module

public import Lynx.Servers.Unbounded
public import Lynx.Concurrent.Traced
public import Lynx.Concurrent.Delivery
public import Lynx.Servers.Always
import all Lynx.Servers.Unbounded

public section

/-! The servers and clients of a law's root, traced (`Lynx.Concurrent.Always.Traced`):
what each does, as events of its own, satisfies a guarantee of what it did
before, when its callbacks keep an invariant of its own history and state
(`Lynx.Concurrent.Always.Server.Keeps`). Facts relating processes then follow
from the messages between them (`Lynx.Concurrent.Always.root_run_traced`). -/

namespace Lynx.Concurrent.Always

open Lynx Lynx.Concurrent Lynx.Servers.GenServer Erlang.erlang Lynx.Concurrent.Kernel

/-- Whether an event may deliver a message (`Lynx.Concurrent.Event.Delivers`):
a send, through an alias or not, a timer, or a request about a table, which may
transfer it. -/
@[expose] def sendsMessage : Event → Bool
  | .send .. => true
  | .request _ (.sendAlias ..) _ | .request _ (.startTimer ..) _ | .request _ (.etsGiveAway ..) _
  | .request _ (.etsNew ..) _ | .request _ (.ets ..) _ => true
  | _ => false

/-- Whether an event carries a state: a loop's turn starting, or a record. -/
@[expose] def carriesState : Event → Bool
  | .request _ (.iterate ..) _ | .request _ (.record _) _ => true
  | _ => false

/-- Whether an event neither may deliver a message nor carries a state. -/
@[expose] def quietEvent (event : Event) : Bool := !sendsMessage event && !carriesState event

theorem sendsMessage_of_quiet {event : Event} (quiet : quietEvent event = true) : sendsMessage event = false := by
  simp only [quietEvent, Bool.and_eq_true, Bool.not_eq_true'] at quiet
  exact quiet.1

/-- Whether an event of a process records `state`, as a server that
publishes does after `init/1` and each callback (`Lynx.Servers.serverCarried`).
A client's records, of the states it ends with or updates to, have the same
shape. -/
@[expose] def Server.Records (self : PID) (event : Event) (state : Term) : Prop :=
  ∃ reply, event = .request self (.record state) (some reply)

/-- An event that carries no state records none. -/
theorem Server.unrecorded {self : PID} {event : Event} (uncarried : carriesState event = false) :
    ∀ state, ¬Server.Records self event state := by
  rintro _ ⟨_, rfl⟩
  cases uncarried

/-- An event that delivers a message sends. -/
theorem sendsMessage_of_sends {self : PID} {event : Event} {message : Term} (sends : Sends self event message) :
    sendsMessage event = true := by
  rcases sends with ⟨_, rfl⟩ | ⟨query, reply, target, rfl, delivers⟩
  · rfl
  · cases query <;> simp [Request.messages] at delivers <;> rfl

/-- Whether an event of `self` sends nothing of the process's own: it sends
nothing, or it is the acknowledgement `GenServer` sends a server's starter,
`{ack, Tag, Return}` or `{nack, Tag, Return}`. -/
@[expose] def RuntimeOnly (self : PID) (event : Event) : Prop :=
  sendsMessage event = false ∨ ∃ starter kind tag returned, (kind = "ack" ∨ kind = "nack") ∧
    event = .send self starter (.tuple #[.atom kind, tag, returned])

/-- An event that sends nothing sends nothing of the process's own. -/
theorem RuntimeOnly.silent {self : PID} {event : Event} (silent : sendsMessage event = false) :
    RuntimeOnly self event :=
  .inl silent

/-- A server's acknowledgement to its starter, `{ack, Tag, Return}` or
`{nack, Tag, Return}`, is the runtime's. -/
theorem RuntimeOnly.acknowledges {self starter : PID} {kind : String} {tag returned : Term}
    (acknowledgement : kind = "ack" ∨ kind = "nack") :
    RuntimeOnly self (.send self starter (.tuple #[.atom kind, tag, returned])) :=
  .inr ⟨starter, kind, tag, returned, acknowledgement, rfl⟩

/-- What an event that sends nothing of its own sends, the runtime makes. -/
theorem RuntimeOnly.runtimeMade {self : PID} {event : Event} {message : Term} (runtime : RuntimeOnly self event)
    (sent : Sends self event message) : RuntimeMade message := by
  rcases runtime with silent | ⟨_, kind, tag, returned, acknowledgement, rfl⟩
  · exact absurd (sendsMessage_of_sends sent) (by simp [silent])
  · rcases sent with ⟨_, same⟩ | ⟨_, _, _, same, -⟩ <;> cases same
    exact .inr (.inr (.inr ⟨kind, tag, returned, acknowledgement, rfl⟩))


/-- An event of `send/2` from `self`: a message to a process, or through an alias. -/
@[expose] def SendEvent (self : PID) (destination message : Term) (event : Event) : Prop :=
  (∃ pid, destination = .pid pid ∧ event = .send self pid message) ∨
  ∃ alias resource reply, destination = .reference alias resource ∧
    event = .request self (.sendAlias alias message) (some reply)

/-- An event of a reply `{Tag, Reply}` from `self` to a caller `{To, Tag}`
(`respond`). -/
@[expose] def ReplyEvent (self : PID) (caller reply : Term) (event : Event) : Prop :=
  ∃ to tag, caller = .tuple #[to, tag] ∧
    ((∃ alias resource, (tag = .cons (.atom "alias") (.reference alias resource) ∨
        ∃ rest, tag = .cons (.cons (.atom "alias") (.reference alias resource)) rest) ∧
      SendEvent self (.reference alias resource) (.tuple #[tag, reply]) event) ∨
    SendEvent self to (.tuple #[tag, reply]) event)

/-- Events that deliver nothing. -/
@[expose] def Undelivering (events : List Event) : Prop := ∀ event ∈ events, ∀ target message, ¬event.Delivers target message

/-- A history extended only by events that deliver nothing, as the server's
record of its state before it replies. -/
@[expose] def Quietly (history history' : List Event) : Prop := ∃ extra, history' = extra ++ history ∧ Undelivering extra

/-- A reply the server may send from a history and state its invariant holds
of: its events satisfy `g`, and keep the invariant. -/
@[expose] def ReplyOk (g : Guarantee) (self : PID) (invariant : List Event → Term → Prop) (history : List Event)
    (state caller reply : Term) : Prop :=
  ∀ event, ReplyEvent self caller reply event → g.holds self history event ∧ invariant (event :: history) state

/-- Whether a message is a call. -/
@[expose] def IsCall (message : Term) : Prop :=
  ∃ caller request, message = .tuple #[.atom "$gen_call", caller, request]

/-- Whether a message is a cast. -/
@[expose] def IsCast (message : Term) : Prop :=
  ∃ request, message = .tuple #[.atom "$gen_cast", request]

/-- A message a server handles without receiving it, as an action of its
loop gives it: one `ok` allows it to receive, other than a call or a cast. -/
@[expose] def Injected (ok : Allowed) (self : PID) (message : Term) : Prop :=
  ok.receives self message ∧ ¬IsCall message ∧ ¬IsCast message

/-- A return of `handle_cast/2`, `handle_info/2` or `handle_continue/2` that
keeps `invariant` of any state it continues or stops with, at the history it
returns at, and whose action handles only a message it may be given. -/
@[expose] def Server.InfoReturn (ok : Allowed) (self : PID) (invariant : List Event → Term → Prop)
    (history : List Event) : Term → Prop
  | .tuple ⟨[.atom "noreply", state]⟩ => invariant history state
  | .tuple ⟨[.atom "noreply", state, returned]⟩ =>
    invariant history state ∧ ActionDelivers (Injected ok self) returned
  | .tuple ⟨[.atom "stop", _, state]⟩ => invariant history state
  | _ => True

/-- The returns only `handle_call/3` has, keeping `invariant`, with a reply
the server may send to `caller`: from the history it returns at, extended by
events that deliver nothing (`Quietly`), where the invariant holds, or, as it
stops, from any history. -/
@[expose] def Server.CallOnly (ok : Allowed) (g : Guarantee) (self : PID) (invariant : List Event → Term → Prop)
    (caller : Term) (history : List Event) : Term → Prop
  | .tuple ⟨[.atom "reply", reply, state]⟩ => invariant history state ∧
      ∀ history', Quietly history history' → invariant history' state →
        ReplyOk g self invariant history' state caller reply
  | .tuple ⟨[.atom "reply", reply, state, returned]⟩ => invariant history state ∧
      ActionDelivers (Injected ok self) returned ∧
      ∀ history', Quietly history history' → invariant history' state →
        ReplyOk g self invariant history' state caller reply
  | .tuple ⟨[.atom "stop", _, reply, state]⟩ => invariant history state ∧
      ∀ history', ReplyOk g self invariant history' state caller reply
  | _ => True

/-- A return of `handle_call/3` from `caller`, traced (`Server.CallOnly`). -/
@[expose] def Server.CallReturn (ok : Allowed) (g : Guarantee) (self : PID) (invariant : List Event → Term → Prop)
    (caller : Term) (history : List Event) (returned : Term) : Prop :=
  Server.InfoReturn ok self invariant history returned ∧ Server.CallOnly ok g self invariant caller history returned

/-- What a callback may raise: anything, throwing only a value `returns`
holds of, as a thrown value is the callback's return. -/
@[expose] def Throwing (returns : List Event → Term → Prop) (history : List Event) (exception : Exception) : Prop :=
  ∀ value, exception = .throw value → returns history value

/-- A return of `init/1` that keeps `invariant` of any state it starts with,
at the history it returns at. -/
@[expose] def Server.InitReturn (ok : Allowed) (self : PID) (invariant : List Event → Term → Prop)
    (history : List Event) : Term → Prop
  | .tuple ⟨[.atom "ok", state]⟩ => invariant history state
  | .tuple ⟨[.atom "ok", state, returned]⟩ => invariant history state ∧ ActionDelivers (Injected ok self) returned
  | _ => True

/-- What a server's action delivers: a message it may be given (`Injected`),
or `timeout`. -/
@[expose] def Server.Delivers (ok : Allowed) (self : PID) : Action → Prop
  | .message message => Injected ok self message
  | .timeout _ => ok.receives self (.atom "timeout")
  | _ => True

/-- What one process guarantees of its own events (`Guarantee.ofParts`):
the messages it sends, the states it carries as a client and records as a
server, given its own history before each, and what its loop carries between
its turns. -/
structure Part where
  sends : List Event → Term → Prop
  carries : List Event → Term → Prop
  iterates : List Event → Term → Prop
  records : List Event → Term → Prop := fun _ _ => True

/-- A server's part: it sends what `sends` allows, records only states its
invariant holds of, and its loop carries between its turns the states its
invariant holds of, with the actions it may be given, as `Server.Keeps`
requires. -/
@[expose] def Part.server (ok : Allowed) (self : PID) (invariant : List Event → Term → Prop)
    (sends : List Event → Term → Prop) : Part where
  sends := sends
  carries _ _ := True
  iterates history argument :=
    ∃ state action, argument = .tuple #[state, action.toTerm] ∧ invariant history state ∧ Server.Delivers ok self action
  records := invariant

/-- A client's part: it sends what `sends` allows, carries the states
`carries` allows, and its loop carries between its turns the states its
invariant holds of, with the turns it has left, as `Client.Keeps` requires. -/
@[expose] def Part.client (invariant sends carries : List Event → Term → Prop) : Part where
  sends := sends
  carries := carries
  iterates history argument := ∃ remaining state, argument = .tuple #[.integer remaining, state] ∧ invariant history state

/-- Callbacks that keep `invariant` of a server's own history and state,
which `ok` allows as recorded: every event the server takes that sends no
message of its own (`RuntimeOnly`) keeps the invariant and, unless it records
the state, satisfies `g`. A record of a state the invariant holds of
satisfies `g`, and so does every reply it sends from a callback's return. Each callback is traced from a history and
state the invariant holds of, given the message it handles, received last
when it is a call or a cast, and returns or throws what keeps the invariant. The server
carries exactly such states and actions between the turns of its loop. -/
structure Server.Keeps (ok : Allowed) (g : Guarantee) (processId : PID) (callbacks : Callbacks)
    (argument : Term) (invariant : List Event → Term → Prop) : Prop where
  /-- `init/1`, given the server's argument, starts from no history and
  returns a state the invariant holds of. -/
  init : Returns ok g processId [] (Server.InitReturn ok processId invariant)
    (Throwing (Server.InitReturn ok processId invariant)) (callback callbacks.«init/1» (· argument))
  allowed : ∀ history state, invariant history state → ok processId state
  /-- The server replies `{Tag, Reply}` to the callers `{To, Tag}` it was asked by. -/
  replies : ∀ to tag reply target, Asked ok processId (.tuple #[to, tag]) → ok.receives target (.tuple #[tag, reply])
  /-- Every event of the server that sends nothing of its own, such as its
  acknowledgement to its starter, satisfies the guarantee, unless it records
  the server's state. -/
  neutral : ∀ history event, RuntimeOnly processId event → (∀ state, ¬Server.Records processId event state) →
    g.holds processId history event
  /-- A record of a state the invariant holds of, as the server records after
  `init/1` and each callback when it publishes, satisfies the guarantee. -/
  recorded : ∀ history state reply, invariant history state →
    g.holds processId history (.request processId (.record state) (some reply))
  /-- Every such event keeps the invariant, with the state unchanged. They
  include receiving any message, before a callback handles it, if one does,
  so an invariant about received messages must hold of those not yet
  handled. -/
  stable : ∀ history state event, invariant history state → RuntimeOnly processId event →
    invariant (event :: history) state
  carries : ∀ history argument, g.iterates processId history argument ↔
    ∃ state action, argument = .tuple #[state, action.toTerm] ∧ invariant history state ∧ Server.Delivers ok processId action
  system : ∀ history state caller reason, invariant history state →
    ok.receives processId (.tuple #[.atom "system", caller, .tuple #[.atom "terminate", reason]]) →
    ReplyOk g processId invariant history state caller (.atom "ok")
  call : ∀ handleCall, callbacks.«handle_call/3» = some handleCall → ∀ request caller state history sender,
    invariant history state → ok.receives processId (.tuple #[.atom "$gen_call", caller, request]) →
    Returns ok g processId (.receive processId sender (.tuple #[.atom "$gen_call", caller, request]) :: history)
      (Server.CallReturn ok g processId invariant caller) (Throwing (Server.CallReturn ok g processId invariant caller))
      (handleCall request caller state) := by
    intro _ found; cases found
  cast : ∀ handleCast, callbacks.«handle_cast/2» = some handleCast → ∀ request state history sender,
    invariant history state → ok.receives processId (.tuple #[.atom "$gen_cast", request]) →
    Returns ok g processId (.receive processId sender (.tuple #[.atom "$gen_cast", request]) :: history)
      (Server.InfoReturn ok processId invariant) (Throwing (Server.InfoReturn ok processId invariant))
      (handleCast request state) := by
    intro _ found; cases found
  info : ∀ handleInfo, callbacks.«handle_info/2» = some handleInfo → ∀ message state history,
    invariant history state → ok.receives processId message →
    Returns ok g processId history (Server.InfoReturn ok processId invariant) (Throwing (Server.InfoReturn ok processId invariant))
      (handleInfo message state) := by
    intro _ found; cases found
  continued : ∀ handleContinue, callbacks.«handle_continue/2» = some handleContinue → ∀ continuation state history,
    invariant history state →
    Returns ok g processId history (Server.InfoReturn ok processId invariant) (Throwing (Server.InfoReturn ok processId invariant))
      (handleContinue continuation state) := by
    intro _ found; cases found
  terminate : ∀ terminate, callbacks.«terminate/2» = some terminate → ∀ reason state history,
    Returns ok g processId history (fun _ _ => True) (fun _ _ => True) (terminate reason state) := by
    intro _ found; cases found
  /-- The loop checks no invariant of its own, as the servers of a law over
  any number of clients and turns do not. -/
  unchecked : callbacks.invariant = none := by rfl
  noHistory : callbacks.histories = false := by rfl
  unsettled : callbacks.settles = none := by rfl
  unrecurring : callbacks.recurs = [] := by rfl

/-- An event of `send/2` delivers only its message. -/
theorem SendEvent.sends {self : PID} {destination message sent : Term} {event : Event}
    (send : SendEvent self destination message event) (sends : Sends self event sent) : sent = message := by
  rcases send with ⟨_, -, rfl⟩ | ⟨_, _, _, -, rfl⟩
  · rcases sends with ⟨_, same⟩ | ⟨_, _, _, same, -⟩ <;> cases same
    rfl
  · rcases sends with ⟨_, same⟩ | ⟨_, _, _, same, delivers⟩ <;> cases same
    exact delivers.2

/-- A reply delivers only `{Tag, Reply}`. -/
theorem ReplyEvent.sends {self : PID} {caller reply sent : Term} {event : Event}
    (replies : ReplyEvent self caller reply event) (sends : Sends self event sent) : ∃ tag, sent = .tuple #[tag, reply] := by
  obtain ⟨to, tag, -, shape⟩ := replies
  rcases shape with ⟨_, _, -, send⟩ | send <;> exact ⟨tag, SendEvent.sends send sends⟩

/-- An event of `send/2` records no state. -/
theorem SendEvent.unrecorded {self : PID} {destination message : Term} {event : Event}
    (send : SendEvent self destination message event) : ∀ state, ¬Server.Records self event state := by
  rintro _ ⟨_, rfl⟩
  rcases send with ⟨_, -, same⟩ | ⟨_, _, _, -, same⟩ <;> cases same

/-- A reply records no state. -/
theorem ReplyEvent.unrecorded {self : PID} {caller reply : Term} {event : Event}
    (replies : ReplyEvent self caller reply event) : ∀ state, ¬Server.Records self event state := by
  obtain ⟨to, tag, -, shape⟩ := replies
  rcases shape with ⟨_, _, -, send⟩ | send <;> exact send.unrecorded

variable {ok : Allowed} {g : Guarantee} {self : PID}

/-- Sending a message without recording it (`Lynx.Term.sendMessage`), traced:
it takes one event sending the message, which `g` must hold of, and returns at
the history after it. -/
theorem sendMessage_returns (destination message : Term) {history : List Event}
    (allowed : ∀ target, (destination = .pid target ∨ ∃ alias resource, destination = .reference alias resource ∧
      target = alias.dropLast) → ok.receives target message)
    (guarantee : ∀ event, SendEvent self destination message event → g.holds self history event) :
    Returns ok g self history
      (fun history' _ => ∃ event, SendEvent self destination message event ∧ history' = event :: history)
      (fun history' exception => history' = history ∧ ∀ value, exception ≠ .throw value)
      (Term.sendMessage destination message) := by
  unfold Term.sendMessage
  split
  · exact .send (allowed _ (.inl rfl)) (guarantee _ (.inl ⟨_, rfl, rfl⟩)) (.ok ⟨_, .inl ⟨_, rfl, rfl⟩, rfl⟩)
  · refine .request (fun _ states => by cases states)
      (fun _ _ sent => by obtain ⟨rfl, rfl⟩ := sent; exact allowed _ (.inr ⟨_, _, rfl, rfl⟩))
      (fun _ _ same => by cases same) (fun reply _ => ?_) fun reply history' _ same => .ok ?_
    · simpa [Event.own, Request.isPersistentAwait, Guarantee.Holds] using guarantee _ (.inr ⟨_, _, _, rfl, rfl⟩)
    · rcases same with ⟨-, defers⟩ | rfl
      · cases defers
      · exact ⟨_, .inr ⟨_, _, reply, rfl, rfl⟩, by simp [ownAfter, Event.own, Request.isPersistentAwait]⟩
  · unfold Term.sendElsewhere
    split <;> exact .error ⟨rfl, fun _ same => by cases same⟩

/-- Recording an event, as a server whose law keeps its history does
(`Lynx.Term.recordEvent`), traced: it takes no event, and records a state `ok`
must allow, before `next`. -/
theorem recordEvent_returns (dispatcher : Dispatcher) (event : Term) {history : List Event}
    {returns : List Event → Term → Prop} {throws : List Event → Exception → Prop} {next : Result}
    (records : dispatcher.histories = true → ∀ state, ok self state)
    (rest : Returns ok g self history returns throws next) :
    Returns ok g self history returns throws (Term.recordEvent dispatcher event next) := by
  unfold Term.recordEvent
  split
  · exact rest
  · rename_i kept
    refine .get fun env _ _ => ?_
    split
    · exact .set (fun _ _ => records (by simpa using kept) _) rest
    · exact rest

/-- `send/2`, traced, as `sendMessage_returns`: a dispatcher that keeps
histories records the message first, which `ok` must then allow
(`lynx_unrecorded`). -/
theorem send_returns (dispatcher : Dispatcher) (destination message : Term) {history : List Event}
    (allowed : ∀ target, (destination = .pid target ∨ ∃ alias resource, destination = .reference alias resource ∧
      target = alias.dropLast) → ok.receives target message)
    (guarantee : ∀ event, SendEvent self destination message event → g.holds self history event)
    (records : dispatcher.histories = true → ∀ state, ok self state := by lynx_unrecorded) :
    Returns ok g self history
      (fun history' _ => ∃ event, SendEvent self destination message event ∧ history' = event :: history)
      (fun history' exception => history' = history ∧ ∀ value, exception ≠ .throw value)
      («send/2» dispatcher destination message) := by
  unfold «send/2»
  split
  · exact .send (allowed _ (.inl rfl)) (guarantee _ (.inl ⟨_, rfl, rfl⟩))
      (recordEvent_returns dispatcher _ records (.ok ⟨_, .inl ⟨_, rfl, rfl⟩, rfl⟩))
  · refine .request (fun _ states => by cases states)
      (fun _ _ sent => by obtain ⟨rfl, rfl⟩ := sent; exact allowed _ (.inr ⟨_, _, rfl, rfl⟩))
      (fun _ _ same => by cases same) (fun reply _ => ?_)
      fun reply history' _ same => recordEvent_returns dispatcher _ records (.ok ?_)
    · simpa [Event.own, Request.isPersistentAwait, Guarantee.Holds] using guarantee _ (.inr ⟨_, _, _, rfl, rfl⟩)
    · rcases same with ⟨-, defers⟩ | rfl
      · cases defers
      · exact ⟨_, .inr ⟨_, _, reply, rfl, rfl⟩, by simp [ownAfter, Event.own, Request.isPersistentAwait]⟩
  · unfold Term.sendElsewhere
    split <;> exact .error ⟨rfl, fun _ same => by cases same⟩

/-- A reply to a caller, traced: it takes one event of the reply, if any,
which `g` must hold of, and returns at the history after it. -/
theorem respond_returns (dispatcher : Dispatcher) (caller reply : Term) {history : List Event}
    (allowed : ∀ to tag, caller = .tuple #[to, tag] → ∀ target, ok.receives target (.tuple #[tag, reply]))
    (guarantee : ∀ event, ReplyEvent self caller reply event → g.holds self history event) :
    Returns ok g self history
      (fun history' _ => history' = history ∨ ∃ event, ReplyEvent self caller reply event ∧ history' = event :: history)
      (fun history' exception => history' = history ∧ ∀ value, exception ≠ .throw value)
      (respond dispatcher caller reply) := by
  unfold respond
  split
  · rename_i to tag
    have sent : ∀ (to' : Term) (shape : ∀ event, SendEvent self to' (.tuple #[tag, reply]) event →
          ReplyEvent self (.tuple #[to, tag]) reply event),
        (∀ target, ok.receives target (.tuple #[tag, reply])) →
        Returns ok g self history
          (fun history' _ => history' = history ∨ ∃ event, ReplyEvent self (.tuple #[to, tag]) reply event ∧
            history' = event :: history)
          (fun history' exception => history' = history ∧ ∀ value, exception ≠ .throw value)
          (Term.sendMessage to' (.tuple #[tag, reply])) := by
      intro to' shape allowed'
      refine (sendMessage_returns _ _ (fun _ _ => allowed' _) fun event sent => guarantee event (shape event sent)).weaken
        (fun history' _ sent => ?_) fun _ _ same => same
      obtain ⟨event, sent, rfl⟩ := sent
      exact .inr ⟨event, shape event sent, rfl⟩
    have aliased : ∀ alias resource, (tag = .cons (.atom "alias") (.reference alias resource) ∨
        ∃ rest, tag = .cons (.cons (.atom "alias") (.reference alias resource)) rest) →
        Returns ok g self history
          (fun history' _ => history' = history ∨ ∃ event, ReplyEvent self (.tuple #[to, tag]) reply event ∧
            history' = event :: history)
          (fun history' exception => history' = history ∧ ∀ value, exception ≠ .throw value)
          (respond.respondAlias dispatcher (.reference alias resource) tag reply) := by
      intro alias resource shape
      unfold respond.respondAlias
      exact (sent _ (fun event sent => ⟨_, _, rfl, .inl ⟨_, _, shape, sent⟩⟩) (allowed _ _ rfl)).bind
        fun _ _ returned => .ok returned
    split
    · exact aliased _ _ (.inl rfl)
    · exact aliased _ _ (.inr ⟨_, rfl⟩)
    · refine Returns.tryWith (sent _ (fun event sent => ⟨_, _, rfl, .inr sent⟩) (allowed _ _ rfl))
        (fun _ same => by obtain ⟨rfl, -⟩ := same; exact ⟨rfl, fun _ same => by cases same⟩)
        (fun _ _ returned => .ok returned) fun _ _ _ same => ?_
      obtain ⟨rfl, -⟩ := same
      exact .ok (.inl rfl)
  · exact .error ⟨rfl, fun _ same => by cases same⟩

/-- `GenServer.reply/2`, traced, as `respond_returns`: a dispatcher that
keeps histories records the reply first, which `ok` must then allow
(`lynx_unrecorded`). -/
theorem reply_returns (dispatcher : Dispatcher) (caller reply : Term) {history : List Event}
    (allowed : ∀ to tag, caller = .tuple #[to, tag] → ∀ target, ok.receives target (.tuple #[tag, reply]))
    (guarantee : ∀ event, ReplyEvent self caller reply event → g.holds self history event)
    (records : dispatcher.histories = true → ∀ state, ok self state := by lynx_unrecorded) :
    Returns ok g self history
      (fun history' _ => history' = history ∨ ∃ event, ReplyEvent self caller reply event ∧ history' = event :: history)
      (fun history' exception => history' = history ∧ ∀ value, exception ≠ .throw value)
      (Elixir.GenServer.«reply/2» dispatcher caller reply) := by
  unfold Elixir.GenServer.«reply/2» respondRecorded
  exact recordEvent_returns dispatcher _ records (respond_returns dispatcher caller reply allowed guarantee)

attribute [local instance high] Concurrent.Kernel.pidBEq

section Loop

variable {callbacks : Callbacks} {argument : Term} {invariant : List Event → Term → Prop}

/-- A request of `self` satisfies `g` as its own events when its event does. -/
private theorem holds_own {query : Request} {history : List Event} {reply : Term}
    (holds : g.holds self history (.request self query (some reply))) :
    g.Holds self history ((Event.request self query (some reply)).own self) := by
  simp only [Event.own, beq_self_eq_true, Bool.true_and]
  split <;> simp [Guarantee.Holds, holds]

/-- A request that neither sends nor carries a state satisfies `g`, which
holds of every such event. -/
private theorem holds_quiet {query : Request} (neutral : ∀ history event, quietEvent event = true → g.holds self history event)
    (quiet : ∀ reply, quietEvent (.request self query (some reply)) = true) (history : List Event) (reply : Term) :
    g.Holds self history ((Event.request self query (some reply)).own self) :=
  holds_own (neutral _ _ (quiet reply))

/-- A request that sends nothing keeps the invariant. -/
private theorem stable_quiet (keeps : Server.Keeps ok g self callbacks argument invariant) {query : Request}
    (quiet : ∀ reply, sendsMessage (.request self query (some reply)) = false) {history : List Event}
    {state : Term} (holding : invariant history state) (reply : Term) :
    invariant (ownAfter self (.request self query (some reply)) history) state := by
  simp only [ownAfter, Event.own, beq_self_eq_true, Bool.true_and]
  split
  · simpa using keeps.stable _ _ _ holding (.silent (quiet reply))
  · simpa using holding

/-- A request that sends no message sends none to any target. -/
private theorem unsent_of_quiet {query : Request} (quiet : ∀ reply, sendsMessage (.request self query (some reply)) = false)
    (target : PID) (message : Term) : ¬query.messages self target message := by
  intro sends
  have := quiet .nil
  cases query <;> simp_all [sendsMessage, Request.messages]

/-- A request that neither sends nor loops, traced, from a history the
invariant holds at, when its event satisfies `g`. -/
private theorem request_quiet (keeps : Server.Keeps ok g self callbacks argument invariant) {query : Request} {β : Type}
    {next : Term → Result β} {count : Option Nat}
    (quiet : ∀ reply, sendsMessage (.request self query (some reply)) = false)
    (states : ∀ state, query.states state → ok self state)
    (unlooped : ∀ fuel argument, query ≠ .iterate fuel argument) {history : List Event} {state : Term}
    (holding : invariant history state) (holds : ∀ reply, g.holds self history (.request self query (some reply)))
    (rest : ∀ reply history', Quietly history history' → invariant history' state →
      Traced ok g self count history' (next reply)) :
    Traced ok g self count history (.request query next) :=
  .request states (fun _ _ sends => absurd sends (unsent_of_quiet quiet _ _)) unlooped
    (fun reply _ => holds_own (holds reply)) fun reply history' _ same => rest reply history' (by
      rcases same with ⟨rfl, -⟩ | rfl
      · exact ⟨[], rfl, fun _ mem => absurd mem List.not_mem_nil⟩
      · refine ⟨_, rfl, fun event mem target message delivers => ?_⟩
        simp only [Event.own, beq_self_eq_true, Bool.true_and] at mem
        split at mem
        · simp only [List.reverse_singleton, List.mem_singleton] at mem
          subst mem
          exact unsent_of_quiet quiet _ _ delivers
        · cases mem) (by
      rcases same with ⟨rfl, -⟩ | rfl
      · exact holding
      · exact stable_quiet keeps quiet holding reply)

/-- `process_info/2`, traced: one request, which sends nothing. -/
private theorem processInfo_returns (neutral : ∀ history event, quietEvent event = true → g.holds self history event)
    (dispatcher : Dispatcher) (target item : Term) (history : List Event) :
    Returns ok g self history (fun _ _ => True) (fun _ _ => True) («process_info/2» dispatcher target item) := by
  unfold «process_info/2»
  split
  · exact .request (fun _ states => by cases states) (fun _ _ sent => by cases sent) (fun _ _ same => by cases same)
      (fun reply _ => holds_quiet neutral (fun _ => rfl) _ reply) fun _ _ _ _ => .ok trivial
  · exact .error trivial
  · exact .error trivial

/-- Ending a server, traced from any history: it sends nothing but what its
`terminate/2` sends. -/
private theorem terminate_traced (keeps : Server.Keeps ok g self callbacks argument invariant) (dispatcher : Dispatcher)
    {server : Server} (same : server.callbacks = callbacks) (state : Term) (exception : Exception) (stacktrace : Bool)
    (history : List Event) :
    Returns ok g self history (fun _ (_ : Term) => True) (fun _ _ => True)
      (terminate dispatcher server state exception stacktrace) := by
  have calls : ∀ history', Returns ok g self history' (fun _ (_ : Term) => True) (fun _ _ => True)
      (terminate.callTerminate server.callbacks state exception) := by
    intro history'
    unfold terminate.callTerminate
    split
    · exact .error trivial
    · rename_i terminate found
      rw [same] at found
      exact Returns.tryWith (keeps.terminate _ found _ _ history') (fun _ _ => trivial)
        (fun _ _ _ => .error trivial) fun _ _ _ _ => by split <;> exact .error trivial
  unfold terminate
  dsimp only
  split
  · exact (processInfo_returns (fun _ _ quiet => keeps.neutral _ _ (.silent (sendsMessage_of_quiet quiet))
      (Server.unrecorded (by simp_all [quietEvent]))) _ _ _ history).bind fun _ _ _ => calls _
  · exact calls _

private theorem delivers_of_actionT {action' : Term} {started : Action}
    (delivers : ActionDelivers (Injected ok self) action') (found : action action' = some (.ok started)) :
    Server.Delivers ok self started := by
  cases started with
  | message message => exact delivers.1 message found
  | timeout duration => exact (delivers.2 duration found).1
  | _ => trivial

/-- Recording a state, as a server that publishes does, traced. -/
private theorem holds_traced (keeps : Server.Keeps ok g self callbacks argument invariant) {state : Term}
    {history : List Event} (holding : invariant history state) {event : Option Term} {next : Result}
    (rest : ∀ history', Quietly history history' → invariant history' state →
      Traced ok g self none history' next) :
    Traced ok g self none history (holds callbacks state event next) := by
  unfold holds
  simp only [keeps.noHistory, Bool.false_eq_true, ↓reduceIte]
  unfold checked
  simp only [keeps.unchecked]
  unfold observed
  split
  · exact request_quiet (query := .record state) keeps (fun _ => rfl)
      (fun _ found => by cases found; exact keeps.allowed _ _ holding)
      (fun _ _ same => by cases same) holding (fun _ => keeps.recorded _ _ _ holding)
      fun _ history' quietly holding' => rest _ quietly holding'
  · exact rest _ ⟨[], rfl, fun _ mem => absurd mem List.not_mem_nil⟩ holding

private theorem replied_traced (keeps : Server.Keeps ok g self callbacks argument invariant) (dispatcher : Dispatcher)
    {server : Server} (same : server.callbacks = callbacks) {next : Term → Action → Result}
    (rest : ∀ history state action, invariant history state → Server.Delivers ok self action →
      Traced ok g self none history (next state action))
    {event returned : Term} {history : List Event} (holding : Server.InfoReturn ok self invariant history returned) :
    Traced ok g self none history (replied dispatcher server next event returned) := by
  subst same
  unfold replied
  split
  · exact holds_traced keeps holding fun _ _ holding' => rest _ _ .infinity holding' trivial
  · obtain ⟨holding, delivers⟩ := holding
    split
    · rename_i started found
      exact holds_traced keeps holding fun _ _ holding' =>
        rest _ _ _ holding' (delivers_of_actionT delivers found)
    · exact .error
    · exact (terminate_traced keeps dispatcher rfl _ _ _ _).toTraced
  · exact holds_traced keeps holding fun _ _ _ =>
      (terminate_traced keeps dispatcher rfl _ _ _ _).toTraced
  · exact (terminate_traced keeps dispatcher rfl _ _ _ _).toTraced

/-- A reply of the server loop, traced. -/
private theorem respond_traced (dispatcher : Dispatcher)
    {caller reply state : Term} {history : List Event} (holding : invariant history state)
    (replies : ReplyOk g self invariant history state caller reply)
    (allowed : ∀ to tag, caller = .tuple #[to, tag] → ∀ target, ok.receives target (.tuple #[tag, reply]))
    {next : Term → Result}
    (rest : ∀ history' value, invariant history' state → Traced ok g self none history' (next value)) :
    Traced ok g self none history (respond dispatcher caller reply >>= next) := by
  refine (respond_returns dispatcher caller reply allowed fun event sent => (replies event sent).1).traced
    fun history' _ found => rest _ _ ?_
  rcases found with rfl | ⟨event, sent, rfl⟩
  · exact holding
  · exact (replies event sent).2

private theorem called_traced (keeps : Server.Keeps ok g self callbacks argument invariant) (dispatcher : Dispatcher)
    {server : Server} (same : server.callbacks = callbacks) {next : Term → Action → Result}
    (rest : ∀ history state action, invariant history state → Server.Delivers ok self action →
      Traced ok g self none history (next state action))
    (caller : Term) (allowed : ∀ reply to tag, caller = .tuple #[to, tag] → ∀ target,
      ok.receives target (.tuple #[tag, reply]))
    {request returned : Term} {history : List Event}
    (holding : Server.CallReturn ok g self invariant caller history returned) :
    Traced ok g self none history (called dispatcher server next caller request returned) := by
  obtain ⟨info, call⟩ := holding
  unfold called
  split
  · rw [same]
    obtain ⟨holding, replies⟩ := call
    exact holds_traced keeps holding fun _ quietly holding' =>
      respond_traced dispatcher holding' (replies _ quietly holding') (allowed _) fun _ _ holding'' =>
        rest _ _ .infinity holding'' trivial
  · obtain ⟨holding, delivers, replies⟩ := call
    split
    · rename_i started found
      rw [same]
      exact holds_traced keeps holding fun _ quietly holding' =>
        respond_traced dispatcher holding' (replies _ quietly holding') (allowed _) fun _ _ holding'' =>
          rest _ _ _ holding'' (delivers_of_actionT delivers found)
    · exact .error
    · exact (terminate_traced keeps dispatcher same _ _ _ _).toTraced
  · rw [same]
    obtain ⟨holding, replies⟩ := call
    refine holds_traced keeps holding fun history' _ _ => ?_
    refine Returns.tryWithTraced (terminate_traced keeps dispatcher (by simp) _ _ _ history')
      (fun history'' _ _ => ?_) fun history'' _ _ _ => ?_
    · exact (respond_returns dispatcher _ _ (allowed _) fun event sent => (replies history'' event sent).1).traced
        fun _ _ _ => .ok
    · exact (respond_returns dispatcher _ _ (allowed _) fun event sent => (replies history'' event sent).1).traced
        fun _ _ _ => .error
  · exact replied_traced keeps dispatcher same rest info

private theorem run_traced (keeps : Server.Keeps ok g self callbacks argument invariant) (dispatcher : Dispatcher)
    {server : Server} (same : server.callbacks = callbacks) {returns : List Event → Term → Prop} {call : Result}
    {history : List Event} (yields : Returns ok g self history returns (Throwing returns) call)
    {next : Term → Result} (rest : ∀ history' value, returns history' value → Traced ok g self none history' (next value)) :
    Traced ok g self none history (run dispatcher server call next) := by
  unfold run
  refine Returns.tryWithTraced yields rest fun history' exception _ thrown => ?_
  split
  · exact rest _ _ (thrown _ rfl)
  · exact (terminate_traced keeps dispatcher same _ _ _ _).toTraced

private theorem callback_returns {α : Type 1} {history : List Event} {returns : List Event → Term → Prop}
    {function : Option α} {apply : α → Result}
    (applied : ∀ found, function = some found →
      Returns ok g self history returns (Throwing returns) (apply found)) :
    Returns ok g self history returns (Throwing returns) (callback function apply) := by
  unfold callback
  split
  · exact applied _ rfl
  · exact .error fun _ found => by cases found

/-- Handling a message the server may handle, traced, from a history the
invariant holds at for its state, where a call or a cast was received last. -/
private theorem handle_traced (keeps : Server.Keeps ok g self callbacks argument invariant) (dispatcher : Dispatcher)
    {server : Server} (same : server.callbacks = callbacks) {next : Term → Action → Result}
    (rest : ∀ history state action, invariant history state → Server.Delivers ok self action →
      Traced ok g self none history (next state action))
    (replies : ∀ caller request reply to tag,
      ok.receives self (.tuple #[.atom "$gen_call", caller, request]) → caller = .tuple #[to, tag] →
        ∀ target, ok.receives target (.tuple #[tag, reply]))
    (sender : Sender) {message : Term} {history : List Event} (holding : invariant history server.state)
    (delivered : ok.receives self message)
    (origin : IsCall message ∨ IsCast message → ∃ earlier, history = .receive self sender message :: earlier ∧
      invariant earlier server.state)
    (systemReplies : ∀ caller reason to tag, message = .tuple #[.atom "system", caller,
      .tuple #[.atom "terminate", reason]] → caller = .tuple #[to, tag] → ∀ target,
        ok.receives target (.tuple #[tag, .atom "ok"])) :
    Traced ok g self none history (handle dispatcher server next sender message) := by
  have info : Traced ok g self none history (info dispatcher server next sender message) := by
    unfold info
    split
    · simp only [same, keeps.noHistory, Bool.false_eq_true, ↓reduceIte]
      exact rest _ _ .infinity holding trivial
    · rename_i handleInfo found
      rw [same] at found
      exact run_traced keeps dispatcher same (keeps.info _ found _ _ _ holding delivered)
        fun _ _ returned => replied_traced keeps dispatcher same rest returned
  unfold handle
  split
  · rename_i caller reason
    exact (respond_returns dispatcher _ _ (fun to tag shape => systemReplies _ _ to tag rfl shape)
      fun event sent => (keeps.system _ _ _ _ holding delivered event sent).1).traced
      fun _ _ _ => (terminate_traced keeps dispatcher same _ _ _ _).toTraced
  · exact .error
  · split
    · exact (terminate_traced keeps dispatcher same _ _ _ _).toTraced
    · exact info
  · rename_i caller request
    obtain ⟨earlier, rfl, holding'⟩ := origin (.inl ⟨_, _, rfl⟩)
    refine run_traced keeps dispatcher same (callback_returns fun handleCall found => ?_)
      fun _ _ returned => called_traced keeps dispatcher same rest _
        (fun reply to tag shape => replies _ _ reply to tag delivered shape) returned
    rw [same] at found
    exact keeps.call _ found _ _ _ _ _ holding' delivered
  · obtain ⟨earlier, rfl, holding'⟩ := origin (.inr ⟨_, rfl⟩)
    refine run_traced keeps dispatcher same (callback_returns fun handleCast found => ?_)
      fun _ _ returned => replied_traced keeps dispatcher same rest returned
    rw [same] at found
    exact keeps.cast _ found _ _ _ _ holding' delivered
  · exact info

/-- An action of the server loop, traced. -/
private theorem act_traced (keeps : Server.Keeps ok g self callbacks argument invariant) (dispatcher : Dispatcher)
    {server : Server} (same : server.callbacks = callbacks) {next : Term → Action → Result}
    (rest : ∀ history state action, invariant history state → Server.Delivers ok self action →
      Traced ok g self none history (next state action))
    (replies : ∀ caller request reply to tag,
      ok.receives self (.tuple #[.atom "$gen_call", caller, request]) → caller = .tuple #[to, tag] →
        ∀ target, ok.receives target (.tuple #[tag, reply]))
    (systemReplies : ∀ caller reason to tag,
      ok.receives self (.tuple #[.atom "system", caller, .tuple #[.atom "terminate", reason]]) →
      caller = .tuple #[to, tag] → ∀ target, ok.receives target (.tuple #[tag, .atom "ok"]))
    {history : List Event} (holding : invariant history server.state)
    {action : Action} (delivers : Server.Delivers ok self action) :
    Traced ok g self none history (act dispatcher server next action) := by
  have received : ∀ sender message, ok.receives self message →
      Traced ok g self none (.receive self sender message :: history)
        (handle dispatcher server next sender message) := fun sender message allowed =>
    handle_traced keeps dispatcher same rest replies sender (keeps.stable _ _ _ holding (.silent rfl)) allowed
      (fun _ => ⟨_, rfl, holding⟩) fun caller reason to tag shape => by subst shape; exact systemReplies _ _ _ _ allowed
  cases action with
  | infinity =>
    refine .receive (fun _ _ _ => keeps.neutral _ _ (.silent rfl) (Server.unrecorded rfl)) (fun env sender message value _ allowed selected => ?_)
      (keeps.neutral _ _ (.silent rfl) (Server.unrecorded rfl)) .error
    cases selected
    exact received sender message allowed
  | timeout duration =>
    unfold act
    have timeouts : Returns ok g self history (fun history' _ => history' = history) (fun _ _ => True)
        (ReceiveTimeout.ofTerm duration) := by
      unfold ReceiveTimeout.ofTerm
      repeat (first | exact .ok rfl | exact .error trivial | split)
    refine timeouts.traced fun history' _ same' => ?_
    subst same'
    refine .receive (fun _ _ _ => keeps.neutral _ _ (.silent rfl) (Server.unrecorded rfl)) (fun env sender message value _ allowed selected => ?_)
      (keeps.neutral _ _ (.silent rfl) (Server.unrecorded rfl)) ?_
    · cases selected
      exact received sender message allowed
    · exact handle_traced keeps dispatcher same rest replies _ (keeps.stable _ _ _ holding (.silent rfl)) delivers
        (fun found => by rcases found with ⟨_, _, called⟩ | ⟨_, called⟩ <;> cases called)
        fun _ _ _ _ found => by cases found
  | message message =>
    exact handle_traced keeps dispatcher same rest replies _ holding delivers.1
      (fun found => found.elim (absurd · delivers.2.1) (absurd · delivers.2.2))
      fun caller reason to tag shape => by subst shape; exact systemReplies _ _ _ _ delivers.1
  | «continue» continuation =>
    refine run_traced keeps dispatcher same (callback_returns fun handleContinue found => ?_)
      fun _ _ returned => replied_traced keeps dispatcher same rest returned
    rw [same] at found
    exact keeps.continued _ found _ _ _ holding

/-- The turns of the server loop, traced, from what the server carries. -/
private theorem turn_traced (keeps : Server.Keeps ok g self callbacks argument invariant) (dispatcher : Dispatcher) :
    ∀ bound (server : Server) argument history, server.callbacks = callbacks → g.iterates self history argument →
      Traced ok g self none history (turn dispatcher server bound argument)
  | 0, _, _, _, _, _ => .error
  | bound + 1, server, argument, history, same, allowed => by
    obtain ⟨state, action, rfl, holding, delivers⟩ := (keeps.carries _ _).1 allowed
    show Traced ok g self none history (match Action.ofTerm action.toTerm with
      | some action => act dispatcher { server with state } (fun state action =>
          iterating server.callbacks 0 state action (turn dispatcher server bound)) action
      | none => .error .exhausted)
    rw [ofTerm_toTerm]
    have plain : server.callbacks.settles = none := same ▸ keeps.unsettled
    have plain' : server.callbacks.recurs = [] := same ▸ keeps.unrecurring
    simp only [iterating, plain, plain']
    refine act_traced (server := { server with state }) keeps dispatcher same (fun history' state' action' holding' delivers' => ?_)
      (fun caller request reply to tag allowed shape target => keeps.replies to tag _ _ (by
        subst shape; exact .inl ⟨_, allowed⟩))
      (fun caller reason to tag allowed shape target => keeps.replies to tag _ _ (by
        subst shape; exact .inr ⟨_, allowed⟩))
      holding delivers
    exact .iterate rfl (keeps.neutral _ _ (.silent rfl) (fun _ ⟨_, same⟩ => by cases same)) ((keeps.carries _ _).2 ⟨_, _, rfl, keeps.stable _ _ _ holding' (.silent rfl), delivers'⟩)
      fun argument history'' allowed' => turn_traced keeps dispatcher bound server argument history'' same allowed'

/-- The server loop, traced, from a history and state the invariant holds of. -/
theorem Server.serve_traced (keeps : Server.Keeps ok g self callbacks argument invariant) (dispatcher : Dispatcher)
    (server : Server) (same : server.callbacks = callbacks) {history : List Event}
    (holding : invariant history server.state) (action : Action) (delivers : Server.Delivers ok self action) :
    Traced ok g self none history (serve dispatcher server action) := by
  unfold serve
  split
  · have plain : server.callbacks.settles = none := same ▸ keeps.unsettled
    have plain' : server.callbacks.recurs = [] := same ▸ keeps.unrecurring
    simp only [iterating, plain, plain']
    exact .iterate rfl (keeps.neutral _ _ (.silent rfl) (fun _ ⟨_, same⟩ => by cases same)) ((keeps.carries _ _).2 ⟨_, _, rfl, keeps.stable _ _ _ holding (.silent rfl), delivers⟩)
      fun argument history' allowed => turn_traced keeps dispatcher _ server argument history' same allowed
  · exact .error

private theorem initialized_traced (keeps : Server.Keeps ok g self callbacks argument invariant) (dispatcher : Dispatcher)
    (module : Term) (starter : PID) (tag : Term) (acks : Lynx.Servers.GenServer.Acks ok starter) {history : List Event}
    {returned : Term} (holding : Server.InitReturn ok self invariant history returned) :
    Traced ok g self none history (initialized dispatcher module callbacks starter self tag returned) := by
  have acked : ∀ (history : List Event) (state value : Term) {next : Term → Result}, invariant history state →
      (∀ history' value', invariant history' state → Traced ok g self none history' (next value')) →
      Traced ok g self none history (reply dispatcher starter tag "ack" value >>= next) := by
    intro history state value next holding rest
    unfold reply Term.sendMessage
    exact .send (acks _ _).1 (keeps.neutral _ _ (.acknowledges (.inl rfl)) (Server.unrecorded rfl))
      (rest _ _ (keeps.stable _ _ _ holding (.acknowledges (.inl rfl))))
  unfold initialized
  split
  · have holding : invariant _ _ := holding
    exact holds_traced keeps holding fun history' _ holding' => acked _ _ _ holding' fun _ _ holding'' =>
      Server.serve_traced keeps dispatcher _ rfl holding'' _ trivial
  · obtain ⟨holding, delivers⟩ := holding
    split
    · rename_i started found
      exact holds_traced keeps holding fun history' _ holding' => acked _ _ _ holding' fun _ _ holding'' =>
        Server.serve_traced keeps dispatcher _ rfl holding'' _ (delivers_of_actionT delivers found)
    · exact .error
    · exact .error
  all_goals first
    | exact .error
    | (unfold reply Term.sendMessage
       exact .send (acks _ _).2 (keeps.neutral _ _ (.acknowledges (.inr rfl)) (Server.unrecorded rfl)) .error)

/-- A server process, traced, when its callbacks keep an invariant of its own
history and state that `init/1` establishes, and `ok` lets its starter
receive its acknowledgement, which this proves itself of `ok`s that allow
every message but system ones. -/
theorem Server.traced (keeps : Server.Keeps ok g self callbacks argument invariant) (dispatcher : Dispatcher)
    (module : Term) (starter : PID) (tag parent ancestors : Term)
    (acks : Lynx.Servers.GenServer.Acks ok starter := by
      first
        | exact fun _ _ => ⟨trivial, trivial⟩
        | exact fun _ _ => ⟨fun _ _ same => by simp at same, fun _ _ same => by simp at same⟩) :
    Traced ok g self none [] (server dispatcher module callbacks argument starter tag parent ancestors) := by
  unfold server
  refine .get fun env pid recorded => .set recorded ?_
  unfold server.initializing
  rw [pid]
  refine Returns.tryWithTraced keeps.init (fun _ _ returned => initialized_traced keeps _ _ _ _ acks returned)
    fun history' exception _ thrown => ?_
  split
  · exact initialized_traced keeps _ _ _ _ acks (thrown _ rfl)
  · exact .error
  · exact .error

end Loop

/-! ### Calls -/

/-- Events that are at most a demonitor request of `self`. -/
@[expose] def Demonitors (self : PID) (events : List Event) : Prop :=
  ∀ event ∈ events, ∃ reference flush info reply, event = .request self (.demonitor reference flush info) (some reply)

/-- `demonitor/2`, traced: at most one request, which sends nothing. -/
private theorem demonitor_returns (neutral : ∀ history event, quietEvent event = true → g.holds self history event)
    (dispatcher : Dispatcher) (reference options : Term) (history : List Event) :
    Returns ok g self history (fun after _ => ∃ extra, after = extra ++ history ∧ Demonitors self extra)
      (fun after _ => after = history) («demonitor/2» dispatcher reference options) := by
  unfold «demonitor/2»
  split
  · refine .request (fun _ states => by cases states) (fun _ _ sent => by cases sent) (fun _ _ same => by cases same)
      (fun reply _ => by simpa [Event.own, Request.isPersistentAwait, Guarantee.Holds] using neutral history _ rfl)
      fun reply after _ same => .ok ?_
    rcases same with ⟨rfl, -⟩ | rfl
    · exact ⟨[], rfl, fun _ mem => absurd mem List.not_mem_nil⟩
    · refine ⟨_, rfl, fun event mem => ?_⟩
      simp only [Event.own, Request.isPersistentAwait, Bool.not_false, Bool.and_true, beq_self_eq_true,
        ite_true, List.reverse_singleton, List.mem_singleton] at mem
      exact ⟨_, _, _, _, mem⟩
  · exact .error rfl

/-- What a call to `server` returned, `{ok, Reply}`, was received as
`{Tag, Reply}`, right after the call monitored the server and sent it
`{Label, {Self, Tag}, Request}`, with a reference `Tag` (the monitor's, when
monitoring returned one). At most the demonitor of the server followed. -/
@[expose] def CallReplied (self : PID) (server label request : Term) (history after : List Event) (returned : Term) :
    Prop :=
  ∀ reply, returned = .tuple #[.atom "ok", reply] → ∃ pid monitored reference sender extra, server = .pid pid ∧
    after = extra ++ .receive self sender (.tuple #[.reference reference, reply]) ::
      .send self pid (.tuple #[label, .tuple #[.pid self, .reference reference], request]) ::
      .request self (.monitor pid false) (some monitored) :: history ∧ Demonitors self extra

/-- A call that waits for its reply, as `gen:do_call/4` makes it with timeout
`infinity`, traced: it monitors the server and sends it the call tagged with
the monitor's reference, which `g` must allow, and returns `{ok, Reply}` only
once it received `{Tag, Reply}` (`CallReplied`). -/
theorem doCall_returns (neutral : ∀ history event, quietEvent event = true → g.holds self history event)
    (dispatcher : Dispatcher) (server : PID) (label request : Term) {history : List Event}
    (sent : ∀ reference, ok.receives server (.tuple #[label, .tuple #[.pid self, .reference reference], request]))
    (guarantee : ∀ reference monitored, g.holds self (.request self (.monitor server false) (some monitored) :: history)
      (.send self server (.tuple #[label, .tuple #[.pid self, .reference reference], request])))
    (records : dispatcher.histories = true → ∀ state, ok self state := by lynx_unrecorded) :
    Returns ok g self history (CallReplied self (.pid server) label request history) (fun _ _ => True)
      (doCall dispatcher server label request (.atom "infinity")) := by
  unfold doCall
  refine .get fun env pid _ => ?_
  split
  · exact .error trivial
  · rw [pid]
    show Returns ok g self history (CallReplied self (.pid server) label request history) (fun _ _ => True)
      (Term.monitorTarget (.atom "process") (.pid server) false >>= fun monitor => match monitor with
        | .reference reference _ => doCall.awaitReply dispatcher server label request (.pid self) monitor reference
        | _ => doCall.awaitReply dispatcher server label request (.pid self) monitor [])
    unfold Term.monitorTarget
    refine .request (fun _ states => by cases states) (fun _ _ found => by cases found) (fun _ _ same => by cases same)
      (fun reply _ => by simpa [Event.own, Request.isPersistentAwait, Guarantee.Holds] using neutral history _ rfl)
      fun monitored before _ same => ?_
    have same' : before = .request self (.monitor server false) (some monitored) :: history := by
      rcases same with ⟨-, defers⟩ | rfl
      · cases defers
      · simp [ownAfter, Event.own, Request.isPersistentAwait]
    subst same'
    have awaits : ∀ reference, Returns ok g self (.request self (.monitor server false) (some monitored) :: history)
        (CallReplied self (.pid server) label request history)
        (fun _ _ => True) (doCall.awaitReply dispatcher server label request (.pid self) monitored reference) := by
      intro reference
      unfold doCall.awaitReply
      refine Returns.bind (Returns.weaken (send_returns dispatcher _ _ (fun target found => by
        rcases found with found | ⟨_, _, found, -⟩
        · cases found; exact sent reference
        · cases found)
        (fun event sent' => ?_) records) (fun _ _ found => found) fun _ _ _ => trivial) fun sentAt _ sending => ?_
      · rcases sent' with ⟨_, same, rfl⟩ | ⟨_, _, _, found, -⟩
        · cases same; exact guarantee _ _
        · cases found
      · obtain ⟨event, sendEvent, rfl⟩ := sending
        have : event = .send self server (.tuple #[label, .tuple #[.pid self, .reference reference], request]) := by
          rcases sendEvent with ⟨_, same, rfl⟩ | ⟨_, _, _, found, -⟩
          · cases same; rfl
          · cases found
        subst this
        refine .receive (fun _ _ _ => neutral _ _ rfl) (fun env sender message value _ _ selected => ?_)
          (neutral _ _ rfl) (.error trivial)
        unfold callAnswer at selected
        split at selected
        · split at selected
          · simp only [Option.some.injEq] at selected
            subst selected
            refine Returns.bind (Returns.weaken (demonitor_returns neutral _ _ _ _)
              (fun _ _ found => found) fun _ _ _ => trivial) fun after _ found => .ok fun reply same => ?_
            obtain ⟨extra, rfl, quiet⟩ := found
            cases same
            rename_i tag _ _ tagged _
            simp only [Term.equalExact_eq_decide, decide_eq_true_eq, Term.compareExact_eq_reference] at tagged
            subst tagged
            exact ⟨server, monitored, reference, sender, extra, rfl, rfl, quiet⟩
          · simp at selected
        · split at selected
          · simp only [Option.some.injEq] at selected
            subst selected
            exact .error trivial
          · simp at selected
        · simp at selected
    cases monitored <;> exact awaits _

/-- `GenServer.call/3` with timeout `infinity`, traced: it returns only a
reply it received to the call it sent (`CallReplied`). A server other than a
pid raises. -/
theorem call_returns (neutral : ∀ history event, quietEvent event = true → g.holds self history event)
    (dispatcher : Dispatcher) (server request : Term) {history : List Event}
    (sent : ∀ pid reference, server = .pid pid →
      ok.receives pid (.tuple #[.atom "$gen_call", .tuple #[.pid self, .reference reference], request]))
    (guarantee : ∀ pid reference monitored, server = .pid pid →
      g.holds self (.request self (.monitor pid false) (some monitored) :: history)
        (.send self pid (.tuple #[.atom "$gen_call", .tuple #[.pid self, .reference reference], request])))
    (records : dispatcher.histories = true → ∀ state, ok self state := by lynx_unrecorded) :
    Returns ok g self history
      (fun after reply => CallReplied self server (.atom "$gen_call") request history after (.tuple #[.atom "ok", reply]))
      (fun _ _ => True)
      (Elixir.GenServer.«call/3» dispatcher server request (.atom "infinity")) := by
  match server with
  | .pid server =>
    unfold Elixir.GenServer.«call/3» elixirCall
    refine Returns.tryWith (doCall_returns neutral dispatcher server _ request (fun _ => sent _ _ rfl)
      (fun _ _ => guarantee _ _ _ rfl) records) (fun _ _ => trivial) (fun after returned replied => ?_) fun _ exception _ _ => ?_
    · split
      · exact .ok fun reply' same => by cases same; exact replied _ rfl
      · exact .error trivial
    · split <;> exact .error trivial
  | .integer _ | .float _ | .atom _ | .reference .. | .function .. | .tuple _ | .map _ | .nil | .cons ..
  | .bitstring .. =>
    simp only [Elixir.GenServer.«call/3», elixirCall]
    (repeat' split) <;> first | (apply Returns.error; trivial) | (exfalso; simp_all)

end Lynx.Concurrent.Always

namespace Lynx.Concurrent.Always.Client

open Lynx Lynx.Concurrent Lynx.Concurrent.Always Lynx.Servers Lynx.Servers.Client Lynx.Concurrent.Kernel

variable {ok : Allowed} {g : Guarantee} {self : PID}

/-- A return of a client's `turn/1` that keeps `invariant` of the state it
continues or stops with, at the history it returns at. -/
@[expose] def TurnReturn (invariant : List Event → Term → Prop) (history : List Event) (returned : Term) : Prop :=
  (∀ state, returned = .tuple #[.atom "ok", state] → invariant history state) ∧
  ∀ reason state, returned = .tuple #[.atom "stop", reason, state] → invariant history state

theorem TurnReturn.continue {invariant : List Event → Term → Prop} {history : List Event} {state : Term}
    (holding : invariant history state) : TurnReturn invariant history (.tuple #[.atom "ok", state]) :=
  ⟨fun _ same => by simp only [Term.tuple.injEq, List.cons.injEq, Array.mk.injEq] at same; exact same.2.1 ▸ holding,
    fun _ _ same => by simp at same⟩

/-- A client that keeps `invariant` of its own history and state: it may
record any state, carries between its turns exactly the states the invariant
holds of with the turns it has left, each turn's start satisfies `g` and
keeps the invariant, and so does the state it records as it ends. Its
callbacks start it in such a state and keep it. -/
structure Keeps (ok : Allowed) (g : Guarantee) (processId : PID) (callbacks : Callbacks)
    (servers argument : Term) (invariant : List Event → Term → Prop) : Prop where
  records : ∀ state, ok processId state
  carries : ∀ history argument, g.iterates processId history argument ↔
    ∃ remaining state, argument = .tuple #[.integer remaining, state] ∧ invariant history state
  iterated : ∀ history state fuel remaining, invariant history state →
    g.holds processId history (.request processId (.iterate fuel (.tuple #[.integer remaining, state]))
      (some (.tuple #[.integer remaining, state]))) ∧
    invariant (.request processId (.iterate fuel (.tuple #[.integer remaining, state]))
      (some (.tuple #[.integer remaining, state])) :: history) state
  ended : ∀ history state reply, invariant history state →
    g.holds processId history (.request processId (.record (done state)) (some reply))
  init : Returns ok g processId [] invariant (fun _ _ => True) (Client.init callbacks servers argument)
  takes : ∀ found, callbacks.«turn/1» = some found → ∀ history state, invariant history state →
    Returns ok g processId history (TurnReturn invariant) (fun _ _ => True) (found state)

/-- A turn that returns an atom neither continues nor stops with a state. -/
theorem TurnReturn.atom {invariant : List Event → Term → Prop} {history : List Event} {name : String} :
    TurnReturn invariant history (.atom name) :=
  ⟨fun _ same => (by cases same), fun _ _ same => (by cases same)⟩

/-- A turn that stops with a state the invariant holds of. -/
theorem TurnReturn.stop {invariant : List Event → Term → Prop} {history : List Event} {reason state : Term}
    (holding : invariant history state) : TurnReturn invariant history (.tuple #[.atom "stop", reason, state]) :=
  ⟨fun _ same => by simp at same,
    fun _ _ same => by simp only [Term.tuple.injEq, List.cons.injEq, Array.mk.injEq] at same; exact same.2.2.1 ▸ holding⟩

private theorem exit_traced {callbacks : Callbacks} {servers argument : Term} {invariant : List Event → Term → Prop}
    (keeps : Keeps ok g self callbacks servers argument invariant) {history : List Event} {state : Term}
    (holding : invariant history state) (reason : Term) :
    Traced ok g self none history (exit state reason) := by
  unfold exit
  exact .request (fun _ found => by cases found; exact keeps.records _) (fun _ _ sent => by cases sent)
    (fun _ _ same => by cases same)
    (fun reply _ => by simpa [Event.own, Request.isPersistentAwait, Guarantee.Holds] using keeps.ended _ _ reply holding)
    fun _ _ _ _ => .error

private theorem turn_traced {callbacks : Callbacks} {servers argument : Term} {invariant : List Event → Term → Prop}
    (keeps : Keeps ok g self callbacks servers argument invariant) :
    ∀ bound carried history, g.iterates self history carried →
      Traced ok g self none history (turn callbacks bound carried)
  | 0, _, _, _ => .error
  | bound + 1, carried, history, allowed => by
    obtain ⟨remaining, state, rfl, holding⟩ := (keeps.carries _ _).1 allowed
    unfold turn
    split
    · exact exit_traced keeps holding _
    · have taken : Returns ok g self history (TurnReturn invariant) (fun _ _ => True)
          (takeTurn callbacks state) := by
        unfold takeTurn
        split
        · exact keeps.takes _ ‹_› _ _ holding
        · exact .error trivial
      refine taken.traced fun after returned holds => ?_
      split
      · rename_i state'
        have holding' := holds.1 state' rfl
        exact .iterate rfl (keeps.iterated _ _ _ _ holding').1
          ((keeps.carries _ _).2 ⟨_, _, rfl, (keeps.iterated _ _ _ _ holding').2⟩)
          fun carried' history' allowed' => turn_traced keeps bound carried' history' allowed'
      · exact exit_traced keeps (holds.2 _ _ rfl) _
      · exact .error

/-- A client taking up to `turns` turns, traced from no history, when its
callbacks keep an invariant of its own history and state. -/
theorem traced {callbacks : Callbacks} {servers argument : Term} {invariant : List Event → Term → Prop}
    (keeps : Keeps ok g self callbacks servers argument invariant) (turns : Nat) :
    Traced ok g self none [] (run callbacks servers argument turns) := by
  unfold run
  refine keeps.init.traced fun history state holding => ?_
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold loop
  exact .iterate rfl (keeps.iterated _ _ _ _ holding).1
    ((keeps.carries _ _).2 ⟨_, _, rfl, (keeps.iterated _ _ _ _ holding).2⟩)
    fun carried history' allowed => turn_traced keeps _ carried history' allowed

end Lynx.Concurrent.Always.Client

namespace Lynx.Servers

open Lynx Lynx.Concurrent Lynx.Concurrent.Always Erlang.erlang GenServer Lynx.Concurrent.Kernel

attribute [local instance high] Concurrent.Kernel.pidBEq

variable {ok : Allowed} {g : Guarantee} {self : PID}

private theorem flushExit_returns (neutral : ∀ history event, sendsMessage event = false → g.holds self history event)
    (dispatcher : Dispatcher) (child : PID) (history : List Event) :
    Returns ok g self history (fun _ _ => True) (fun _ _ => True) (flushExit dispatcher child) := by
  unfold flushExit «unlink/1»
  refine .request (fun _ states => by cases states) (fun _ _ sent => by cases sent) (fun _ _ same => by cases same)
    (fun reply _ => holds_quiet (fun _ _ quiet => neutral _ _ (sendsMessage_of_quiet quiet)) (fun _ => rfl) _ reply)
    fun _ _ _ _ => ?_
  exact .receive (fun _ _ _ => neutral _ _ rfl) (fun _ _ _ _ _ _ _ => .ok trivial) (neutral _ _ rfl) (.ok trivial)

private theorem awaitDown_returns (neutral : ∀ history event, sendsMessage event = false → g.holds self history event)
    (monitor : List Nat) (child : PID) (history : List Event) :
    Returns ok g self history (fun _ _ => True) (fun _ _ => True) (awaitDown monitor child) := by
  unfold awaitDown
  refine .receive (fun _ _ _ => neutral _ _ rfl) (fun _ _ _ _ _ _ _ => .ok trivial) (neutral _ _ rfl) (.error trivial)

/-- Starting a server, from the starter's side, traced: it spawns the server
as its next child, which must be traced, and sends nothing. -/
private theorem start_traced (neutral : ∀ history event, sendsMessage event = false → g.holds self history event)
    (dispatcher : Dispatcher) (module : Term) (callbacks : Callbacks) (argument : Term) {count : Nat}
    {history : List Event}
    (server : ∀ tag parent ancestors, Traced ok g (self ++ [count + 1]) none []
      (GenServer.server dispatcher module callbacks argument self tag parent ancestors))
    {next : Term → Result} (rest : ∀ value history', Traced ok g self (some (count + 1)) history' (next value)) :
    Traced ok g self (some count) history (start dispatcher module callbacks argument >>= next) := by
  unfold start
  refine .get fun env pid recorded => ?_
  refine .set recorded ?_
  unfold start.spawning
  simp only [result_bind_eq, bind_assoc]
  refine (processInfo_returns (fun _ _ quiet => neutral _ _ (sendsMessage_of_quiet quiet)) _ _ _ _).traced fun history' name _ => ?_
  split <;> unfold start.spawned
  all_goals refine .schedule (fun index found => ?_) (fun _ => neutral _ _ rfl) fun child =>
    .receive (fun _ _ _ => neutral _ _ rfl) (fun env sender message reply _ _ selected => ?_) (neutral _ _ rfl) .error
  all_goals first
    | (cases found _ rfl
       rw [pid]
       exact server _ _ _)
    | (simp only [Option.map_some, result_bind_eq]
       rcases reply with value | value | reason
       · simp only [bind_assoc]
         exact (demonitor_returns (fun _ _ quiet => neutral _ _ (sendsMessage_of_quiet quiet)) _ _ _ _).traced fun _ _ _ => rest _ _
       · simp only [bind_assoc]
         exact (flushExit_returns neutral _ _ _).traced fun _ _ _ =>
           (awaitDown_returns neutral _ _ _).traced fun _ _ _ => rest _ _
       · simp only [bind_assoc]
         exact (flushExit_returns neutral _ _ _).traced fun _ _ _ => rest _ _)

private theorem startServers_traced (neutral : ∀ history event, sendsMessage event = false → g.holds self history event)
    (dispatcher : Dispatcher) :
    ∀ (servers : List Server) (offset : Nat) {history : List Event},
    (∀ index server, servers[index]? = some server → ∀ tag parent ancestors,
      Traced ok g (self ++ [offset + index + 1]) none []
        (GenServer.server dispatcher server.module server.callbacks server.argument self tag parent ancestors)) →
    ∀ {next : List (Term × Term) → Result},
    (∀ value history', Traced ok g self (some (offset + servers.length)) history' (next value)) →
    Traced ok g self (some offset) history (startServers dispatcher servers >>= next)
  | [], offset, history, _, _, rest => by
    have := rest [] history; simp only [List.length_nil, Nat.add_zero] at this; exact this
  | server :: servers, offset, history, spawned, next, rest => by
    unfold startServers
    simp only [bind_assoc]
    refine start_traced neutral _ _ _ _ (fun tag parent ancestors => by
      simpa using spawned 0 server rfl tag parent ancestors) fun returned history' => ?_
    split
    · simp only [bind_assoc]
      refine startServers_traced neutral dispatcher servers (offset + 1) (fun index server found tag parent ancestors => ?_)
        fun value history'' => ?_
      · have := spawned (index + 1) server (by simpa using found) tag parent ancestors
        rwa [show offset + (index + 1) + 1 = offset + 1 + index + 1 by omega] at this
      · have := rest ((server.name, ‹Term›) :: value) history''
        rw [List.length_cons, show offset + (servers.length + 1) = offset + 1 + servers.length by omega] at this
        exact this
    · exact .error

private theorem spawnRole_traced (neutral : ∀ history event, sendsMessage event = false → g.holds self history event)
    (role : Role) (servers : Term) (turns : Nat) (unlimited : Bool) {base limit : Nat}
    (clients : ∀ index, base < index → index ≤ limit → Traced ok g (self ++ [index]) none []
      (Client.run role.callbacks servers role.argument turns unlimited)) :
    ∀ (count offset : Nat) {history : List Event} {next : List PID → Result}, base ≤ offset → offset + count ≤ limit →
    (∀ value history', Traced ok g self (some (offset + count)) history' (next value)) →
    Traced ok g self (some offset) history (spawnRole role servers turns unlimited count >>= next)
  | 0, offset, history, _, _, _, rest => by have := rest [] history; simp only [Nat.add_zero] at this; exact this
  | count + 1, offset, history, next, above, below, rest => by
    unfold spawnRole
    refine .schedule (fun index found => clients index (by have := found _ rfl; omega) (by have := found _ rfl; omega))
      (fun _ => neutral _ _ rfl) fun pid => ?_
    show Traced ok g self (some (offset + 1)) _
      ((spawnRole role servers turns unlimited count >>= fun pids => .ok (pid :: pids)) >>= next)
    simp only [bind_assoc]
    refine spawnRole_traced neutral role servers turns unlimited clients count (offset + 1) (by omega) (by omega)
      fun value history' => ?_
    rw [show offset + 1 + count = offset + (count + 1) by omega]
    exact rest _ _

private theorem spawnRoles_traced (neutral : ∀ history event, sendsMessage event = false → g.holds self history event)
    (servers : Term) (turns instances : Nat) (unlimited : Bool) :
    ∀ (roles : List Role) (offset : Nat) {history : List Event} {next : List (Term × List PID) → Result},
    (∀ position role, roles[position]? = some role → ∀ copy, copy < instances →
      Traced ok g (self ++ [offset + position * instances + copy + 1]) none []
        (Client.run role.callbacks servers role.argument turns unlimited)) →
    (∀ value history', Traced ok g self (some (offset + roles.length * instances)) history' (next value)) →
    Traced ok g self (some offset) history (spawnRoles servers turns instances unlimited roles >>= next)
  | [], offset, history, _, _, rest => by
    have := rest [] history; simp only [List.length_nil, Nat.zero_mul, Nat.add_zero] at this; exact this
  | role :: roles, offset, history, next, clients, rest => by
    unfold spawnRoles
    simp only [bind_assoc]
    refine spawnRole_traced (base := offset) (limit := offset + instances) neutral role servers turns unlimited
      (fun index above below => by
        have := clients 0 role rfl (index - offset - 1) (by omega)
        rwa [show offset + 0 * instances + (index - offset - 1) + 1 = index by rw [Nat.zero_mul]; omega] at this)
      instances offset (Nat.le_refl _) (Nat.le_refl _) fun pids history' => ?_
    refine spawnRoles_traced neutral servers turns instances unlimited roles (offset + instances)
      (fun position role' found copy below => by
        have := clients (position + 1) role' (by simpa using found) copy below
        rwa [show offset + (position + 1) * instances + copy + 1 = offset + instances + position * instances + copy + 1
          by rw [Nat.succ_mul]; omega] at this) fun spawned history'' => ?_
    have := rest ((role.name, pids) :: spawned) history''
    rw [List.length_cons, show offset + (roles.length + 1) * instances =
      offset + instances + roles.length * instances by rw [Nat.succ_mul]; omega] at this
    exact this

/-- A law's root, traced from no history: it sends nothing, and spawns its
servers and clients, which must be traced. -/
theorem _root_.Lynx.Concurrent.Always.root_traced (neutral : ∀ history event, sendsMessage event = false → g.holds [] history event)
    (dispatcher : Dispatcher) (servers : List Server) (roles : List Role) (turns instances : Nat) (publishes : Bool)
    (serving : ∀ index server, servers[index]? = some server → ∀ tag parent ancestors,
      Traced ok g [index + 1] none []
        (GenServer.server dispatcher server.module
          { server.callbacks with publishes := publishes, histories := false, collector := none }
          server.argument [] tag parent ancestors))
    (clients : ∀ position role, roles[position]? = some role → ∀ copy, copy < instances → ∀ started,
      Traced ok g [servers.length + position * instances + copy + 1] none []
        (Client.run role.callbacks started role.argument turns false)) :
    Traced ok g [] (some 0) [] (root dispatcher servers roles turns instances publishes) := by
  unfold root
  refine startServers_traced (self := []) neutral dispatcher _ 0 (fun index server found tag parent ancestors => ?_)
    fun started history => ?_
  · simp only [Concurrent.Kernel.map_eq, List.getElem?_map, Option.map_eq_some_iff] at found
    obtain ⟨original, found, rfl⟩ := found
    simpa using serving index original found tag parent ancestors
  · simp only [Concurrent.Kernel.map_eq, List.length_map, Nat.zero_add]
    refine spawnRoles_traced (self := []) neutral _ _ _ _ roles _
      (fun position role found copy below => by simpa using clients position role found copy below _) fun spawned history' => ?_
    split
    · exact .error
    · exact .receive (fun _ _ _ => neutral _ _ rfl) (fun _ _ _ _ _ _ found => by cases found) (neutral _ _ rfl) .ok

/-- In every trace of a law's root, every own event of every process satisfies
`g` at the process's own history before it, every message received was
delivered by an earlier event (`Lynx.Concurrent.Kernel.Run.traced`), and no message
more times than events delivered it (`Lynx.Concurrent.Kernel.Run.counted`), when the
root sends nothing, and its servers and clients are traced. -/
theorem _root_.Lynx.Concurrent.Always.root_run_traced (neutral : ∀ history event, sendsMessage event = false → g.holds [] history event)
    (dispatcher : Dispatcher) (servers : List Server) (roles : List Role) (turns instances : Nat) (publishes : Bool)
    (serving : ∀ index server, servers[index]? = some server → ∀ tag parent ancestors,
      Traced ok g [index + 1] none []
        (GenServer.server dispatcher server.module
          { server.callbacks with publishes := publishes, histories := false, collector := none }
          server.argument [] tag parent ancestors))
    (clients : ∀ position role, roles[position]? = some role → ∀ copy, copy < instances → ∀ started,
      Traced ok g [servers.length + position * instances + copy + 1] none []
        (Client.run role.callbacks started role.argument turns false))
    {events : List Event} (trace : Trace (root dispatcher servers roles turns instances publishes) events) :
    (∀ processId, g.Valid processId (ownHistory processId events.reverse)) ∧ Causal events.reverse ∧
      Counted events.reverse :=
  let ⟨_, _, run⟩ := trace
  let ⟨valid, causal⟩ := Run.traced (root_traced neutral dispatcher servers roles turns instances publishes serving clients)
    (root_starts dispatcher servers roles turns instances publishes) (fun _ found => by cases found) run
  ⟨valid, causal, Run.counted run⟩

end Lynx.Servers

namespace Lynx.Concurrent.Always.Client

open Lynx Lynx.Concurrent Lynx.Concurrent.Always Lynx.Servers Lynx.Servers.Client Lynx.Concurrent.Kernel

attribute [local instance high] Concurrent.Kernel.pidBEq

/-- An event of a client that carries a state (`Lynx.Servers.clientCarried`):
a turn of its loop starting with it, or its record as the client ends. A turn
of a server's loop, which starts with `{State, Action}`, has the same shape,
so guarantees about clients' states say which processes are clients. -/
@[expose] def Carries (self : PID) (event : Event) (state : Term) : Prop :=
  (∃ fuel remaining reply, event = .request self (.iterate fuel (.tuple #[remaining, state])) (some reply)) ∨
  ∃ recorded reply, event = .request self (.record recorded) (some reply) ∧ clientState recorded = state

/-- The own events of an event that carries a state are that event. -/
theorem Carries.own {self : PID} {event : Event} {state : Term} (carries : Carries self event state) :
    event.own self = [event] := by
  rcases carries with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl, -⟩ <;> simp [Event.own, Request.isPersistentAwait]

/-- An event that carries a state sends nothing. -/
theorem Carries.not_sends {self : PID} {event : Event} {state message : Term} (carries : Carries self event state) :
    ¬Sends self event message := by
  intro sends
  have := sendsMessage_of_sends sends
  rcases carries with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl, -⟩ <;> simp [sendsMessage] at this

/-- Whether every state `self` carried in a history satisfies `holds`. -/
@[expose] def CarriedOnly (self : PID) (holds : Term → Prop) (history : List Event) : Prop :=
  ∀ event ∈ history, ∀ state, Carries self event state → holds state

@[simp] theorem carriedOnly_nil {self : PID} {holds : Term → Prop} : CarriedOnly self holds [] :=
  fun _ mem => absurd mem List.not_mem_nil

@[simp] theorem carriedOnly_cons {self : PID} {holds : Term → Prop} {event : Event} {history : List Event} :
    CarriedOnly self holds (event :: history) ↔
      (∀ state, Carries self event state → holds state) ∧ CarriedOnly self holds history := by
  simp only [CarriedOnly, List.mem_cons, forall_eq_or_imp]

/-- An event that carries no state keeps what the states carried before hold. -/
theorem CarriedOnly.cons {self : PID} {holds : Term → Prop} {event : Event} {history : List Event}
    (only : CarriedOnly self holds history) (quiet : carriesState event = false) :
    CarriedOnly self holds (event :: history) :=
  carriedOnly_cons.mpr ⟨fun _ carries => by
    rcases carries with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl, -⟩ <;> simp [carriesState] at quiet, only⟩

/-- A client last carried the state its last event carries. -/
theorem clientCarried_cons_carries {self : PID} {event : Event} {history : List Event} {state : Term}
    (carries : Carries self event state) : clientCarried self (event :: history) = some state := by
  rcases carries with ⟨fuel, remaining, reply, rfl⟩ | ⟨recorded, reply, rfl, rfl⟩ <;>
    simp [clientCarried, (Concurrent.Kernel.pidEq_iff self self).2 rfl]

/-- An event that carries no state of a client leaves what it last carried. -/
theorem clientCarried_cons_other {self : PID} {event : Event} {history : List Event}
    (other : ∀ state, ¬Carries self event state) : clientCarried self (event :: history) = clientCarried self history := by
  rw [clientCarried.eq_def]
  split
  · rename_i same
    cases same
  · rename_i processId fuel remaining state reply events same
    cases same
    split
    · rename_i equal
      cases (Concurrent.Kernel.pidEq_iff _ _).1 equal
      exact (other _ (.inl ⟨_, _, _, rfl⟩)).elim
    · rfl
  · rename_i processId recorded reply events same
    cases same
    split
    · rename_i equal
      cases (Concurrent.Kernel.pidEq_iff _ _).1 equal
      exact (other _ (.inr ⟨_, _, rfl, rfl⟩)).elim
    · rfl
  · rename_i same
    cases same
    rfl

private theorem clientCarried_append_other {self : PID} :
    ∀ {events history : List Event}, (∀ event ∈ events, ∀ state, ¬Carries self event state) →
      clientCarried self (events ++ history) = clientCarried self history
  | [], _, _ => rfl
  | event :: events, _, other => by
    rw [List.cons_append, clientCarried_cons_other (other event (.head _)),
      clientCarried_append_other fun found mem => other found (.tail _ mem)]

/-- An own event that carries a state comes from an event that carries it. -/
private theorem carries_own {self : PID} {event found : Event} {state : Term} (mem : found ∈ event.own self)
    (carries : Carries self found state) : Carries self event state := by
  cases event with
  | request processId query reply =>
    cases reply with
    | none => simp [Event.own] at mem
    | some reply =>
      simp only [Event.own] at mem
      split at mem
      · simp only [List.mem_singleton] at mem
        subst mem
        exact carries
      · cases mem
  | monitorSend =>
    simp only [Event.own] at mem
    split at mem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> rcases carries with ⟨_, _, _, same⟩ | ⟨_, _, same, -⟩ <;> cases same
    · cases mem
  | _ =>
    simp only [Event.own] at mem
    first
      | (split at mem
         · simp only [List.mem_singleton] at mem
           subst mem
           rcases carries with ⟨_, _, _, same⟩ | ⟨_, _, same, -⟩ <;> cases same
         · cases mem)
      | cases mem

/-- What a client last carried is what it last carried in its own history. -/
theorem clientCarried_ownHistory (self : PID) :
    ∀ past : List Event, clientCarried self (ownHistory self past) = clientCarried self past
  | [] => rfl
  | event :: past => by
    rw [ownHistory_cons, ownAfter]
    by_cases carries : ∃ state, Carries self event state
    · obtain ⟨state, carries⟩ := carries
      rw [clientCarried_cons_carries carries, carries.own, List.reverse_singleton, List.singleton_append,
        clientCarried_cons_carries carries]
    · rw [clientCarried_cons_other fun state found => carries ⟨state, found⟩,
        clientCarried_append_other fun found mem state carried =>
          carries ⟨state, carries_own (List.mem_reverse.mp mem) carried⟩, clientCarried_ownHistory self past]

/-- The state a client last carried was carried by an event of its own
history after which none carried a state. -/
theorem clientCarried_last {self : PID} {state : Term} {past : List Event}
    (found : clientCarried self past = some state) :
    ∃ later event before, ownHistory self past = later ++ event :: before ∧ Carries self event state ∧
      ∀ other ∈ later, ∀ state', ¬Carries self other state' := by
  rw [← clientCarried_ownHistory] at found
  generalize ownHistory self past = history at found ⊢
  induction history with
  | nil => cases found
  | cons event history ih =>
    by_cases carries : ∃ state', Carries self event state'
    · obtain ⟨state', carries⟩ := carries
      rw [clientCarried_cons_carries carries] at found
      cases found
      exact ⟨[], event, history, rfl, carries, fun _ mem => absurd mem List.not_mem_nil⟩
    · rw [clientCarried_cons_other fun state' found => carries ⟨state', found⟩] at found
      obtain ⟨later, event', before, rfl, carried, uncarried⟩ := ih found
      refine ⟨event :: later, event', before, rfl, carried, fun other mem state' found' => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact carries ⟨state', found'⟩
      · exact uncarried other mem state' found'

/-- The state a client last carried at a point of a run was carried by an
event of its own history. -/
theorem clientCarried_occurs {self : PID} {state : Term} {past : List Event}
    (found : clientCarried self past = some state) :
    ∃ event before, Occurs (ownHistory self past) event before ∧ Carries self event state :=
  let ⟨later, event, before, split, carries, _⟩ := clientCarried_last found
  ⟨event, before, ⟨later, split⟩, carries⟩

end Lynx.Concurrent.Always.Client

namespace Lynx.Concurrent.Always

open Lynx.Concurrent.Kernel

open Lynx Lynx.Servers

attribute [local instance high] Kernel.pidBEq

/-- A guarantee stated by what each process sends, carries and records: every message
an event of `pid` delivers, other than one the runtime makes (`RuntimeMade`),
satisfies `sends pid before`, every state it
carries as a client (`Lynx.Concurrent.Always.Client.Carries`) satisfies
`carries pid before`, and every state it records as a server
(`Server.Records`) satisfies `records pid before`, at its own history
`before`. Its loops carry what `iterates` holds of. It is stated here, with
the servers and clients whose states it reads, though its namespace is the
concurrency model's. -/
@[expose] def Guarantee.ofSends (sends carries iterates : PID → List Event → Term → Prop)
    (records : PID → List Event → Term → Prop := fun _ _ _ => True) : Guarantee where
  holds pid before event := (∀ message, Sends pid event message → ¬RuntimeMade message → sends pid before message) ∧
    (∀ state, Client.Carries pid event state → carries pid before state) ∧
    ∀ state, Server.Records pid event state → records pid before state
  iterates := iterates

variable {sends carries iterates records : PID → List Event → Term → Prop}

/-- A send of a message the runtime does not make satisfies a guarantee by
what processes send when its message does. -/
@[simp] theorem Guarantee.ofSends_send {pid target : PID} {before : List Event} {message : Term}
    (plain : ¬RuntimeMade message := by simp [RuntimeMade, Table.transfer]) :
    (Guarantee.ofSends sends carries iterates records).holds pid before (.send pid target message) ↔ sends pid before message := by
  refine ⟨fun holds => holds.1 _ (.inl ⟨_, rfl⟩) plain,
    fun holds => ⟨fun sent found _ => ?_, fun _ found => ?_, fun _ ⟨_, same⟩ => by cases same⟩⟩
  · rcases found with ⟨_, same⟩ | ⟨_, _, _, same, -⟩ <;> cases same
    exact holds
  · rcases found with ⟨_, _, _, same⟩ | ⟨_, _, same, -⟩ <;> cases same

/-- An event that carries no state, as one that sends does, satisfies a
guarantee by what processes send when the messages it sends do. -/
theorem Guarantee.ofSends_uncarried {pid : PID} {before : List Event} {event : Event}
    (uncarried : carriesState event = false) :
    (Guarantee.ofSends sends carries iterates records).holds pid before event ↔
      ∀ message, Sends pid event message → ¬RuntimeMade message → sends pid before message := by
  refine ⟨fun holds => holds.1, fun sent => ⟨sent, fun _ found => ?_, fun _ found => absurd found (Server.unrecorded uncarried _)⟩⟩
  rcases found with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl, -⟩ <;> cases uncarried

/-- An event that sends nothing satisfies a guarantee by what processes send,
when the states it carries and records do. -/
theorem Guarantee.ofSends_silent {pid : PID} {before : List Event} {event : Event}
    (silent : sendsMessage event = false)
    (carried : ∀ state, Client.Carries pid event state → carries pid before state)
    (recorded : ∀ state, Server.Records pid event state → records pid before state := by
      first
        | exact fun _ _ => trivial
        | exact fun _ ⟨_, same⟩ => by cases same) :
    (Guarantee.ofSends sends carries iterates records).holds pid before event :=
  ⟨fun _ found _ => absurd (sendsMessage_of_sends found) (by simp [silent]), carried, recorded⟩

/-- An event that sends only messages the runtime makes, such as a server's
acknowledgement to its starter, satisfies a guarantee by what processes
send, when the states it carries and records do. -/
theorem Guarantee.ofSends_runtime {pid : PID} {before : List Event} {event : Event}
    (runtime : RuntimeOnly pid event)
    (carried : ∀ state, Client.Carries pid event state → carries pid before state)
    (recorded : ∀ state, Server.Records pid event state → records pid before state := by
      first
        | exact fun _ _ => trivial
        | exact fun _ ⟨_, same⟩ => by cases same) :
    (Guarantee.ofSends sends carries iterates records).holds pid before event :=
  ⟨fun _ found plain => absurd (runtime.runtimeMade found) plain, carried, recorded⟩

/-- An event that neither sends nor carries a state satisfies a guarantee by
what processes send. -/
theorem Guarantee.ofSends_quiet {pid : PID} {before : List Event} {event : Event}
    (quiet : quietEvent event = true) : (Guarantee.ofSends sends carries iterates records).holds pid before event := by
  simp only [quietEvent, Bool.and_eq_true, Bool.not_eq_true'] at quiet
  refine Guarantee.ofSends_silent quiet.1 (fun _ found => ?_) fun _ found => absurd found (Server.unrecorded quiet.2 _)
  rcases found with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl, -⟩ <;> simp [carriesState] at quiet

/-- A turn of a loop satisfies a guarantee by what processes send when the
state it carries does. -/
@[simp] theorem Guarantee.ofSends_iterate {pid : PID} {before : List Event} {fuel : Nat} {remaining state reply : Term} :
    (Guarantee.ofSends sends carries iterates records).holds pid before
      (.request pid (.iterate fuel (.tuple #[remaining, state])) (some reply)) ↔ carries pid before state := by
  refine ⟨fun holds => holds.2.1 _ (.inl ⟨_, _, _, rfl⟩), fun holds => Guarantee.ofSends_silent rfl fun _ found => ?_⟩
  rcases found with ⟨_, _, _, same⟩ | ⟨_, _, same, -⟩ <;> cases same
  exact holds

/-- A record satisfies a guarantee by what processes send when the state a
client ends with, and the state a server records, do. -/
@[simp] theorem Guarantee.ofSends_record {pid : PID} {before : List Event} {recorded reply : Term} :
    (Guarantee.ofSends sends carries iterates records).holds pid before (.request pid (.record recorded) (some reply)) ↔
      carries pid before (clientState recorded) ∧ records pid before recorded := by
  refine ⟨fun holds => ⟨holds.2.1 _ (.inr ⟨_, _, rfl, rfl⟩), holds.2.2 _ ⟨_, rfl⟩⟩,
    fun ⟨carried, recorded'⟩ => Guarantee.ofSends_silent rfl (fun _ found => ?_) fun _ ⟨_, same⟩ => ?_⟩
  · rcases found with ⟨_, _, _, same⟩ | ⟨_, _, same, rfl⟩ <;> cases same
    exact carried
  · cases same
    exact recorded'

/-! ### Parts of a guarantee -/

/-- The guarantee of a law's processes, each by its part: a process without
one, such as the root, sends no message. -/
abbrev Guarantee.ofParts (parts : PID → Option Part) : Guarantee :=
  .ofSends (fun pid before message => ∃ part, parts pid = some part ∧ part.sends before message)
    (fun pid before state => ∀ part, parts pid = some part → part.carries before state)
    (fun pid before argument => ∃ part, parts pid = some part ∧ part.iterates before argument)
    (fun pid before state => ∀ part, parts pid = some part → part.records before state)

variable {parts : PID → Option Part}

/-- What a process with a part sends satisfies the guarantee as its part allows. -/
theorem Guarantee.ofParts_sends {pid : PID} {part : Part} (found : parts pid = some part) {before : List Event}
    {message : Term} : (∃ part, parts pid = some part ∧ part.sends before message) ↔ part.sends before message := by
  simp [found]

/-- What a client with a part carries satisfies the guarantee as its part allows. -/
theorem Guarantee.ofParts_carries {pid : PID} {part : Part} (found : parts pid = some part) {before : List Event}
    {state : Term} : (∀ part, parts pid = some part → part.carries before state) ↔ part.carries before state := by
  simp [found]

/-- A send of a message the runtime does not make satisfies the guarantee as
its sender's part allows. -/
theorem Guarantee.ofParts_send {pid target : PID} {part : Part} (found : parts pid = some part)
    {before : List Event} {message : Term} (plain : ¬RuntimeMade message := by simp [RuntimeMade, Table.transfer]) :
    (Guarantee.ofParts parts).holds pid before (.send pid target message) ↔ part.sends before message :=
  (Guarantee.ofSends_send plain).trans (Guarantee.ofParts_sends found)

/-- A turn of a client's loop satisfies the guarantee as its part allows the
state it carries. -/
theorem Guarantee.ofParts_iterate {pid : PID} {part : Part} (found : parts pid = some part) {before : List Event}
    {fuel : Nat} {remaining state reply : Term} :
    (Guarantee.ofParts parts).holds pid before
      (.request pid (.iterate fuel (.tuple #[remaining, state])) (some reply)) ↔ part.carries before state :=
  Guarantee.ofSends_iterate.trans (Guarantee.ofParts_carries found)

/-- A client's record satisfies the guarantee as its part allows the state it
ends with. -/
theorem Guarantee.ofParts_record {pid : PID} {invariant sends carries : List Event → Term → Prop}
    (found : parts pid = some (.client invariant sends carries)) {before : List Event} {recorded reply : Term} :
    (Guarantee.ofParts parts).holds pid before (.request pid (.record recorded) (some reply)) ↔
      carries before (clientState recorded) := by
  simp [found, Part.client]

/-- Events of the root, which has no part, that send nothing satisfy the
guarantee, as `Lynx.Concurrent.Always.of_traced` requires. -/
theorem Guarantee.ofParts_root (rootless : parts [] = none) :
    ∀ history event, sendsMessage event = false → (Guarantee.ofParts parts).holds [] history event :=
  fun _ _ silent => Guarantee.ofSends_silent silent (fun _ _ part found => absurd (rootless.symm.trans found) (by simp))
    fun _ _ part found => absurd (rootless.symm.trans found) (by simp)

/-- Events of a server that send nothing and record no state satisfy the
guarantee (`Server.Keeps.neutral`). -/
theorem Guarantee.ofParts_server_neutral {ok : Allowed} {self : PID} {invariant sends : List Event → Term → Prop}
    (found : parts self = some (.server ok self invariant sends)) :
    ∀ history event, RuntimeOnly self event → (∀ state, ¬Server.Records self event state) →
      (Guarantee.ofParts parts).holds self history event :=
  fun _ _ runtime unrecorded => Guarantee.ofSends_runtime runtime (fun _ _ => (Guarantee.ofParts_carries found).mpr trivial)
    fun _ records => absurd records (unrecorded _)

/-- A server's record of a state its invariant holds of satisfies the
guarantee (`Server.Keeps.recorded`). -/
theorem Guarantee.ofParts_server_recorded {ok : Allowed} {self : PID} {invariant sends : List Event → Term → Prop}
    (found : parts self = some (.server ok self invariant sends)) :
    ∀ history state reply, invariant history state →
      (Guarantee.ofParts parts).holds self history (.request self (.record state) (some reply)) := by
  intro _ _ _ holding
  simpa [found, Part.server] using holding

/-- What a server's loop carries (`Server.Keeps.carries`). -/
theorem Guarantee.ofParts_server_iterates {ok : Allowed} {self : PID} {invariant sends : List Event → Term → Prop}
    (found : parts self = some (.server ok self invariant sends)) (history : List Event) (argument : Term) :
    (Guarantee.ofParts parts).iterates self history argument ↔
      ∃ state action, argument = .tuple #[state, action.toTerm] ∧ invariant history state ∧
        Server.Delivers ok self action := by
  simp [Guarantee.ofSends, found, Part.server]

/-- What a client's loop carries (`Client.Keeps.carries`). -/
theorem Guarantee.ofParts_client_iterates {self : PID} {invariant sends carries : List Event → Term → Prop}
    (found : parts self = some (.client invariant sends carries)) (history : List Event) (argument : Term) :
    (Guarantee.ofParts parts).iterates self history argument ↔
      ∃ remaining state, argument = .tuple #[.integer remaining, state] ∧ invariant history state := by
  simp [Guarantee.ofSends, found, Part.client]

end Lynx.Concurrent.Always

namespace Lynx.Concurrent.Always

open Lynx Lynx.Concurrent Lynx.Servers Lynx.Concurrent.Kernel

/-- A law's `always:` over the root of its servers and clients holds when it
holds at every point of a trace of the root where every process kept its guarantee,
received only messages delivered earlier, and received no message more times
than events delivered it (`Lynx.Concurrent.Always.Counted`). -/
theorem of_traced {ok : Allowed} {g : Guarantee}
    (neutral : ∀ history event, sendsMessage event = false → g.holds [] history event)
    (dispatcher : Dispatcher) (servers : List Server) (roles : List Role) (turns instances : Nat) (publishes : Bool)
    (serving : ∀ index server, servers[index]? = some server → ∀ tag parent ancestors,
      Traced ok g [index + 1] none []
        (GenServer.server dispatcher server.module
          { server.callbacks with publishes := publishes, histories := false, collector := none }
          server.argument [] tag parent ancestors))
    (clients : ∀ position role, roles[position]? = some role → ∀ copy, copy < instances → ∀ started,
      Traced ok g [servers.length + position * instances + copy + 1] none []
        (Client.run role.callbacks started role.argument turns false))
    {names roleNames : List Term} {checks : List (Term → Term → Except Exception Term)}
    (holds : ∀ events, Trace (root dispatcher servers roles turns instances publishes) events →
      (∀ pid, g.Valid pid (ownHistory pid events.reverse)) → Causal events.reverse → Counted events.reverse →
      holdsAlways names roleNames instances checks events.reverse = true) :
    always names roleNames instances checks (root dispatcher servers roles turns instances publishes) :=
  fun events trace =>
    let ⟨valid, causal, counted⟩ :=
      root_run_traced neutral dispatcher servers roles turns instances publishes serving clients trace
    holds events trace valid causal counted

/-! ### Points of a run -/

/-- A message received, other than one the runtime makes, was sent at an
event of its sender's own history, as what `sends` allows there. -/
theorem Guarantee.ofSends_received {sends carries iterates : PID → List Event → Term → Prop}
    {past before : List Event} {self : PID} {sender : Sender} {message : Term}
    (valid : ∀ pid, (Guarantee.ofSends sends carries iterates records).Valid pid (ownHistory pid past))
    (causal : Causal past) (occurs : Occurs (ownHistory self past) (.receive self sender message) before)
    (plain : ¬RuntimeMade message) :
    ∃ source event before', Occurs (ownHistory source past) event before' ∧ Sends source event message ∧
      sends source before' message :=
  let ⟨source, event, before', found, holds, sent, _⟩ := received_from valid causal occurs
    (fun source reason same => plain (.inl ⟨source, reason, same⟩))
    fun reference source reason same => plain (.inr (.inl ⟨reference, source, reason, same⟩))
  ⟨source, event, before', found, sent, holds.1 _ sent plain⟩

/-- An event of a process's own history that delivers a message sends it,
as no own event is a monitor taken with a send. -/
theorem sendsMessage_of_delivering {self : PID} {past : List Event} {event : Event} {p : Term → Bool}
    {target : PID} (mem : event ∈ ownHistory self past) (delivering : event.delivering p target = true) :
    sendsMessage event = true := by
  obtain ⟨_, global, _, _, own⟩ := ownHistory_mem mem
  have unfused : ∀ sender receiver alias reference message,
      event ≠ .monitorSend sender receiver alias reference message := by
    rintro _ _ _ _ _ rfl
    cases global <;> simp only [Event.own] at own <;> (try split at own) <;> simp_all
  cases event with
  | monitorSend => exact (unfused _ _ _ _ _ rfl).elim
  | request processId query reply =>
    cases query <;> cases reply <;> simp_all [Event.delivering, sendsMessage]
  | _ => simp_all [Event.delivering, sendsMessage]

/-- The state a server last recorded at a point of a run was recorded by an
event of its own history. -/
theorem Server.serverCarried_occurs {self : PID} {state : Term} {past : List Event}
    (found : serverCarried self past = some state) :
    ∃ event before, Occurs (ownHistory self past) event before ∧ Server.Records self event state := by
  have split : ∃ later event earlier, past = later ++ event :: earlier ∧ Server.Records self event state := by
    fun_induction serverCarried self past
    all_goals first
      | (cases found; done)
      | (rename_i ih
         obtain ⟨later, event, earlier, rfl, records⟩ := ih found
         exact ⟨_ :: later, event, earlier, rfl, records⟩)
      | (simp only [Option.some.injEq] at found
         subst found
         rename_i same
         rw [Concurrent.Kernel.pidEq_iff] at same
         subst same
         exact ⟨[], _, _, rfl, _, rfl⟩)
  obtain ⟨later, event, earlier, split, ⟨reply, rfl⟩⟩ := split
  obtain ⟨before, occurs⟩ := own_occurs (self := self) (global := .request self (.record state) (some reply))
    (event := .request self (.record state) (some reply)) split (by simp [Event.own, Request.isPersistentAwait])
  exact ⟨_, before, occurs, reply, rfl⟩

variable {parts : PID → Option Part} {past : List Event}

/-- The state a server last recorded at a point of a run, when every process
kept a guarantee of parts, is one its invariant held of. -/
theorem Guarantee.ofParts_serverCarried (valid : ∀ pid, (Guarantee.ofParts parts).Valid pid (ownHistory pid past))
    {ok : Allowed} {self : PID} {invariant sends : List Event → Term → Prop}
    (found : parts self = some (.server ok self invariant sends)) {state : Term}
    (carried : serverCarried self past = some state) :
    ∃ event before, Occurs (ownHistory self past) event before ∧ Server.Records self event state ∧
      invariant before state := by
  obtain ⟨event, before, occurs, records⟩ := Server.serverCarried_occurs carried
  exact ⟨event, before, occurs, records, ((valid self).holds occurs).2.2 state records _ found⟩

/-- The state a client last carried at a point of a run, when every process
kept a guarantee of parts, is one its part allows it to carry. -/
theorem Guarantee.ofParts_clientCarried (valid : ∀ pid, (Guarantee.ofParts parts).Valid pid (ownHistory pid past))
    {self : PID} {invariant sends carries : List Event → Term → Prop}
    (found : parts self = some (.client invariant sends carries)) {state : Term}
    (carried : clientCarried self past = some state) :
    ∃ event before, Occurs (ownHistory self past) event before ∧ Client.Carries self event state ∧
      carries before state := by
  obtain ⟨event, before, occurs, carriesState⟩ := Client.clientCarried_occurs carried
  exact ⟨event, before, occurs, carriesState, ((valid self).holds occurs).2.1 state carriesState _ found⟩

/-- A law's `always:` holds at a point of a run when each of its checks
returns `true` on the states the servers and the clients last carried. -/
theorem holdsAlways_iff {servers roles : List Term} {instances : Nat}
    {checks : List (Term → Term → Except Exception Term)} {events : List Event} :
    holdsAlways servers roles instances checks events = true ↔
      ∀ check ∈ checks, check (carriedStates servers roles instances events).1
        (carriedStates servers roles instances events).2 = .ok (.atom "true") := by
  unfold holdsAlways
  simp only [Kernel.all_eq, List.all_eq_true]
  refine forall₂_congr fun check _ => ?_
  split <;> simp_all

/-- The states the clients last carried, role by role. -/
theorem carriedStates_clients (servers roles : List Term) (instances : Nat) (events : List Event) :
    (carriedStates servers roles instances events).2 =
      .map ((clientPids servers.length roles instances).map fun (name, pids) =>
        (name, carriedEntries clientEntry (clientCarried · events) pids)) := by
  simp [carriedStates, Kernel.map_eq]

/-- The entries of the processes that carried a state, as a list. -/
theorem carriedEntries_eq (entry : PID → Term → Term) (stateOf : PID → Option Term) :
    ∀ pids : List PID, carriedEntries entry stateOf pids = Term.list (pids.filterMap fun pid => (stateOf pid).map (entry pid))
  | [] => rfl
  | pid :: pids => by
    unfold carriedEntries
    rw [carriedEntries_eq entry stateOf pids]
    cases found : stateOf pid <;> simp [found]

@[simp] theorem clientEntry_pid (pid : PID) (state : Term) :
    Term.getMapKeys [.atom "pid"] (clientEntry pid state) = [.pid pid] := rfl

@[simp] theorem clientEntry_state (pid : PID) (state : Term) :
    Term.getMapKeys [.atom "state"] (clientEntry pid state) = [state] := rfl

/-- The clients of a law with one role, after `count` servers: one pid for
each of its `instances`. -/
theorem clientPids_single (count : Nat) (role : Term) (instances : Nat) :
    clientPids count [role] instances = [(role, (List.range instances).map fun copy => [count + copy + 1])] := by
  simp [clientPids]

end Lynx.Concurrent.Always
