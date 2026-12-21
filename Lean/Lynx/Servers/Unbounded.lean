module

public import Lynx.Concurrent.Publishes
public import Lynx.Servers
public import Lynx.Modules.Elixir.GenServer

public section

/-! Laws over any number of clients, each taking any number of turns: the
servers of a law's root record and publish only states their invariants hold
of, when their callbacks keep them (`Lynx.Concurrent.Invariably.root_records`). -/

/-- Proves what a server would record as it sends, `dispatcher.histories =
true → ∀ state, ok self state`: that the dispatcher keeps no histories, as a
law's does (`Dispatcher.ofTable_histories`) or a hypothesis says, or that `ok`
allows any state. Lemmas on sends take it by default. -/
syntax "lynx_unrecorded" : tactic

macro_rules
  | `(tactic| lynx_unrecorded) => `(tactic| first
      | exact fun kept => nomatch (show false = true from kept)
      | exact fun _ _ => trivial
      | (intro kept; simp_all; done))

/-! ### Servers -/

namespace Lynx.Servers.GenServer

open Lynx Lynx.Concurrent Erlang.erlang Lynx.Concurrent.Kernel

variable {ok : Allowed} {self : PID}

/-- An action whose message, if it handles one at once, `delivered` holds of,
as of every message the server handles, and whose timeout, if it sets one,
delivers `timeout`. -/
@[expose] def ActionDelivers (delivered : Term → Prop) (returned : Term) : Prop :=
  (∀ message, action returned = some (.ok (.message message)) → delivered message) ∧
  (∀ duration, action returned = some (.ok (.timeout duration)) → delivered (.atom "timeout"))

/-- A caller the server was asked by, in a message `ok` allows it to receive:
a call, or a system request to terminate, which the server replies to. -/
@[expose] def Asked (ok : Allowed) (self : PID) (caller : Term) : Prop :=
  (∃ request, ok.receives self (.tuple #[.atom "$gen_call", caller, request])) ∨
  (∃ reason, ok.receives self (.tuple #[.atom "system", caller, .tuple #[.atom "terminate", reason]]))

/-- A return of `handle_cast/2`, `handle_info/2` or `handle_continue/2` that
keeps `invariant` of any state it continues or stops with, and whose action
handles only a message `delivered` holds of. -/
@[expose] def _root_.Lynx.Concurrent.Invariably.Server.InfoReturn (invariant delivered : Term → Prop) : Term → Prop
  | .tuple ⟨[.atom "noreply", state]⟩ => invariant state
  | .tuple ⟨[.atom "noreply", state, returned]⟩ => invariant state ∧ ActionDelivers delivered returned
  | .tuple ⟨[.atom "stop", _, state]⟩ => invariant state
  | _ => True

/-- The returns only `handle_call/3` has, keeping `invariant`. -/
@[expose] def _root_.Lynx.Concurrent.Invariably.Server.CallOnly (invariant delivered : Term → Prop) : Term → Prop
  | .tuple ⟨[.atom "reply", _, state]⟩ => invariant state
  | .tuple ⟨[.atom "reply", _, state, returned]⟩ => invariant state ∧ ActionDelivers delivered returned
  | .tuple ⟨[.atom "stop", _, _, state]⟩ => invariant state
  | _ => True

/-- A return of `handle_call/3` that keeps `invariant` of any state it
continues or stops with, and whose action handles only a message `delivered`
holds of. -/
@[expose] def _root_.Lynx.Concurrent.Invariably.Server.CallReturn (invariant delivered : Term → Prop) (returned : Term) : Prop :=
  Invariably.Server.InfoReturn invariant delivered returned ∧ Invariably.Server.CallOnly invariant delivered returned

/-- Callbacks that keep `invariant` of a server's state, which `ok` allows as
recorded: every callback, and the law's invariant of the server's state if
any (`Callbacks.invariant`), publishes and sends only what `ok` allows, and
every callback returns, or throws, a state that keeps it, from a state that
does, given that `ok` allows the server to receive the message it handles.
The server itself replies `{Tag, Reply}` to the callers it was asked by, which
`ok` must allow any process to receive; its starter receives its answer as it
starts (`Acks`). The callbacks a server does not define, nor a law invariant
it does not have, need no proof: their fields default to dismissing them. -/
structure _root_.Lynx.Concurrent.Invariably.Server.Keeps (ok : Allowed) (self : PID) (callbacks : Callbacks) (invariant : Term → Prop) :
    Prop where
  allowed : ∀ state, invariant state → ok self state
  /-- The server replies `{Tag, Reply}` to the callers `{To, Tag}` it was asked by. -/
  replies : ∀ to tag reply target, Asked ok self (.tuple #[to, tag]) → ok.receives target (.tuple #[tag, reply])
  checks : ∀ check, callbacks.invariant = some check → ∀ state, Result.Publishes ok self none (check state .nil) := by
    intro _ found; cases found
  call : ∀ handleCall, callbacks.«handle_call/3» = some handleCall → ∀ request caller state, invariant state →
    ok.receives self (.tuple #[.atom "$gen_call", caller, request]) →
    Result.Yields ok self (Invariably.Server.CallReturn invariant (ok.receives self)) (Invariably.Server.CallReturn invariant (ok.receives self))
      (handleCall request caller state) := by
    intro _ found; cases found
  cast : ∀ handleCast, callbacks.«handle_cast/2» = some handleCast → ∀ request state, invariant state →
    ok.receives self (.tuple #[.atom "$gen_cast", request]) →
    Result.Yields ok self (Invariably.Server.InfoReturn invariant (ok.receives self)) (Invariably.Server.InfoReturn invariant (ok.receives self))
      (handleCast request state) := by
    intro _ found; cases found
  info : ∀ handleInfo, callbacks.«handle_info/2» = some handleInfo → ∀ message state, invariant state →
    ok.receives self message →
    Result.Yields ok self (Invariably.Server.InfoReturn invariant (ok.receives self)) (Invariably.Server.InfoReturn invariant (ok.receives self))
      (handleInfo message state) := by
    intro _ found; cases found
  continued : ∀ handleContinue, callbacks.«handle_continue/2» = some handleContinue → ∀ continuation state,
    invariant state →
    Result.Yields ok self (Invariably.Server.InfoReturn invariant (ok.receives self)) (Invariably.Server.InfoReturn invariant (ok.receives self))
      (handleContinue continuation state) := by
    intro _ found; cases found
  terminate : ∀ terminate, callbacks.«terminate/2» = some terminate → ∀ reason state,
    Result.Publishes ok self none (terminate reason state) := by
    intro _ found; cases found
  /-- The server keeps no history, as laws over any number of clients and
  turns accept no `:history` yet, so its invariant reads an empty one. -/
  noHistory : callbacks.histories = false := by rfl
  /-- The server states nothing its states settle into, as laws over any
  number of clients and turns accept no `:eventually_always`. -/
  unsettled : callbacks.settles = none := by rfl
  /-- The server states nothing its states return to, as laws over any
  number of clients and turns accept no `:infinitely_often`. -/
  unrecurring : callbacks.recurs = [] := by rfl

/-- Sending a message without recording it, as servers reply, publishes
nothing, sends only a message `ok` allows any process to receive, and throws
nothing. -/
theorem _root_.Lynx.Concurrent.Invariably.sendMessage_yields (destination message : Term) {throwing : Term → Prop}
    (allowed : ∀ target, ok.receives target message) :
    Result.Yields ok self (fun _ => True) throwing (Term.sendMessage destination message) := by
  unfold Term.sendMessage
  split
  · exact .send (allowed _) (.ok trivial)
  · exact .request (fun _ states => by cases states) (fun _ _ sent => by obtain ⟨-, rfl⟩ := sent; exact allowed _)
      (fun _ _ same => by cases same) fun _ _ => .ok trivial
  · unfold Term.sendElsewhere
    split <;> exact .error fun _ found => by cases found

/-- Recording an event, as a server whose law keeps its history does
(`Lynx.Term.recordEvent`), publishes only what `ok` allows, when `ok` allows
any state such a server records, and then what `next` publishes. -/
theorem _root_.Lynx.Concurrent.Invariably.recordEvent_yields {returns : Term → Prop}
    (dispatcher : Dispatcher) (event : Term) {next : Result} {throwing : Term → Prop}
    (records : dispatcher.histories = true → ∀ state, ok self state)
    (rest : Result.Yields ok self returns throwing next) :
    Result.Yields ok self returns throwing (Term.recordEvent dispatcher event next) := by
  unfold Term.recordEvent
  split
  · exact rest
  · rename_i kept
    refine .get fun env _ _ => ?_
    split
    · exact .set (fun _ _ => records (by simpa using kept) _) rest
    · exact rest

/-- `send/2` publishes only what `ok` allows, when `ok` allows any process to
receive the message, and any state a server whose law keeps its history
records (`Lynx.Term.recordEvent`), and throws nothing. A law's dispatcher keeps
none (`Dispatcher.ofTable_histories`). -/
theorem _root_.Lynx.Concurrent.Invariably.send_yields (dispatcher : Dispatcher) (destination message : Term) {throwing : Term → Prop}
    (allowed : ∀ target, ok.receives target message)
    (records : dispatcher.histories = true → ∀ state, ok self state := by lynx_unrecorded) :
    Result.Yields ok self (fun _ => True) throwing («send/2» dispatcher destination message) := by
  unfold «send/2»
  split
  · exact .send (allowed _) (Invariably.recordEvent_yields dispatcher _ records (.ok trivial))
  · exact .request (fun _ states => by cases states) (fun _ _ sent => by obtain ⟨-, rfl⟩ := sent; exact allowed _)
      (fun _ _ same => by cases same) fun _ _ => Invariably.recordEvent_yields dispatcher _ records (.ok trivial)
  · unfold Term.sendElsewhere
    split <;> exact .error fun _ found => by cases found

/-- `send/2` to a pid publishes only what `ok` allows, when `ok` allows the
process to receive the message, and any state a server whose law keeps its
history records (`Lynx.Term.recordEvent`). -/
theorem _root_.Lynx.Concurrent.Invariably.sendPid_publishes (dispatcher : Dispatcher) (target : PID) (message : Term)
    (allowed : ok.receives target message)
    (records : dispatcher.histories = true → ∀ state, ok self state := by lynx_unrecorded) :
    Result.Publishes ok self none («send/2» dispatcher (.pid target) message) := by
  unfold «send/2»
  exact (Result.Yields.send (returns := fun _ => True) (throwing := fun _ => True) allowed
    (Invariably.recordEvent_yields dispatcher _ records (.ok trivial))).publishes

/-- Replying to a caller, as a server's loop and `GenServer.reply/2` do,
publishes only what `ok` allows, and throws nothing, when `ok` allows any
process to receive the reply `{Tag, Reply}` to a caller `{To, Tag}`. -/
theorem _root_.Lynx.Concurrent.Invariably.respond_yields (dispatcher : Dispatcher) (caller reply : Term) {throwing : Term → Prop}
    (replies : ∀ to tag, caller = .tuple #[to, tag] → ∀ target, ok.receives target (.tuple #[tag, reply])) :
    Result.Yields ok self (fun _ => True) throwing (respond dispatcher caller reply) := by
  unfold respond
  split
  · split
    · unfold respond.respondAlias
      exact (Invariably.sendMessage_yields _ _ fun _ => replies _ _ rfl _).bind fun _ _ => .ok trivial
    · unfold respond.respondAlias
      exact (Invariably.sendMessage_yields _ _ fun _ => replies _ _ rfl _).bind fun _ _ => .ok trivial
    · unfold Result.tryWith
      refine Result.Yields.bind (returns := fun _ => True) (Result.Yields.handle (throwing := fun _ => True) ?_
        fun _ _ => .ok trivial) fun reply _ => ?_
      · exact (Invariably.sendMessage_yields _ _ fun _ => replies _ _ rfl _).bind fun _ _ => .ok trivial
      · cases reply <;> exact .ok trivial
  · exact .error fun _ found => by cases found

/-- Replying to a caller publishes only what `ok` allows (`Invariably.respond_yields`). -/
theorem _root_.Lynx.Concurrent.Invariably.respond_publishes (dispatcher : Dispatcher) (caller reply : Term)
    (replies : ∀ to tag, caller = .tuple #[to, tag] → ∀ target, ok.receives target (.tuple #[tag, reply])) :
    Result.Publishes ok self none (respond dispatcher caller reply) :=
  (Invariably.respond_yields (throwing := fun _ => True) dispatcher caller reply replies).publishes

/-- Replying in a law whose servers keep no histories, as `GenServer.reply/2`
does (`respondRecorded`), yields as `respond` does (`Invariably.respond_yields`). -/
theorem _root_.Lynx.Concurrent.Invariably.respondRecorded_yields (dispatcher : Dispatcher) (plain : dispatcher.histories = false)
    (caller reply : Term) {throwing : Term → Prop}
    (replies : ∀ to tag, caller = .tuple #[to, tag] → ∀ target, ok.receives target (.tuple #[tag, reply])) :
    Result.Yields ok self (fun _ => True) throwing (respondRecorded dispatcher caller reply) := by
  rw [respondRecorded_of_plain plain]
  exact Invariably.respond_yields dispatcher caller reply replies

private theorem processInfo_publishes (dispatcher : Dispatcher) (target item : Term) :
    Result.Publishes ok self none («process_info/2» dispatcher target item) := by
  unfold «process_info/2»
  split
  · exact .request (fun _ states => by cases states) (fun _ _ sent => by cases sent) (fun _ _ same => by cases same) fun _ _ => .ok
  · exact .error
  · exact .error

private theorem terminate_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    (keeps : Invariably.Server.Keeps ok self callbacks invariant) (dispatcher : Dispatcher) {server : Server}
    (same : server.callbacks = callbacks) (state : Term) (exception : Exception) (stacktrace : Bool) :
    Result.Publishes ok self none (terminate dispatcher server state exception stacktrace) := by
  have calls : Result.Publishes ok self none (terminate.callTerminate server.callbacks state exception) := by
    unfold terminate.callTerminate
    split
    · exact .error
    · rename_i terminate found
      rw [same] at found
      refine (Result.Yields.tryWith (returns := fun _ => True) (throwing := fun _ => True)
        (returns' := fun _ => True) (throwing' := fun _ => True)
        (Result.Yields.of_publishes (Invariably.Server.Keeps.terminate keeps _ found _ _)) (fun _ _ => .error fun _ _ => trivial)
        fun exception _ => ?_).publishes
      split <;> exact .error fun _ _ => trivial
  unfold terminate
  dsimp only
  split
  · exact Result.Publishes.bind' (processInfo_publishes _ _ _) fun _ => calls
  · exact calls

/-- The callbacks a law starts a server with keep what its own callbacks keep,
whether or not it records its states. -/
theorem _root_.Lynx.Concurrent.Invariably.Server.Keeps.law {callbacks : Callbacks} {invariant : Term → Prop} (keeps : Invariably.Server.Keeps ok self callbacks invariant)
    (publishes : Bool) (collector : Option Collector := none) :
    Invariably.Server.Keeps ok self { callbacks with publishes, histories := false, collector } invariant :=
  match keeps with
  | ⟨allowed, replies, checks, call, cast, info, continued, terminate, _, unsettled, unrecurring⟩ =>
    ⟨allowed, replies, checks, call, cast, info, continued, terminate, rfl, unsettled, unrecurring⟩

private theorem observed_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    (keeps : Invariably.Server.Keeps ok self callbacks invariant) {state : Term} (holding : invariant state) {next : Result}
    (rest : Result.Publishes ok self none next) : Result.Publishes ok self none (observed callbacks state next) := by
  unfold observed
  split
  · exact .request (fun _ found => by cases found; exact Invariably.Server.Keeps.allowed keeps _ holding)
      (fun _ _ sent => by cases sent) (fun _ _ same => by cases same) fun _ _ => rest
  · exact rest

private theorem holds_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    (keeps : Invariably.Server.Keeps ok self callbacks invariant) {state : Term} (holding : invariant state) {next : Result}
    {event : Option Term} (rest : Result.Publishes ok self none next) :
    Result.Publishes ok self none (holds callbacks state event next) := by
  unfold holds
  simp only [Invariably.Server.Keeps.noHistory keeps, Bool.false_eq_true, ↓reduceIte]
  unfold checked
  split
  · exact observed_publishes keeps holding rest
  · rename_i check found
    refine (Invariably.Server.Keeps.checks keeps _ found state).bind' fun value => ?_
    split
    · exact observed_publishes keeps holding rest
    · exact .error

/-- A server's next action, which handles only a message it `receives`. -/
@[expose] def _root_.Lynx.Concurrent.Invariably.Server.Delivers (receives : Term → Prop) : Action → Prop
  | .message message => receives message
  | .timeout _ => receives (.atom "timeout")
  | _ => True

/-- What a server carries from one turn of its loop to the next
(`GenServer.turn`): a state its invariant holds of, and an action that handles
only a message it `receives`. -/
@[expose] def _root_.Lynx.Concurrent.Invariably.Server.Carries (receives : Term → Prop) (invariant : Term → Prop) (argument : Term) : Prop :=
  ∃ state action, argument = .tuple #[state, action.toTerm] ∧ invariant state ∧ Invariably.Server.Delivers receives action

private theorem delivers_of_action {action' : Term} {started : Action} (delivers : ActionDelivers (ok.receives self) action')
    (found : action action' = some (.ok started)) : Invariably.Server.Delivers (ok.receives self) started := by
  cases started with
  | message message => exact delivers.1 message found
  | timeout duration => exact delivers.2 duration found
  | _ => trivial

/-- Replies to a caller the server was asked by are allowed. -/
private theorem asked_replies {callbacks : Callbacks} {invariant : Term → Prop}
    (keeps : Invariably.Server.Keeps ok self callbacks invariant) {caller : Term} (asked : Asked ok self caller) (reply : Term) :
    ∀ to tag, caller = .tuple #[to, tag] → ∀ target, ok.receives target (.tuple #[tag, reply]) :=
  fun to tag same target => Invariably.Server.Keeps.replies keeps to tag reply target (same ▸ asked)

private theorem replied_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    (keeps : Invariably.Server.Keeps ok self callbacks invariant) (dispatcher : Dispatcher) {server : Server}
    (same : server.callbacks = callbacks) {next : Term → Action → Result}
    (rest : ∀ state action, invariant state → Invariably.Server.Delivers (ok.receives self) action →
      Result.Publishes ok self none (next state action))
    {event returned : Term} (holding : Invariably.Server.InfoReturn invariant (ok.receives self) returned) :
    Result.Publishes ok self none (replied dispatcher server next event returned) := by
  subst same
  unfold replied
  split
  · exact holds_publishes keeps holding (rest _ _ holding trivial)
  · obtain ⟨holding, delivers⟩ := holding
    split
    · rename_i started found
      exact holds_publishes keeps holding (rest _ _ holding (delivers_of_action delivers found))
    · exact .error
    · exact terminate_publishes keeps dispatcher rfl _ _ _
  · exact holds_publishes keeps holding (terminate_publishes keeps dispatcher rfl _ _ _)
  · exact terminate_publishes keeps dispatcher rfl _ _ _

private theorem called_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    (keeps : Invariably.Server.Keeps ok self callbacks invariant) (dispatcher : Dispatcher) {server : Server}
    (same : server.callbacks = callbacks) {next : Term → Action → Result}
    (rest : ∀ state action, invariant state → Invariably.Server.Delivers (ok.receives self) action →
      Result.Publishes ok self none (next state action))
    (caller : Term) (asked : Asked ok self caller) {request returned : Term}
    (holding : Invariably.Server.CallReturn invariant (ok.receives self) returned) :
    Result.Publishes ok self none (called dispatcher server next caller request returned) := by
  obtain ⟨info, call⟩ := holding
  unfold called
  split
  · rw [same] at *
    exact holds_publishes keeps call ((Invariably.respond_publishes _ _ _ (asked_replies keeps asked _)).bind' fun _ => rest _ _ call trivial)
  · obtain ⟨call, delivers⟩ := call
    split
    · rename_i started found
      subst same
      exact holds_publishes keeps call ((Invariably.respond_publishes _ _ _ (asked_replies keeps asked _)).bind' fun _ =>
        rest _ _ call (delivers_of_action delivers found))
    · exact .error
    · exact terminate_publishes keeps dispatcher same _ _ _
  · subst same
    refine holds_publishes keeps call ?_
    exact (Result.Yields.tryWith (returns := fun _ => True) (throwing := fun _ => True)
      (returns' := fun _ => True) (throwing' := fun _ => True)
      (Result.Yields.of_publishes (terminate_publishes keeps dispatcher rfl _ _ _))
      (fun _ _ => Result.Yields.of_publishes ((Invariably.respond_publishes _ _ _ (asked_replies keeps asked _)).bind' fun _ => .ok))
      fun _ _ => Result.Yields.of_publishes ((Invariably.respond_publishes _ _ _ (asked_replies keeps asked _)).bind' fun _ => .error)).publishes
  · exact replied_publishes keeps dispatcher same rest info

private theorem run_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    (keeps : Invariably.Server.Keeps ok self callbacks invariant) (dispatcher : Dispatcher) {server : Server}
    (same : server.callbacks = callbacks) {returns : Term → Prop} {call : Result}
    (yields : Result.Yields ok self returns returns call) {next : Term → Result}
    (rest : ∀ value, returns value → Result.Publishes ok self none (next value)) :
    Result.Publishes ok self none (run dispatcher server call next) := by
  unfold run
  refine (Result.Yields.tryWith (returns' := fun _ => True) (throwing' := fun _ => True) yields
    (fun value returned => Result.Yields.of_publishes (rest value returned)) fun exception thrown => ?_).publishes
  split
  · exact Result.Yields.of_publishes (rest _ (thrown _ rfl))
  · exact Result.Yields.of_publishes (terminate_publishes keeps dispatcher same _ _ _)

private theorem callback_yields {α : Type 1} {returns : Term → Prop} {function : Option α} {apply : α → Result}
    (applied : ∀ found, function = some found → Result.Yields ok self returns returns (apply found)) :
    Result.Yields ok self returns returns (callback function apply) := by
  unfold callback
  split
  · exact applied _ rfl
  · exact .error fun _ found => by cases found

/-- Handling a message `ok` allows the server to receive. -/
private theorem handle_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    (keeps : Invariably.Server.Keeps ok self callbacks invariant) (dispatcher : Dispatcher) {server : Server}
    (same : server.callbacks = callbacks) (holding : invariant server.state) {next : Term → Action → Result}
    (rest : ∀ state action, invariant state → Invariably.Server.Delivers (ok.receives self) action →
      Result.Publishes ok self none (next state action))
    (sender : Sender) {message : Term} (delivered : ok.receives self message) :
    Result.Publishes ok self none (handle dispatcher server next sender message) := by
  have restWith := rest
  have info : Result.Publishes ok self none (info dispatcher server next sender message) := by
    unfold info
    split
    · simp only [same, Invariably.Server.Keeps.noHistory keeps, Bool.false_eq_true, ↓reduceIte]
      exact rest _ _ holding trivial
    · rename_i handleInfo found
      rw [same] at found
      exact run_publishes keeps dispatcher same (Invariably.Server.Keeps.info keeps _ found _ _ holding delivered)
        fun _ returned => replied_publishes keeps dispatcher same restWith returned
  unfold handle
  split
  · exact (Invariably.respond_publishes _ _ _ (asked_replies keeps (.inr ⟨_, delivered⟩) _)).bind' fun _ => terminate_publishes keeps dispatcher same _ _ _
  · exact .error
  · split
    · exact terminate_publishes keeps dispatcher same _ _ _
    · exact info
  · refine run_publishes keeps dispatcher same (callback_yields fun handleCall found => ?_)
      fun _ returned => called_publishes keeps dispatcher same restWith _ (.inl ⟨_, delivered⟩) returned
    rw [same] at found
    exact Invariably.Server.Keeps.call keeps _ found _ _ _ holding delivered
  · refine run_publishes keeps dispatcher same (callback_yields fun handleCast found => ?_)
      fun _ returned => replied_publishes keeps dispatcher same restWith returned
    rw [same] at found
    exact Invariably.Server.Keeps.cast keeps _ found _ _ holding delivered
  · exact info

/-- What a receive of any message selects, the server loop's, is a message `ok`
allows the process to receive. -/
private theorem received_message {sender : Sender} {message : Term}
    (received : Received ok self (fun _ sender message => some (sender, message)) (some (sender, message))) :
    ok.receives self message := by
  obtain ⟨_, _, message', _, allowed, same⟩ := received (sender, message) rfl
  cases same
  exact allowed

/-- An action of the server loop publishes only what `ok` allows, from a state
that keeps the invariant its callbacks keep, when it handles only a message
`ok` allows the server to receive. -/
private theorem act_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    (keeps : Invariably.Server.Keeps ok self callbacks invariant) (dispatcher : Dispatcher) {server : Server}
    (same : server.callbacks = callbacks) (holding : invariant server.state) {next : Term → Action → Result}
    (rest : ∀ state action, invariant state → Invariably.Server.Delivers (ok.receives self) action →
      Result.Publishes ok self none (next state action))
    {action : Action} (delivers : Invariably.Server.Delivers (ok.receives self) action) :
    Result.Publishes ok self none (act dispatcher server next action) := by
  cases action with
  | infinity =>
    exact .receive fun reply received => by
      split
      · exact handle_publishes keeps _ same holding rest _ (received_message received)
      · exact .error
  | timeout duration =>
    unfold act
    refine Result.Publishes.bind' ?_ fun _ => .receive fun reply received => ?_
    · unfold ReceiveTimeout.ofTerm
      repeat (first | exact .ok | exact .error | split)
    · split
      · exact handle_publishes keeps _ same holding rest _ (received_message received)
      · exact handle_publishes keeps _ same holding rest _ delivers
  | message message => exact handle_publishes keeps _ same holding rest _ delivers
  | «continue» continuation =>
    refine run_publishes keeps _ same (callback_yields fun handleContinue found => ?_)
      fun _ returned => replied_publishes keeps _ same rest returned
    rw [same] at found
    exact Invariably.Server.Keeps.continued keeps _ found _ _ holding

private theorem ofTerm_toTerm (action : Action) : Action.ofTerm action.toTerm = some action := by
  cases action <;> rfl

/-- The turns of the server loop publish only what `ok` allows, from what the
server carries (`Invariably.Server.Carries`), when `ok` lets it carry exactly that. -/
private theorem turn_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    (keeps : Invariably.Server.Keeps ok self callbacks invariant)
    (carries : ∀ argument, ok.iterates self argument ↔ Invariably.Server.Carries (ok.receives self) invariant argument)
    (dispatcher : Dispatcher) :
    ∀ bound (server : Server) argument, server.callbacks = callbacks → ok.iterates self argument →
      Result.Publishes ok self none (turn dispatcher server bound argument)
  | 0, _, _, _, _ => .error
  | bound + 1, server, argument, same, allowed => by
    obtain ⟨state, action, rfl, holding, delivers⟩ := (carries _).1 allowed
    show Result.Publishes ok self none (match Action.ofTerm action.toTerm with
      | some action => act dispatcher { server with state } (fun state action =>
          iterating server.callbacks 0 state action (turn dispatcher server bound)) action
      | none => .error .exhausted)
    rw [ofTerm_toTerm]
    have plain : server.callbacks.settles = none := same ▸ Invariably.Server.Keeps.unsettled keeps
    have plain' : server.callbacks.recurs = [] := same ▸ Invariably.Server.Keeps.unrecurring keeps
    simp only [iterating, plain, plain']
    refine act_publishes (server := { server with state }) keeps dispatcher same holding
      (fun state' action' holding' delivers' => ?_) delivers
    exact .iterate rfl ((carries _).2 ⟨_, _, rfl, holding', delivers'⟩)
      fun argument allowed => turn_publishes keeps carries dispatcher bound server argument same allowed

/-- The server loop publishes only what `ok` allows, from a state that keeps
the invariant its callbacks keep, with an action that handles only a message
`ok` allows the server to receive, and that sets a timeout only if `ok`
allows it to receive `timeout`, when `ok` lets the server carry exactly such
states and actions between the turns of its loop. -/
theorem _root_.Lynx.Concurrent.Invariably.Server.serve_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    (keeps : Invariably.Server.Keeps ok self callbacks invariant)
    (carries : ∀ argument, ok.iterates self argument ↔ Invariably.Server.Carries (ok.receives self) invariant argument)
    (dispatcher : Dispatcher) (server : Server)
    (same : server.callbacks = callbacks) (holding : invariant server.state) (action : Action)
    (delivers : ∀ message, action = .message message → ok.receives self message)
    (times : ∀ duration, action = .timeout duration → ok.receives self (.atom "timeout")) :
    Result.Publishes ok self none (serve dispatcher server action) := by
  have delivered : Invariably.Server.Delivers (ok.receives self) action := by
    cases action with
    | message message => exact delivers message rfl
    | timeout duration => exact times duration rfl
    | _ => trivial
  unfold serve
  split
  · have plain : server.callbacks.settles = none := same ▸ Invariably.Server.Keeps.unsettled keeps
    have plain' : server.callbacks.recurs = [] := same ▸ Invariably.Server.Keeps.unrecurring keeps
    simp only [iterating, plain, plain']
    exact .iterate rfl ((carries _).2 ⟨_, _, rfl, holding, delivered⟩)
      fun argument allowed => turn_publishes keeps carries dispatcher _ server argument same allowed
  · exact .error

private theorem result_bind_eq {β γ : Type} (code : Result β) (next : β → Result γ) :
    Result.bind code next = code >>= next := rfl

private theorem processInfo_childless (dispatcher : Dispatcher) (target item : Term) :
    Result.Childless ok self («process_info/2» dispatcher target item) := by
  unfold «process_info/2»
  split
  · exact .request (fun _ states => by cases states) (fun _ _ sent => by cases sent) (fun _ _ same => by cases same) fun _ => .ok
  · exact .error
  · exact .error

private theorem demonitor_childless (dispatcher : Dispatcher) (reference options : Term) :
    Result.Childless ok self («demonitor/2» dispatcher reference options) := by
  unfold «demonitor/2»
  split
  · exact .request (fun _ states => by cases states) (fun _ _ sent => by cases sent) (fun _ _ same => by cases same) fun _ => .ok
  · exact .error

private theorem flushExit_childless (dispatcher : Dispatcher) (child : PID) :
    Result.Childless ok self (flushExit dispatcher child) := by
  unfold flushExit
  refine Result.Childless.bind ?_ fun _ => .receive fun _ _ => .ok
  unfold «unlink/1»
  exact .request (fun _ states => by cases states) (fun _ _ sent => by cases sent) (fun _ _ same => by cases same) fun _ => .ok

private theorem awaitDown_childless (monitor : List Nat) (child : PID) :
    Result.Childless ok self (awaitDown monitor child) := by
  unfold awaitDown
  refine .receive fun reply _ => ?_
  split
  · exact .ok
  · exact .error

/-- Starting a server spawns it as the next child of the starter, whose code
publishes only what `ok` allows. -/
private theorem start_publishes (dispatcher : Dispatcher) (module : Term) (callbacks : Callbacks) (argument : Term)
    {count : Nat}
    (server : ∀ tag parent ancestors, Result.Publishes ok (self ++ [count + 1]) none
      (GenServer.server dispatcher module callbacks argument self tag parent ancestors))
    {next : Term → Result} (rest : ∀ value, Result.Publishes ok self (some (count + 1)) (next value)) :
    Result.Publishes ok self (some count) (start dispatcher module callbacks argument >>= next) := by
  unfold start
  refine .get fun env pid recorded => ?_
  refine .set recorded ?_
  unfold start.spawning
  simp only [result_bind_eq, bind_assoc]
  refine (processInfo_childless _ _ _).andThen fun name => ?_
  split <;> unfold start.spawned
  all_goals refine .schedule (fun index found => ?_) fun child => .receive fun reply _ => ?_
  all_goals first
    | (cases found _ rfl
       rw [pid]
       exact server _ _ _)
    | (simp only [Option.map_some, result_bind_eq]
       rcases reply with _ | (value | value | reason)
       · exact .error
       · simp only [bind_assoc]
         exact (demonitor_childless _ _ _).andThen fun _ => rest _
       · simp only [bind_assoc]
         exact (flushExit_childless _ _).andThen fun _ => (awaitDown_childless _ _).andThen fun _ => rest _
       · simp only [bind_assoc]
         exact (flushExit_childless _ _).andThen fun _ => rest _)

/-- What `ok` allows a server's starter to receive: its answers,
`{ack, Tag, Return}` and `{nack, Tag, Return}`. -/
@[expose] def Acks (ok : Allowed) (starter : PID) : Prop :=
  ∀ tag returned, ok.receives starter (.tuple #[.atom "ack", tag, returned]) ∧
    ok.receives starter (.tuple #[.atom "nack", tag, returned])

/-- A return of `init/1` that keeps `invariant` of any state it starts with. -/
@[expose] def _root_.Lynx.Concurrent.Invariably.Server.InitReturn (invariant delivered : Term → Prop) : Term → Prop
  | .tuple ⟨[.atom "ok", state]⟩ => invariant state
  | .tuple ⟨[.atom "ok", state, returned]⟩ => invariant state ∧ ActionDelivers delivered returned
  | _ => True

private theorem initialized_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    (keeps : Invariably.Server.Keeps ok self callbacks invariant)
    (carries : ∀ argument, ok.iterates self argument ↔ Invariably.Server.Carries (ok.receives self) invariant argument) (dispatcher : Dispatcher) (module : Term) (starter self' : PID)
    (tag : Term) (acks : Acks ok starter) {returned : Term}
    (holding : Invariably.Server.InitReturn invariant (ok.receives self) returned) :
    Result.Publishes ok self none (initialized dispatcher module callbacks starter self' tag returned) := by
  have replies : ∀ (tag : Term) (kind : String) (value : Term), kind = "ack" ∨ kind = "nack" →
      Result.Publishes ok self none (reply dispatcher starter tag kind value) := by
    intro _ kind _ known
    rcases known with rfl | rfl
    · exact .send (acks _ _).1 .ok
    · exact .send (acks _ _).2 .ok
  unfold initialized
  split
  · have holding : invariant _ := holding
    exact holds_publishes keeps holding ((replies _ _ _ (by simp)).bind' fun _ =>
      Invariably.Server.serve_publishes keeps carries dispatcher _ rfl holding _ (fun _ found => by cases found)
        fun _ found => by cases found)
  · obtain ⟨holding, delivers⟩ := holding
    split
    · rename_i started found
      exact holds_publishes keeps holding ((replies _ _ _ (by simp)).bind' fun _ =>
        Invariably.Server.serve_publishes keeps carries dispatcher _ rfl holding _
          (fun message same => by subst same; exact delivers_of_action delivers found)
          fun duration same => by subst same; exact delivers_of_action delivers found)
    · exact .error
    · exact .error
  all_goals first
    | exact .error
    | exact (replies _ _ _ (by simp)).bind' fun _ => .error

/-- A server process publishes only what `ok` allows, when its callbacks keep
an invariant that `init/1` establishes, and `ok` allows its starter to receive
its answer. -/
theorem _root_.Lynx.Concurrent.Invariably.Server.publishes {callbacks : Callbacks} {invariant : Term → Prop}
    (keeps : Invariably.Server.Keeps ok self callbacks invariant)
    (carries : ∀ argument, ok.iterates self argument ↔ Invariably.Server.Carries (ok.receives self) invariant argument) (dispatcher : Dispatcher) (module argument : Term)
    (init : Result.Yields ok self (Invariably.Server.InitReturn invariant (ok.receives self)) (Invariably.Server.InitReturn invariant (ok.receives self))
      (callback callbacks.«init/1» (· argument)))
    (starter : PID) (acks : Acks ok starter) (tag parent ancestors : Term) :
    Result.Publishes ok self none (server dispatcher module callbacks argument starter tag parent ancestors) := by
  unfold server
  refine .get fun env pid recorded => .set recorded ?_
  unfold server.initializing
  refine (Result.Yields.tryWith (returns' := fun _ => True) (throwing' := fun _ => True) init
    (fun _ returned => Result.Yields.of_publishes (initialized_publishes keeps carries _ _ _ _ _ acks returned))
    fun exception thrown => ?_).publishes
  split
  · exact Result.Yields.of_publishes (initialized_publishes keeps carries _ _ _ _ _ acks (thrown _ rfl))
  · exact .error fun _ _ => trivial
  · exact .error fun _ _ => trivial

/-- Code that neither publishes nor sends, which any `ok` allows. -/
local syntax "quiet" : tactic

local macro_rules
  | `(tactic| quiet) => `(tactic| repeat (first
    | exact .ok
    | exact .error
    | refine .request (fun _ states => by cases states) (fun _ _ sent => by cases sent) (fun _ _ same => by cases same) fun _ _ => ?_
    | refine .receive fun _ _ => ?_
    | refine Result.Publishes.bind' ?_ fun _ => ?_
    | split))

/-- Calling a local process, as `gen:do_call/4` does, publishes only what `ok`
allows, when `ok` allows the process to receive the call, which names the
caller by its pid and a tag `doCall` makes (`CallTag`). -/
theorem _root_.Lynx.Concurrent.Invariably.doCall_publishes (dispatcher : Dispatcher) (server : PID) (label request timeout : Term)
    (allowed : ∀ tag, CallTag tag → ok.receives server (.tuple #[label, .tuple #[.pid self, tag], request]))
    (records : dispatcher.histories = true → ∀ state, ok self state := by lynx_unrecorded) :
    Result.Publishes ok self none (doCall dispatcher server label request timeout) := by
  unfold doCall
  refine .get fun env pid _ => ?_
  have replies : ∀ monitor reference, Result.Publishes ok self none
      (doCall.awaitReply dispatcher server label request (.pid env.currentPid) monitor reference) := by
    intro monitor reference
    unfold doCall.awaitReply
    refine Result.Publishes.bind' (Invariably.sendPid_publishes dispatcher _ _ (by rw [pid]; exact allowed _ trivial) records)
      fun _ => ?_
    refine .receive fun _ _ => ?_
    unfold «demonitor/2»
    quiet
  have repliesFor : ∀ monitor reference, Result.Publishes ok self none
      (doCall.awaitReplyFor dispatcher server label request timeout (.pid env.currentPid) monitor reference) := by
    intro monitor reference
    unfold doCall.awaitReplyFor
    refine Result.Publishes.bind' (Invariably.sendPid_publishes dispatcher _ _ (by rw [pid]; exact allowed _ trivial) records)
      fun _ => ?_
    unfold Result.receiveWith
    refine Result.Publishes.bind' ?_ fun _ => .receive fun _ _ => ?_
    · unfold ReceiveTimeout.ofTerm; quiet
    · unfold «demonitor/2»; quiet
  split
  · exact .error
  · split
    · refine Result.Publishes.bind' ?_ fun monitor => ?_
      · unfold «monitor/2»; quiet
      · split
        · exact replies _ _
        · exact replies _ _
    · refine Result.Publishes.bind' ?_ fun monitor => ?_
      · unfold «monitor/3»; quiet
      · split
        · exact repliesFor _ _
        · exact repliesFor _ _

/-- A call to a server, as `gen_server:call/2,3` make it, publishes only what
`ok` allows, when `ok` allows the process the server names (`doForProc`) to
receive the call, which names the caller by its pid and a tag `doCall` makes
(`CallTag`). -/
theorem _root_.Lynx.Concurrent.Invariably.call_publishes (dispatcher : Dispatcher) (server request timeout : Term) (arguments : List Term)
    (allowed : ∀ pid tag, doForProc server = .ok (.pid pid) → CallTag tag →
      ok.receives pid (.tuple #[.atom "$gen_call", .tuple #[.pid self, tag], request]))
    (records : dispatcher.histories = true → ∀ state, ok self state := by lynx_unrecorded) :
    Result.Publishes ok self none
      (callCaught (genCall dispatcher server (.atom "$gen_call") request timeout) arguments) := by
  unfold callCaught
  dsimp only
  refine (Result.Yields.tryWith (returns := fun _ => True) (throwing := fun _ => True)
    (returns' := fun _ => True) (throwing' := fun _ => True) ?_ (fun _ _ => ?_) fun _ _ => ?_).publishes
  · refine Result.Yields.of_publishes ?_
    have process : Result.Publishes ok self none (genCall.callProcess dispatcher server (.atom "$gen_call") request timeout) := by
      unfold genCall.callProcess
      split
      · rename_i pid found
        exact Invariably.doCall_publishes _ _ _ _ _ (fun tag called => allowed pid tag found called) records
      · exact .error
      · exact .error
    unfold genCall
    split
    · split
      · exact process
      · exact .error
    · exact process
    · exact .error
  · refine Result.Yields.of_publishes ?_
    quiet
  · refine Result.Yields.of_publishes ?_
    split
    · exact .error
    · quiet

/-- A call to a server, as Elixir's `GenServer.call/2,3` make it, publishes
only what `ok` allows, when `ok` allows the server's pid to receive the call,
which names the caller by its pid and a tag `doCall` makes (`CallTag`). -/
theorem _root_.Lynx.Concurrent.Invariably.elixirCall_publishes (dispatcher : Dispatcher) (server request timeout : Term)
    (allowed : ∀ pid tag, server = .pid pid → CallTag tag →
      ok.receives pid (.tuple #[.atom "$gen_call", .tuple #[.pid self, tag], request]))
    (records : dispatcher.histories = true → ∀ state, ok self state := by lynx_unrecorded) :
    Result.Publishes ok self none (Elixir.GenServer.«call/3» dispatcher server request timeout) := by
  have calls : Result.Publishes ok self none
      (elixirCall dispatcher server request timeout) := by
    unfold elixirCall
    split
    · refine (Result.Yields.tryWith (returns := fun _ => True) (throwing := fun _ => True)
        (returns' := fun _ => True) (throwing' := fun _ => True)
        (Result.Yields.of_publishes
          (Invariably.doCall_publishes _ _ _ _ _ (fun tag called => allowed _ tag rfl called) records))
        (fun _ _ => ?_) fun _ _ => ?_).publishes
      · refine Result.Yields.of_publishes ?_
        quiet
      · refine Result.Yields.of_publishes ?_
        quiet
    all_goals exact .error
  unfold Elixir.GenServer.«call/3»
  split
  · split
    · exact calls
    · exact .error
  · exact calls
  · exact .error

/-- A cast to a server, as `GenServer.cast/2` and `gen_server:cast/2` make it,
publishes only what `ok` allows, when `ok` allows the server's pid, and only
it, to receive `{'$gen_cast', Request}`. -/
theorem _root_.Lynx.Concurrent.Invariably.cast_publishes (dispatcher : Dispatcher) (server request : Term)
    (allowed : ∀ pid, server = .pid pid → ok.receives pid (.tuple #[.atom "$gen_cast", request]))
    (records : dispatcher.histories = true → ∀ state, ok self state := by lynx_unrecorded) :
    Result.Publishes ok self none (cast dispatcher server request) := by
  unfold cast
  split
  all_goals first
    | exact .error
    | exact Result.Publishes.bind' (Invariably.sendPid_publishes dispatcher _ _ (allowed _ rfl) records) fun _ => .ok

end Lynx.Servers.GenServer

namespace Lynx.Servers.Client

open Lynx Lynx.Concurrent Lynx.Concurrent.Kernel

variable {ok : Allowed} {self : PID}

private theorem exit_publishes (state reason : Term) (records : ∀ state, ok self state) :
    Result.Publishes ok self none (exit state reason) :=
  .request (fun _ _ => records _) (fun _ _ sent => by cases sent) (fun _ _ same => by cases same) fun _ _ => .error

private theorem takeTurn_publishes (callbacks : Callbacks)
    (takes : ∀ found, callbacks.«turn/1» = some found → ∀ state, Result.Publishes ok self none (found state))
    (state : Term) : Result.Publishes ok self none (Client.takeTurn callbacks state) := by
  unfold Client.takeTurn
  split
  · exact takes _ ‹_› _
  · exact .error

private theorem turn_publishes (callbacks : Callbacks) (records : ∀ state, ok self state)
    (iterates : ∀ state, ok.iterates self state)
    (takes : ∀ found, callbacks.«turn/1» = some found → ∀ state, Result.Publishes ok self none (found state)) :
    ∀ bound argument, Result.Publishes ok self none (turn callbacks bound argument)
  | 0, _ => .error
  | bound + 1, argument => by
    unfold turn
    split
    all_goals try exact .error
    · split
      · exact exit_publishes _ _ records
      · refine (takeTurn_publishes callbacks takes _).bind' fun returned => ?_
        split
        · exact .iterate rfl (iterates _) fun _ _ => turn_publishes callbacks records iterates takes _ _
        · exact exit_publishes _ _ records
        · exact .error
    · refine .request (fun _ states => by cases states) (fun _ _ sent => by cases sent)
        (fun _ _ same => by cases same) fun _ _ => ?_
      split
      · exact exit_publishes _ _ records
      · refine (takeTurn_publishes callbacks takes _).bind' fun returned => ?_
        split
        · exact .iterate rfl (iterates _) fun _ _ => turn_publishes callbacks records iterates takes _ _
        · exact exit_publishes _ _ records
        · exact .error

private theorem loop_publishes (callbacks : Callbacks) (records : ∀ state, ok self state)
    (iterates : ∀ state, ok.iterates self state)
    (takes : ∀ found, callbacks.«turn/1» = some found → ∀ state, Result.Publishes ok self none (found state))
    (turns : Nat) (state : Term) : Result.Publishes ok self none (loop callbacks state turns) :=
  .iterate rfl (iterates _) fun _ _ => turn_publishes callbacks records iterates takes _ _

/-- A client publishes only what `ok` allows, when `ok` allows it to record
any state and carry any term between its turns (its turns left and its state),
and its callbacks publish only
what `ok` allows. -/
theorem _root_.Lynx.Concurrent.Invariably.Client.publishes (callbacks : Callbacks) (servers argument : Term) (turns : Nat)
    (records : ∀ state, ok self state) (iterates : ∀ state, ok.iterates self state)
    (init : ∀ found, callbacks.«init/2» = some found → Result.Publishes ok self none (found servers argument))
    (takes : ∀ found, callbacks.«turn/1» = some found → ∀ state, Result.Publishes ok self none (found state))
    (unlimited : Bool := false) :
    Result.Publishes ok self none (run callbacks servers argument turns unlimited) := by
  unfold run
  have initialized : Result.Publishes ok self none (Client.init callbacks servers argument) := by
    unfold Client.init
    split
    · exact init _ ‹_›
    · exact .error
  refine initialized.bind' fun state => ?_
  split
  · exact .iterate rfl (iterates _) fun _ _ => turn_publishes callbacks records iterates takes _ _
  · exact loop_publishes callbacks records iterates takes turns state

end Lynx.Servers.Client

namespace Lynx.Servers

open Lynx Lynx.Concurrent Erlang.erlang Lynx.Concurrent.Kernel

variable {ok : Allowed} {self : PID}

private theorem startServers_publishes (dispatcher : Dispatcher) :
    ∀ (servers : List Server) (offset : Nat),
    (∀ index server, servers[index]? = some server → ∀ tag parent ancestors,
      Result.Publishes ok (self ++ [offset + index + 1]) none
        (GenServer.server dispatcher server.module server.callbacks server.argument self tag parent ancestors)) →
    ∀ {next : List (Term × Term) → Result},
    (∀ value, Result.Publishes ok self (some (offset + servers.length)) (next value)) →
    Result.Publishes ok self (some offset) (startServers dispatcher servers >>= next)
  | [], offset, _, _, rest => by have := rest []; simp only [List.length_nil, Nat.add_zero] at this; exact this
  | server :: servers, offset, spawned, next, rest => by
    unfold startServers
    simp only [bind_assoc]
    refine GenServer.start_publishes _ _ _ _ (fun tag parent ancestors => by
      simpa using spawned 0 server rfl tag parent ancestors) fun returned => ?_
    split
    · simp only [bind_assoc]
      refine startServers_publishes dispatcher servers (offset + 1) (fun index server found tag parent ancestors => ?_)
        fun value => ?_
      · have := spawned (index + 1) server (by simpa using found) tag parent ancestors
        rwa [show offset + (index + 1) + 1 = offset + 1 + index + 1 by omega] at this
      · have := rest ((server.name, ‹Term›) :: value)
        rw [List.length_cons, show offset + (servers.length + 1) = offset + 1 + servers.length by omega] at this
        exact this
    · exact .error

/-- Spawning clients, whose code publishes only what `ok` allows. -/
private theorem spawnRole_publishes (role : Role) (servers : Term) (turns : Nat)
    (unlimited : Bool)
    {base : Nat} (clients : ∀ index, base < index → Result.Publishes ok (self ++ [index]) none
      (Client.run role.callbacks servers role.argument turns unlimited)) :
    ∀ (count offset : Nat) {next : List PID → Result}, base ≤ offset →
    (∀ value, Result.Publishes ok self (some (offset + count)) (next value)) →
    Result.Publishes ok self (some offset) (spawnRole role servers turns unlimited count >>= next)
  | 0, offset, _, _, rest => by have := rest []; simp only [Nat.add_zero] at this; exact this
  | count + 1, offset, next, above, rest => by
    unfold spawnRole
    refine .schedule (fun index found => clients index (by have := found _ rfl; omega)) fun pid => ?_
    show Result.Publishes ok self (some (offset + 1))
      ((spawnRole role servers turns unlimited count >>= fun pids => .ok (pid :: pids)) >>= next)
    simp only [bind_assoc]
    refine spawnRole_publishes role servers turns unlimited clients count (offset + 1) (by omega) fun value => ?_
    rw [show offset + 1 + count = offset + (count + 1) by omega]
    exact rest _

private theorem spawnRoles_publishes (servers : Term) (turns instances : Nat)
    (unlimited : Bool)
    {base : Nat} {spawned : List Role} (clients : ∀ (role : Role), role ∈ spawned → ∀ index, base < index →
      Result.Publishes ok (self ++ [index]) none
        (Client.run role.callbacks servers role.argument turns unlimited)) :
    ∀ (roles : List Role) (offset : Nat) {next : List (Term × List PID) → Result}, (∀ role ∈ roles, role ∈ spawned) →
    base ≤ offset →
    (∀ value, Result.Publishes ok self (some (offset + roles.length * instances)) (next value)) →
    Result.Publishes ok self (some offset) (spawnRoles servers turns instances unlimited roles >>= next)
  | [], offset, _, _, _, rest => by have := rest []; simp only [List.length_nil, Nat.zero_mul, Nat.add_zero] at this; exact this
  | role :: roles, offset, next, inside, above, rest => by
    unfold spawnRoles
    simp only [bind_assoc]
    refine spawnRole_publishes role servers turns unlimited (clients role (inside _ (.head _))) instances offset
      above fun pids => ?_
    refine spawnRoles_publishes servers turns instances unlimited clients roles (offset + instances)
      (fun role mem => inside _ (.tail _ mem)) (by omega) fun spawned => ?_
    have := rest ((role.name, pids) :: spawned)
    rw [List.length_cons, show offset + (roles.length + 1) * instances =
      offset + instances + roles.length * instances by rw [Nat.succ_mul]; omega] at this
    exact this

/-- What the servers of a law may record and publish: each server, the root's
child in the order of the law's servers, only states its invariant holds of.
Other processes, as the clients and what the servers spawn, may record anything. -/
@[expose] def _root_.Lynx.Concurrent.Invariably.serversOk (invariants : List (Term → Prop)) (pid : PID) (state : Term) : Prop :=
  ∀ index invariant, invariants[index]? = some invariant → pid = [index + 1] → invariant state

/-- What the servers of a law may carry between the turns of their loops: each
server, the root's child in the order of the law's servers, only states its
invariant holds of, with an action that handles only a message it `receives`.
Other processes may carry anything. -/
@[expose] def _root_.Lynx.Concurrent.Invariably.serversCarry (invariants : List (Term → Prop)) (receives : PID → Term → Prop := fun _ _ => True)
    (pid : PID) (argument : Term) : Prop :=
  ∀ index invariant, invariants[index]? = some invariant → pid = [index + 1] →
    Invariably.Server.Carries (receives pid) invariant argument

/-- What a law allows its processes, given each server's invariant and the
messages it receives, by predicates in the order of the law's servers. Each
server, the root's child, records only states its invariant holds of
(`Invariably.serversOk`), and receives only messages its predicate holds of, besides
what any process may receive:
* the `EXIT` and `DOWN` messages the runtime sends any process;
* the replies `{Tag, Reply}` a server sends the callers `{To, Tag}` that its
  predicate lets it be asked by, in a call or a request to terminate, as
  `Invariably.Server.Keeps.replies` needs (`Invariably.serversAllowed_replies`). Any process may
  receive them, whoever `To` is, as a reply only names its receiver.
Other processes may record and receive anything.

A reply tagged `'$gen_cast'` is a cast to its receiver. So a predicate that
lets its server be asked by callers with any tag lets every process receive
any `{Tag, Reply}`, and no server's invariant may then depend on what it is
cast. When every server's predicate only allows callers with the tags calls
make (`GenServer.CallTag`), as clients' calls meet (`Invariably.call_publishes`),
in calls and requests to terminate, no reply looks like a cast. -/
@[expose] def _root_.Lynx.Concurrent.Invariably.serversAllowed (invariants receives : List (Term → Prop)) : Allowed :=
  let message := fun (pid : PID) (message : Term) =>
    ((∃ source reason, message = .tuple #[.atom "EXIT", .pid source, reason]) ∨
      (∃ reference source reason,
        message = .tuple #[.atom "DOWN", .reference reference, .atom "process", .pid source, reason])) ∨
    (∃ (index : Nat) (receive : Term → Prop) (to tag reply : Term), receives[index]? = some receive ∧
      message = .tuple #[tag, reply] ∧
      ((∃ request, receive (.tuple #[.atom "$gen_call", .tuple #[to, tag], request])) ∨
        ∃ reason, receive (.tuple #[.atom "system", .tuple #[to, tag], .tuple #[.atom "terminate", reason]]))) ∨
    ∀ index receive, receives[index]? = some receive → pid = [index + 1] → receive message
  { records := Invariably.serversOk invariants
    receives := message
    exits _ source reason := .inl (.inl ⟨source, reason, rfl⟩)
    downs _ reference source reason := .inl (.inr ⟨reference, source, reason, rfl⟩)
    iterates := Invariably.serversCarry invariants message }

/-- A message every server's predicate holds of, when it is the receiver, is
one `Invariably.serversAllowed` allows. -/
theorem _root_.Lynx.Concurrent.Invariably.serversAllowed_receives {invariants receives : List (Term → Prop)} {target : PID} {message : Term}
    (each : ∀ index receive, receives[index]? = some receive → target = [index + 1] → receive message) :
    (Invariably.serversAllowed invariants receives).receives target message :=
  .inr (.inr each)

/-- A call a server is allowed to receive is one its predicate holds of. -/
theorem _root_.Lynx.Concurrent.Invariably.serversAllowed_call {invariants receives : List (Term → Prop)} {index : Nat} {receive : Term → Prop}
    (found : receives[index]? = some receive) {caller request : Term}
    (received : (Invariably.serversAllowed invariants receives).receives [index + 1]
      (.tuple #[.atom "$gen_call", caller, request])) :
    receive (.tuple #[.atom "$gen_call", caller, request]) := by
  rcases received with (⟨_, _, same⟩ | ⟨_, _, _, same⟩) | ⟨_, _, _, _, _, _, same, _⟩ | each
  · simp at same
  · simp at same
  · simp at same
  · exact each index receive found rfl

/-- `Invariably.serversAllowed` lets any process receive the replies a server sends the
callers it was asked by (`Invariably.Server.Keeps.replies`). -/
theorem _root_.Lynx.Concurrent.Invariably.serversAllowed_replies {invariants receives : List (Term → Prop)} {index : Nat} {receive : Term → Prop}
    (found : receives[index]? = some receive) :
    ∀ to tag reply target, GenServer.Asked (Invariably.serversAllowed invariants receives) [index + 1] (.tuple #[to, tag]) →
      (Invariably.serversAllowed invariants receives).receives target (.tuple #[tag, reply]) := by
  intro to tag reply target asked
  refine .inr (.inl ⟨index, receive, to, tag, reply, found, rfl, ?_⟩)
  rcases asked with ⟨request, received⟩ | ⟨reason, received⟩
  · exact .inl ⟨request, Invariably.serversAllowed_call found received⟩
  · refine .inr ⟨reason, ?_⟩
    rcases received with (⟨_, _, same⟩ | ⟨_, _, _, same⟩) | ⟨_, _, _, _, _, _, same, _⟩ | each
    · simp at same
    · simp at same
    · simp at same
    · exact each index receive found rfl

/-- A server of a law that carries what `Invariably.serversCarry` allows carries exactly
what its invariant, the one at its index, allows. -/
theorem _root_.Lynx.Concurrent.Invariably.serversCarry_carries {invariants : List (Term → Prop)} {index : Nat} {invariant : Term → Prop}
    (found : invariants[index]? = some invariant)
    (iterates : ok.iterates = Invariably.serversCarry invariants ok.receives := by rfl) (argument : Term) :
    ok.iterates [index + 1] argument ↔ Invariably.Server.Carries (ok.receives [index + 1]) invariant argument := by
  rw [iterates]
  constructor
  · intro carried
    exact carried index invariant found rfl
  · intro carried index' invariant' found' same
    simp only [List.cons.injEq, and_true, Nat.add_right_cancel_iff] at same
    subst same
    rw [found] at found'
    cases found'
    exact carried

/-- Processes other than a law's servers may carry anything. -/
theorem _root_.Lynx.Concurrent.Invariably.serversCarry_other {invariants : List (Term → Prop)} {receives : PID → Term → Prop} {index : Nat}
    (above : invariants.length < index) (suffix : PID) (argument : Term) :
    Invariably.serversCarry invariants receives (index :: suffix) argument := by
  intro index' invariant found same
  have bound : index' < invariants.length := (List.getElem?_eq_some_iff.mp found).1
  simp only [List.cons.injEq] at same
  omega

/-- A server whose invariant is the one at its index holds of what it records. -/
theorem _root_.Lynx.Concurrent.Invariably.serversOk_self {invariants : List (Term → Prop)} {index : Nat} {invariant : Term → Prop}
    (found : invariants[index]? = some invariant) {state : Term} (holds : invariant state) :
    Invariably.serversOk invariants [index + 1] state := by
  intro index' invariant' found' same
  simp only [List.cons.injEq, and_true, Nat.add_right_cancel_iff] at same
  subst same
  rw [found] at found'
  cases found'
  exact holds

/-- The callbacks of every server of a law keep an invariant, which `init/1`
establishes, under what `ok` allows of the server's PID, the root's child in
the order of the law's servers. -/
@[expose] def _root_.Lynx.Concurrent.Invariably.ServersKeep (ok : Allowed) (servers : List Server) : Prop :=
  ∀ index server, servers[index]? = some server → ∃ invariant,
    Invariably.Server.Keeps ok [index + 1] server.callbacks invariant ∧
    (∀ argument, ok.iterates [index + 1] argument ↔ Invariably.Server.Carries (ok.receives [index + 1]) invariant argument) ∧
    Result.Yields ok [index + 1] (Invariably.Server.InitReturn invariant (ok.receives [index + 1]))
      (Invariably.Server.InitReturn invariant (ok.receives [index + 1]))
      (GenServer.callback server.callbacks.«init/1» (· server.argument))

/-- The code of every client of a law, the root's children after its
servers, publishes only what `ok` allows, whatever the servers' pids. -/
@[expose] def _root_.Lynx.Concurrent.Invariably.ClientsPublish (ok : Allowed) (servers : Nat) (roles : List Role) (turns : Nat) : Prop :=
  ∀ role ∈ roles, ∀ index, servers < index → ∀ started,
    Result.Publishes ok [index] none (Client.run role.callbacks started role.argument turns)

/-- The callbacks of a law's only server keep an invariant, which `init/1`
establishes. -/
theorem _root_.Lynx.Concurrent.Invariably.ServersKeep.single {server : Server} {invariant : Term → Prop}
    (keeps : Invariably.Server.Keeps ok [1] server.callbacks invariant)
    (carries : ∀ argument, ok.iterates [1] argument ↔ Invariably.Server.Carries (ok.receives [1]) invariant argument)
    (init : Result.Yields ok [1] (Invariably.Server.InitReturn invariant (ok.receives [1]))
      (Invariably.Server.InitReturn invariant (ok.receives [1])) (GenServer.callback server.callbacks.«init/1» (· server.argument))) :
    Invariably.ServersKeep ok [server] := fun index _ found => by
  match index with
  | 0 =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at found
    subst found
    exact ⟨invariant, keeps, carries, init⟩
  | _ + 1 => simp at found

/-- Invariants, server by server, each implying the other list's. -/
@[expose] def _root_.Lynx.Concurrent.Invariably.Stronger : List (Term → Prop) → List (Term → Prop) → Prop
  | [], [] => True
  | stronger :: strong, invariant :: invariants =>
    (∀ state, stronger state → invariant state) ∧ Stronger strong invariants
  | _, _ => False

theorem _root_.Lynx.Concurrent.Invariably.Stronger.found : ∀ {strong invariants : List (Term → Prop)}, Invariably.Stronger strong invariants →
    ∀ {index : Nat} {invariant : Term → Prop}, invariants[index]? = some invariant →
      ∃ stronger, strong[index]? = some stronger ∧ ∀ state, stronger state → invariant state
  | [], [], _, _, _, found => by simp at found
  | _ :: _, _ :: _, implies, 0, _, found => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at found ⊢
    subst found
    exact ⟨_, rfl, implies.1⟩
  | _ :: _, _ :: _, implies, _ + 1, _, found => by
    simpa using Lynx.Concurrent.Invariably.Stronger.found implies.2 (by simpa using found)
  | [], _ :: _, implies, _, _, _ => absurd implies id
  | _ :: _, [], implies, _, _, _ => absurd implies id

/-- What `Invariably.serversOk` allows of stronger invariants, server by server
(`Invariably.Stronger`), it allows of the invariants they imply. -/
theorem _root_.Lynx.Concurrent.Invariably.serversOk_mono {strong invariants : List (Term → Prop)} (implies : Invariably.Stronger strong invariants)
    {pid : PID} {state : Term} (holds : Invariably.serversOk strong pid state) : Invariably.serversOk invariants pid state := by
  intro index invariant found same
  obtain ⟨stronger, found', implied⟩ := implies.found found
  exact implied state (holds index stronger found' same)

/-- The clients of a law publish only what `ok` allows, when `ok` allows
servers to record only what their invariants hold of, and lets any other
process record anything (`Invariably.serversOk`), and every role's `init/2` and
`turn/1` publish only what `ok` allows, whatever process runs them. -/
theorem _root_.Lynx.Concurrent.Invariably.ClientsPublish.of_code {invariants : List (Term → Prop)} {servers : Nat} {roles : List Role}
    {turns : Nat}
    (code : ∀ role ∈ roles, ∀ self,
      (∀ found, role.callbacks.«init/2» = some found → ∀ started,
        Result.Publishes ok self none (found started role.argument)) ∧
      (∀ found, role.callbacks.«turn/1» = some found → ∀ state, Result.Publishes ok self none (found state)))
    (records : ok.records = Invariably.serversOk invariants := by rfl)
    (iterates : ∀ pid argument, Invariably.serversCarry invariants ok.receives pid argument → ok.iterates pid argument := by
      first | exact fun _ _ _ => trivial | exact fun _ _ carried => carried)
    (length : invariants.length ≤ servers := by simp) :
    Invariably.ClientsPublish ok servers roles turns := by
  intro role inside index above started
  refine Invariably.Client.publishes _ _ _ _ (fun state => ?_)
    (fun state => iterates _ _ (Invariably.serversCarry_other (by omega) [] state))
    (fun found same => (code role inside [index]).1 found same started) (code role inside [index]).2
  show ok.records [index] state
  rw [records]
  intro index' invariant found same
  have bound : index' < invariants.length := (List.getElem?_eq_some_iff.mp found).1
  simp only [List.cons.injEq, and_true] at same
  omega

/-- The clients of a law publish only what `.ofRecords (Invariably.serversOk invariants)`
allows, whatever their code: it lets servers record only what their
invariants hold of, any other process record anything, and any process
receive anything. -/
theorem _root_.Lynx.Concurrent.Invariably.ClientsPublish.any {invariants : List (Term → Prop)} {servers : Nat} {roles : List Role} {turns : Nat}
    (length : invariants.length ≤ servers := by simp) :
    Invariably.ClientsPublish (.ofRecords (Invariably.serversOk invariants) (Invariably.serversCarry invariants)) servers roles turns := by
  intro _ _ index above _
  refine Result.Publishes.of_any (fun suffix state index' invariant found same => ?_) (fun _ _ => trivial)
    (fun suffix argument => Invariably.serversCarry_other (invariants := invariants) (receives := fun _ _ => True) (index := index) (by omega) suffix argument) _
  have bound : index' < invariants.length := (List.getElem?_eq_some_iff.mp found).1
  simp only [List.nil_append, List.cons_append, List.cons.injEq] at same
  omega

private theorem root_publishes (dispatcher : Dispatcher) (servers : List Server) (roles : List Role)
    (turns instances : Nat) (publishes : Bool) (ok : Allowed)
    (keeps : Invariably.ServersKeep ok servers) (acks : GenServer.Acks ok []) (clients : Invariably.ClientsPublish ok servers.length roles turns) :
    Result.Publishes ok [] (some 0) (root dispatcher servers roles turns instances publishes) := by
  unfold root
  refine startServers_publishes dispatcher _ 0 (fun index server found tag parent ancestors => ?_) fun started => ?_
  · simp only [Concurrent.Kernel.map_eq, List.getElem?_map, Option.map_eq_some_iff] at found
    obtain ⟨original, found, rfl⟩ := found
    obtain ⟨invariant, kept, carries, init⟩ := keeps index original found
    simp only [List.nil_append, Nat.zero_add]
    refine Invariably.Server.publishes (invariant := invariant) ?_ carries dispatcher _ _ ?_ _ acks _ _ _
    · exact Invariably.Server.Keeps.law kept _
    · exact init
  · simp only [Concurrent.Kernel.map_eq, List.length_map, Nat.zero_add]
    refine spawnRoles_publishes (base := servers.length) (spawned := roles) _ _ _ _
      (fun role mem index above => clients role mem index above _) roles _ (fun _ mem => mem)
      (Nat.le_refl _) fun spawned => ?_
    split
    · exact .error
    · exact .receive fun _ _ => .ok

private theorem spawnRoles_starts (servers : Term) (turns instances : Nat)
    (unlimited : Bool) :
    ∀ roles {next : List (Term × List PID) → Result},
    (∀ value, (∀ continuation, next value ≠ .get continuation) ∧
      ∀ env continuation, next value ≠ .set env continuation) →
    StartsAs [] (spawnRoles servers turns instances unlimited roles >>= next)
  | [], _, direct => .run (direct []).1 (direct []).2
  | role :: roles, next, direct => by
    unfold spawnRoles
    simp only [bind_assoc]
    cases instances with
    | zero =>
      exact spawnRoles_starts servers turns 0 unlimited roles
        (next := fun spawned => .ok ((role.name, []) :: spawned) >>= next) fun value => direct _
    | succ count => exact .run (fun _ found => by cases found) (fun _ _ found => by cases found)

private theorem root_starts (dispatcher : Dispatcher) (servers : List Server) (roles : List Role)
    (turns instances : Nat) (publishes : Bool) :
    StartsAs [] (root dispatcher servers roles turns instances publishes) := by
  unfold root
  cases servers with
  | nil =>
    refine spawnRoles_starts _ _ _ _ roles fun value => ?_
    constructor
    · intro continuation found; dsimp only at found; split at found <;> cases found
    · intro env continuation found; dsimp only at found; split at found <;> cases found
  | cons server servers =>
    simp only [Concurrent.Kernel.map_eq, List.map_cons]
    unfold startServers GenServer.start
    refine .get fun env pid => .set (by simpa using pid) (.run (fun _ found => by cases found)
      (fun _ _ found => by cases found))

/-- In every run of a law's root, every process records and publishes only what
`ok` allows, and receives only messages it allows, when the callbacks of its
servers keep invariants that `ok` allows of them (`Invariably.ServersKeep`), `ok` allows
the root to receive the servers' answers as they start (`GenServer.Acks`),
and its clients' code publishes only what `ok` allows (`Invariably.ClientsPublish`). -/
theorem _root_.Lynx.Concurrent.Invariably.root_records (dispatcher : Dispatcher) (servers : List Server) (roles : List Role)
    (turns instances : Nat) (publishes : Bool) (ok : Allowed)
    (keeps : Invariably.ServersKeep ok servers) (acks : GenServer.Acks ok []) (clients : Invariably.ClientsPublish ok servers.length roles turns)
    {elapsed : PID → Nat → Nat} {events : List Event} {state : State} {tasks : List (PID × Concurrent.Kernel.Task Term)}
    {finished : Option (Except Exception Term)} {exhausted : Bool}
    (run : Run (.start {} (root dispatcher servers roles turns instances publishes) elapsed) events
      (.running state tasks finished exhausted)) :
    state.Publishes ok :=
  Run.publishes (root_publishes dispatcher servers roles turns instances publishes ok keeps acks clients)
    (root_starts dispatcher servers roles turns instances publishes) (fun _ found => by cases found) run

/-- A count a law's root takes from a term, as the turns and instances of a law
over any number of them: the integer, or `0`. -/
@[expose] def count : Term → Nat
  | .integer count => count.toNat
  | _ => 0

/-- Every run of a computation from a fresh runtime keeps every state the
servers record or publish within their invariants (`Invariably.serversOk`), as a law
over any number of clients and turns states it. -/
@[expose] def invariably (invariants : List (Term → Prop)) (computation : Result) : Prop :=
  ∀ elapsed events state tasks finished exhausted,
    Run (.start {} computation elapsed) events (.running state tasks finished exhausted) →
      state.Publishes (.ofRecords (Invariably.serversOk invariants))

/-- A law's root, whose servers record their states, keeps them within their
invariants for any number of clients and turns, when what `ok` allows of the
servers implies their invariants, and the servers, their answers to the root
and the clients' code keep to what `ok` allows (`Invariably.root_records`). -/
theorem _root_.Lynx.Concurrent.Invariably.of_allowed (dispatcher : Dispatcher) (servers : List Server) (roles : List Role)
    (turns instances : Nat) (invariants : List (Term → Prop)) (ok : Allowed)
    (implies : ∀ pid state, ok pid state → Invariably.serversOk invariants pid state)
    (keeps : Invariably.ServersKeep ok servers) (acks : GenServer.Acks ok []) (clients : Invariably.ClientsPublish ok servers.length roles turns) :
    invariably invariants (root dispatcher servers roles turns instances true) :=
  fun _ _ _ _ _ _ run => (Invariably.root_records dispatcher servers roles turns instances true ok keeps acks clients
    run).weaken implies fun _ _ _ => trivial

/-- A law's root, whose servers record their states, keeps them within their
invariants for any number of clients, whatever their code, and turns, when
each server's callbacks keep a stronger invariant that `init/1` establishes. -/
theorem _root_.Lynx.Concurrent.Invariably.root (dispatcher : Dispatcher) (servers : List Server) (roles : List Role)
    (turns instances : Nat) (invariants strong : List (Term → Prop))
    (length : strong.length = servers.length)
    (implies : ∀ (index : Nat) (invariant : Term → Prop), invariants[index]? = some invariant →
      ∃ stronger : Term → Prop, strong[index]? = some stronger ∧ ∀ state, stronger state → invariant state)
    (keeps : ∀ index server invariant, servers[index]? = some server → strong[index]? = some invariant →
      Invariably.Server.Keeps (.ofRecords (Invariably.serversOk strong) (Invariably.serversCarry strong)) [index + 1] server.callbacks invariant ∧
      Result.Yields (.ofRecords (Invariably.serversOk strong) (Invariably.serversCarry strong)) [index + 1] (Invariably.Server.InitReturn invariant (fun _ => True))
        (Invariably.Server.InitReturn invariant (fun _ => True))
        (GenServer.callback server.callbacks.«init/1» (· server.argument))) :
    invariably invariants (root dispatcher servers roles turns instances true) := by
  refine Invariably.of_allowed dispatcher servers roles turns instances invariants
    (.ofRecords (Invariably.serversOk strong) (Invariably.serversCarry strong))
    (fun pid state holds index invariant found same => ?_) (fun index server found => ?_)
    (fun _ _ => ⟨trivial, trivial⟩) (fun role _ index above _ => ?_)
  · obtain ⟨stronger, found', implied⟩ := implies index invariant found
    exact implied state (holds index stronger found' same)
  · have bound : index < strong.length := by rw [length]; exact (List.getElem?_eq_some_iff.mp found).1
    obtain ⟨kept, init⟩ := keeps index server _ found (List.getElem?_eq_getElem bound)
    exact ⟨_, kept, Invariably.serversCarry_carries (List.getElem?_eq_getElem bound), init⟩
  · exact Invariably.ClientsPublish.any (by rw [length]; exact Nat.le_refl _) _ ‹_› index above _

/-- A law's root, whose servers record their states, keeps them within their
invariants for any number of clients and turns, when each server receives only
messages a predicate holds of, in the order of the law's servers, besides the
runtime's and the replies of servers (`Invariably.serversAllowed`), and: each server's
callbacks keep a stronger invariant, which `init/1` establishes, given the
messages it handles are allowed, and the clients' `init/2` and `turn/1`
send only allowed messages, whatever process runs them. Its invariant may then
depend on what the clients send, as a lock's holder being a caller. `receives`
has a predicate per server: one past them would restrict a client's messages. -/
theorem _root_.Lynx.Concurrent.Invariably.of_receives (dispatcher : Dispatcher) (servers : List Server) (roles : List Role)
    (turns instances : Nat) (invariants strong receives : List (Term → Prop))
    (length : strong.length = servers.length) (implies : Invariably.Stronger strong invariants)
    (keeps : ∀ index server invariant, servers[index]? = some server → strong[index]? = some invariant →
      Invariably.Server.Keeps (Invariably.serversAllowed strong receives) [index + 1] server.callbacks invariant ∧
      Result.Yields (Invariably.serversAllowed strong receives) [index + 1]
        (Invariably.Server.InitReturn invariant ((Invariably.serversAllowed strong receives).receives [index + 1]))
        (Invariably.Server.InitReturn invariant ((Invariably.serversAllowed strong receives).receives [index + 1]))
        (GenServer.callback server.callbacks.«init/1» (· server.argument)))
    (clients : ∀ role ∈ roles, ∀ self,
      (∀ found, role.callbacks.«init/2» = some found → ∀ started,
        Result.Publishes (Invariably.serversAllowed strong receives) self none (found started role.argument)) ∧
      (∀ found, role.callbacks.«turn/1» = some found → ∀ state,
        Result.Publishes (Invariably.serversAllowed strong receives) self none (found state))) :
    invariably invariants (root dispatcher servers roles turns instances true) := by
  refine Invariably.of_allowed dispatcher servers roles turns instances invariants
    (Invariably.serversAllowed strong receives) (fun _ _ holds => Invariably.serversOk_mono implies holds)
    (fun index server found => ?_) (fun _ _ => ⟨?_, ?_⟩)
    (Invariably.ClientsPublish.of_code clients rfl (fun _ _ carried => carried) (Nat.le_of_eq length))
  · have bound : index < strong.length := by rw [length]; exact (List.getElem?_eq_some_iff.mp found).1
    obtain ⟨kept, init⟩ := keeps index server _ found (List.getElem?_eq_getElem bound)
    exact ⟨_, kept, Invariably.serversCarry_carries (List.getElem?_eq_getElem bound), init⟩
  all_goals exact Invariably.serversAllowed_receives fun _ _ _ same => by simp at same


/-- A message a law's only server's predicate holds of is one `Invariably.serversAllowed`
allows any process. -/
theorem _root_.Lynx.Concurrent.Invariably.serversAllowed_single {invariants : List (Term → Prop)} {receive : Term → Prop} {target : PID}
    {message : Term} (holds : receive message) : (Invariably.serversAllowed invariants [receive]).receives target message :=
  Invariably.serversAllowed_receives fun index _ found _ => by
    match index, found with
    | 0, found =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      exact holds

/-- `Invariably.of_receives` for a law's only server, with its stronger
invariant `strong` and the messages it receives, `receive`. -/
theorem _root_.Lynx.Concurrent.Invariably.of_receives_single (dispatcher : Dispatcher) (server : Server) (roles : List Role)
    (turns instances : Nat) (invariant strong receive : Term → Prop)
    (implies : ∀ state, strong state → invariant state)
    (keeps : Invariably.Server.Keeps (Invariably.serversAllowed [strong] [receive]) [1] server.callbacks strong)
    (init : Result.Yields (Invariably.serversAllowed [strong] [receive]) [1]
      (Invariably.Server.InitReturn strong ((Invariably.serversAllowed [strong] [receive]).receives [1]))
      (Invariably.Server.InitReturn strong ((Invariably.serversAllowed [strong] [receive]).receives [1]))
      (GenServer.callback server.callbacks.«init/1» (· server.argument)))
    (clients : ∀ role ∈ roles, ∀ self,
      (∀ found, role.callbacks.«init/2» = some found → ∀ started,
        Result.Publishes (Invariably.serversAllowed [strong] [receive]) self none (found started role.argument)) ∧
      (∀ found, role.callbacks.«turn/1» = some found → ∀ state,
        Result.Publishes (Invariably.serversAllowed [strong] [receive]) self none (found state))) :
    invariably [invariant] (root dispatcher [server] roles turns instances true) :=
  Invariably.of_receives dispatcher [server] roles turns instances [invariant] [strong] [receive] rfl
    ⟨implies, trivial⟩ (fun index _ _ found found' => by
      match index, found, found' with
      | 0, found, found' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at found found'
        subst found found'
        exact ⟨keeps, init⟩) clients

end Lynx.Servers
