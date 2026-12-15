module

public import Lynx.Servers.Unbounded

public section

/-! Inductive proof interface for `gen_statem` servers (`handle_event_function`,
with or without `state_enter`) and mixed `GenServer` + `gen_statem` systems
over any number of clients, turns, and call depth (`Lynx.Servers.rootOf_records`). -/

/-! ### Generic state machines (`gen_statem`) -/

namespace Lynx.Servers.GenStatem

open Lynx Lynx.Concurrent Lynx.Concurrent.Kernel Lynx.Concurrent.Invariably Erlang.erlang

variable {ok : Allowed} {self : PID}

/-- Exact equality (`exactEq`) is reflexive. -/
theorem exactEq_self (a : Term) : exactEq a a = true := by
  simp [exactEq]

/-- Exact equality (`exactEq`) is symmetric. -/
theorem exactEq_symm {a b : Term} (same : exactEq a b = true) : exactEq b a = true := by
  rw [exactEq, Term.equalExact_iff] at same ⊢
  exact Term.compareExact_eq_symm same

/-- Exact equality (`exactEq`) is transitive. -/
theorem exactEq_trans {a b c : Term} (first : exactEq a b = true) (second : exactEq b c = true) :
    exactEq a c = true := by
  rw [exactEq, Term.equalExact_iff] at first second ⊢
  exact Term.compareExact_eq_trans first second

/-- An atom is exactly equal only to itself. -/
theorem exactEq_atom_iff (name : String) (other : Term) :
    exactEq (.atom name) other = true ↔ other = .atom name := by
  constructor
  · intro same
    have := exactEq_symm same
    rw [exactEq, Term.equalExact_iff, Term.compareExact_eq_atom] at this
    exact this
  · rintro rfl
    exact exactEq_self _

/-- A two-element tuple of atoms (such as `{timeout, Name}`) is exactly equal
only to itself. -/
theorem exactEq_tuple2_atom_iff (first second : String) (other : Term) :
    exactEq (.tuple #[.atom first, .atom second]) other = true ↔
      other = .tuple #[.atom first, .atom second] := by
  constructor
  · intro same
    rw [exactEq, Term.equalExact_iff] at same
    cases other with
    | tuple elements =>
      rw [Term.compareExact_tuple] at same
      rcases elements with ⟨elems⟩
      match elems with
      | [a, b] =>
        simp only [List.compareLex] at same
        cases h₁ : Term.compareExact (Term.fuel (.atom first) a) (.atom first) a with
        | lt => simp [h₁] at same
        | gt => simp [h₁] at same
        | eq =>
          simp only [h₁] at same
          cases h₂ : Term.compareExact (Term.fuel (.atom second) b) (.atom second) b with
          | lt => simp [h₂] at same
          | gt => simp [h₂] at same
          | eq =>
            have eq₁ : a = .atom first := (Term.compareExact_eq_atom a first).mp (Term.compareExact_eq_symm h₁)
            have eq₂ : b = .atom second := (Term.compareExact_eq_atom b second).mp (Term.compareExact_eq_symm h₂)
            subst eq₁ eq₂
            rfl
      | [] | [_] | _ :: _ :: _ :: _ =>
        simp [List.compareLex] at same
    | _ =>
      rw [Term.compareExact_step] at same
      simp [Term.Compare.compareStep] at same
  · rintro rfl
    exact exactEq_self _

/-- An external event decoded by `handleMessage` from a process message that
`receives` allows: calls from `{'$gen_call', From, Request}`, casts from
`{'$gen_cast', Request}`, and info events from any allowed message. -/
@[expose] def ExternalEvent (receives : Term → Prop) : Term → Term → Prop
  | .tuple ⟨[.atom "call", caller]⟩, request =>
    receives (.tuple #[.atom "$gen_call", caller, request])
  | .atom "cast", request =>
    receives (.tuple #[.atom "$gen_cast", request])
  | .atom "info", message =>
    receives message
  | _, _ => False

/-- An active timer whose payload is allowed for any timeout event type
exactly equal to its `kind`. -/
@[expose] def TimerOk (events : Term → Term → Prop) (timer : ActiveTimer) : Prop :=
  ∀ kind', exactEq timer.kind kind' = true → events kind' timer.message

/-- A parsed timeout action whose timer events satisfy `events` and whose
positive relative timers are allowed to send `{timeout, Ref, Kind}` to the
server itself (`receives`). -/
@[expose] def TimeoutActionOk (receives : Term → Prop) (events : Term → Term → Prop)
    (action : TimeoutAction) : Prop :=
  match action.spec with
  | .cancel => True
  | .update message =>
    ∀ kind', exactEq action.kind kind' = true → events kind' message
  | .relative duration message =>
    (∀ kind', exactEq action.kind kind' = true → events kind' message) ∧
    (0 < duration → duration ≤ 4294967295 →
      ∀ ref, receives (.tuple #[.atom "timeout", .reference ref, action.kind]))
  | .absolute duration message =>
    duration = 0 → ∀ kind', exactEq action.kind kind' = true → events kind' message

/-- A list of `{reply, From, Reply}` actions for `{stop_and_reply, ...}`: each
valid `{reply, {Pid, Tag}, Reply}` sends a reply `ok` allows any process to
receive; invalid actions or improper tails stop processing without sending
further replies. -/
inductive RepliesOk (ok : Allowed) : Term → Prop where
  | nil : RepliesOk ok .nil
  | reply {from' reply rest : Term}
      (allowed : ∀ pid tag, from' = .tuple #[.pid pid, tag] →
        ∀ target, ok.receives target (.tuple #[tag, reply]))
      (restOk : RepliesOk ok rest) :
      RepliesOk ok (.cons (.tuple #[.atom "reply", from', reply]) rest)
  | badReply {from' reply rest : Term}
      (invalid : isFrom from' = false) :
      RepliesOk ok (.cons (.tuple #[.atom "reply", from', reply]) rest)
  | bad {action rest : Term}
      (notReply : ∀ from' reply, action ≠ .tuple #[.atom "reply", from', reply]) :
      RepliesOk ok (.cons action rest)
  | improper {tail : Term}
      (notNil : tail ≠ .nil) (notCons : ∀ head rest, tail ≠ .cons head rest) :
      RepliesOk ok tail

/-- A list of `{reply, From, Reply}` actions for `gen_statem:reply/1`
(`replyActions`), where any `{To, Tag}` caller is sent `{Tag, Reply}` via
`gen:reply/2`. -/
inductive ReplyActionsOk (ok : Allowed) : Term → Prop where
  | nil : ReplyActionsOk ok .nil
  | reply {from' reply rest : Term}
      (allowed : ∀ to tag, from' = .tuple #[to, tag] →
        ∀ target, ok.receives target (.tuple #[tag, reply]))
      (restOk : ReplyActionsOk ok rest) :
      ReplyActionsOk ok (.cons (.tuple #[.atom "reply", from', reply]) rest)
  | bad {action rest : Term}
      (notReply : ∀ from' reply, action ≠ .tuple #[.atom "reply", from', reply]) :
      ReplyActionsOk ok (.cons action rest)
  | improper {tail : Term}
      (notNil : tail ≠ .nil) (notCons : ∀ head rest, tail ≠ .cons head rest) :
      ReplyActionsOk ok tail

/-- An inductive predicate over `gen_statem` action lists (`processActions`):
* `{reply, From, Reply}` sends an allowed reply when `isFrom From`,
* `{next_event, Type, Content}` stays within `events` (when `stateCall = true`
  and `isEventType Type`),
* timeout actions (event/state/generic relative, update, cancel) satisfy
  `TimeoutActionOk`,
* `postpone` / `{postpone, Bool}` and `hibernate` / `{hibernate, Bool}` respect
  state-enter action restrictions (`stateCall`),
* invalid actions and improper tails terminate or error without processing
  further actions. -/
inductive ActionsOk (ok : Allowed) (self : PID) (events : Term → Term → Prop)
    (stateCall : Bool) : Term → Prop where
  | nil : ActionsOk ok self events stateCall .nil
  | reply {from' reply rest : Term}
      (allowed : ∀ pid tag, from' = .tuple #[.pid pid, tag] →
        ∀ target, ok.receives target (.tuple #[tag, reply]))
      (restOk : ActionsOk ok self events stateCall rest) :
      ActionsOk ok self events stateCall (.cons (.tuple #[.atom "reply", from', reply]) rest)
  | badReply {from' reply rest : Term}
      (invalid : isFrom from' = false) :
      ActionsOk ok self events stateCall (.cons (.tuple #[.atom "reply", from', reply]) rest)
  | hibernate {rest : Term}
      (restOk : ActionsOk ok self events stateCall rest) :
      ActionsOk ok self events stateCall (.cons (.atom "hibernate") rest)
  | hibernateBool {flag : String} {rest : Term}
      (boolFlag : flag = "true" ∨ flag = "false")
      (restOk : ActionsOk ok self events stateCall rest) :
      ActionsOk ok self events stateCall (.cons (.tuple #[.atom "hibernate", .atom flag]) rest)
  | postponeFalse {rest : Term}
      (restOk : ActionsOk ok self events stateCall rest) :
      ActionsOk ok self events stateCall (.cons (.tuple #[.atom "postpone", .atom "false"]) rest)
  | postpone {rest : Term}
      (restOk : stateCall = true → ActionsOk ok self events stateCall rest) :
      ActionsOk ok self events stateCall (.cons (.atom "postpone") rest)
  | postponeTrue {rest : Term}
      (restOk : stateCall = true → ActionsOk ok self events stateCall rest) :
      ActionsOk ok self events stateCall (.cons (.tuple #[.atom "postpone", .atom "true"]) rest)
  | nextEvent {type content rest : Term}
      (allowed : stateCall = true → isEventType type = true → events type content)
      (restOk : stateCall = true → isEventType type = true → ActionsOk ok self events stateCall rest) :
      ActionsOk ok self events stateCall (.cons (.tuple #[.atom "next_event", type, content]) rest)
  | timeout {action rest : Term} {parsed : TimeoutAction}
      (found : parseTimeoutAction action = some parsed)
      (allowed : TimeoutActionOk (ok.receives self) events parsed)
      (restOk : ActionsOk ok self events stateCall rest) :
      ActionsOk ok self events stateCall (.cons action rest)
  | badAction {action rest : Term}
      (notReply : ∀ from' reply, action ≠ .tuple #[.atom "reply", from', reply])
      (notHibernate : action ≠ .atom "hibernate" ∧
        action ≠ .tuple #[.atom "hibernate", .atom "true"] ∧
        action ≠ .tuple #[.atom "hibernate", .atom "false"])
      (notPostpone : action ≠ .atom "postpone" ∧
        action ≠ .tuple #[.atom "postpone", .atom "true"] ∧
        action ≠ .tuple #[.atom "postpone", .atom "false"])
      (notNextEvent : ∀ type content, action ≠ .tuple #[.atom "next_event", type, content])
      (notTimeout : parseTimeoutAction action = none) :
      ActionsOk ok self events stateCall (.cons action rest)
  | improper {tail : Term}
      (notNil : tail ≠ .nil) (notCons : ∀ head rest, tail ≠ .cons head rest) :
      ActionsOk ok self events stateCall tail

/-- A return of `callback_mode/0`: enables `state_enter` only when `stateEnter`
is `true`. -/
@[expose] def CallbackModeReturn (stateEnter : Bool) (returned : Term) : Prop :=
  match parseCallbackMode returned with
  | .handleEventFunction enabled => enabled = true → stateEnter = true
  | _ => True

/-- A return of `init/1` that establishes `invariant` on `{State, Data}` and
whose actions (if any) satisfy `ActionsOk`. -/
@[expose] def InitReturn (ok : Allowed) (self : PID) (events : Term → Term → Prop)
    (invariant : Term → Prop) : Term → Prop
  | .tuple ⟨[.atom "ok", state, data]⟩ => invariant (.tuple #[state, data])
  | .tuple ⟨[.atom "ok", state, data, actions]⟩ =>
    invariant (.tuple #[state, data]) ∧ ActionsOk ok self events true (listify actions)
  | _ => True

/-- A return of `handle_event/4` (for non-enter events) that preserves
`invariant` on `{NextState, NewData}` and whose actions/replies satisfy
`ActionsOk` / `RepliesOk`. -/
@[expose] def EventReturn (ok : Allowed) (self : PID) (events : Term → Term → Prop)
    (invariant : Term → Prop) (state : Term) : Term → Prop
  | .tuple ⟨[.atom "next_state", nextState, newData]⟩ =>
    if exactEq nextState state then invariant (.tuple #[state, newData])
    else invariant (.tuple #[nextState, newData])
  | .tuple ⟨[.atom "next_state", nextState, newData, actions]⟩ =>
    (if exactEq nextState state then invariant (.tuple #[state, newData])
     else invariant (.tuple #[nextState, newData])) ∧
    ActionsOk ok self events true (listify actions)
  | .tuple ⟨[.atom "keep_state", newData]⟩ => invariant (.tuple #[state, newData])
  | .tuple ⟨[.atom "keep_state", newData, actions]⟩ =>
    invariant (.tuple #[state, newData]) ∧ ActionsOk ok self events true (listify actions)
  | .atom "keep_state_and_data" => True
  | .tuple ⟨[.atom "keep_state_and_data", actions]⟩ =>
    ActionsOk ok self events true (listify actions)
  | .tuple ⟨[.atom "repeat_state", newData]⟩ => invariant (.tuple #[state, newData])
  | .tuple ⟨[.atom "repeat_state", newData, actions]⟩ =>
    invariant (.tuple #[state, newData]) ∧ ActionsOk ok self events true (listify actions)
  | .atom "repeat_state_and_data" => True
  | .tuple ⟨[.atom "repeat_state_and_data", actions]⟩ =>
    ActionsOk ok self events true (listify actions)
  | .atom "stop" => True
  | .tuple ⟨[.atom "stop", _]⟩ => True
  | .tuple ⟨[.atom "stop", _, newData]⟩ => invariant (.tuple #[state, newData])
  | .tuple ⟨[.atom "stop_and_reply", _, replies]⟩ => RepliesOk ok (listify replies)
  | .tuple ⟨[.atom "stop_and_reply", _, replies, newData]⟩ =>
    invariant (.tuple #[state, newData]) ∧ RepliesOk ok (listify replies)
  | _ => True

/-- A return of `handle_event/4` for a `state_enter` call (`stateCall = false`):
a `next_state` return must keep the state (`exactEq nextState state = true`),
actions are checked under `stateCall = false`, and `invariant` is preserved on
`{State, NewData}`. -/
@[expose] def EnterReturn (ok : Allowed) (self : PID) (events : Term → Term → Prop)
    (invariant : Term → Prop) (state : Term) : Term → Prop
  | .tuple ⟨[.atom "next_state", nextState, newData]⟩ =>
    exactEq nextState state = true → invariant (.tuple #[state, newData])
  | .tuple ⟨[.atom "next_state", nextState, newData, actions]⟩ =>
    exactEq nextState state = true →
      invariant (.tuple #[state, newData]) ∧ ActionsOk ok self events false (listify actions)
  | .tuple ⟨[.atom "keep_state", newData]⟩ => invariant (.tuple #[state, newData])
  | .tuple ⟨[.atom "keep_state", newData, actions]⟩ =>
    invariant (.tuple #[state, newData]) ∧ ActionsOk ok self events false (listify actions)
  | .atom "keep_state_and_data" => True
  | .tuple ⟨[.atom "keep_state_and_data", actions]⟩ =>
    ActionsOk ok self events false (listify actions)
  | .tuple ⟨[.atom "repeat_state", newData]⟩ => invariant (.tuple #[state, newData])
  | .tuple ⟨[.atom "repeat_state", newData, actions]⟩ =>
    invariant (.tuple #[state, newData]) ∧ ActionsOk ok self events false (listify actions)
  | .atom "repeat_state_and_data" => True
  | .tuple ⟨[.atom "repeat_state_and_data", actions]⟩ =>
    ActionsOk ok self events false (listify actions)
  | .atom "stop" => True
  | .tuple ⟨[.atom "stop", _]⟩ => True
  | .tuple ⟨[.atom "stop", _, newData]⟩ => invariant (.tuple #[state, newData])
  | .tuple ⟨[.atom "stop_and_reply", _, replies]⟩ => RepliesOk ok (listify replies)
  | .tuple ⟨[.atom "stop_and_reply", _, replies, newData]⟩ =>
    invariant (.tuple #[state, newData]) ∧ RepliesOk ok (listify replies)
  | _ => True

/-- Loop phase invariant carried across `Request.iterate` turns:
* every queued, postponed, or pending `next_event` satisfies `events`,
* every active timer satisfies `TimerOk events`,
* in `.entering`, `stateEnter = true`, `{prevState, prevData}` satisfies
  `invariant`, `postpone = true → events current.type current.content`, and
  every pending timeout action satisfies `TimeoutActionOk`. -/
@[expose] def PhaseOk (receives : Term → Prop) (events : Term → Term → Prop)
    (invariant : Term → Prop) (stateEnter : Bool) : Phase → Prop
  | .ready queue postponed timers _ _ =>
    (∀ event ∈ queue, events event.type event.content) ∧
    (∀ event ∈ postponed, events event.type event.content) ∧
    (∀ timer ∈ timers, TimerOk events timer)
  | .entering prevState prevData current restEvents nextEventsR timeoutsR postpone postponed timers _ _ =>
    stateEnter = true ∧
    invariant (.tuple #[prevState, prevData]) ∧
    (postpone = true → events current.type current.content) ∧
    (∀ event ∈ restEvents, events event.type event.content) ∧
    (∀ event ∈ nextEventsR, events event.type event.content) ∧
    (∀ timeout ∈ timeoutsR, TimeoutActionOk receives events timeout) ∧
    (∀ event ∈ postponed, events event.type event.content) ∧
    (∀ timer ∈ timers, TimerOk events timer)

/-- What a `gen_statem` carries from one turn of its loop to the next
(`GenStatem.turn`): `{State, Data}` satisfying `invariant` paired with a
`Phase` satisfying `PhaseOk`. -/
@[expose] def Carries (receives : Term → Prop) (events : Term → Term → Prop)
    (invariant : Term → Prop) (stateEnter : Bool) (argument : Term) : Prop :=
  ∃ state data phase, argument = .tuple #[.tuple #[state, data], phase.toTerm] ∧
    invariant (.tuple #[state, data]) ∧ PhaseOk receives events invariant stateEnter phase

/-- Inductive proof obligations for a `gen_statem` server
(`handle_event_function`, with or without `state_enter`). -/
structure Keeps (ok : Allowed) (self : PID) (callbacks : Callbacks) (invariant : Term → Prop)
    (events : Term → Term → Prop := fun _ _ => True) (stateEnter : Bool := false) : Prop where
  allowed : ∀ state, invariant state → ok self state
  /-- The server replies `{Tag, Reply}` to callers `{To, Tag}` it was asked by
  (e.g. `system` terminate requests). -/
  replies : ∀ to tag reply target, GenServer.Asked ok self (.tuple #[to, tag]) →
    ok.receives target (.tuple #[tag, reply])
  /-- Every external message `ok` allows `self` to receive decodes to an event
  allowed by `events`. -/
  external : ∀ eventType content, ExternalEvent (ok.receives self) eventType content →
    events eventType content := by
    intro _ _ _; trivial
  /-- The law's invariant check of `{State, Data}`, if any, publishes only what
  `ok` allows. -/
  checks : ∀ check, callbacks.invariant = some check → ∀ state,
    Result.Publishes ok self none (check state .nil) := by
    intro _ found; cases found
  /-- `callback_mode/0` publishes only what `ok` allows and enables `state_enter`
  only when `stateEnter = true`. -/
  callbackMode : ∀ mode, callbacks.«callback_mode/0» = some mode →
    Result.Yields ok self (CallbackModeReturn stateEnter) (CallbackModeReturn stateEnter) mode := by
    intro _ found; cases found
  /-- `handle_event/4` for non-enter events keeps `invariant`, returns only
  allowed actions, and publishes only what `ok` allows. -/
  handleEvent : ∀ handleEvent, callbacks.«handle_event/4» = some handleEvent →
    ∀ eventType content state data, invariant (.tuple #[state, data]) →
    events eventType content →
    Result.Yields ok self
      (EventReturn ok self events invariant state)
      (EventReturn ok self events invariant state)
      (handleEvent eventType content state data) := by
    intro _ found; cases found
  /-- `handle_event/4` for `state_enter` calls (discharged automatically when
  `stateEnter = false`). -/
  stateEnter : stateEnter = true →
    ∀ handleEvent, callbacks.«handle_event/4» = some handleEvent →
    ∀ prevState prevData state data,
    invariant (.tuple #[prevState, prevData]) →
    invariant (.tuple #[state, data]) →
    Result.Yields ok self
      (EnterReturn ok self events invariant state)
      (EnterReturn ok self events invariant state)
      (handleEvent (.atom "enter") prevState state data) := by
    intro enabled; cases enabled
  /-- `terminate/3`, if defined, publishes only what `ok` allows. -/
  terminate : ∀ terminate, callbacks.«terminate/3» = some terminate →
    ∀ reason state data, Result.Publishes ok self none (terminate reason state data) := by
    intro _ found; cases found
  /-- The server keeps no history. -/
  noHistory : callbacks.histories = false := by rfl
  /-- The server states nothing its states settle into. -/
  unsettled : callbacks.settles = none := by rfl
  /-- The server states nothing its states return to. -/
  unrecurring : callbacks.recurs = [] := by rfl

/-- The callbacks a law starts a `gen_statem` with keep what its own callbacks
keep, whether or not it records its states. -/
theorem Keeps.law {callbacks : Callbacks} {invariant : Term → Prop} {events : Term → Term → Prop}
    {stateEnter : Bool} (keeps : Keeps ok self callbacks invariant events stateEnter)
    (publishes : Bool) (collector : Option GenServer.Collector := none) :
    Keeps ok self { callbacks with publishes, histories := false, collector } invariant events stateEnter :=
  match keeps with
  | ⟨allowed, replies, external, checks, callbackMode, handleEvent, stateEnter, terminate, _, unsettled, unrecurring⟩ =>
    ⟨allowed, replies, external, checks, callbackMode, handleEvent, stateEnter, terminate, rfl, unsettled, unrecurring⟩

/-! ### Phase round-trip and helper lemmas -/

private theorem senderOfTerm_toTerm (sender : Sender) : senderOfTerm (senderToTerm sender) = some sender := by
  cases sender <;> rfl

private theorem event_ofTerm_toTerm (event : Event) : Event.ofTerm event.toTerm = some event := by
  cases event with
  | mk type content sender =>
    simp [Event.toTerm, Event.ofTerm, senderOfTerm_toTerm]

private theorem activeTimer_ofTerm_toTerm (timer : ActiveTimer) : ActiveTimer.ofTerm timer.toTerm = some timer := by
  cases timer with
  | mk kind ref message isZero =>
    cases isZero <;> rfl

private theorem zeroEntry_ofTerm_toTerm (entry : ZeroEntry) : ZeroEntry.ofTerm entry.toTerm = some entry := by
  cases entry; rfl

private theorem timeoutAction_ofTerm_toTerm (action : TimeoutAction) : TimeoutAction.ofTerm action.toTerm = some action := by
  cases action with
  | mk kind spec =>
    cases spec <;> rfl

private theorem decodeList_encodeList {α : Type} {encode : α → Term} {decode : Term → Option α}
    (roundtrip : ∀ a, decode (encode a) = some a) :
    ∀ items : List α, decodeList decode (encodeList encode items) = some items
  | [] => rfl
  | head :: tail => by
    simp [encodeList, decodeList, roundtrip head, decodeList_encodeList roundtrip tail]

private theorem phase_ofTerm_toTerm (phase : Phase) : Phase.ofTerm phase.toTerm = some phase := by
  cases phase with
  | ready queue postponed timers t0q cancelled =>
    simp [Phase.toTerm, Phase.ofTerm, decodeList_encodeList event_ofTerm_toTerm,
      decodeList_encodeList activeTimer_ofTerm_toTerm,
      decodeList_encodeList zeroEntry_ofTerm_toTerm,
      decodeList_encodeList (fun _ => rfl : ∀ r, refOfTerm (.reference r) = some r)]
  | entering prevState prevData current restEvents nextEventsR timeoutsR postpone postponed timers t0q cancelled =>
    cases postpone <;>
      simp [Phase.toTerm, Phase.ofTerm, event_ofTerm_toTerm,
        decodeList_encodeList event_ofTerm_toTerm,
        decodeList_encodeList timeoutAction_ofTerm_toTerm,
        decodeList_encodeList activeTimer_ofTerm_toTerm,
        decodeList_encodeList zeroEntry_ofTerm_toTerm,
        decodeList_encodeList (fun _ => rfl : ∀ r, refOfTerm (.reference r) = some r)]

private theorem findTimer_mem {kind : Term} {timers : List ActiveTimer} {timer : ActiveTimer}
    (found : findTimer kind timers = some timer) :
    timer ∈ timers ∧ exactEq timer.kind kind = true := by
  induction timers with
  | nil => simp [findTimer] at found
  | cons head tail ih =>
    unfold findTimer at found
    split at found
    · rename_i same
      cases found
      exact ⟨.head _, same⟩
    · obtain ⟨mem, same⟩ := ih found
      exact ⟨.tail _ mem, same⟩

private theorem mem_removeTimer {kind : Term} {timers : List ActiveTimer} {timer : ActiveTimer}
    (mem : timer ∈ removeTimer kind timers) : timer ∈ timers := by
  induction timers with
  | nil => cases mem
  | cons head tail ih =>
    unfold removeTimer at mem
    split at mem
    · exact .tail _ (ih mem)
    · cases mem with
      | head => exact .head _
      | tail _ rest => exact .tail _ (ih rest)

private theorem updateTimerMessage_ok {events : Term → Term → Prop} {kind message : Term}
    (msgOk : ∀ kind', exactEq kind kind' = true → events kind' message) :
    ∀ {timers : List ActiveTimer}, (∀ timer ∈ timers, TimerOk events timer) →
      ∀ timer ∈ updateTimerMessage kind message timers, TimerOk events timer
  | [], _, _, mem => by cases mem
  | head :: tail, allOk, timer, mem => by
    unfold updateTimerMessage at mem
    split at mem
    · rename_i same
      cases mem with
      | head =>
        intro kind' eq'
        exact msgOk kind' (exactEq_trans (exactEq_symm same) eq')
      | tail _ rest =>
        exact allOk _ (.tail _ rest)
    · cases mem with
      | head => exact allOk _ (.head _)
      | tail _ rest =>
        exact updateTimerMessage_ok msgOk (fun t ht => allOk t (.tail _ ht)) timer rest

private theorem foldl_cons_ok {events : Term → Term → Prop} :
    ∀ (rest added : List Event),
      (∀ event ∈ rest, events event.type event.content) →
      (∀ event ∈ added, events event.type event.content) →
      ∀ event ∈ Concurrent.Kernel.foldl (fun acc event => event :: acc) rest added,
        events event.type event.content
  | rest, [], restOk, _, event, mem => by
    simp only [Concurrent.Kernel.foldl_eq, List.foldl_nil] at mem
    exact restOk event mem
  | rest, head :: tail, restOk, addedOk, event, mem => by
    simp only [Concurrent.Kernel.foldl_eq, List.foldl_cons] at mem
    rw [← Concurrent.Kernel.foldl_eq] at mem
    refine foldl_cons_ok (head :: rest) tail ?_ (fun e he => addedOk e (.tail _ he)) event mem
    intro e he
    cases he with
    | head => exact addedOk head (.head _)
    | tail _ he => exact restOk e he

/-- Whether an action list ends with `{postpone, false}`, as `enter` ensures by
appending `[{postpone, false}]` via `appendProper`. -/
private inductive ResetsPostpone : Term → Prop where
  | last : ResetsPostpone (.cons (.tuple #[.atom "postpone", .atom "false"]) .nil)
  | cons {head rest : Term} (nonNil : rest ≠ .nil) (next : ResetsPostpone rest) :
      ResetsPostpone (.cons head rest)

private theorem appendProper_nonempty {tail : Term} (nonNil : tail ≠ .nil) :
    ∀ {xs ys : Term}, appendProper tail xs = some ys → ys ≠ .nil
  | .nil, _, found => by
    simp only [appendProper, Option.some.injEq] at found
    subst found
    exact nonNil
  | .cons _ _, _, found => by
    simp only [appendProper, Option.map_eq_some_iff] at found
    obtain ⟨_, _, rfl⟩ := found
    intro h; cases h
  | .atom _, _, found | .integer _, _, found | .float _, _, found | .pid _, _, found
  | .reference _, _, found | .bitstring _ _ _, _, found | .tuple _, _, found
  | .map _, _, found | .function _ _ _ _ _, _, found => by
    simp [appendProper] at found

private theorem resetsPostpone_appendProper :
    ∀ {xs ys : Term},
      appendProper (.cons (.tuple #[.atom "postpone", .atom "false"]) .nil) xs = some ys →
      ResetsPostpone ys
  | .nil, _, found => by
    simp only [appendProper, Option.some.injEq] at found
    subst found
    exact .last
  | .cons head rest, ys, found => by
    simp only [appendProper, Option.map_eq_some_iff] at found
    obtain ⟨ys', found', rfl⟩ := found
    exact .cons (appendProper_nonempty (fun h => by cases h) found') (resetsPostpone_appendProper found')
  | .atom _, _, found | .integer _, _, found | .float _, _, found | .pid _, _, found
  | .reference _, _, found | .bitstring _ _ _, _, found | .tuple _, _, found
  | .map _, _, found | .function _ _ _ _ _, _, found => by
    simp [appendProper] at found

private theorem actionsOk_appendPostponeFalse {events : Term → Term → Prop} {stateCall : Bool} :
    ∀ {xs ys : Term},
      ActionsOk ok self events stateCall xs →
      appendProper (.cons (.tuple #[.atom "postpone", .atom "false"]) .nil) xs = some ys →
      ActionsOk ok self events stateCall ys := by
  intro xs ys hOk
  induction hOk generalizing ys with
  | nil =>
    intro found
    simp only [appendProper, Option.some.injEq] at found
    subst found
    exact .postponeFalse .nil
  | reply allowed _ ih =>
    intro found
    simp only [appendProper, Option.map_eq_some_iff] at found
    obtain ⟨ys', found', rfl⟩ := found
    exact .reply allowed (ih found')
  | badReply invalid =>
    intro found
    simp only [appendProper, Option.map_eq_some_iff] at found
    obtain ⟨_, _, rfl⟩ := found
    exact .badReply invalid
  | hibernate _ ih =>
    intro found
    simp only [appendProper, Option.map_eq_some_iff] at found
    obtain ⟨ys', found', rfl⟩ := found
    exact .hibernate (ih found')
  | hibernateBool flag _ ih =>
    intro found
    simp only [appendProper, Option.map_eq_some_iff] at found
    obtain ⟨ys', found', rfl⟩ := found
    exact .hibernateBool flag (ih found')
  | postponeFalse _ ih =>
    intro found
    simp only [appendProper, Option.map_eq_some_iff] at found
    obtain ⟨ys', found', rfl⟩ := found
    exact .postponeFalse (ih found')
  | postpone _ ih =>
    intro found
    simp only [appendProper, Option.map_eq_some_iff] at found
    obtain ⟨ys', found', rfl⟩ := found
    exact .postpone fun h => ih h found'
  | postponeTrue _ ih =>
    intro found
    simp only [appendProper, Option.map_eq_some_iff] at found
    obtain ⟨ys', found', rfl⟩ := found
    exact .postponeTrue fun h => ih h found'
  | nextEvent allowed _ ih =>
    intro found
    simp only [appendProper, Option.map_eq_some_iff] at found
    obtain ⟨ys', found', rfl⟩ := found
    exact .nextEvent allowed fun h₁ h₂ => ih h₁ h₂ found'
  | timeout foundTimeout allowed _ ih =>
    intro found
    simp only [appendProper, Option.map_eq_some_iff] at found
    obtain ⟨ys', found', rfl⟩ := found
    exact .timeout foundTimeout allowed (ih found')
  | badAction notReply notHib notPost notNext notTimeout =>
    intro found
    simp only [appendProper, Option.map_eq_some_iff] at found
    obtain ⟨_, _, rfl⟩ := found
    exact .badAction notReply notHib notPost notNext notTimeout
  | @improper tail notNil notCons =>
    intro found
    cases tail with
    | nil => exact absurd rfl notNil
    | cons h t => exact absurd rfl (notCons h t)
    | _ => simp [appendProper] at found

private theorem resetsPostpone_tail {head rest : Term}
    (resets : ResetsPostpone (.cons head rest))
    (notResetNil : head = .tuple #[.atom "postpone", .atom "false"] → rest ≠ .nil) :
    ResetsPostpone rest := by
  cases resets with
  | last => exact absurd rfl (notResetNil rfl)
  | cons _ next => exact next

private theorem not_resetsPostpone_nil : ¬ ResetsPostpone .nil := fun h => by cases h

/-! ### Core `gen_statem` `Publishes` proofs -/

private theorem processInfo_publishes (dispatcher : Dispatcher) (target item : Term) :
    Result.Publishes ok self none («process_info/2» dispatcher target item) := by
  unfold «process_info/2»
  split
  · exact .request (fun _ states => by cases states) (fun _ _ sent => by cases sent) (fun _ _ same => by cases same) fun _ => .ok
  · exact .error
  · exact .error

private theorem terminate_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    {events : Term → Term → Prop} {stateEnter : Bool}
    (keeps : Keeps ok self callbacks invariant events stateEnter) (dispatcher : Dispatcher)
    {server : Server} (same : server.callbacks = callbacks)
    (state data : Term) (exception : Exception) (stacktrace : Bool) :
    Result.Publishes ok self none (terminate dispatcher server state data exception stacktrace) := by
  have finishOk : ∀ ex flag, Result.Publishes ok self none
      (terminate.finish dispatcher server.module server.callbacks ex flag) := by
    intro ex flag
    unfold terminate.finish
    repeat (first | exact .error | split | dsimp only)
  have calls : Result.Publishes ok self none
      (terminate.callTerminate dispatcher server.module server.callbacks state data exception) := by
    unfold terminate.callTerminate
    split
    · exact finishOk _ _
    · rename_i termFn found
      rw [same] at found
      refine (Result.Yields.tryWith (returns := fun _ => True) (throwing := fun _ => True)
        (returns' := fun _ => True) (throwing' := fun _ => True)
        (Result.Yields.of_publishes (Keeps.terminate keeps _ found _ _ _))
        (fun _ _ => Result.Yields.of_publishes (finishOk _ _))
        fun ex _ => by
          split <;> exact Result.Yields.of_publishes (finishOk _ _)).publishes
  unfold terminate
  dsimp only
  split
  · exact Result.Publishes.bind' (processInfo_publishes _ _ _) fun _ => calls
  · exact calls

private theorem holds_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    {events : Term → Term → Prop} {stateEnter : Bool}
    (keeps : Keeps ok self callbacks invariant events stateEnter)
    {state data : Term} (holding : invariant (.tuple #[state, data]))
    {event : Option Term} {next : Result}
    (rest : Result.Publishes ok self none next) :
    Result.Publishes ok self none (holds callbacks state data event next) := by
  unfold holds GenServer.holds
  simp only [Callbacks.instrumentation, Keeps.noHistory keeps, Bool.false_eq_true, ↓reduceIte]
  unfold GenServer.checked
  split
  · unfold GenServer.observed
    split
    · exact .request (fun _ found => by cases found; exact Keeps.allowed keeps _ holding)
        (fun _ _ sent => by cases sent) (fun _ _ same => by cases same) fun _ => rest
    · exact rest
  · rename_i check found
    refine (Keeps.checks keeps _ found (.tuple #[state, data])).bind' fun value => ?_
    split
    · unfold GenServer.observed
      split
      · exact .request (fun _ found => by cases found; exact Keeps.allowed keeps _ holding)
          (fun _ _ sent => by cases sent) (fun _ _ same => by cases same) fun _ => rest
      · exact rest
    · exact .error

private theorem cancelActive_publishes {events : Term → Term → Prop}
    (timer : ActiveTimer) (timers : List ActiveTimer) (t0q : List ZeroEntry)
    (cancelled : List (List Nat))
    (timersOk : ∀ t ∈ timers, TimerOk events t)
    {next : List ActiveTimer → List ZeroEntry → List (List Nat) → Result}
    (rest : ∀ timers' t0q' cancelled', (∀ t ∈ timers', TimerOk events t) →
      Result.Publishes ok self none (next timers' t0q' cancelled')) :
    Result.Publishes ok self none (cancelActive timer timers t0q cancelled next) := by
  have sub : ∀ t ∈ removeTimer timer.kind timers, TimerOk events t :=
    fun t mem => timersOk t (mem_removeTimer mem)
  unfold cancelActive
  dsimp only
  split
  · exact rest _ _ _ sub
  · refine .request (fun _ states => by cases states) (fun _ _ sent => by cases sent)
      (fun _ _ same => by cases same) fun dropped => ?_
    split <;> exact rest _ _ _ sub

private theorem cancelKind_publishes {events : Term → Term → Prop}
    (kind : Term) (timers : List ActiveTimer) (t0q : List ZeroEntry)
    (cancelled : List (List Nat))
    (timersOk : ∀ t ∈ timers, TimerOk events t)
    {next : List ActiveTimer → List ZeroEntry → List (List Nat) → Result}
    (rest : ∀ timers' t0q' cancelled', (∀ t ∈ timers', TimerOk events t) →
      Result.Publishes ok self none (next timers' t0q' cancelled')) :
    Result.Publishes ok self none (cancelKind kind timers t0q cancelled next) := by
  unfold cancelKind
  split
  · exact cancelActive_publishes _ timers t0q cancelled timersOk rest
  · exact rest timers t0q cancelled timersOk

private theorem registerTimer_publishes {events : Term → Term → Prop}
    (timer : ActiveTimer) (timers : List ActiveTimer) (t0q : List ZeroEntry)
    (cancelled : List (List Nat))
    (timerOk : TimerOk events timer)
    (timersOk : ∀ t ∈ timers, TimerOk events t)
    {next : List ActiveTimer → List ZeroEntry → List (List Nat) → Result}
    (rest : ∀ timers' t0q' cancelled', (∀ t ∈ timers', TimerOk events t) →
      Result.Publishes ok self none (next timers' t0q' cancelled')) :
    Result.Publishes ok self none (registerTimer timer timers t0q cancelled next) := by
  unfold registerTimer
  split
  · refine cancelActive_publishes _ timers t0q cancelled timersOk fun timers' t0q' cancelled' sub => ?_
    refine rest (timer :: timers') t0q' cancelled' fun t mem => ?_
    cases mem with
    | head => exact timerOk
    | tail _ mem => exact sub t mem
  · refine rest (timer :: timers) t0q cancelled fun t mem => ?_
    cases mem with
    | head => exact timerOk
    | tail _ mem => exact timersOk t mem

private theorem applyTimeouts_publishes {events : Term → Term → Prop}
    (timers : List ActiveTimer) (t0q : List ZeroEntry) (cancelled : List (List Nat))
    (seen : List Term) (t0Events : List ZeroEntry)
    (actions : List TimeoutAction)
    (timersOk : ∀ t ∈ timers, TimerOk events t)
    (actionsOk : ∀ a ∈ actions, TimeoutActionOk (ok.receives self) events a)
    {next : List ActiveTimer → List ZeroEntry → List (List Nat) → Result}
    (rest : ∀ timers' t0q' cancelled', (∀ t ∈ timers', TimerOk events t) →
      Result.Publishes ok self none (next timers' t0q' cancelled')) :
    Result.Publishes ok self none (applyTimeouts self timers t0q cancelled seen t0Events actions next) := by
  induction actions generalizing timers t0q cancelled seen t0Events with
  | nil => exact rest timers (t0q ++ t0Events) cancelled timersOk
  | cons entry tail ih =>
    have entryOk : TimeoutActionOk (ok.receives self) events entry := actionsOk entry (.head _)
    have tailOk : ∀ a ∈ tail, TimeoutActionOk (ok.receives self) events a :=
      fun a ha => actionsOk a (.tail _ ha)
    rcases entry with ⟨kind, spec⟩
    cases spec with
    | cancel =>
      simp only [applyTimeouts]
      split
      · exact ih timers t0q cancelled seen t0Events timersOk tailOk
      · exact cancelKind_publishes kind timers t0q cancelled timersOk fun timers' t0q' cancelled' sub =>
          ih timers' t0q' cancelled' (kind :: seen) t0Events sub tailOk
    | update message =>
      simp only [TimeoutActionOk] at entryOk
      simp only [applyTimeouts]
      split
      · exact ih timers t0q cancelled seen t0Events timersOk tailOk
      · split
        · exact ih (updateTimerMessage kind message timers) t0q cancelled (kind :: seen) t0Events
            (updateTimerMessage_ok entryOk timersOk) tailOk
        · refine .get fun env _ recorded => .set recorded ?_
          refine ih (⟨kind, env.currentPid ++ [env.refCounter + 1], message, true⟩ :: timers)
            t0q cancelled (kind :: seen) _ ?_ tailOk
          intro t mem
          cases mem with
          | head => exact entryOk
          | tail _ mem => exact timersOk t mem
    | relative duration message =>
      simp only [TimeoutActionOk] at entryOk
      cases duration with
      | ofNat n =>
        cases n with
        | zero =>
          simp only [applyTimeouts]
          split
          · exact ih timers t0q cancelled seen t0Events timersOk tailOk
          · refine .get fun env _ recorded => .set recorded ?_
            exact registerTimer_publishes ⟨kind, env.currentPid ++ [env.refCounter + 1], message, true⟩
              timers t0q cancelled entryOk.1 timersOk fun timers' t0q' cancelled' sub =>
              ih timers' t0q' cancelled' (kind :: seen) _ sub tailOk
        | succ k =>
          simp only [applyTimeouts]
          split
          · exact ih timers t0q cancelled seen t0Events timersOk tailOk
          · split
            · exact .error
            · split
              · exact .error
              · rename_i notNeg notHuge
                have pos : (0 : Int) < Int.ofNat (k + 1) := by
                  rw [Int.ofNat_eq_natCast]; omega
                have leMax : Int.ofNat (k + 1) ≤ 4294967295 := by
                  rw [Int.ofNat_eq_natCast] at notHuge ⊢
                  omega
                refine .get fun env _ _ => ?_
                refine .request (fun _ states => by cases states) (fun target sent hMsg => ?_)
                  (fun _ _ same => by cases same) fun _ => ?_
                · obtain ⟨rfl, rfl⟩ := hMsg
                  exact entryOk.2 pos leMax _
                · exact registerTimer_publishes
                    ⟨kind, env.currentPid ++ [env.refCounter + 1], message, false⟩
                    timers t0q cancelled entryOk.1 timersOk fun timers' t0q' cancelled' sub =>
                    ih timers' t0q' cancelled' (kind :: seen) t0Events sub tailOk
      | negSucc k =>
        simp only [applyTimeouts]
        split
        · exact ih timers t0q cancelled seen t0Events timersOk tailOk
        · split
          · exact .error
          · rename_i notNeg
            exfalso
            apply notNeg
            simp only [Bool.or_eq_true, decide_eq_true_eq]
            exact .inl (by omega)
    | absolute duration message =>
      simp only [TimeoutActionOk] at entryOk
      cases duration with
      | ofNat n =>
        cases n with
        | zero =>
          simp only [applyTimeouts]
          split
          · exact ih timers t0q cancelled seen t0Events timersOk tailOk
          · refine .get fun env _ recorded => .set recorded ?_
            exact registerTimer_publishes ⟨kind, env.currentPid ++ [env.refCounter + 1], message, true⟩
              timers t0q cancelled (entryOk rfl) timersOk fun timers' t0q' cancelled' sub =>
              ih timers' t0q' cancelled' (kind :: seen) _ sub tailOk
        | succ k =>
          simp only [applyTimeouts]
          split
          · exact ih timers t0q cancelled seen t0Events timersOk tailOk
          · split <;> exact .error
      | negSucc k =>
        simp only [applyTimeouts]
        split
        · exact ih timers t0q cancelled seen t0Events timersOk tailOk
        · split <;> exact .error

private theorem finishTransition_publishes {invariant : Term → Prop} {events : Term → Term → Prop}
    {stateEnter : Bool} {server : Server} (sameSelf : server.self = self)
    {prevState nextState newData : Term} (holding : invariant (.tuple #[nextState, newData]))
    {current : Event} {restEvents nextEventsR : List Event} {timeoutsR : List TimeoutAction}
    {postpone : Bool} {postponed : List Event} {timers : List ActiveTimer}
    {t0q : List ZeroEntry} {cancelled : List (List Nat)}
    (postponeOk : postpone = true → events current.type current.content)
    (restOk : ∀ e ∈ restEvents, events e.type e.content)
    (nextEventsOk : ∀ e ∈ nextEventsR, events e.type e.content)
    (timeoutsOk : ∀ t ∈ timeoutsR, TimeoutActionOk (ok.receives self) events t)
    (postponedOk : ∀ e ∈ postponed, events e.type e.content)
    (timersOk : ∀ t ∈ timers, TimerOk events t)
    {next : Term → Term → Phase → Result}
    (cont : ∀ state data phase, invariant (.tuple #[state, data]) →
      PhaseOk (ok.receives self) events invariant stateEnter phase →
      Result.Publishes ok self none (next state data phase)) :
    Result.Publishes ok self none
      (finishTransition server prevState nextState newData current restEvents nextEventsR
        timeoutsR postpone postponed timers t0q cancelled next) := by
  have postponed1Ok : ∀ e ∈ (if postpone then current :: postponed else postponed), events e.type e.content := by
    cases postpone with
    | false => exact postponedOk
    | true =>
      intro e mem
      cases mem with
      | head => exact postponeOk rfl
      | tail _ mem => exact postponedOk e mem
  have finishOk : ∀ (evts post : List Event) (tmrs : List ActiveTimer) (z : List ZeroEntry) (canc : List (List Nat)),
      (∀ e ∈ evts, events e.type e.content) →
      (∀ e ∈ post, events e.type e.content) →
      (∀ t ∈ tmrs, TimerOk events t) →
      Result.Publishes ok self none
        (match timeoutsR with
         | [] => next nextState newData (.ready (Concurrent.Kernel.foldl (fun acc event => event :: acc) evts nextEventsR) post tmrs z canc)
         | _ => applyTimeouts server.self tmrs z canc [] [] timeoutsR fun timers3 t0q3 cancelled3 =>
             next nextState newData (.ready (Concurrent.Kernel.foldl (fun acc event => event :: acc) evts nextEventsR) post timers3 t0q3 cancelled3)) := by
    intro evts post tmrs z canc evtsOk postOk tmrsOk
    have queueOk := foldl_cons_ok evts nextEventsR evtsOk nextEventsOk
    split
    · exact cont nextState newData _ holding ⟨queueOk, postOk, tmrsOk⟩
    · rw [sameSelf]
      exact applyTimeouts_publishes tmrs z canc [] [] timeoutsR tmrsOk timeoutsOk fun timers3 t0q3 cancelled3 sub =>
        cont nextState newData _ holding ⟨queueOk, postOk, sub⟩
  unfold finishTransition
  dsimp only
  split
  · exact cancelKind_publishes (.atom "timeout") timers t0q cancelled timersOk fun timers1 t0q1 cancelled1 sub =>
      finishOk restEvents _ timers1 t0q1 cancelled1 restOk postponed1Ok sub
  · exact cancelKind_publishes (.atom "state_timeout") timers t0q cancelled timersOk fun timers1 t0q1 cancelled1 sub1 =>
      cancelKind_publishes (.atom "timeout") timers1 t0q1 cancelled1 sub1 fun timers2 t0q2 cancelled2 sub2 =>
        finishOk _ [] timers2 t0q2 cancelled2 (foldl_cons_ok restEvents _ restOk postponed1Ok)
          (fun _ mem => by cases mem) sub2

private theorem replyThenTerminate_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    {events : Term → Term → Prop} {stateEnter : Bool}
    (keeps : Keeps ok self callbacks invariant events stateEnter) (dispatcher : Dispatcher)
    {server : Server} (same : server.callbacks = callbacks)
    {state data : Term} (holding : invariant (.tuple #[state, data]))
    (reason event : Term) {replies : Term} (repliesOk : RepliesOk ok replies) :
    Result.Publishes ok self none (replyThenTerminate dispatcher server state data reason event replies) := by
  unfold replyThenTerminate
  induction repliesOk with
  | nil =>
    unfold replyThenTerminate.sendReplies
    rw [same]
    exact holds_publishes keeps holding (terminate_publishes keeps dispatcher same _ _ _ _)
  | @reply from' reply rest allowed _ ih =>
    simp only [replyThenTerminate.sendReplies]
    split
    · rename_i valid
      have plain : ({ dispatcher with histories := server.callbacks.histories } : Dispatcher).histories = false := by
        simp [same, Keeps.noHistory keeps]
      refine (Invariably.respondRecorded_yields (throwing := fun _ => True) _ plain from' reply ?_).publishes.bind'
        fun _ => ih
      intro to tag eq target
      subst eq
      cases to with
      | pid pid => exact allowed pid tag rfl target
      | _ => simp [isFrom] at valid
    · exact terminate_publishes keeps dispatcher same _ _ _ _
  | @badReply from' reply rest invalid =>
    simp only [replyThenTerminate.sendReplies, invalid, Bool.false_eq_true, ↓reduceIte]
    exact terminate_publishes keeps dispatcher same _ _ _ _
  | @bad action rest notReply =>
    unfold replyThenTerminate.sendReplies
    split
    · rename_i eq; cases eq
    · rename_i f r _ eq
      cases eq
      exact absurd rfl (notReply f r)
    · exact terminate_publishes keeps dispatcher same _ _ _ _
    · exact .error
  | @improper tail notNil notCons =>
    unfold replyThenTerminate.sendReplies
    cases tail with
    | nil => exact absurd rfl notNil
    | cons h t => exact absurd rfl (notCons h t)
    | _ => exact .error

private theorem processActions_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    {events : Term → Term → Prop} {stateEnter : Bool}
    (keeps : Keeps ok self callbacks invariant events stateEnter) (dispatcher : Dispatcher)
    {server : Server} (same : server.callbacks = callbacks) (sameSelf : server.self = self)
    (modeOk : server.stateEnter = true → stateEnter = true)
    {prevState prevData nextState newData : Term}
    (prevHolding : invariant (.tuple #[prevState, prevData]))
    (holding : invariant (.tuple #[nextState, newData]))
    {current : Event} {callEnter stateCall : Bool} (recordEvent : Option Term)
    {next : Term → Term → Phase → Result}
    (cont : ∀ state data phase, invariant (.tuple #[state, data]) →
      PhaseOk (ok.receives self) events invariant stateEnter phase →
      Result.Publishes ok self none (next state data phase)) :
    ∀ {actions : Term}, ActionsOk ok self events stateCall actions →
      ∀ (restEvents nextEventsR : List Event) (timeoutsR : List TimeoutAction)
      (postpone : Bool) (postponed : List Event) (timers : List ActiveTimer)
      (t0q : List ZeroEntry) (cancelled : List (List Nat)),
      (postpone = true → events current.type current.content ∨ ResetsPostpone actions) →
      (stateCall = true → actions ≠ .nil → events current.type current.content ∨ ResetsPostpone actions) →
      (∀ e ∈ restEvents, events e.type e.content) →
      (∀ e ∈ nextEventsR, events e.type e.content) →
      (∀ t ∈ timeoutsR, TimeoutActionOk (ok.receives self) events t) →
      (∀ e ∈ postponed, events e.type e.content) →
      (∀ t ∈ timers, TimerOk events t) →
      Result.Publishes ok self none
        (processActions dispatcher server prevState prevData nextState newData current restEvents
          nextEventsR timeoutsR postpone postponed timers t0q cancelled callEnter stateCall recordEvent next actions) := by
  intro actions actionsOk
  induction actionsOk with
  | nil =>
    intro restEvents nextEventsR timeoutsR postpone postponed timers t0q cancelled
      postponeOk _ restOk nextEventsOk timeoutsOk postponedOk timersOk
    have postponeOk' : postpone = true → events current.type current.content := fun h =>
      (postponeOk h).resolve_right not_resetsPostpone_nil
    have doneOk : Result.Publishes ok self none
        (if callEnter && server.stateEnter then
          next nextState newData (.entering prevState prevData current restEvents nextEventsR
            timeoutsR postpone postponed timers t0q cancelled)
        else
          finishTransition server prevState nextState newData current restEvents nextEventsR
            timeoutsR postpone postponed timers t0q cancelled next) := by
      split
      · rename_i cond
        simp only [Bool.and_eq_true] at cond
        exact cont nextState newData _ holding
          ⟨modeOk cond.2, prevHolding, postponeOk', restOk, nextEventsOk, timeoutsOk, postponedOk, timersOk⟩
      · exact finishTransition_publishes sameSelf holding postponeOk' restOk nextEventsOk
          timeoutsOk postponedOk timersOk cont
    unfold processActions
    dsimp only
    cases recordEvent with
    | some event =>
      rw [same]
      exact holds_publishes keeps holding doneOk
    | none =>
      simp only [same, Keeps.noHistory keeps, Bool.false_eq_true, ↓reduceIte]
      exact doneOk
  | @reply from' reply rest allowed _ ih =>
    intro restEvents nextEventsR timeoutsR postpone postponed timers t0q cancelled
      postponeOk curOk restOk nextEventsOk timeoutsOk postponedOk timersOk
    have tailOr : events current.type current.content ∨ ResetsPostpone (.cons (.tuple #[.atom "reply", from', reply]) rest) →
        events current.type current.content ∨ ResetsPostpone rest := fun h =>
      h.imp_right fun r => resetsPostpone_tail r (fun eq => by simp at eq)
    simp only [processActions]
    split
    · rename_i valid
      have plain : ({ dispatcher with histories := server.callbacks.histories } : Dispatcher).histories = false := by
        simp [same, Keeps.noHistory keeps]
      refine (Invariably.respondRecorded_yields (throwing := fun _ => True) _ plain from' reply ?_).publishes.bind' fun _ =>
        ih restEvents nextEventsR timeoutsR postpone postponed timers t0q cancelled
          (fun h => tailOr (postponeOk h))
          (fun h _ => tailOr (curOk h (by intro eq; cases eq)))
          restOk nextEventsOk timeoutsOk postponedOk timersOk
      intro to tag eq target
      subst eq
      cases to with
      | pid pid => exact allowed pid tag rfl target
      | _ => simp [isFrom] at valid
    · exact terminate_publishes keeps dispatcher same _ _ _ _
  | @badReply from' reply rest invalid =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    simp only [processActions, invalid, Bool.false_eq_true, ↓reduceIte]
    exact terminate_publishes keeps dispatcher same _ _ _ _
  | @hibernate rest _ ih =>
    intro restEvents nextEventsR timeoutsR postpone postponed timers t0q cancelled
      postponeOk curOk restOk nextEventsOk timeoutsOk postponedOk timersOk
    have step : events current.type current.content ∨ ResetsPostpone (.cons (.atom "hibernate") rest) →
        events current.type current.content ∨ ResetsPostpone rest := fun h =>
      h.imp_right fun r => resetsPostpone_tail r (fun eq => by simp at eq)
    simp only [processActions]
    exact ih restEvents nextEventsR timeoutsR postpone postponed timers t0q cancelled
      (fun h => step (postponeOk h))
      (fun h _ => step (curOk h (by intro eq; cases eq)))
      restOk nextEventsOk timeoutsOk postponedOk timersOk
  | @hibernateBool flag rest boolFlag _ ih =>
    intro restEvents nextEventsR timeoutsR postpone postponed timers t0q cancelled
      postponeOk curOk restOk nextEventsOk timeoutsOk postponedOk timersOk
    have step : events current.type current.content ∨ ResetsPostpone (.cons (.tuple #[.atom "hibernate", .atom flag]) rest) →
        events current.type current.content ∨ ResetsPostpone rest := fun h =>
      h.imp_right fun r => resetsPostpone_tail r (fun eq => by simp at eq)
    rcases boolFlag with rfl | rfl <;> (
      simp only [processActions]
      exact ih restEvents nextEventsR timeoutsR postpone postponed timers t0q cancelled
        (fun h => step (postponeOk h))
        (fun h _ => step (curOk h (by intro eq; cases eq)))
        restOk nextEventsOk timeoutsOk postponedOk timersOk)
  | @postponeFalse rest _ ih =>
    intro restEvents nextEventsR timeoutsR postpone postponed timers t0q cancelled
      _ curOk restOk nextEventsOk timeoutsOk postponedOk timersOk
    simp only [processActions]
    refine ih restEvents nextEventsR timeoutsR false postponed timers t0q cancelled
      (fun h => by cases h) (fun h nonNil => ?_)
      restOk nextEventsOk timeoutsOk postponedOk timersOk
    exact (curOk h (by intro eq; cases eq)).imp_right fun r => resetsPostpone_tail r (fun _ => nonNil)
  | @postpone rest _ ih =>
    intro restEvents nextEventsR timeoutsR postpone postponed timers t0q cancelled
      _ curOk restOk nextEventsOk timeoutsOk postponedOk timersOk
    have step : events current.type current.content ∨ ResetsPostpone (.cons (.atom "postpone") rest) →
        events current.type current.content ∨ ResetsPostpone rest := fun h =>
      h.imp_right fun r => resetsPostpone_tail r (fun eq => by simp at eq)
    cases stateCall with
    | true =>
      simp only [processActions, ↓reduceIte]
      exact ih rfl restEvents nextEventsR timeoutsR true postponed timers t0q cancelled
        (fun _ => step (curOk rfl (by intro eq; cases eq)))
        (fun h _ => step (curOk h (by intro eq; cases eq)))
        restOk nextEventsOk timeoutsOk postponedOk timersOk
    | false =>
      simp only [processActions, Bool.false_eq_true, ↓reduceIte]
      exact terminate_publishes keeps dispatcher same _ _ _ _
  | @postponeTrue rest _ ih =>
    intro restEvents nextEventsR timeoutsR postpone postponed timers t0q cancelled
      _ curOk restOk nextEventsOk timeoutsOk postponedOk timersOk
    have step : events current.type current.content ∨ ResetsPostpone (.cons (.tuple #[.atom "postpone", .atom "true"]) rest) →
        events current.type current.content ∨ ResetsPostpone rest := fun h =>
      h.imp_right fun r => resetsPostpone_tail r (fun eq => by simp at eq)
    cases stateCall with
    | true =>
      simp only [processActions, ↓reduceIte]
      exact ih rfl restEvents nextEventsR timeoutsR true postponed timers t0q cancelled
        (fun _ => step (curOk rfl (by intro eq; cases eq)))
        (fun h _ => step (curOk h (by intro eq; cases eq)))
        restOk nextEventsOk timeoutsOk postponedOk timersOk
    | false =>
      simp only [processActions, Bool.false_eq_true, ↓reduceIte]
      exact terminate_publishes keeps dispatcher same _ _ _ _
  | @nextEvent type content rest allowed _ ih =>
    intro restEvents nextEventsR timeoutsR postpone postponed timers t0q cancelled
      postponeOk curOk restOk nextEventsOk timeoutsOk postponedOk timersOk
    have step : events current.type current.content ∨ ResetsPostpone (.cons (.tuple #[.atom "next_event", type, content]) rest) →
        events current.type current.content ∨ ResetsPostpone rest := fun h =>
      h.imp_right fun r => resetsPostpone_tail r (fun eq => by simp at eq)
    cases stateCall with
    | true =>
      simp only [processActions, ↓reduceIte]
      split
      · rename_i validType
        refine ih rfl validType restEvents (⟨type, content, .untracked⟩ :: nextEventsR) timeoutsR
          postpone postponed timers t0q cancelled
          (fun h => step (postponeOk h))
          (fun h _ => step (curOk h (by intro eq; cases eq)))
          restOk (fun e mem => ?_) timeoutsOk postponedOk timersOk
        cases mem with
        | head => exact allowed rfl validType
        | tail _ mem => exact nextEventsOk e mem
      · exact terminate_publishes keeps dispatcher same _ _ _ _
    | false =>
      simp only [processActions, Bool.false_eq_true, ↓reduceIte]
      exact terminate_publishes keeps dispatcher same _ _ _ _
  | @timeout action rest parsed found allowed _ ih =>
    intro restEvents nextEventsR timeoutsR postpone postponed timers t0q cancelled
      postponeOk curOk restOk nextEventsOk timeoutsOk postponedOk timersOk
    have notSpecial :
        (∀ from' reply, action ≠ .tuple #[.atom "reply", from', reply]) ∧
        action ≠ .atom "hibernate" ∧
        action ≠ .tuple #[.atom "hibernate", .atom "true"] ∧
        action ≠ .tuple #[.atom "hibernate", .atom "false"] ∧
        action ≠ .atom "postpone" ∧
        action ≠ .tuple #[.atom "postpone", .atom "true"] ∧
        action ≠ .tuple #[.atom "postpone", .atom "false"] ∧
        (∀ type content, action ≠ .tuple #[.atom "next_event", type, content]) ∧
        (∀ m, action ≠ .tuple #[.atom "change_callback_module", .atom m]) ∧
        (∀ m, action ≠ .tuple #[.atom "push_callback_module", .atom m]) := by
      refine ⟨fun _ _ h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
        fun h => ?_, fun h => ?_, fun _ _ h => ?_, fun m h => ?_, fun m h => ?_⟩
      · subst h; change none = some parsed at found; cases found
      · subst h; change none = some parsed at found; cases found
      · subst h; change none = some parsed at found; cases found
      · subst h; change none = some parsed at found; cases found
      · subst h; change none = some parsed at found; cases found
      · subst h; change none = some parsed at found; cases found
      · subst h; change none = some parsed at found; cases found
      · subst h; change none = some parsed at found; cases found
      · subst h
        by_cases hm : m = "cancel"
        · subst hm; simp [parseTimeoutAction, isTimeoutEventType] at found
        · simp [parseTimeoutAction, hm] at found
      · subst h
        by_cases hm : m = "cancel"
        · subst hm; simp [parseTimeoutAction, isTimeoutEventType] at found
        · simp [parseTimeoutAction, hm] at found
    have step : events current.type current.content ∨ ResetsPostpone (.cons action rest) →
        events current.type current.content ∨ ResetsPostpone rest := fun h =>
      h.imp_right fun r => resetsPostpone_tail r (fun eq => absurd eq notSpecial.2.2.2.2.2.2.1)
    unfold processActions
    dsimp only
    split
    · exact absurd rfl (notSpecial.1 _ _)
    · exact absurd rfl notSpecial.2.1
    · exact absurd rfl notSpecial.2.2.1
    · exact absurd rfl notSpecial.2.2.2.1
    · exact absurd rfl notSpecial.2.2.2.2.2.2.1
    · exact absurd rfl notSpecial.2.2.2.2.2.1
    · exact absurd rfl notSpecial.2.2.2.2.1
    · exact absurd rfl (notSpecial.2.2.2.2.2.2.2.1 _ _)
    · exact absurd rfl (notSpecial.2.2.2.2.2.2.2.2.1 _)
    · exact absurd rfl (notSpecial.2.2.2.2.2.2.2.2.2 _)
    · rw [found]
      refine ih restEvents nextEventsR (parsed :: timeoutsR) postpone postponed timers t0q cancelled
        (fun h => step (postponeOk h))
        (fun h _ => step (curOk h (by intro eq; cases eq)))
        restOk nextEventsOk (fun t mem => ?_) postponedOk timersOk
      cases mem with
      | head => exact allowed
      | tail _ mem => exact timeoutsOk t mem
  | @badAction action rest notReply notHib notPost notNext notTimeout =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    unfold processActions
    dsimp only
    split
    · exact absurd rfl (notReply _ _)
    · exact absurd rfl notHib.1
    · exact absurd rfl notHib.2.1
    · exact absurd rfl notHib.2.2
    · exact absurd rfl notPost.2.2
    · exact absurd rfl notPost.2.1
    · exact absurd rfl notPost.1
    · exact absurd rfl (notNext _ _)
    · split
      · exact .error
      · exact terminate_publishes keeps dispatcher same _ _ _ _
    · split
      · exact .error
      · exact terminate_publishes keeps dispatcher same _ _ _ _
    · rw [notTimeout]
      exact terminate_publishes keeps dispatcher same _ _ _ _
  | @improper tail notNil notCons =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    unfold processActions
    cases tail with
    | nil => exact absurd rfl notNil
    | cons h t => exact absurd rfl (notCons h t)
    | _ => exact .error

private theorem callbackResult_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    {events : Term → Term → Prop} {stateEnter : Bool}
    (keeps : Keeps ok self callbacks invariant events stateEnter) (dispatcher : Dispatcher)
    {server : Server} (same : server.callbacks = callbacks) (sameSelf : server.self = self)
    (modeOk : server.stateEnter = true → stateEnter = true)
    {prevState prevData state data : Term}
    (prevHolding : invariant (.tuple #[prevState, prevData]))
    (holding : invariant (.tuple #[state, data]))
    {current : Event} {restEvents nextEventsR : List Event} {timeoutsR : List TimeoutAction}
    {postpone : Bool} {postponed : List Event} {timers : List ActiveTimer}
    {t0q : List ZeroEntry} {cancelled : List (List Nat)}
    {stateCall : Bool} (event : Term)
    (postponeOk : postpone = true → events current.type current.content)
    (curOk : stateCall = true → events current.type current.content)
    (restOk : ∀ e ∈ restEvents, events e.type e.content)
    (nextEventsOk : ∀ e ∈ nextEventsR, events e.type e.content)
    (timeoutsOk : ∀ t ∈ timeoutsR, TimeoutActionOk (ok.receives self) events t)
    (postponedOk : ∀ e ∈ postponed, events e.type e.content)
    (timersOk : ∀ t ∈ timers, TimerOk events t)
    {next : Term → Term → Phase → Result}
    (cont : ∀ state data phase, invariant (.tuple #[state, data]) →
      PhaseOk (ok.receives self) events invariant stateEnter phase →
      Result.Publishes ok self none (next state data phase))
    {returned : Term}
    (retOk : if stateCall then EventReturn ok self events invariant state returned
             else EnterReturn ok self events invariant state returned) :
    Result.Publishes ok self none
      (callbackResult dispatcher server prevState prevData state data current restEvents
        nextEventsR timeoutsR postpone postponed timers t0q cancelled stateCall event next returned) := by
  have runAct : ∀ {nextState newData actions : Term} {callEnter : Bool},
      invariant (.tuple #[nextState, newData]) →
      ActionsOk ok self events stateCall actions →
      Result.Publishes ok self none
        (processActions dispatcher server prevState prevData nextState newData current restEvents
          nextEventsR timeoutsR postpone postponed timers t0q cancelled callEnter stateCall (some event) next actions) :=
    fun nextHold actOk =>
      processActions_publishes keeps dispatcher same sameSelf modeOk prevHolding nextHold (some event) cont
        actOk restEvents nextEventsR timeoutsR postpone postponed timers t0q cancelled
        (fun h => .inl (postponeOk h)) (fun h _ => .inl (curOk h))
        restOk nextEventsOk timeoutsOk postponedOk timersOk
  unfold callbackResult
  dsimp only
  cases stateCall with
  | true =>
    simp only [↓reduceIte] at retOk
    split
    · -- next_state, 3-tuple
      rename_i nextState newData
      simp only [EventReturn] at retOk
      split
      · rename_i eqState
        rw [eqState] at retOk
        exact runAct retOk .nil
      · rename_i neqState
        have hFalse : exactEq nextState state = false := Bool.eq_false_iff.mpr neqState
        rw [hFalse] at retOk
        exact runAct retOk .nil
    · -- next_state, 4-tuple
      rename_i nextState newData actions
      simp only [EventReturn] at retOk
      obtain ⟨stateOk, actOk⟩ := retOk
      split
      · rename_i eqState
        rw [eqState] at stateOk
        exact runAct stateOk actOk
      · rename_i neqState
        have hFalse : exactEq nextState state = false := Bool.eq_false_iff.mpr neqState
        rw [hFalse] at stateOk
        exact runAct stateOk actOk
    · exact runAct retOk .nil
    · exact runAct retOk.1 retOk.2
    · exact runAct holding .nil
    · exact runAct holding retOk
    · exact runAct retOk .nil
    · exact runAct retOk.1 retOk.2
    · exact runAct holding .nil
    · exact runAct holding retOk
    · rw [same]; exact holds_publishes keeps holding (terminate_publishes keeps dispatcher same _ _ _ _)
    · rw [same]; exact holds_publishes keeps holding (terminate_publishes keeps dispatcher same _ _ _ _)
    · rw [same]; exact holds_publishes keeps retOk (terminate_publishes keeps dispatcher same _ _ _ _)
    · exact replyThenTerminate_publishes keeps dispatcher same holding _ _ retOk
    · exact replyThenTerminate_publishes keeps dispatcher same retOk.1 _ _ retOk.2
    · exact terminate_publishes keeps dispatcher same _ _ _ _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at retOk
    split
    · rename_i nextState newData
      simp only [EnterReturn] at retOk
      split
      · rename_i eqState
        exact runAct (retOk eqState) .nil
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact terminate_publishes keeps dispatcher same _ _ _ _
    · rename_i nextState newData actions
      simp only [EnterReturn] at retOk
      split
      · rename_i eqState
        exact runAct (retOk eqState).1 (retOk eqState).2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact terminate_publishes keeps dispatcher same _ _ _ _
    · exact runAct retOk .nil
    · exact runAct retOk.1 retOk.2
    · exact runAct holding .nil
    · exact runAct holding retOk
    · exact runAct retOk .nil
    · exact runAct retOk.1 retOk.2
    · exact runAct holding .nil
    · exact runAct holding retOk
    · rw [same]; exact holds_publishes keeps holding (terminate_publishes keeps dispatcher same _ _ _ _)
    · rw [same]; exact holds_publishes keeps holding (terminate_publishes keeps dispatcher same _ _ _ _)
    · rw [same]; exact holds_publishes keeps retOk (terminate_publishes keeps dispatcher same _ _ _ _)
    · exact replyThenTerminate_publishes keeps dispatcher same holding _ _ retOk
    · exact replyThenTerminate_publishes keeps dispatcher same retOk.1 _ _ retOk.2
    · exact terminate_publishes keeps dispatcher same _ _ _ _

private theorem callHandleEvent_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    {events : Term → Term → Prop} {stateEnter : Bool}
    (keeps : Keeps ok self callbacks invariant events stateEnter) (dispatcher : Dispatcher)
    {server : Server} (same : server.callbacks = callbacks) (sameSelf : server.self = self)
    (modeOk : server.stateEnter = true → stateEnter = true)
    {prevState prevData state data : Term}
    (prevHolding : invariant (.tuple #[prevState, prevData]))
    (holding : invariant (.tuple #[state, data]))
    {callbackEvent current : Event} {restEvents nextEventsR : List Event}
    {timeoutsR : List TimeoutAction} {postpone : Bool} {postponed : List Event}
    {timers : List ActiveTimer} {t0q : List ZeroEntry} {cancelled : List (List Nat)}
    {stateCall : Bool}
    (cbOk : if stateCall then events callbackEvent.type callbackEvent.content
            else stateEnter = true ∧ callbackEvent.type = .atom "enter" ∧ callbackEvent.content = prevState)
    (postponeOk : postpone = true → events current.type current.content)
    (curOk : stateCall = true → events current.type current.content)
    (restOk : ∀ e ∈ restEvents, events e.type e.content)
    (nextEventsOk : ∀ e ∈ nextEventsR, events e.type e.content)
    (timeoutsOk : ∀ t ∈ timeoutsR, TimeoutActionOk (ok.receives self) events t)
    (postponedOk : ∀ e ∈ postponed, events e.type e.content)
    (timersOk : ∀ t ∈ timers, TimerOk events t)
    {next : Term → Term → Phase → Result}
    (cont : ∀ state data phase, invariant (.tuple #[state, data]) →
      PhaseOk (ok.receives self) events invariant stateEnter phase →
      Result.Publishes ok self none (next state data phase)) :
    Result.Publishes ok self none
      (callHandleEvent dispatcher server prevState prevData state data callbackEvent current
        restEvents nextEventsR timeoutsR postpone postponed timers t0q cancelled stateCall next) := by
  let R : Term → Prop := fun returned =>
    if stateCall then EventReturn ok self events invariant state returned
    else EnterReturn ok self events invariant state returned
  have yields : Result.Yields ok self R R
      (GenServer.callback server.callbacks.«handle_event/4»
        (· callbackEvent.type callbackEvent.content state data)) := by
    unfold GenServer.callback
    split
    · rename_i fn found
      rw [same] at found
      cases stateCall with
      | true =>
        simp only [↓reduceIte] at cbOk
        exact Keeps.handleEvent keeps fn found _ _ state data holding cbOk
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at cbOk
        obtain ⟨enabled, hType, hContent⟩ := cbOk
        rw [hType, hContent]
        exact Keeps.stateEnter keeps enabled fn found prevState prevData state data prevHolding holding
    · exact .error fun _ h => by cases h
  unfold callHandleEvent
  dsimp only
  refine (Result.Yields.tryWith (returns' := fun _ => True) (throwing' := fun _ => True) yields
    (fun returned retOk => Result.Yields.of_publishes
      (callbackResult_publishes keeps dispatcher same sameSelf modeOk prevHolding holding _
        postponeOk curOk restOk nextEventsOk timeoutsOk postponedOk timersOk cont retOk))
    fun exception thrown => ?_).publishes
  split
  · exact Result.Yields.of_publishes
      (callbackResult_publishes keeps dispatcher same sameSelf modeOk prevHolding holding _
        postponeOk curOk restOk nextEventsOk timeoutsOk postponedOk timersOk cont (thrown _ rfl))
  · exact Result.Yields.of_publishes (terminate_publishes keeps dispatcher same _ _ _ _)

private theorem handleMessage_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    {events : Term → Term → Prop} {stateEnter : Bool}
    (keeps : Keeps ok self callbacks invariant events stateEnter) (dispatcher : Dispatcher)
    {server : Server} (same : server.callbacks = callbacks) (sameSelf : server.self = self)
    (modeOk : server.stateEnter = true → stateEnter = true)
    {state data : Term} (holding : invariant (.tuple #[state, data]))
    {postponed : List Event} {timers : List ActiveTimer} {cancelled : List (List Nat)}
    (postponedOk : ∀ e ∈ postponed, events e.type e.content)
    (timersOk : ∀ t ∈ timers, TimerOk events t)
    {next : Term → Term → Phase → Result}
    (cont : ∀ state data phase, invariant (.tuple #[state, data]) →
      PhaseOk (ok.receives self) events invariant stateEnter phase →
      Result.Publishes ok self none (next state data phase))
    {discard : List (List Nat) → Result}
    (discardOk : ∀ c, Result.Publishes ok self none (discard c))
    (sender : Sender) {message : Term} (delivered : ok.receives self message) :
    Result.Publishes ok self none
      (handleMessage dispatcher server state data postponed timers cancelled next discard sender message) := by
  have dispatchOk : ∀ (event : Event) (timers' : List ActiveTimer),
      events event.type event.content →
      (∀ t ∈ timers', TimerOk events t) →
      Result.Publishes ok self none
        (callHandleEvent dispatcher server state data state data event event [] [] [] false
          postponed timers' [] cancelled true next) :=
    fun event timers' evOk tmrsOk =>
      callHandleEvent_publishes (stateCall := true) keeps dispatcher same sameSelf modeOk holding holding
        evOk (fun h => by cases h) (fun _ => evOk)
        (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
        postponedOk tmrsOk cont
  unfold handleMessage
  dsimp only
  split
  · -- system terminate
    refine (Invariably.respond_publishes _ _ _ ?_).bind' fun _ =>
      terminate_publishes keeps dispatcher same _ _ _ _
    intro to tag eq target
    subst eq
    exact Keeps.replies keeps to tag (.atom "ok") target (.inr ⟨_, delivered⟩)
  · exact .error
  · -- EXIT
    split
    · exact terminate_publishes keeps dispatcher same _ _ _ _
    · exact dispatchOk _ timers (Keeps.external keeps (.atom "info") _ delivered) timersOk
  · -- $gen_call
    exact dispatchOk _ timers (Keeps.external keeps (.tuple #[.atom "call", _]) _ delivered) timersOk
  · -- $gen_cast
    exact dispatchOk _ timers (Keeps.external keeps (.atom "cast") _ delivered) timersOk
  · -- timeout
    split
    · rename_i timer found
      obtain ⟨mem, sameKind⟩ := findTimer_mem found
      split
      · exact dispatchOk _ (removeTimer _ timers) (timersOk timer mem _ sameKind)
          (fun t ht => timersOk t (mem_removeTimer ht))
      · split
        · exact discardOk _
        · exact dispatchOk _ timers (Keeps.external keeps (.atom "info") _ delivered) timersOk
    · split
      · exact discardOk _
      · exact dispatchOk _ timers (Keeps.external keeps (.atom "info") _ delivered) timersOk
  · exact dispatchOk _ timers (Keeps.external keeps (.atom "info") _ delivered) timersOk

private theorem received_message {sender : Sender} {message : Term}
    (received : Received ok self (fun _ sender message => some (sender, message)) (some (sender, message))) :
    ok.receives self message := by
  obtain ⟨_, _, message', _, allowed, same⟩ := received (sender, message) rfl
  cases same
  exact allowed

private theorem receiveMessage_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    {events : Term → Term → Prop} {stateEnter : Bool}
    (keeps : Keeps ok self callbacks invariant events stateEnter) (dispatcher : Dispatcher)
    {server : Server} (same : server.callbacks = callbacks) (sameSelf : server.self = self)
    (modeOk : server.stateEnter = true → stateEnter = true)
    {state data : Term} (holding : invariant (.tuple #[state, data]))
    {postponed : List Event} {timers : List ActiveTimer}
    (postponedOk : ∀ e ∈ postponed, events e.type e.content)
    (timersOk : ∀ t ∈ timers, TimerOk events t)
    {next : Term → Term → Phase → Result}
    (cont : ∀ state data phase, invariant (.tuple #[state, data]) →
      PhaseOk (ok.receives self) events invariant stateEnter phase →
      Result.Publishes ok self none (next state data phase)) :
    ∀ fuel cancelled,
      Result.Publishes ok self none
        (receiveMessage dispatcher server state data postponed timers next fuel cancelled)
  | 0, _ => .error
  | fuel + 1, cancelled => by
    unfold receiveMessage
    refine .receive fun reply received => ?_
    split
    · exact handleMessage_publishes keeps dispatcher same sameSelf modeOk holding postponedOk timersOk cont
        (receiveMessage_publishes keeps dispatcher same sameSelf modeOk holding postponedOk timersOk cont fuel)
        _ (received_message received)
    · exact .error

private theorem actT0q_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    {events : Term → Term → Prop} {stateEnter : Bool}
    (keeps : Keeps ok self callbacks invariant events stateEnter) (dispatcher : Dispatcher)
    {server : Server} (same : server.callbacks = callbacks) (sameSelf : server.self = self)
    (modeOk : server.stateEnter = true → stateEnter = true)
    {state data : Term} (holding : invariant (.tuple #[state, data]))
    {postponed : List Event} {timers : List ActiveTimer} {cancelled : List (List Nat)}
    (postponedOk : ∀ e ∈ postponed, events e.type e.content)
    (timersOk : ∀ t ∈ timers, TimerOk events t)
    {next : Term → Term → Phase → Result}
    (cont : ∀ state data phase, invariant (.tuple #[state, data]) →
      PhaseOk (ok.receives self) events invariant stateEnter phase →
      Result.Publishes ok self none (next state data phase)) :
    ∀ t0q,
      Result.Publishes ok self none
        (actT0q dispatcher server state data postponed timers cancelled next t0q)
  | [] =>
    receiveMessage_publishes keeps dispatcher same sameSelf modeOk holding postponedOk timersOk cont _ _
  | entry :: restT0q => by
    unfold actT0q
    split
    · rename_i timer found
      obtain ⟨mem, sameKind⟩ := findTimer_mem found
      split
      · have evOk : events entry.kind timer.message := timersOk timer mem entry.kind sameKind
        exact callHandleEvent_publishes (stateCall := true) (callbackEvent := ⟨entry.kind, timer.message, .timer⟩)
          keeps dispatcher same sameSelf modeOk holding holding
          evOk (fun h => by cases h) (fun _ => evOk)
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
          postponedOk (fun t ht => timersOk t (mem_removeTimer ht)) cont
      · exact actT0q_publishes keeps dispatcher same sameSelf modeOk holding postponedOk timersOk cont restT0q
    · exact actT0q_publishes keeps dispatcher same sameSelf modeOk holding postponedOk timersOk cont restT0q

private theorem act_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    {events : Term → Term → Prop} {stateEnter : Bool}
    (keeps : Keeps ok self callbacks invariant events stateEnter) (dispatcher : Dispatcher)
    {server : Server} (same : server.callbacks = callbacks) (sameSelf : server.self = self)
    (modeOk : server.stateEnter = true → stateEnter = true)
    {state data : Term} (holding : invariant (.tuple #[state, data]))
    {phase : Phase} (phaseOk : PhaseOk (ok.receives self) events invariant stateEnter phase)
    {next : Term → Term → Phase → Result}
    (cont : ∀ state data phase, invariant (.tuple #[state, data]) →
      PhaseOk (ok.receives self) events invariant stateEnter phase →
      Result.Publishes ok self none (next state data phase)) :
    Result.Publishes ok self none (act dispatcher server state data next phase) := by
  cases phase with
  | ready queue postponed timers t0q cancelled =>
    obtain ⟨queueOk, postponedOk, timersOk⟩ := phaseOk
    cases queue with
    | nil =>
      exact actT0q_publishes keeps dispatcher same sameSelf modeOk holding postponedOk timersOk cont t0q
    | cons event restEvents =>
      have evOk : events event.type event.content := queueOk event (.head _)
      exact callHandleEvent_publishes (stateCall := true) keeps dispatcher same sameSelf modeOk holding holding
        evOk (fun h => by cases h) (fun _ => evOk)
        (fun e he => queueOk e (.tail _ he)) (fun _ h => by cases h) (fun _ h => by cases h)
        postponedOk timersOk cont
  | entering prevState prevData current restEvents nextEventsR timeoutsR postpone postponed timers t0q cancelled =>
    obtain ⟨enabled, prevHolding, postponeOk, restOk, nextEventsOk, timeoutsOk, postponedOk, timersOk⟩ := phaseOk
    exact callHandleEvent_publishes (stateCall := false) keeps dispatcher same sameSelf modeOk prevHolding holding
      ⟨enabled, rfl, rfl⟩ postponeOk (fun h => by cases h)
      restOk nextEventsOk timeoutsOk postponedOk timersOk cont

private theorem turn_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    {events : Term → Term → Prop} {stateEnter : Bool}
    (keeps : Keeps ok self callbacks invariant events stateEnter)
    (carries : ∀ argument, ok.iterates self argument ↔ Carries (ok.receives self) events invariant stateEnter argument)
    (dispatcher : Dispatcher) :
    ∀ bound (server : Server) argument,
      server.callbacks = callbacks → server.self = self → (server.stateEnter = true → stateEnter = true) →
      ok.iterates self argument →
      Result.Publishes ok self none (turn dispatcher server bound argument)
  | 0, _, _, _, _, _, _ => .error
  | bound + 1, server, argument, same, sameSelf, modeOk, allowed => by
    obtain ⟨state, data, phase, rfl, holding, phaseOk⟩ := (carries _).1 allowed
    show Result.Publishes ok self none (match Phase.ofTerm phase.toTerm with
      | some phase => act dispatcher server state data (fun state data phase =>
          iterating server.callbacks 0 state data phase (turn dispatcher server bound)) phase
      | none => .error .exhausted)
    rw [phase_ofTerm_toTerm]
    have plain : server.callbacks.settles = none := same ▸ Keeps.unsettled keeps
    have plain' : server.callbacks.recurs = [] := same ▸ Keeps.unrecurring keeps
    simp only [iterating, plain, plain']
    refine act_publishes keeps dispatcher same sameSelf modeOk holding phaseOk
      fun state' data' phase' holding' phaseOk' => ?_
    exact .iterate rfl ((carries _).2 ⟨_, _, _, rfl, holding', phaseOk'⟩)
      fun argument allowed => turn_publishes keeps carries dispatcher bound server argument same sameSelf modeOk allowed

/-- The `gen_statem` loop publishes only what `ok` allows, from `{state, data}`
satisfying `invariant` and a `phase` satisfying `PhaseOk`, when `ok` lets the
server carry `Carries` between loop turns. -/
theorem serve_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    {events : Term → Term → Prop} {stateEnter : Bool}
    (keeps : Keeps ok self callbacks invariant events stateEnter)
    (carries : ∀ argument, ok.iterates self argument ↔ Carries (ok.receives self) events invariant stateEnter argument)
    (dispatcher : Dispatcher) (server : Server)
    (same : server.callbacks = callbacks) (sameSelf : server.self = self)
    (modeOk : server.stateEnter = true → stateEnter = true)
    (state data : Term) (phase : Phase)
    (holding : invariant (.tuple #[state, data]))
    (phaseOk : PhaseOk (ok.receives self) events invariant stateEnter phase) :
    Result.Publishes ok self none (serve dispatcher server state data phase) := by
  unfold serve
  split
  · have plain : server.callbacks.settles = none := same ▸ Keeps.unsettled keeps
    have plain' : server.callbacks.recurs = [] := same ▸ Keeps.unrecurring keeps
    simp only [iterating, plain, plain']
    exact .iterate rfl ((carries _).2 ⟨_, _, _, rfl, holding, phaseOk⟩)
      fun argument allowed => turn_publishes keeps carries dispatcher _ server argument same sameSelf modeOk allowed
  · exact .error

private theorem enter_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    {events : Term → Term → Prop} {stateEnter : Bool}
    (keeps : Keeps ok self callbacks invariant events stateEnter)
    (carries : ∀ argument, ok.iterates self argument ↔ Carries (ok.receives self) events invariant stateEnter argument)
    (dispatcher : Dispatcher) (module : Term) (parent : PID)
    {state data actions : Term} (holding : invariant (.tuple #[state, data]))
    (actionsOk : ActionsOk ok self events true (listify actions)) :
    Result.Publishes ok self none (enter dispatcher module callbacks parent self state data actions) := by
  unfold enter
  split
  · exact .error
  · rename_i actions1 found
    have actions1Ok := actionsOk_appendPostponeFalse actionsOk found
    have resets := resetsPostpone_appendProper found
    have onModeOk : ∀ returned, CallbackModeReturn stateEnter returned →
        Result.Publishes ok self none (match parseCallbackMode returned with
          | .handleEventFunction stateEnter' =>
            let server : Server := ⟨module, callbacks, parent, self, stateEnter'⟩
            let initEvent : Event := ⟨.atom "internal", .atom "init_state", .untracked⟩
            processActions dispatcher server state data state data initEvent [] [] [] false [] [] [] []
              true true none (serve dispatcher server) actions1
          | .stateFunctions _ =>
            .error (Exception.exhaustedBy "gen_statem state_functions callback mode is not modeled")
          | .invalid =>
            terminate dispatcher ⟨module, callbacks, parent, self, false⟩ state data
              (.error (.tuple #[.atom "bad_return_from_callback_mode", returned])) true
          | .improper =>
            .error (.error (.atom "function_clause"))) := by
      intro returned modeRet
      unfold CallbackModeReturn at modeRet
      split
      · rename_i stateEnter' parsed
        rw [parsed] at modeRet
        exact processActions_publishes keeps dispatcher rfl rfl modeRet holding holding none
          (fun s d p hold pOk => serve_publishes keeps carries dispatcher _ rfl rfl modeRet s d p hold pOk)
          actions1Ok [] [] [] false [] [] [] []
          (fun h => by cases h) (fun _ _ => .inr resets)
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
          (fun _ h => by cases h) (fun _ h => by cases h)
      · exact .error
      · exact terminate_publishes keeps dispatcher rfl _ _ _ _
      · exact .error
    have modeYields : Result.Yields ok self (CallbackModeReturn stateEnter) (CallbackModeReturn stateEnter)
        (GenServer.callback callbacks.«callback_mode/0» id) := by
      unfold GenServer.callback
      split
      · rename_i mode found
        exact Keeps.callbackMode keeps mode found
      · exact .error fun _ h => by cases h
    refine (Result.Yields.tryWith (returns' := fun _ => True) (throwing' := fun _ => True) modeYields
      (fun returned ret => Result.Yields.of_publishes (onModeOk returned ret)) fun exception thrown => ?_).publishes
    split
    · exact Result.Yields.of_publishes (onModeOk _ (thrown _ rfl))
    · exact Result.Yields.of_publishes (terminate_publishes keeps dispatcher rfl _ _ _ _)

private theorem initialized_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    {events : Term → Term → Prop} {stateEnter : Bool}
    (keeps : Keeps ok self callbacks invariant events stateEnter)
    (carries : ∀ argument, ok.iterates self argument ↔ Carries (ok.receives self) events invariant stateEnter argument)
    (dispatcher : Dispatcher) (module : Term) (starter : PID) (acks : GenServer.Acks ok starter)
    {returned : Term} (holding : InitReturn ok self events invariant returned) :
    Result.Publishes ok self none (initialized dispatcher module callbacks starter self returned) := by
  have replies : ∀ (tag : Term) (kind : String) (value : Term), kind = "ack" ∨ kind = "nack" →
      Result.Publishes ok self none (GenServer.reply dispatcher starter tag kind value) := by
    intro _ kind _ known
    rcases known with rfl | rfl
    · exact .send (acks _ _).1 .ok
    · exact .send (acks _ _).2 .ok
  unfold initialized
  split
  · exact holds_publishes keeps holding ((replies _ _ _ (by simp)).bind' fun _ =>
      enter_publishes keeps carries dispatcher module starter holding .nil)
  · exact holds_publishes keeps holding.1 ((replies _ _ _ (by simp)).bind' fun _ =>
      enter_publishes keeps carries dispatcher module starter holding.1 holding.2)
  · exact .error
  · exact (replies _ _ _ (by simp)).bind' fun _ => .error
  · exact (replies _ _ _ (by simp)).bind' fun _ => .error
  · split <;> exact .error

/-- A `gen_statem` process publishes only what `ok` allows, when its callbacks
keep `invariant` (which `init/1` establishes) and `ok` allows its starter to
receive its `ack`/`nack` answer. -/
theorem server_publishes {callbacks : Callbacks} {invariant : Term → Prop}
    {events : Term → Term → Prop} {stateEnter : Bool}
    (keeps : Keeps ok self callbacks invariant events stateEnter)
    (carries : ∀ argument, ok.iterates self argument ↔ Carries (ok.receives self) events invariant stateEnter argument)
    (dispatcher : Dispatcher) (module argument : Term)
    (init : Result.Yields ok self (InitReturn ok self events invariant) (InitReturn ok self events invariant)
      (GenServer.callback callbacks.«init/1» (· argument)))
    (starter : PID) (acks : GenServer.Acks ok starter) (parent ancestors : Term) :
    Result.Publishes ok self none (server dispatcher module callbacks argument starter parent ancestors) := by
  unfold server
  refine .get fun env pid recorded => .set recorded ?_
  rw [pid]
  unfold server.initializing
  refine (Result.Yields.tryWith (returns' := fun _ => True) (throwing' := fun _ => True) init
    (fun _ returned => Result.Yields.of_publishes (initialized_publishes keeps carries dispatcher module starter acks returned))
    fun exception thrown => ?_).publishes
  split
  · exact Result.Yields.of_publishes (initialized_publishes keeps carries dispatcher module starter acks (thrown _ rfl))
  · split
    · exact .error fun _ _ => trivial
    · exact Result.Yields.of_publishes ((.send (acks _ _).2 .ok : Result.Publishes ok self none _).bind' fun _ => .error)
  · split
    · exact .error fun _ _ => trivial
    · exact Result.Yields.of_publishes ((.send (acks _ _).2 .ok : Result.Publishes ok self none _).bind' fun _ => .error)
  · exact .error fun _ _ => trivial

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
    Result.Childless ok self (GenServer.flushExit dispatcher child) := by
  unfold GenServer.flushExit
  refine Result.Childless.bind ?_ fun _ => .receive fun _ _ => .ok
  unfold «unlink/1»
  exact .request (fun _ states => by cases states) (fun _ _ sent => by cases sent) (fun _ _ same => by cases same) fun _ => .ok

private theorem awaitDown_childless (monitor : List Nat) (child : PID) :
    Result.Childless ok self (GenServer.awaitDown monitor child) := by
  unfold GenServer.awaitDown
  refine .receive fun reply _ => ?_
  split
  · exact .ok
  · exact .error

private theorem result_bind_eq {β γ : Type} (code : Result β) (next : β → Result γ) :
    Result.bind code next = code >>= next := rfl

/-- Starting a `gen_statem` spawns it as the next child of the starter, whose
code publishes only what `ok` allows. -/
theorem start_publishes (dispatcher : Dispatcher) (module : Term) (callbacks : Callbacks) (argument : Term)
    {count : Nat}
    (child : ∀ parent ancestors, Result.Publishes ok (self ++ [count + 1]) none
      (GenStatem.server dispatcher module callbacks argument self parent ancestors))
    {next : Term → Result} (rest : ∀ value, Result.Publishes ok self (some (count + 1)) (next value)) :
    Result.Publishes ok self (some count) (start dispatcher module callbacks argument >>= next) := by
  unfold start
  split
  · refine .get fun env pid _ => ?_
    unfold start.spawning
    simp only [result_bind_eq, bind_assoc]
    refine (processInfo_childless _ _ _).andThen fun name => ?_
    split <;> unfold start.spawned
    all_goals refine .schedule (fun index found => ?_) fun childPid => .receive fun reply _ => ?_
    all_goals first
      | (cases found _ rfl
         rw [pid]
         exact child _ _)
      | (simp only [Option.map_some, result_bind_eq]
         rcases reply with _ | (value | value | reason)
         · exact .error
         · simp only [bind_assoc]
           exact (demonitor_childless _ _ _).andThen fun _ => rest _
         · simp only [bind_assoc]
           exact (flushExit_childless _ _).andThen fun _ => (awaitDown_childless _ _).andThen fun _ => rest _
         · simp only [bind_assoc]
           exact (flushExit_childless _ _).andThen fun _ => rest _)
  · exact .error

/-! ### Client BIF helper `Publishes` lemmas -/

/-- `GenStatem.doForProc` and `GenServer.doForProc` resolve to the same PID
whenever either returns `.ok (.pid pid)`. -/
theorem doForProc_eq_genServer {server : Term} {pid : PID}
    (found : GenServer.doForProc server = .ok (.pid pid)) :
    GenStatem.doForProc server = .ok (.pid pid) := by
  fun_induction GenServer.doForProc server <;> simp_all [GenStatem.doForProc]

/-- Wrapping a `gen:call/4` computation in `statemCallCaught` preserves
`Result.Publishes`. -/
theorem statemCallCaught_publishes {call : Result} (publishes : Result.Publishes ok self none call)
    (arguments : List Term) :
    Result.Publishes ok self none (statemCallCaught call arguments) := by
  unfold statemCallCaught
  refine (Result.Yields.tryWith (returns := fun _ => True) (throwing := fun _ => True)
    (returns' := fun _ => True) (throwing' := fun _ => True)
    (Result.Yields.of_publishes publishes)
    (fun _ _ => by split <;> first | exact .ok trivial | exact .error fun _ _ => trivial)
    fun _ _ => by split <;> exact .error fun _ _ => trivial).publishes

/-- `gen:call/4` (`GenServer.genCall`) publishes only what `ok` allows, when
`ok` allows the target process (`GenStatem.doForProc`) to receive the labelled
call. -/
theorem genCall_publishes (dispatcher : Dispatcher) (server label request timeout : Term)
    (allowed : ∀ pid tag, GenStatem.doForProc server = .ok (.pid pid) → GenServer.CallTag tag →
      ok.receives pid (.tuple #[label, .tuple #[.pid self, tag], request])) :
    Result.Publishes ok self none (GenServer.genCall dispatcher server label request timeout) := by
  have process : Result.Publishes ok self none (GenServer.genCall.callProcess dispatcher server label request timeout) := by
    unfold GenServer.genCall.callProcess
    split
    · rename_i pid found
      exact Invariably.doCall_publishes dispatcher pid label request timeout fun tag called =>
        allowed pid tag (doForProc_eq_genServer found) called
    · exact .error
    · exact .error
  unfold GenServer.genCall
  split
  · split
    · exact process
    · exact .error
  · exact process
  · exact .error

/-- Sending a list of `{reply, From, Reply}` actions via `replyActions`
(`gen_statem:reply/1`) publishes only what `ok` allows. -/
theorem replyActions_publishes (dispatcher : Dispatcher) (plain : dispatcher.histories = false)
    {replies : Term} (allowed : ReplyActionsOk ok replies) :
    Result.Publishes ok self none (replyActions dispatcher replies) := by
  induction allowed with
  | nil => exact .ok
  | @reply from' reply rest okReply _ ih =>
    unfold replyActions
    split
    · rename_i eq; cases eq
    · rename_i to tag r _ eq
      cases eq
      exact (Invariably.respondRecorded_yields (throwing := fun _ => True) dispatcher plain
        (.tuple #[to, tag]) reply okReply).publishes.bind' fun _ => ih
    · exact .error
  | @bad action rest notReply =>
    unfold replyActions
    split
    · rename_i eq; cases eq
    · rename_i to tag r _ eq
      cases eq
      exact absurd rfl (notReply (.tuple #[to, tag]) r)
    · exact .error
  | @improper tail notNil notCons =>
    unfold replyActions
    cases tail with
    | nil => exact absurd rfl notNil
    | cons h t => exact absurd rfl (notCons h t)
    | _ => exact .error

/-- Stopping a process via `GenServer.procStop` (`gen_statem:stop/1,3`)
publishes only what `ok` allows, when `ok` allows the target process to receive
`{system, {self, Tag}, {terminate, Reason}}`. -/
theorem procStop_publishes (dispatcher : Dispatcher) (process : PID) (reason : Term)
    (allowed : ∀ tag, GenServer.CallTag tag →
      ok.receives process (.tuple #[.atom "system", .tuple #[.pid self, tag],
        .tuple #[.atom "terminate", reason]])) :
    Result.Publishes ok self none (GenServer.procStop dispatcher process reason) := by
  have monitorOk : Result.Publishes ok self none («monitor/2» dispatcher (.atom "process") (.pid process)) := by
    unfold «monitor/2»
    exact .request (fun _ states => by cases states) (fun _ _ sent => by cases sent)
      (fun _ _ same => by cases same) fun _ => .ok
  have demonitorOk : ∀ monitor flush, Result.Publishes ok self none («demonitor/2» dispatcher monitor flush) := by
    intro monitor flush
    unfold «demonitor/2»
    split
    · exact .request (fun _ states => by cases states) (fun _ _ sent => by cases sent)
        (fun _ _ same => by cases same) fun _ => .ok
    · exact .error
  have stopWithOk : ∀ monitor reference, Result.Publishes ok self none
      (GenServer.procStop.stopWith dispatcher process reason monitor reference) := by
    intro monitor reference
    unfold GenServer.procStop.stopWith
    dsimp only
    have awaitOk : Result.Publishes ok self none
        (.receive .infinity (fun _ _ message => match message with
          | .tuple ⟨[.atom "DOWN", .reference found, _, _, exited]⟩ =>
            if Concurrent.Kernel.pidEq found reference then some exited else none
          | _ => none) fun
          | some exited =>
            if Term.equalExact (Term.fuel exited reason) exited reason then pure (Term.atom "ok")
            else .error (.exit exited)
          | none => .error .exhausted) := by
      refine .receive fun _ _ => ?_
      split
      · split
        · exact .ok
        · exact .error
      · exact .error
    refine (Result.Yields.tryWith (returns := fun _ => True) (throwing := fun _ => True)
      (returns' := fun _ => True) (throwing' := fun _ => True)
      (Result.Yields.of_publishes (genCall_publishes dispatcher (.pid process) (.atom "system")
        (.tuple #[.atom "terminate", reason]) (.atom "infinity")
        fun pid tag found called => by
          simp only [doForProc, Except.ok.injEq, Term.pid.injEq] at found
          subst found
          exact allowed tag called))
      (fun _ _ => Result.Yields.of_publishes (by split <;> first | exact awaitOk | exact .error))
      fun _ _ => Result.Yields.of_publishes (by
        split
        · exact (demonitorOk _ _).bind' fun _ => .error
        · exact (demonitorOk _ _).bind' fun _ => .error
        · split
          · exact awaitOk
          · exact (demonitorOk _ _).bind' fun _ => .error
        · exact .error)).publishes
  unfold GenServer.procStop
  refine monitorOk.bind' fun monitor => ?_
  split <;> exact stopWithOk _ _

end Lynx.Servers.GenStatem

/-! ### System-level `rootOf` theorems (mixed `GenServer` and `gen_statem`) -/

namespace Lynx.Servers

open Lynx Lynx.Concurrent Lynx.Concurrent.Kernel Lynx.Concurrent.Invariably Erlang.erlang

variable {ok : Allowed} {self : PID}

/-- Per-member specification of what a server carries between loop turns:
a `GenServer`'s invariant, or a `gen_statem`'s invariant, allowed event
predicate, and `state_enter` flag. -/
inductive MemberInvariant where
  | genServer (invariant : Term → Prop)
  | genStatem (invariant : Term → Prop) (events : Term → Term → Prop := fun _ _ => True)
      (stateEnter : Bool := false)

/-- The state invariant carried by a `MemberInvariant`. -/
@[expose] def MemberInvariant.invariant : MemberInvariant → (Term → Prop)
  | .genServer invariant => invariant
  | .genStatem invariant _ _ => invariant

/-- What the server members of a law may carry between the turns of their
loops: each `GenServer` carries `Invariably.Server.Carries`, each `gen_statem` carries
`GenStatem.Carries`, and all other processes may carry anything. -/
@[expose] def membersCarry (specs : List MemberInvariant)
    (receives : PID → Term → Prop := fun _ _ => True)
    (pid : PID) (argument : Term) : Prop :=
  ∀ index spec, specs[index]? = some spec → pid = [index + 1] →
    match spec with
    | .genServer invariant => Invariably.Server.Carries (receives pid) invariant argument
    | .genStatem invariant events stateEnter =>
      GenStatem.Carries (receives pid) events invariant stateEnter argument

/-- What a law over mixed `GenServer` and `gen_statem` members allows its
processes, paralleling `serversAllowed`: each member records only states its
invariant holds of (`serversOk`), carries `membersCarry` between turns, and
receives only messages its predicate holds of besides `EXIT`, `DOWN`, and
replies to callers asked by any member. -/
@[expose] def membersAllowed (specs : List MemberInvariant) (receives : List (Term → Prop)) : Allowed :=
  let message := fun (pid : PID) (message : Term) =>
    ((∃ source reason, message = .tuple #[.atom "EXIT", .pid source, reason]) ∨
      (∃ reference source reason,
        message = .tuple #[.atom "DOWN", .reference reference, .atom "process", .pid source, reason])) ∨
    (∃ (index : Nat) (receive : Term → Prop) (to tag reply : Term), receives[index]? = some receive ∧
      message = .tuple #[tag, reply] ∧
      ((∃ request, receive (.tuple #[.atom "$gen_call", .tuple #[to, tag], request])) ∨
        ∃ reason, receive (.tuple #[.atom "system", .tuple #[to, tag], .tuple #[.atom "terminate", reason]]))) ∨
    ∀ index receive, receives[index]? = some receive → pid = [index + 1] → receive message
  { records := serversOk (specs.map MemberInvariant.invariant)
    receives := message
    exits _ source reason := .inl (.inl ⟨source, reason, rfl⟩)
    downs _ reference source reason := .inl (.inr ⟨reference, source, reason, rfl⟩)
    iterates := membersCarry specs message }

/-- A message every member's predicate holds of, when it is the receiver, is
one `membersAllowed` allows. -/
theorem membersAllowed_receives {specs : List MemberInvariant} {receives : List (Term → Prop)}
    {target : PID} {message : Term}
    (each : ∀ index receive, receives[index]? = some receive → target = [index + 1] → receive message) :
    (membersAllowed specs receives).receives target message :=
  .inr (.inr each)

/-- A call a member is allowed to receive is one its predicate holds of. -/
theorem membersAllowed_call {specs : List MemberInvariant} {receives : List (Term → Prop)}
    {index : Nat} {receive : Term → Prop}
    (found : receives[index]? = some receive) {caller request : Term}
    (received : (membersAllowed specs receives).receives [index + 1]
      (.tuple #[.atom "$gen_call", caller, request])) :
    receive (.tuple #[.atom "$gen_call", caller, request]) := by
  rcases received with (⟨_, _, same⟩ | ⟨_, _, _, same⟩) | ⟨_, _, _, _, _, _, same, _⟩ | each
  · simp at same
  · simp at same
  · simp at same
  · exact each index receive found rfl

/-- `membersAllowed` lets any process receive the replies a member sends the
callers it was asked by (`Invariably.Server.Keeps.replies` / `GenStatem.Keeps.replies`). -/
theorem membersAllowed_replies {specs : List MemberInvariant} {receives : List (Term → Prop)}
    {index : Nat} {receive : Term → Prop}
    (found : receives[index]? = some receive) :
    ∀ to tag reply target, GenServer.Asked (membersAllowed specs receives) [index + 1] (.tuple #[to, tag]) →
      (membersAllowed specs receives).receives target (.tuple #[tag, reply]) := by
  intro to tag reply target asked
  refine .inr (.inl ⟨index, receive, to, tag, reply, found, rfl, ?_⟩)
  rcases asked with ⟨request, received⟩ | ⟨reason, received⟩
  · exact .inl ⟨request, membersAllowed_call found received⟩
  · refine .inr ⟨reason, ?_⟩
    rcases received with (⟨_, _, same⟩ | ⟨_, _, _, same⟩) | ⟨_, _, _, _, _, _, same, _⟩ | each
    · simp at same
    · simp at same
    · simp at same
    · exact each index receive found rfl

/-- A message a law's only member's predicate holds of is one `membersAllowed`
allows any process. -/
theorem membersAllowed_single {specs : List MemberInvariant} {receive : Term → Prop} {target : PID}
    {message : Term} (holds : receive message) :
    (membersAllowed specs [receive]).receives target message :=
  membersAllowed_receives fun index _ found _ => by
    match index, found with
    | 0, found =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      exact holds

/-- A `GenServer` member carries `Invariably.Server.Carries` under `membersCarry`. -/
theorem membersCarry_genServer {specs : List MemberInvariant} {index : Nat} {invariant : Term → Prop}
    (found : specs[index]? = some (.genServer invariant))
    (iterates : ok.iterates = membersCarry specs ok.receives := by rfl) (argument : Term) :
    ok.iterates [index + 1] argument ↔ Invariably.Server.Carries (ok.receives [index + 1]) invariant argument := by
  rw [iterates]
  constructor
  · intro carried
    exact carried index (.genServer invariant) found rfl
  · intro carried index' spec found' same
    simp only [List.cons.injEq, and_true, Nat.add_right_cancel_iff] at same
    subst same
    rw [found] at found'
    cases found'
    exact carried

/-- A `gen_statem` member carries `GenStatem.Carries` under `membersCarry`. -/
theorem membersCarry_genStatem {specs : List MemberInvariant} {index : Nat}
    {invariant : Term → Prop} {events : Term → Term → Prop} {stateEnter : Bool}
    (found : specs[index]? = some (.genStatem invariant events stateEnter))
    (iterates : ok.iterates = membersCarry specs ok.receives := by rfl) (argument : Term) :
    ok.iterates [index + 1] argument ↔
      GenStatem.Carries (ok.receives [index + 1]) events invariant stateEnter argument := by
  rw [iterates]
  constructor
  · intro carried
    exact carried index (.genStatem invariant events stateEnter) found rfl
  · intro carried index' spec found' same
    simp only [List.cons.injEq, and_true, Nat.add_right_cancel_iff] at same
    subst same
    rw [found] at found'
    cases found'
    exact carried

/-- Processes other than a law's server members may carry anything under
`membersCarry`. -/
theorem membersCarry_other {specs : List MemberInvariant} {receives : PID → Term → Prop} {index : Nat}
    (above : specs.length < index) (suffix : PID) (argument : Term) :
    membersCarry specs receives (index :: suffix) argument := by
  intro index' spec found same
  have bound : index' < specs.length := (List.getElem?_eq_some_iff.mp found).1
  simp only [List.cons.injEq] at same
  omega

/-- A single member (`GenServer` or `gen_statem`) keeps an invariant that
`init/1` establishes, under what `ok` allows of its PID. -/
@[expose] def MemberKeep (ok : Allowed) (self : PID) : Member → Prop
  | .genServer server => ∃ invariant,
      Invariably.Server.Keeps ok self server.callbacks invariant ∧
      (∀ argument, ok.iterates self argument ↔ Invariably.Server.Carries (ok.receives self) invariant argument) ∧
      Result.Yields ok self (Invariably.Server.InitReturn invariant (ok.receives self))
        (Invariably.Server.InitReturn invariant (ok.receives self))
        (GenServer.callback server.callbacks.«init/1» (· server.argument))
  | .genStatem server => ∃ invariant events stateEnter,
      GenStatem.Keeps ok self server.callbacks invariant events stateEnter ∧
      (∀ argument, ok.iterates self argument ↔
        GenStatem.Carries (ok.receives self) events invariant stateEnter argument) ∧
      Result.Yields ok self (GenStatem.InitReturn ok self events invariant)
        (GenStatem.InitReturn ok self events invariant)
        (GenServer.callback server.callbacks.«init/1» (· server.argument))

/-- Every member (`GenServer` and/or `gen_statem`) of a law keeps an invariant,
which `init/1` establishes, under what `ok` allows of its PID, the root's child
in the order of the law's members. -/
@[expose] def MembersKeep (ok : Allowed) (members : List Member) : Prop :=
  ∀ index member, members[index]? = some member → MemberKeep ok [index + 1] member

/-- Proof obligations for a member matched with its `MemberInvariant`. -/
@[expose] def MemberKeeps (ok : Allowed) (self : PID) : Member → MemberInvariant → Prop
  | .genServer server, .genServer invariant =>
      Invariably.Server.Keeps ok self server.callbacks invariant ∧
      Result.Yields ok self (Invariably.Server.InitReturn invariant (ok.receives self))
        (Invariably.Server.InitReturn invariant (ok.receives self))
        (GenServer.callback server.callbacks.«init/1» (· server.argument))
  | .genStatem server, .genStatem invariant events stateEnter =>
      GenStatem.Keeps ok self server.callbacks invariant events stateEnter ∧
      Result.Yields ok self (GenStatem.InitReturn ok self events invariant)
        (GenStatem.InitReturn ok self events invariant)
        (GenServer.callback server.callbacks.«init/1» (· server.argument))
  | _, _ => False

/-- `MembersKeep` for a law whose only server is a `gen_statem`. -/
theorem MembersKeep.singleStatem {server : GenStatem.Spec} {invariant : Term → Prop}
    {events : Term → Term → Prop} {stateEnter : Bool}
    (keeps : GenStatem.Keeps ok [1] server.callbacks invariant events stateEnter)
    (carries : ∀ argument, ok.iterates [1] argument ↔
      GenStatem.Carries (ok.receives [1]) events invariant stateEnter argument)
    (init : Result.Yields ok [1] (GenStatem.InitReturn ok [1] events invariant)
      (GenStatem.InitReturn ok [1] events invariant)
      (GenServer.callback server.callbacks.«init/1» (· server.argument))) :
    MembersKeep ok [.genStatem server] := fun index _ found => by
  match index with
  | 0 =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at found
    subst found
    exact ⟨invariant, events, stateEnter, keeps, carries, init⟩
  | _ + 1 => simp at found

/-- Clients publish only what `ok` allows, when `ok` allows members to record
only their invariants (`serversOk`) and carry `membersCarry`, and every role's
`init/2` and `turn/1` publish only what `ok` allows. -/
theorem ClientsPublish.of_code_members {specs : List MemberInvariant} {servers : Nat}
    {roles : List Role} {turns : Nat}
    (code : ∀ role ∈ roles, ∀ self,
      (∀ found, role.callbacks.«init/2» = some found → ∀ started,
        Result.Publishes ok self none (found started role.argument)) ∧
      (∀ found, role.callbacks.«turn/1» = some found → ∀ state, Result.Publishes ok self none (found state)))
    (records : ok.records = serversOk (specs.map MemberInvariant.invariant) := by rfl)
    (iterates : ∀ pid argument, membersCarry specs ok.receives pid argument → ok.iterates pid argument := by
      first | exact fun _ _ _ => trivial | exact fun _ _ carried => carried)
    (length : specs.length ≤ servers := by simp) :
    ClientsPublish ok servers roles turns := by
  intro role inside index above started
  refine Invariably.Client.publishes _ _ _ _ (fun state => ?_)
    (fun state => iterates _ _ (membersCarry_other (by omega) [] state))
    (fun found same => (code role inside [index]).1 found same started) (code role inside [index]).2
  show ok.records [index] state
  rw [records]
  intro index' invariant found same
  have bound : index' < specs.length := by
    have := (List.getElem?_eq_some_iff.mp found).1
    simpa using this
  simp only [List.cons.injEq, and_true] at same
  omega

/-- Clients publish only what `.ofRecords (serversOk (specs.map MemberInvariant.invariant)) (membersCarry specs)`
allows, whatever their code. -/
theorem ClientsPublish.any_members {specs : List MemberInvariant} {servers : Nat}
    {roles : List Role} {turns : Nat}
    (length : specs.length ≤ servers := by simp) :
    ClientsPublish (.ofRecords (serversOk (specs.map MemberInvariant.invariant)) (membersCarry specs))
      servers roles turns := by
  intro _ _ index above _
  refine Result.Publishes.of_any (fun suffix state index' invariant found same => ?_) (fun _ _ => trivial)
    (fun suffix argument => membersCarry_other (specs := specs) (receives := fun _ _ => True)
      (index := index) (by omega) suffix argument) _
  have bound : index' < specs.length := by
    have := (List.getElem?_eq_some_iff.mp found).1
    simpa using this
  simp only [List.nil_append, List.cons_append, List.cons.injEq] at same
  omega

private theorem genServerStart_publishes (dispatcher : Dispatcher) (module : Term)
    (callbacks : GenServer.Callbacks) (argument : Term) {count : Nat}
    (server : ∀ tag parent ancestors, Result.Publishes ok (self ++ [count + 1]) none
      (GenServer.server dispatcher module callbacks argument self tag parent ancestors))
    {next : Term → Result} (rest : ∀ value, Result.Publishes ok self (some (count + 1)) (next value)) :
    Result.Publishes ok self (some count) (GenServer.start dispatcher module callbacks argument >>= next) := by
  have processInfoChildless : ∀ target item, Result.Childless ok self («process_info/2» dispatcher target item) := by
    intro target item
    unfold «process_info/2»
    split
    · exact .request (fun _ states => by cases states) (fun _ _ sent => by cases sent) (fun _ _ same => by cases same) fun _ => .ok
    · exact .error
    · exact .error
  have demonitorChildless : ∀ ref opts, Result.Childless ok self («demonitor/2» dispatcher ref opts) := by
    intro ref opts
    unfold «demonitor/2»
    split
    · exact .request (fun _ states => by cases states) (fun _ _ sent => by cases sent) (fun _ _ same => by cases same) fun _ => .ok
    · exact .error
  have flushChildless : ∀ child, Result.Childless ok self (GenServer.flushExit dispatcher child) := by
    intro child
    unfold GenServer.flushExit
    refine Result.Childless.bind ?_ fun _ => .receive fun _ _ => .ok
    unfold «unlink/1»
    exact .request (fun _ states => by cases states) (fun _ _ sent => by cases sent) (fun _ _ same => by cases same) fun _ => .ok
  have awaitChildless : ∀ monitor child, Result.Childless ok self (GenServer.awaitDown monitor child) := by
    intro monitor child
    unfold GenServer.awaitDown
    refine .receive fun reply _ => ?_
    split
    · exact .ok
    · exact .error
  have bindEq : ∀ {β γ : Type} (code : Result β) (f : β → Result γ), Result.bind code f = code >>= f :=
    fun _ _ => rfl
  unfold GenServer.start
  refine .get fun env pid recorded => .set recorded ?_
  unfold GenServer.start.spawning
  simp only [bindEq, bind_assoc]
  refine (processInfoChildless _ _).andThen fun name => ?_
  split <;> unfold GenServer.start.spawned
  all_goals refine .schedule (fun index found => ?_) fun child => .receive fun reply _ => ?_
  all_goals first
    | (cases found _ rfl
       rw [pid]
       exact server _ _ _)
    | (simp only [Option.map_some, bindEq]
       rcases reply with _ | (value | value | reason)
       · exact .error
       · simp only [bind_assoc]
         exact (demonitorChildless _ _).andThen fun _ => rest _
       · simp only [bind_assoc]
         exact (flushChildless _).andThen fun _ => (awaitChildless _ _).andThen fun _ => rest _
       · simp only [bind_assoc]
         exact (flushChildless _).andThen fun _ => rest _)

private theorem startMembers_publishes (dispatcher : Dispatcher) :
    ∀ (members : List Member) (offset : Nat),
    (∀ index member, members[index]? = some member →
      match member with
      | Member.genServer server => ∀ tag parent ancestors,
        Result.Publishes ok (self ++ [offset + index + 1]) none
          (GenServer.server dispatcher server.module server.callbacks server.argument self tag parent ancestors)
      | Member.genStatem server => ∀ parent ancestors,
        Result.Publishes ok (self ++ [offset + index + 1]) none
          (GenStatem.server dispatcher server.module server.callbacks server.argument self parent ancestors)) →
    ∀ {next : List (Term × Term) → Result},
    (∀ value, Result.Publishes ok self (some (offset + members.length)) (next value)) →
    Result.Publishes ok self (some offset) (startMembers dispatcher members >>= next)
  | [], offset, _, _, rest => by
    have := rest []
    simp only [List.length_nil, Nat.add_zero] at this
    exact this
  | member :: members, offset, spawned, next, rest => by
    unfold startMembers
    dsimp only
    cases member with
    | genServer server =>
      simp only [bind_assoc]
      refine genServerStart_publishes dispatcher _ _ _ (fun tag parent ancestors => by
        simpa using spawned 0 (.genServer server) rfl tag parent ancestors) fun returned => ?_
      split
      · simp only [bind_assoc]
        refine startMembers_publishes dispatcher members (offset + 1) (fun index m found => ?_) fun value => ?_
        · have h := spawned (index + 1) m (by simpa using found)
          rwa [show offset + (index + 1) + 1 = offset + 1 + index + 1 by omega] at h
        · have h := rest ((Member.name (.genServer server), ‹Term›) :: value)
          rw [List.length_cons, show offset + (members.length + 1) = offset + 1 + members.length by omega] at h
          exact h
      · exact .error
    | genStatem server =>
      simp only [bind_assoc]
      refine GenStatem.start_publishes dispatcher _ _ _ (fun parent ancestors => by
        simpa using spawned 0 (.genStatem server) rfl parent ancestors) fun returned => ?_
      split
      · simp only [bind_assoc]
        refine startMembers_publishes dispatcher members (offset + 1) (fun index m found => ?_) fun value => ?_
        · have h := spawned (index + 1) m (by simpa using found)
          rwa [show offset + (index + 1) + 1 = offset + 1 + index + 1 by omega] at h
        · have h := rest ((Member.name (.genStatem server), ‹Term›) :: value)
          rw [List.length_cons, show offset + (members.length + 1) = offset + 1 + members.length by omega] at h
          exact h
      · exact .error

private theorem spawnRole_publishes' (role : Role) (servers : Term) (turns : Nat) (unlimited : Bool)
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
    refine spawnRole_publishes' role servers turns unlimited clients count (offset + 1) (by omega) fun value => ?_
    rw [show offset + 1 + count = offset + (count + 1) by omega]
    exact rest _

private theorem spawnRoles_publishes' (servers : Term) (turns instances : Nat) (unlimited : Bool)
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
    refine spawnRole_publishes' role servers turns unlimited (clients role (inside _ (.head _))) instances offset
      above fun pids => ?_
    refine spawnRoles_publishes' servers turns instances unlimited clients roles (offset + instances)
      (fun role mem => inside _ (.tail _ mem)) (by omega) fun spawned => ?_
    have := rest ((role.name, pids) :: spawned)
    rw [List.length_cons, show offset + (roles.length + 1) * instances =
      offset + instances + roles.length * instances by rw [Nat.succ_mul]; omega] at this
    exact this

private theorem spawnRoles_starts' (servers : Term) (turns instances : Nat) (unlimited : Bool) :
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
      exact spawnRoles_starts' servers turns 0 unlimited roles
        (next := fun spawned => .ok ((role.name, []) :: spawned) >>= next) fun value => direct _
    | succ count => exact .run (fun _ found => by cases found) (fun _ _ found => by cases found)

private theorem rootOf_publishes (dispatcher : Dispatcher) (members : List Member) (roles : List Role)
    (turns instances : Nat) (publishes : Bool) (ok : Allowed)
    (keeps : MembersKeep ok members) (acks : GenServer.Acks ok [])
    (clients : ClientsPublish ok members.length roles turns) :
    Result.Publishes ok [] (some 0) (rootOf dispatcher members roles turns instances publishes) := by
  unfold rootOf
  refine startMembers_publishes dispatcher _ 0 (fun index member found => ?_) fun started => ?_
  · simp only [Concurrent.Kernel.map_eq, List.getElem?_map, Option.map_eq_some_iff] at found
    obtain ⟨original, found, rfl⟩ := found
    have kept := keeps index original found
    cases original with
    | genServer server =>
      obtain ⟨invariant, kept, carries, init⟩ := kept
      intro tag parent ancestors
      simp only [List.nil_append, Nat.zero_add]
      exact Invariably.Server.publishes (invariant := invariant) (Invariably.Server.Keeps.law kept _) carries
        dispatcher _ _ init _ acks _ _ _
    | genStatem server =>
      obtain ⟨invariant, events, stateEnter, kept, carries, init⟩ := kept
      intro parent ancestors
      simp only [List.nil_append, Nat.zero_add]
      exact GenStatem.server_publishes (invariant := invariant) (GenStatem.Keeps.law kept _) carries
        dispatcher _ _ init _ acks _ _
  · simp only [Concurrent.Kernel.map_eq, List.length_map, Nat.zero_add]
    refine spawnRoles_publishes' (base := members.length) (spawned := roles) _ _ _ _
      (fun role mem index above => clients role mem index above _) roles _ (fun _ mem => mem)
      (Nat.le_refl _) fun spawned => ?_
    split
    · exact .error
    · exact .receive fun _ _ => .ok

private theorem rootOf_starts (dispatcher : Dispatcher) (members : List Member) (roles : List Role)
    (turns instances : Nat) (publishes : Bool) :
    StartsAs [] (rootOf dispatcher members roles turns instances publishes) := by
  unfold rootOf
  cases members with
  | nil =>
    refine spawnRoles_starts' _ _ _ _ roles fun value => ?_
    constructor
    · intro continuation found; dsimp only at found; split at found <;> cases found
    · intro env continuation found; dsimp only at found; split at found <;> cases found
  | cons member members =>
    simp only [Concurrent.Kernel.map_eq, List.map_cons]
    cases member with
    | genServer server =>
      unfold Member.configure startMembers GenServer.start
      refine .get fun env pid => .set (by simpa using pid) (.run (fun _ found => by cases found)
        (fun _ _ found => by cases found))
    | genStatem server =>
      unfold Member.configure startMembers GenStatem.start
      dsimp only
      split
      · refine .get fun env pid => .run (fun _ found => by cases found) (fun _ _ found => by cases found)
      · exact .run (fun _ found => by cases found) (fun _ _ found => by cases found)

/-- In every run of a `rootOf` law (over `GenServer` and/or `gen_statem`
members), every process records and publishes only what `ok` allows, and
receives only messages it allows, when its members keep invariants that `ok`
allows (`MembersKeep`), `ok` allows the root to receive startup answers
(`GenServer.Acks`), and its clients publish only what `ok` allows
(`ClientsPublish`). -/
theorem rootOf_records (dispatcher : Dispatcher) (members : List Member) (roles : List Role)
    (turns instances : Nat) (publishes : Bool) (ok : Allowed)
    (keeps : MembersKeep ok members) (acks : GenServer.Acks ok [])
    (clients : ClientsPublish ok members.length roles turns)
    {elapsed : PID → Nat → Nat} {events : List Event} {state : State}
    {tasks : List (PID × Concurrent.Kernel.Task Term)} {finished : Option (Except Exception Term)}
    {exhausted : Bool}
    (run : Run (.start {} (rootOf dispatcher members roles turns instances publishes) elapsed) events
      (.running state tasks finished exhausted)) :
    state.Publishes ok :=
  Run.publishes (rootOf_publishes dispatcher members roles turns instances publishes ok keeps acks clients)
    (rootOf_starts dispatcher members roles turns instances publishes) (fun _ found => by cases found) run

/-- A `rootOf` law whose members record their states keeps them within their
invariants for any number of clients and turns, when `ok` implies `serversOk`,
the members keep their invariants (`MembersKeep`), startup answers are allowed,
and clients publish only what `ok` allows. -/
theorem invariably_of_members (dispatcher : Dispatcher) (members : List Member) (roles : List Role)
    (turns instances : Nat) (invariants : List (Term → Prop)) (ok : Allowed)
    (implies : ∀ pid state, ok pid state → serversOk invariants pid state)
    (keeps : MembersKeep ok members) (acks : GenServer.Acks ok [])
    (clients : ClientsPublish ok members.length roles turns) :
    invariably invariants (rootOf dispatcher members roles turns instances true) :=
  fun _ _ _ _ _ _ run => (rootOf_records dispatcher members roles turns instances true ok keeps acks clients
    run).weaken implies fun _ _ _ => trivial

/-- A `rootOf` law (`gen_statem` and/or `GenServer` members) keeps its members'
recorded states within `invariants` for any number of clients (whatever their
code) and turns, when each member keeps its `MemberInvariant` and establishes
it in `init/1`. -/
theorem invariably_statem_root (dispatcher : Dispatcher) (members : List Member) (roles : List Role)
    (turns instances : Nat) (invariants : List (Term → Prop)) (specs : List MemberInvariant)
    (length : specs.length = members.length)
    (implies : Stronger (specs.map MemberInvariant.invariant) invariants)
    (keeps : ∀ index member spec, members[index]? = some member → specs[index]? = some spec →
      MemberKeeps (.ofRecords (serversOk (specs.map MemberInvariant.invariant)) (membersCarry specs))
        [index + 1] member spec) :
    invariably invariants (rootOf dispatcher members roles turns instances true) := by
  let ok := Allowed.ofRecords (serversOk (specs.map MemberInvariant.invariant)) (membersCarry specs)
  refine invariably_of_members dispatcher members roles turns instances invariants ok
    (fun _ _ holds => serversOk_mono implies holds) (fun index member found => ?_)
    (fun _ _ => ⟨trivial, trivial⟩) (ClientsPublish.any_members (Nat.le_of_eq length))
  have bound : index < specs.length := by rw [length]; exact (List.getElem?_eq_some_iff.mp found).1
  have specFound : specs[index]? = some specs[index] := List.getElem?_eq_getElem bound
  have hKeep := keeps index member specs[index] found specFound
  match member, hSpec : specs[index] with
  | .genServer _, .genServer invariant =>
    rw [hSpec] at hKeep specFound
    exact ⟨invariant, hKeep.1, membersCarry_genServer specFound, hKeep.2⟩
  | .genStatem _, .genStatem invariant events stateEnter =>
    rw [hSpec] at hKeep specFound
    exact ⟨invariant, events, stateEnter, hKeep.1, membersCarry_genStatem specFound, hKeep.2⟩
  | .genServer _, .genStatem .. | .genStatem _, .genServer _ =>
    rw [hSpec] at hKeep
    exact absurd hKeep id

/-- `invariably_statem_root` specialized to a single `gen_statem` server with
arbitrary clients. -/
theorem invariably_statem_single (dispatcher : Dispatcher) (server : GenStatem.Spec) (roles : List Role)
    (turns instances : Nat) (invariant strong : Term → Prop)
    (events : Term → Term → Prop := fun _ _ => True) (stateEnter : Bool := false)
    (implies : ∀ state, strong state → invariant state)
    (keeps : GenStatem.Keeps
      (.ofRecords (serversOk [strong]) (membersCarry [.genStatem strong events stateEnter]))
      [1] server.callbacks strong events stateEnter)
    (init : Result.Yields
      (.ofRecords (serversOk [strong]) (membersCarry [.genStatem strong events stateEnter]))
      [1]
      (GenStatem.InitReturn (.ofRecords (serversOk [strong]) (membersCarry [.genStatem strong events stateEnter]))
        [1] events strong)
      (GenStatem.InitReturn (.ofRecords (serversOk [strong]) (membersCarry [.genStatem strong events stateEnter]))
        [1] events strong)
      (GenServer.callback server.callbacks.«init/1» (· server.argument))) :
    invariably [invariant] (rootOf dispatcher [.genStatem server] roles turns instances true) :=
  invariably_statem_root dispatcher [.genStatem server] roles turns instances [invariant]
    [.genStatem strong events stateEnter] rfl ⟨implies, trivial⟩ fun index _ _ found found' => by
      match index, found, found' with
      | 0, found, found' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at found found'
        subst found found'
        exact ⟨keeps, init⟩

/-- A `rootOf` law (`gen_statem` and/or `GenServer` members) keeps its members'
recorded states within `invariants` for any number of clients and turns, given
per-member message predicates (`receives`) and client `Publishes` proofs. -/
theorem invariably_statem_of_receives (dispatcher : Dispatcher) (members : List Member) (roles : List Role)
    (turns instances : Nat) (invariants : List (Term → Prop)) (specs : List MemberInvariant)
    (receives : List (Term → Prop))
    (length : specs.length = members.length)
    (implies : Stronger (specs.map MemberInvariant.invariant) invariants)
    (keeps : ∀ index member spec, members[index]? = some member → specs[index]? = some spec →
      MemberKeeps (membersAllowed specs receives) [index + 1] member spec)
    (clients : ∀ role ∈ roles, ∀ self,
      (∀ found, role.callbacks.«init/2» = some found → ∀ started,
        Result.Publishes (membersAllowed specs receives) self none (found started role.argument)) ∧
      (∀ found, role.callbacks.«turn/1» = some found → ∀ state,
        Result.Publishes (membersAllowed specs receives) self none (found state))) :
    invariably invariants (rootOf dispatcher members roles turns instances true) := by
  refine invariably_of_members dispatcher members roles turns instances invariants
    (membersAllowed specs receives) (fun _ _ holds => serversOk_mono implies holds)
    (fun index member found => ?_) (fun _ _ => ⟨?_, ?_⟩)
    (ClientsPublish.of_code_members clients rfl (fun _ _ carried => carried) (Nat.le_of_eq length))
  · have bound : index < specs.length := by rw [length]; exact (List.getElem?_eq_some_iff.mp found).1
    have specFound : specs[index]? = some specs[index] := List.getElem?_eq_getElem bound
    have hKeep := keeps index member specs[index] found specFound
    match member, hSpec : specs[index] with
    | .genServer _, .genServer invariant =>
      rw [hSpec] at hKeep specFound
      exact ⟨invariant, hKeep.1, membersCarry_genServer specFound, hKeep.2⟩
    | .genStatem _, .genStatem invariant events stateEnter =>
      rw [hSpec] at hKeep specFound
      exact ⟨invariant, events, stateEnter, hKeep.1, membersCarry_genStatem specFound, hKeep.2⟩
    | .genServer _, .genStatem .. | .genStatem _, .genServer _ =>
      rw [hSpec] at hKeep
      exact absurd hKeep id
  all_goals exact membersAllowed_receives fun _ _ _ same => by simp at same

/-- `invariably_statem_of_receives` specialized to a single `gen_statem` server
with its stronger invariant `strong`, allowed mailbox messages `receive`,
allowed events `events`, and `state_enter` flag `stateEnter`. -/
theorem invariably_statem_of_receives_single (dispatcher : Dispatcher) (server : GenStatem.Spec)
    (roles : List Role) (turns instances : Nat) (invariant strong receive : Term → Prop)
    (events : Term → Term → Prop := fun _ _ => True) (stateEnter : Bool := false)
    (implies : ∀ state, strong state → invariant state)
    (keeps : GenStatem.Keeps (membersAllowed [.genStatem strong events stateEnter] [receive])
      [1] server.callbacks strong events stateEnter)
    (init : Result.Yields (membersAllowed [.genStatem strong events stateEnter] [receive]) [1]
      (GenStatem.InitReturn (membersAllowed [.genStatem strong events stateEnter] [receive]) [1] events strong)
      (GenStatem.InitReturn (membersAllowed [.genStatem strong events stateEnter] [receive]) [1] events strong)
      (GenServer.callback server.callbacks.«init/1» (· server.argument)))
    (clients : ∀ role ∈ roles, ∀ self,
      (∀ found, role.callbacks.«init/2» = some found → ∀ started,
        Result.Publishes (membersAllowed [.genStatem strong events stateEnter] [receive]) self none
          (found started role.argument)) ∧
      (∀ found, role.callbacks.«turn/1» = some found → ∀ state,
        Result.Publishes (membersAllowed [.genStatem strong events stateEnter] [receive]) self none
          (found state))) :
    invariably [invariant] (rootOf dispatcher [.genStatem server] roles turns instances true) :=
  invariably_statem_of_receives dispatcher [.genStatem server] roles turns instances [invariant]
    [.genStatem strong events stateEnter] [receive] rfl ⟨implies, trivial⟩
    (fun index _ _ found found' => by
      match index, found, found' with
      | 0, found, found' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at found found'
        subst found found'
        exact ⟨keeps, init⟩) clients

end Lynx.Servers

end
