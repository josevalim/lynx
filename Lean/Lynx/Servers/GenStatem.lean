module

public import Lynx.Servers.GenServer

public section

/-! Generic state machines (`gen_statem`) modeled from OTP 28's `gen_statem.erl`
and `proc_lib.erl`, supporting `handle_event_function` callback mode (with or
without `state_enter`). `state_functions` and dynamic callback module switching
are not yet modeled and raise `Exception.exhaustedBy`.

The starter and server reuse the `proc_lib` startup protocol, history
collection, and reply machinery of `Lynx.Servers.GenServer`. Each callback
invocation (`handle_event/4`, including `state_enter`, internal `next_event`s,
replayed postponed events, and zero-duration timeouts) runs as one turn of the
server loop (`Request.iterate`), exposing `{State, Data}` as the server's
observable state. -/

namespace Lynx.Servers.GenStatem

open Lynx Erlang.erlang

/-- The callbacks of a `gen_statem` module the model uses, or `none` when the
module does not define them. -/
structure Callbacks where
  «callback_mode/0» : Option Result := none
  «init/1» : Option (Term → Result) := none
  «handle_event/4» : Option (Term → Term → Term → Term → Result) := none
  «terminate/3» : Option (Term → Term → Term → Result) := none
  /-- Not a callback: a law's invariant of the server's `{State, Data}` and
  history (`holds`). -/
  invariant : Option (Term → Term → Result) := none
  /-- Not a callback: what a law states `{State, Data}` and history settle
  into (`eventually_always`). -/
  settles : Option (Term → Term → Result) := none
  /-- Not a callback: what a law states `{State, Data}` and history return to
  again and again (`infinitely_often`). -/
  recurs : List (Term → Term → Result) := []
  /-- Not a callback: whether the server records `{State, Data}` for a law's
  final checks. -/
  publishes : Bool := false
  /-- Not a callback: whether the server keeps its history. -/
  histories : Bool := false
  /-- Not a callback: whether the callback module exports `format_status/1` or
  `format_status/2`, when known statically at translation time (`none` falls
  back to `dispatcher.exports`). -/
  hasFormatStatus : Option Bool := none
  /-- Not a callback: the law's collector of the server's history, if any. -/
  collector : Option GenServer.Collector := none

/-- Specification of a `gen_statem` server in a `server_law`. -/
structure Spec where
  name : Term
  module : Term
  callbacks : Callbacks
  argument : Term

/-- Static parameters of a running `gen_statem` (`#params{}` in OTP). -/
structure Server where
  module : Term
  callbacks : Callbacks
  parent : PID
  self : PID
  stateEnter : Bool

/-- View a `GenStatem.Callbacks`'s instrumentation fields as a
`GenServer.Callbacks` so history collection, invariant checking, and state
recording reuse `GenServer.holds` directly. -/
@[expose] def Callbacks.instrumentation (callbacks : Callbacks) : GenServer.Callbacks :=
  { invariant := callbacks.invariant
    settles := callbacks.settles
    recurs := callbacks.recurs
    publishes := callbacks.publishes
    histories := callbacks.histories
    collector := callbacks.collector }

/-- Check invariants, collect history, and record `{State, Data}` using
`GenServer.holds`. -/
@[expose] def holds (callbacks : Callbacks) (state data : Term) (event : Option Term)
    (next : Result) : Result :=
  GenServer.holds callbacks.instrumentation (.tuple #[state, data]) event next

/-! ### Events, timers, and transition state -/

/-- A queued `gen_statem` event, keeping its sender for history tracking. -/
structure Event where
  type : Term
  content : Term
  sender : Sender

/-- An active timer in the `gen_statem` timer table (`#state.timers` in OTP).
`isZero` is `true` for zero-duration timers queued in `t0q` (which have no
kernel timer in `Concurrent.State.timers`), and `false` for kernel timers
started with `Request.startTimer`. -/
structure ActiveTimer where
  kind : Term
  ref : List Nat
  message : Term
  isZero : Bool

/-- A pending zero-duration timeout in `#state.t0q`. -/
structure ZeroEntry where
  kind : Term
  ref : List Nat

/-- A parsed timeout action collected during `loop_actions_list`. -/
inductive TimeoutSpec where
  | cancel
  | update (message : Term)
  | relative (duration : Int) (message : Term)
  | absolute (duration : Int) (message : Term)

/-- A timeout action paired with its timeout event type (`timeout`,
`state_timeout`, or `{timeout, Name}`). -/
structure TimeoutAction where
  kind : Term
  spec : TimeoutSpec

/-- What the next turn of the `gen_statem` loop executes: either ready to
dispatch the next queued/t0q/mailbox event, or running a `state_enter` callback
with the transition state accumulated so far. -/
inductive Phase where
  | ready
      (queue : List Event)
      (postponed : List Event)
      (timers : List ActiveTimer)
      (t0q : List ZeroEntry)
      (cancelled : List (List Nat))
  | entering
      (prevState : Term)
      (prevData : Term)
      (current : Event)
      (restEvents : List Event)
      (nextEventsR : List Event)
      (timeoutsR : List TimeoutAction)
      (postpone : Bool)
      (postponed : List Event)
      (timers : List ActiveTimer)
      (t0q : List ZeroEntry)
      (cancelled : List (List Nat))

/-! ### Encoding loop phases as terms for `Request.iterate` -/

@[expose] def senderToTerm : Sender → Term
  | .process pid => .pid pid
  | .timer => .atom "timer"
  | .untracked => .nil

@[expose] def senderOfTerm : Term → Option Sender
  | .pid pid => some (.process pid)
  | .atom "timer" => some .timer
  | .nil => some .untracked
  | _ => none

@[expose] def Event.toTerm (event : Event) : Term :=
  .tuple #[event.type, event.content, senderToTerm event.sender]

@[expose] def Event.ofTerm : Term → Option Event
  | .tuple ⟨[type, content, sender]⟩ =>
    (senderOfTerm sender).map fun sender => ⟨type, content, sender⟩
  | _ => none

@[expose] def ActiveTimer.toTerm (timer : ActiveTimer) : Term :=
  .tuple #[timer.kind, .reference timer.ref, timer.message,
    if timer.isZero then .atom "true" else .atom "false"]

@[expose] def ActiveTimer.ofTerm : Term → Option ActiveTimer
  | .tuple ⟨[kind, .reference ref, message, .atom "true"]⟩ => some ⟨kind, ref, message, true⟩
  | .tuple ⟨[kind, .reference ref, message, .atom "false"]⟩ => some ⟨kind, ref, message, false⟩
  | _ => none

@[expose] def ZeroEntry.toTerm (entry : ZeroEntry) : Term :=
  .tuple #[entry.kind, .reference entry.ref]

@[expose] def ZeroEntry.ofTerm : Term → Option ZeroEntry
  | .tuple ⟨[kind, .reference ref]⟩ => some ⟨kind, ref⟩
  | _ => none

@[expose] def TimeoutAction.toTerm (entry : TimeoutAction) : Term :=
  match entry.spec with
  | .cancel => .tuple #[.atom "cancel", entry.kind]
  | .update message => .tuple #[.atom "update", entry.kind, message]
  | .relative duration message => .tuple #[.atom "rel", entry.kind, .integer duration, message]
  | .absolute duration message => .tuple #[.atom "abs", entry.kind, .integer duration, message]

@[expose] def TimeoutAction.ofTerm : Term → Option TimeoutAction
  | .tuple ⟨[.atom "cancel", kind]⟩ => some ⟨kind, .cancel⟩
  | .tuple ⟨[.atom "update", kind, message]⟩ => some ⟨kind, .update message⟩
  | .tuple ⟨[.atom "rel", kind, .integer duration, message]⟩ => some ⟨kind, .relative duration message⟩
  | .tuple ⟨[.atom "abs", kind, .integer duration, message]⟩ => some ⟨kind, .absolute duration message⟩
  | _ => none

@[expose] def encodeList {α : Type} (encode : α → Term) : List α → Term
  | [] => .nil
  | head :: tail => .cons (encode head) (encodeList encode tail)

@[expose] def decodeList {α : Type} (decode : Term → Option α) : Term → Option (List α)
  | .nil => some []
  | .cons head tail => do
    let head ← decode head
    let tail ← decodeList decode tail
    some (head :: tail)
  | _ => none

@[expose] def refOfTerm : Term → Option (List Nat)
  | .reference ref => some ref
  | _ => none

@[expose] def Phase.toTerm : Phase → Term
  | .ready queue postponed timers t0q cancelled =>
    .tuple #[.atom "ready", encodeList Event.toTerm queue, encodeList Event.toTerm postponed,
      encodeList ActiveTimer.toTerm timers, encodeList ZeroEntry.toTerm t0q,
      encodeList Term.reference cancelled]
  | .entering prevState prevData current restEvents nextEventsR timeoutsR postpone postponed timers t0q cancelled =>
    .tuple #[.atom "entering", prevState, prevData, current.toTerm,
      encodeList Event.toTerm restEvents, encodeList Event.toTerm nextEventsR,
      encodeList TimeoutAction.toTerm timeoutsR,
      if postpone then .atom "true" else .atom "false",
      encodeList Event.toTerm postponed, encodeList ActiveTimer.toTerm timers,
      encodeList ZeroEntry.toTerm t0q, encodeList Term.reference cancelled]

@[expose] def Phase.ofTerm : Term → Option Phase
  | .tuple ⟨[.atom "ready", queue, postponed, timers, t0q, cancelled]⟩ => do
    let queue ← decodeList Event.ofTerm queue
    let postponed ← decodeList Event.ofTerm postponed
    let timers ← decodeList ActiveTimer.ofTerm timers
    let t0q ← decodeList ZeroEntry.ofTerm t0q
    let cancelled ← decodeList refOfTerm cancelled
    some (.ready queue postponed timers t0q cancelled)
  | .tuple ⟨[.atom "entering", prevState, prevData, current, restEvents, nextEventsR,
      timeoutsR, postpone, postponed, timers, t0q, cancelled]⟩ => do
    let current ← Event.ofTerm current
    let restEvents ← decodeList Event.ofTerm restEvents
    let nextEventsR ← decodeList Event.ofTerm nextEventsR
    let timeoutsR ← decodeList TimeoutAction.ofTerm timeoutsR
    let postpone ← match postpone with
      | .atom "true" => some true
      | .atom "false" => some false
      | _ => none
    let postponed ← decodeList Event.ofTerm postponed
    let timers ← decodeList ActiveTimer.ofTerm timers
    let t0q ← decodeList ZeroEntry.ofTerm t0q
    let cancelled ← decodeList refOfTerm cancelled
    some (.entering prevState prevData current restEvents nextEventsR timeoutsR postpone postponed timers t0q cancelled)
  | _ => none

/-! ### Term predicates matching OTP's `gen_statem.erl` -/

/-- Exact equality of two terms (`=:=`). -/
@[expose] def exactEq (left right : Term) : Bool :=
  Term.equalExact (Term.fuel left right) left right

/-- `timeout_event_type/1` in `gen_statem.erl`. -/
@[expose] def isTimeoutEventType : Term → Bool
  | .atom "timeout" | .atom "state_timeout" | .tuple ⟨[.atom "timeout", _]⟩ => true
  | _ => false

/-- `from/1` in `gen_statem.erl`: `{Pid, _Tag}` where `is_pid(Pid)`. -/
@[expose] def isFrom : Term → Bool
  | .tuple ⟨[.pid _, _]⟩ => true
  | _ => false

/-- `event_type/1` in `gen_statem.erl`. -/
@[expose] def isEventType : Term → Bool
  | .tuple ⟨[.atom "call", from']⟩ => isFrom from'
  | .atom "cast" | .atom "info" | .atom "internal" => true
  | other => isTimeoutEventType other

/-- `listify/1` in `gen_statem.erl`. -/
@[expose] def listify : Term → Term
  | .nil => .nil
  | .cons head tail => .cons head tail
  | item => .cons item .nil

/-- Append `tail` to a proper list, returning `none` for an improper list (which
raises `badarg` in OTP's `listify(Actions) ++ [{postpone, false}]`). -/
@[expose] def appendProper (tail : Term) : Term → Option Term
  | .nil => some tail
  | .cons head rest => (appendProper tail rest).map (.cons head)
  | _ => none

/-- Parsed `callback_mode/0` return value. -/
inductive CallbackMode where
  | handleEventFunction (stateEnter : Bool)
  | stateFunctions (stateEnter : Bool)
  | invalid
  | improper

/-- Parse `callback_mode/0` result as `gen_statem:callback_mode_result/6` does:
last mode atom wins, `state_enter` sets the flag, an invalid list element or
missing mode returns `.invalid` (calling `terminate/3`), and an improper tail
reached after valid entries returns `.improper` (raising `function_clause`
without calling `terminate/3`). -/
@[expose] def parseCallbackMode (returned : Term) : CallbackMode :=
  go (listify returned) none false
where
  go : Term → Option Bool → Bool → CallbackMode
    | .nil, some true, stateEnter => .handleEventFunction stateEnter
    | .nil, some false, stateEnter => .stateFunctions stateEnter
    | .nil, none, _ => .invalid
    | .cons (.atom "handle_event_function") rest, _, stateEnter => go rest (some true) stateEnter
    | .cons (.atom "state_functions") rest, _, stateEnter => go rest (some false) stateEnter
    | .cons (.atom "state_enter") rest, mode, _ => go rest mode true
    | .cons _ _, _, _ => .invalid
    | _, _, _ => .improper

/-! ### Timer table helpers (using `Term.equalExact`, never `Term.compare`) -/

/-- Find an active timer by its timeout event type (`timeout`, `state_timeout`,
or `{timeout, Name}`). -/
@[expose] def findTimer (kind : Term) : List ActiveTimer → Option ActiveTimer
  | [] => none
  | timer :: rest => if exactEq timer.kind kind then some timer else findTimer kind rest

/-- Remove an active timer by its timeout event type. -/
@[expose] def removeTimer (kind : Term) : List ActiveTimer → List ActiveTimer
  | [] => []
  | timer :: rest =>
    if exactEq timer.kind kind then removeTimer kind rest else timer :: removeTimer kind rest

/-- Update the message of an active timer in place. -/
@[expose] def updateTimerMessage (kind message : Term) : List ActiveTimer → List ActiveTimer
  | [] => []
  | timer :: rest =>
    if exactEq timer.kind kind then { timer with message } :: rest
    else timer :: updateTimerMessage kind message rest

/-- Remove a zero-duration timer entry from `t0q` by its reference. -/
@[expose] def removeZeroRef (ref : List Nat) : List ZeroEntry → List ZeroEntry
  | [] => []
  | entry :: rest =>
    if Concurrent.Kernel.pidEq entry.ref ref then removeZeroRef ref rest
    else entry :: removeZeroRef ref rest

/-- Whether a timeout event type has already been processed in `loop_timeouts`. -/
@[expose] def seenContains (kind : Term) : List Term → Bool
  | [] => false
  | seen :: rest => if exactEq seen kind then true else seenContains kind rest

/-- Whether a cancelled-timer reference list contains `ref`. -/
@[expose] def containsRef (ref : List Nat) : List (List Nat) → Bool
  | [] => false
  | head :: rest => if Concurrent.Kernel.pidEq head ref then true else containsRef ref rest

/-- Remove `ref` from a cancelled-timer reference list. -/
@[expose] def removeRef (ref : List Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | head :: rest =>
    if Concurrent.Kernel.pidEq head ref then removeRef ref rest else head :: removeRef ref rest

/-- Cancel an active timer in the runtime: for a `t0q` timer, remove it from
`t0q`; for a kernel timer, drop it with `Request.dropTimerStatus`, recording
`timer.ref` in `cancelled` only when the timer had already fired (`false`), so
its in-flight `{timeout, Ref, _}` message is ignored when it arrives
(`handleMessage`). -/
@[expose] def cancelActive (timer : ActiveTimer) (timers : List ActiveTimer) (t0q : List ZeroEntry)
    (cancelled : List (List Nat))
    (next : List ActiveTimer → List ZeroEntry → List (List Nat) → Result) : Result :=
  let timers' := removeTimer timer.kind timers
  if timer.isZero then
    next timers' (removeZeroRef timer.ref t0q) cancelled
  else
    .request (.dropTimerStatus timer.ref) fun dropped =>
      match dropped with
      | .atom "true" => next timers' t0q cancelled
      | _ => next timers' t0q (timer.ref :: cancelled)

/-- Cancel the active timer of `kind`, if one is running. -/
@[expose] def cancelKind (kind : Term) (timers : List ActiveTimer) (t0q : List ZeroEntry)
    (cancelled : List (List Nat))
    (next : List ActiveTimer → List ZeroEntry → List (List Nat) → Result) : Result :=
  match findTimer kind timers with
  | some timer => cancelActive timer timers t0q cancelled next
  | none => next timers t0q cancelled

/-- Register a newly started timer of `kind`, cancelling any previous timer of
the same `kind`. -/
@[expose] def registerTimer (timer : ActiveTimer) (timers : List ActiveTimer) (t0q : List ZeroEntry)
    (cancelled : List (List Nat))
    (next : List ActiveTimer → List ZeroEntry → List (List Nat) → Result) : Result :=
  match findTimer timer.kind timers with
  | some old =>
    cancelActive old timers t0q cancelled fun timers' t0q' cancelled' =>
      next (timer :: timers') t0q' cancelled'
  | none => next (timer :: timers) t0q cancelled

/-- Process the reversed list of timeout actions (`loop_timeouts` in OTP),
keeping the last action for each `TimeoutType` (`seen`) and building `t0Events`
in original action order. -/
@[expose] def applyTimeouts (self : PID) (timers : List ActiveTimer) (t0q : List ZeroEntry)
    (cancelled : List (List Nat)) (seen : List Term) (t0Events : List ZeroEntry) :
    List TimeoutAction → (List ActiveTimer → List ZeroEntry → List (List Nat) → Result) → Result
  | [], next => next timers (t0q ++ t0Events) cancelled
  | entry :: rest, next =>
    if seenContains entry.kind seen then
      applyTimeouts self timers t0q cancelled seen t0Events rest next
    else
      let seen' := entry.kind :: seen
      match entry.spec with
      | .cancel =>
        cancelKind entry.kind timers t0q cancelled fun timers' t0q' cancelled' =>
          applyTimeouts self timers' t0q' cancelled' seen' t0Events rest next
      | .update message =>
        match findTimer entry.kind timers with
        | some _ =>
          applyTimeouts self (updateTimerMessage entry.kind message timers) t0q cancelled seen' t0Events rest next
        | none =>
          .get fun env =>
            let ref := env.currentPid ++ [env.refCounter + 1]
            .set { env with refCounter := env.refCounter + 1 } <|
              let timer : ActiveTimer := ⟨entry.kind, ref, message, true⟩
              let t0Events' := ⟨entry.kind, ref⟩ :: t0Events
              applyTimeouts self (timer :: timers) t0q cancelled seen' t0Events' rest next
      | .relative 0 message | .absolute 0 message =>
        .get fun env =>
          let ref := env.currentPid ++ [env.refCounter + 1]
          .set { env with refCounter := env.refCounter + 1 } <|
            let timer : ActiveTimer := ⟨entry.kind, ref, message, true⟩
            let t0Events' := ⟨entry.kind, ref⟩ :: t0Events
            registerTimer timer timers t0q cancelled fun timers' t0q' cancelled' =>
              applyTimeouts self timers' t0q' cancelled' seen' t0Events' rest next
      | .relative duration message =>
        -- `erl_hl_timer.c:parse_timeout_pos` requires `0 ≤ t` and
        -- `ticks(t) + ticks(now - 1) + 1 ≤ ticks(ERTS_MONOTONIC_END)`. With
        -- `ERTS_MONOTONIC_TIME_UNIT ≥ 10^6` (`erl_time.h:248`),
        -- `ERTS_MONOTONIC_TO_MSEC(ERTS_MONOTONIC_END) ≤ (2^63 - 1) / 1000 = 9223372036854775`,
        -- so any larger duration always raises `badarg`. Below that ceiling,
        -- OTP's exact limit depends on the platform's time unit and uptime, so
        -- durations above `2^32 - 1` exhaust as unmodeled.
        if duration < 0 || duration > 9223372036854775 then
          .error (.error (.atom "badarg"))
        else if duration > 4294967295 then
          .error (Exception.exhaustedBy "timers longer than 2^32 - 1 milliseconds are not modeled")
        else
          .get fun env =>
            let ref := env.currentPid ++ [env.refCounter + 1]
            let payload := Term.tuple #[.atom "timeout", .reference ref, entry.kind]
            .request (.startTimer self payload duration.toNat) fun _ =>
              let timer : ActiveTimer := ⟨entry.kind, ref, message, false⟩
              registerTimer timer timers t0q cancelled fun timers' t0q' cancelled' =>
                applyTimeouts self timers' t0q' cancelled' seen' t0Events rest next
      | .absolute duration _ =>
        -- `erl_hl_timer.c:parse_timeout_pos` converts the deadline to internal
        -- monotonic ms and checks `[ERTS_MONOTONIC_BEGIN, ERTS_MONOTONIC_END]`.
        -- Across 32- and 64-bit OTP builds with `ERTS_MONOTONIC_TIME_UNIT ≥ 10^6`
        -- (`erl_time.h:248,295,318`, `erl_time_sup.c:1116`), the external offset
        -- lies in `[-576460752303423, 4294000]` ms (32-bit microsecond clock gives
        -- `((2^32 - 1) / 10^6) * 10^3 = 4294000` ms) and
        -- `ERTS_MONOTONIC_TO_MSEC(ERTS_MONOTONIC_END) ≤ 9223372036854775`, so
        -- deadlines outside `[-576460752303423, 9223372041148775]` always raise
        -- `badarg`.
        if duration < -576460752303423 || duration > 9223372041148775 then
          .error (.error (.atom "badarg"))
        else
          .error (Exception.exhaustedBy "gen_statem absolute timeouts are not modeled")

/-! ### Termination and history events -/

/-- Whether `module` may export `format_status/1` or `format_status/2`, which
OTP invokes during `error_info` on abnormal exits and startup failures. Returns
`false` only when `dispatcher.exports` explicitly confirms both are absent. -/
@[expose] def hasFormatStatus (dispatcher : Dispatcher) (module : Term) : Bool :=
  match module with
  | .atom name =>
    dispatcher.exports name "format_status" 1 != some false ||
    dispatcher.exports name "format_status" 2 != some false
  | _ => false

/-- End the server, as `gen_statem:terminate/7` does: call `terminate/3` (when
defined) with `Reason`, `State`, `Data` — note that unlike `gen_server`,
`gen_statem` passes `Reason` directly without wrapping errors in
`{Reason, Stacktrace}` — then re-raise the original exception (preserving error
vs exit class), or whatever `terminate/3` raised (ignoring throws). When OTP
would invoke `error_info` and the callback module exports `format_status/1` or
`/2`, exhaust as unmodeled so potential formatter side effects are not silently
skipped. -/
@[expose] def terminate (dispatcher : Dispatcher) (server : Server) (state data : Term)
    (exception : Exception) (stacktrace : Bool) : Result := do
  if stacktrace then
    let _ ← «process_info/2» dispatcher (.pid server.self) (.atom "registered_name")
  callTerminate dispatcher server.module server.callbacks state data exception
where
  finish (dispatcher : Dispatcher) (module : Term) (callbacks : Callbacks) (ex : Exception)
      (alwaysReport : Bool) : Result :=
    match ex with
    | .exhausted => .error .exhausted
    | _ =>
      let reports := alwaysReport || match ex.reason with
        | .atom "normal" | .atom "shutdown" | .tuple ⟨[.atom "shutdown", _]⟩ => false
        | _ => true
      if reports && callbacks.hasFormatStatus.getD (hasFormatStatus dispatcher module) then
        .error (Exception.exhaustedBy "format_status callbacks are not modeled")
      else .error ex
  callTerminate (dispatcher : Dispatcher) (module : Term) (callbacks : Callbacks)
      (state data : Term) (exception : Exception) : Result :=
    match callbacks.«terminate/3» with
    | none => finish dispatcher module callbacks exception false
    | some terminate =>
      Result.tryWith (terminate exception.reason state data)
        (fun _ => finish dispatcher module callbacks exception false) fun
        | .throw _ => finish dispatcher module callbacks exception false
        | raised => finish dispatcher module callbacks raised true

/-- Send replies for `{stop_and_reply, Reason, Replies [, NewData]}` before
calling `terminate/3` (`gen_statem:do_reply_then_terminate/8`). -/
@[expose] def replyThenTerminate (dispatcher : Dispatcher) (server : Server) (state data : Term)
    (reason : Term) (event : Term) (replies : Term) : Result :=
  sendReplies replies
where
  sendReplies : Term → Result
    | .nil =>
      holds server.callbacks state data (some event)
        (terminate dispatcher server state data (.exit reason) true)
    | .cons (.tuple ⟨[.atom "reply", from', reply]⟩) rest =>
      if isFrom from' then do
        let _ ← GenServer.respondRecorded { dispatcher with histories := server.callbacks.histories } from' reply
        sendReplies rest
      else
        terminate dispatcher server state data
          (.error (.tuple #[.atom "bad_reply_action_from_state_function",
            .tuple #[.atom "reply", from', reply]])) true
    | .cons bad _ =>
      terminate dispatcher server state data
        (.error (.tuple #[.atom "bad_reply_action_from_state_function", bad])) true
    | _ =>
      -- Improper list tail raises `function_clause` in OTP without calling `terminate/3`.
      .error (.error (.atom "function_clause"))

/-- The history event recorded for a `gen_statem` callback invocation. -/
@[expose] def historyEvent (event : Event) : Term :=
  match event.type with
  | .tuple ⟨[.atom "call", from']⟩ => .tuple #[.atom "noreply_call", event.content, from']
  | .atom "cast" => GenServer.castEvent event.sender event.content
  | .atom "info" => GenServer.received event.sender event.content "info" event.content
  | .atom "enter" => .tuple #[.atom "enter", event.content]
  | .atom "internal" => .tuple #[.atom "internal", event.content]
  | .atom "timeout" => .tuple #[.atom "timeout", event.content]
  | .atom "state_timeout" => .tuple #[.atom "state_timeout", event.content]
  | .tuple ⟨[.atom "timeout", name]⟩ => .tuple #[.tuple #[.atom "timeout", name], event.content]
  | other => .tuple #[other, event.content]

/-! ### Action processing and state transition -/

/-- Complete a state transition after all actions and any `state_enter` calls
have finished (`loop_state_transition`, `loop_keep_state`, `loop_state_change`,
`loop_next_events`, `loop_done` in OTP). -/
@[expose] def finishTransition (server : Server) (prevState nextState newData : Term)
    (current : Event) (restEvents nextEventsR : List Event) (timeoutsR : List TimeoutAction)
    (postpone : Bool) (postponed : List Event) (timers : List ActiveTimer) (t0q : List ZeroEntry)
    (cancelled : List (List Nat)) (next : Term → Term → Phase → Result) : Result :=
  let postponed1 := if postpone then current :: postponed else postponed
  let finish (events : List Event) (postponed2 : List Event) (timers2 : List ActiveTimer)
      (t0q2 : List ZeroEntry) (cancelled2 : List (List Nat)) : Result :=
    let queue := Concurrent.Kernel.foldl (fun acc event => event :: acc) events nextEventsR
    match timeoutsR with
    | [] => next nextState newData (.ready queue postponed2 timers2 t0q2 cancelled2)
    | _ =>
      applyTimeouts server.self timers2 t0q2 cancelled2 [] [] timeoutsR fun timers3 t0q3 cancelled3 =>
        next nextState newData (.ready queue postponed2 timers3 t0q3 cancelled3)
  if exactEq nextState prevState then
    cancelKind (.atom "timeout") timers t0q cancelled fun timers1 t0q1 cancelled1 =>
      finish restEvents postponed1 timers1 t0q1 cancelled1
  else
    let events := Concurrent.Kernel.foldl (fun acc event => event :: acc) restEvents postponed1
    cancelKind (.atom "state_timeout") timers t0q cancelled fun timers1 t0q1 cancelled1 =>
      cancelKind (.atom "timeout") timers1 t0q1 cancelled1 fun timers2 t0q2 cancelled2 =>
        finish events [] timers2 t0q2 cancelled2

/-- Parse a single timeout action when `Action` is not a reply, hibernate,
postpone, next_event, or callback-module action. Returns `none` when the action
is invalid, so `processActions` terminates with
`{bad_action_from_state_function, Action}`.

In OTP 28.3 and OTP 29 (`maint-29` / `master`), two upstream bugs affect
four-tuple timeout actions:
1. `loop_actions_list/13` (`gen_statem.erl:4112-4135`) handles `error` from
   `parse_timeout_opts_abs/1` but lacks a catch-all `_ ->` clause, so a valid
   empty option list with an invalid time (e.g. `{state_timeout, -1, msg, []}`)
   crashes with `{case_clause, false}` without calling `terminate/3`
   (erlang/otp#12424).
2. `parse_timeout_opts_abs/2` (`gen_statem.erl:4815`) reuses the bound variable
   `Opts` as the tail pattern `[{abs, Abs_1} | Opts]`, rejecting non-empty
   multi-option lists such as `[{abs, false}, {abs, true}]` (erlang/otp#12425).

Following `AGENTS.md`, this models the intended OTP behavior: valid `{abs, Bool}`
option lists are parsed with last-wins semantics via `GenServer.absolute`, and
any invalid time or option reports `{bad_action_from_state_function, Action}`
through `terminate/3`. -/
@[expose] def parseTimeoutAction : Term → Option TimeoutAction
  | .tuple ⟨[timeoutType, time, msg, opts]⟩ =>
    if !isTimeoutEventType timeoutType then none else
    match GenServer.absolute false (listify opts) with
    | none => none
    | some true =>
      match time with
      | .atom "infinity" => some ⟨timeoutType, .cancel⟩
      | .integer duration => some ⟨timeoutType, .absolute duration msg⟩
      | _ => none
    | some false =>
      match time with
      | .atom "infinity" => some ⟨timeoutType, .cancel⟩
      | .integer duration => if duration ≥ 0 then some ⟨timeoutType, .relative duration msg⟩ else none
      | _ => none
  | .tuple ⟨[timeoutType, time, msg]⟩ =>
    if !isTimeoutEventType timeoutType then none else
    match time with
    | .atom "update" => some ⟨timeoutType, .update msg⟩
    | .atom "infinity" => some ⟨timeoutType, .cancel⟩
    | .integer duration => if duration ≥ 0 then some ⟨timeoutType, .relative duration msg⟩ else none
    | _ => none
  | .tuple ⟨[timeoutType, .atom "cancel"]⟩ =>
    if isTimeoutEventType timeoutType then some ⟨timeoutType, .cancel⟩ else none
  | .atom "infinity" => some ⟨.atom "timeout", .cancel⟩
  | .integer duration =>
    if duration ≥ 0 then some ⟨.atom "timeout", .relative duration (.integer duration)⟩ else none
  | _ => none

/-- Process the actions returned by `init/1` or `handle_event/4`, as
`gen_statem:loop_actions_list/12` does. Sends `{reply, From, Reply}` actions in
order, accumulates `nextEventsR`, `timeoutsR`, and `postpone`, then either
checks `holds` (for callbacks) and enters `Phase.entering` (when `callEnter`
and `server.stateEnter`) or finishes the state transition. -/
@[expose] def processActions (dispatcher : Dispatcher) (server : Server)
    (prevState prevData nextState newData : Term) (current : Event) (restEvents : List Event)
    (nextEventsR : List Event) (timeoutsR : List TimeoutAction) (postpone : Bool)
    (postponed : List Event) (timers : List ActiveTimer) (t0q : List ZeroEntry)
    (cancelled : List (List Nat)) (callEnter stateCall : Bool) (recordEvent : Option Term)
    (next : Term → Term → Phase → Result) : Term → Result
  | .nil =>
    let done : Result :=
      if callEnter && server.stateEnter then
        next nextState newData (.entering prevState prevData current restEvents nextEventsR
          timeoutsR postpone postponed timers t0q cancelled)
      else
        finishTransition server prevState nextState newData current restEvents nextEventsR
          timeoutsR postpone postponed timers t0q cancelled next
    match recordEvent with
    | some event => holds server.callbacks nextState newData (some event) done
    | none =>
      if server.callbacks.histories then
        .get fun env =>
          match env.recorded with
          | some (.tuple ⟨[_, _, history, .cons head tail]⟩) => do
            let history ← GenServer.collectFresh server.callbacks.instrumentation history (.cons head tail)
            let stateTerm := Term.tuple #[nextState, newData]
            GenServer.checked server.callbacks.instrumentation stateTerm history
              (.set { env with recorded := some (GenServer.serverRecord stateTerm history .nil) } done)
          | _ => done
      else done
  | .cons action rest =>
    let badAction (tag : String) : Result :=
      terminate dispatcher server nextState newData (.error (.tuple #[.atom tag, action])) true
    let cont (nextEventsR' : List Event) (timeoutsR' : List TimeoutAction) (postpone' : Bool) : Result :=
      processActions dispatcher server prevState prevData nextState newData current restEvents
        nextEventsR' timeoutsR' postpone' postponed timers t0q cancelled callEnter stateCall recordEvent next rest
    match action with
    | .tuple ⟨[.atom "reply", from', reply]⟩ =>
      if isFrom from' then do
        let _ ← GenServer.respondRecorded { dispatcher with histories := server.callbacks.histories } from' reply
        cont nextEventsR timeoutsR postpone
      else badAction "bad_action_from_state_function"
    | .atom "hibernate"
    | .tuple ⟨[.atom "hibernate", .atom "true"]⟩
    | .tuple ⟨[.atom "hibernate", .atom "false"]⟩ =>
      cont nextEventsR timeoutsR postpone
    | .tuple ⟨[.atom "postpone", .atom "false"]⟩ =>
      cont nextEventsR timeoutsR false
    | .tuple ⟨[.atom "postpone", .atom "true"]⟩ =>
      if stateCall then cont nextEventsR timeoutsR true
      else badAction "bad_action_from_state_function"
    | .atom "postpone" =>
      if stateCall then cont nextEventsR timeoutsR true
      else badAction "bad_state_enter_action_from_state_function"
    | .tuple ⟨[.atom "next_event", type, content]⟩ =>
      if stateCall then
        if isEventType type then
          cont (⟨type, content, .untracked⟩ :: nextEventsR) timeoutsR postpone
        else badAction "bad_action_from_state_function"
      else badAction "bad_state_enter_action_from_state_function"
    | .tuple ⟨[.atom "change_callback_module", .atom _]⟩
    | .tuple ⟨[.atom "push_callback_module", .atom _]⟩ =>
      if stateCall then .error (Exception.exhaustedBy "changing callback modules is not modeled")
      else badAction "bad_state_enter_action_from_state_function"
    | _ =>
      match parseTimeoutAction action with
      | some parsed => cont nextEventsR (parsed :: timeoutsR) postpone
      | none => badAction "bad_action_from_state_function"
  | _ =>
    -- Improper action list tail raises `function_clause` in OTP without calling `terminate/3`.
    .error (.error (.atom "function_clause"))

/-- Process the value returned (or thrown) by `handle_event/4`, as
`gen_statem:loop_state_callback_result/11` does. -/
@[expose] def callbackResult (dispatcher : Dispatcher) (server : Server)
    (prevState prevData state data : Term) (current : Event) (restEvents : List Event)
    (nextEventsR : List Event) (timeoutsR : List TimeoutAction) (postpone : Bool)
    (postponed : List Event) (timers : List ActiveTimer) (t0q : List ZeroEntry)
    (cancelled : List (List Nat)) (stateCall : Bool) (event : Term)
    (next : Term → Term → Phase → Result) (returned : Term) : Result :=
  let runActions (nextState newData : Term) (callEnter : Bool) (actions : Term) : Result :=
    processActions dispatcher server prevState prevData nextState newData current restEvents
      nextEventsR timeoutsR postpone postponed timers t0q cancelled callEnter stateCall (some event) next actions
  match returned with
  | .tuple ⟨[.atom "next_state", nextState, newData]⟩ =>
    if exactEq nextState state then runActions state newData false .nil
    else if stateCall then runActions nextState newData true .nil
    else terminate dispatcher server state data
      (.error (.tuple #[.atom "bad_state_enter_return_from_state_function", returned])) true
  | .tuple ⟨[.atom "next_state", nextState, newData, actions]⟩ =>
    if exactEq nextState state then runActions state newData false (listify actions)
    else if stateCall then runActions nextState newData true (listify actions)
    else terminate dispatcher server state data
      (.error (.tuple #[.atom "bad_state_enter_return_from_state_function", returned])) true
  | .tuple ⟨[.atom "keep_state", newData]⟩ =>
    runActions state newData false .nil
  | .tuple ⟨[.atom "keep_state", newData, actions]⟩ =>
    runActions state newData false (listify actions)
  | .atom "keep_state_and_data" =>
    runActions state data false .nil
  | .tuple ⟨[.atom "keep_state_and_data", actions]⟩ =>
    runActions state data false (listify actions)
  | .tuple ⟨[.atom "repeat_state", newData]⟩ =>
    runActions state newData true .nil
  | .tuple ⟨[.atom "repeat_state", newData, actions]⟩ =>
    runActions state newData true (listify actions)
  | .atom "repeat_state_and_data" =>
    runActions state data true .nil
  | .tuple ⟨[.atom "repeat_state_and_data", actions]⟩ =>
    runActions state data true (listify actions)
  | .atom "stop" =>
    holds server.callbacks state data (some event)
      (terminate dispatcher server state data (.exit (.atom "normal")) true)
  | .tuple ⟨[.atom "stop", reason]⟩ =>
    holds server.callbacks state data (some event)
      (terminate dispatcher server state data (.exit reason) true)
  | .tuple ⟨[.atom "stop", reason, newData]⟩ =>
    holds server.callbacks state newData (some event)
      (terminate dispatcher server state newData (.exit reason) true)
  | .tuple ⟨[.atom "stop_and_reply", reason, replies]⟩ =>
    replyThenTerminate dispatcher server state data reason event (listify replies)
  | .tuple ⟨[.atom "stop_and_reply", reason, replies, newData]⟩ =>
    replyThenTerminate dispatcher server state newData reason event (listify replies)
  | _ =>
    terminate dispatcher server state data
      (.error (.tuple #[.atom "bad_return_from_state_function", returned])) true

/-- Invoke `handle_event/4`, turning throws into return values and other
exceptions into `terminate/3` with `{prevState, prevData}` (matching OTP's
`loop_state_callback/11`). -/
@[expose] def callHandleEvent (dispatcher : Dispatcher) (server : Server)
    (prevState prevData state data : Term) (callbackEvent : Event)
    (current : Event) (restEvents : List Event) (nextEventsR : List Event)
    (timeoutsR : List TimeoutAction) (postpone : Bool) (postponed : List Event)
    (timers : List ActiveTimer) (t0q : List ZeroEntry) (cancelled : List (List Nat))
    (stateCall : Bool) (next : Term → Term → Phase → Result) : Result :=
  let event := historyEvent callbackEvent
  let call := GenServer.callback server.callbacks.«handle_event/4»
    (· callbackEvent.type callbackEvent.content state data)
  let onReturn := callbackResult dispatcher server prevState prevData state data
    current restEvents nextEventsR timeoutsR postpone postponed timers t0q cancelled stateCall event next
  Result.tryWith call onReturn fun
    | .throw returned => onReturn returned
    | exception => terminate dispatcher server prevState prevData exception false

/-- Handle a received external process message (`gen_statem:loop_msg/4`). -/
@[expose] def handleMessage (dispatcher : Dispatcher) (server : Server)
    (state data : Term) (postponed : List Event) (timers : List ActiveTimer)
    (cancelled : List (List Nat)) (next : Term → Term → Phase → Result)
    (discard : List (List Nat) → Result) (sender : Sender) (message : Term) : Result :=
  let dispatch (event : Event) (timers' : List ActiveTimer) : Result :=
    callHandleEvent dispatcher server state data state data event event [] [] [] false
      postponed timers' [] cancelled true next
  match message with
  | .tuple ⟨[.atom "system", caller, .tuple ⟨[.atom "terminate", reason]⟩]⟩ => do
    let _ ← GenServer.respond dispatcher caller (.atom "ok")
    terminate dispatcher server state data (.exit reason) true
  | .tuple ⟨[.atom "system", _, _]⟩ =>
    .error (Exception.exhaustedBy "system messages are not modeled")
  | .tuple ⟨[.atom "EXIT", .pid source, reason]⟩ =>
    if Concurrent.Kernel.pidEq source server.parent then
      terminate dispatcher server state data (.exit reason) true
    else dispatch ⟨.atom "info", message, sender⟩ timers
  | .tuple ⟨[.atom "$gen_call", caller, request]⟩ =>
    dispatch ⟨.tuple #[.atom "call", caller], request, sender⟩ timers
  | .tuple ⟨[.atom "$gen_cast", request]⟩ =>
    dispatch ⟨.atom "cast", request, sender⟩ timers
  | .tuple ⟨[.atom "timeout", .reference ref, timeoutType]⟩ =>
    match findTimer timeoutType timers with
    | some timer =>
      if Concurrent.Kernel.pidEq timer.ref ref then
        dispatch ⟨timeoutType, timer.message, .timer⟩ (removeTimer timeoutType timers)
      else if containsRef ref cancelled then
        discard (removeRef ref cancelled)
      else dispatch ⟨.atom "info", message, sender⟩ timers
    | none =>
      if containsRef ref cancelled then
        discard (removeRef ref cancelled)
      else dispatch ⟨.atom "info", message, sender⟩ timers
  | _ => dispatch ⟨.atom "info", message, sender⟩ timers

/-- Wait for an external process message, discarding stale `{timeout, Ref, _}`
messages from already-fired canceled timers without spending a `Request.iterate`
turn. Each discarded message removes a reference from `cancelled`, so
`cancelled.length + 1` receives suffice. -/
@[expose] def receiveMessage (dispatcher : Dispatcher) (server : Server)
    (state data : Term) (postponed : List Event) (timers : List ActiveTimer)
    (next : Term → Term → Phase → Result) : Nat → List (List Nat) → Result
  | 0, _ => .error .exhausted
  | fuel + 1, cancelled =>
    .receive .loop (fun _ sender message => some (sender, message)) fun
      | some (sender, received) =>
        handleMessage dispatcher server state data postponed timers cancelled next
          (receiveMessage dispatcher server state data postponed timers next fuel)
          sender received
      | none => .error .exhausted

/-- Dispatch the next active zero-duration timer from `t0q`, skipping stale
entries without spending a turn, or fall through to `receiveMessage`. -/
@[expose] def actT0q (dispatcher : Dispatcher) (server : Server) (state data : Term)
    (postponed : List Event) (timers : List ActiveTimer) (cancelled : List (List Nat))
    (next : Term → Term → Phase → Result) : List ZeroEntry → Result
  | [] => receiveMessage dispatcher server state data postponed timers next (cancelled.length + 1) cancelled
  | entry :: restT0q =>
    match findTimer entry.kind timers with
    | some timer =>
      if Concurrent.Kernel.pidEq timer.ref entry.ref then
        let event : Event := ⟨entry.kind, timer.message, .timer⟩
        callHandleEvent dispatcher server state data state data event event [] [] [] false
          postponed (removeTimer entry.kind timers) restT0q cancelled true next
      else actT0q dispatcher server state data postponed timers cancelled next restT0q
    | none => actT0q dispatcher server state data postponed timers cancelled next restT0q

/-! ### Server loop (`iterating`, `turn`, `serve`) -/

/-- Execute one step of the `gen_statem` loop from `{state, data}` and `phase`. -/
@[expose] def act (dispatcher : Dispatcher) (server : Server) (state data : Term)
    (next : Term → Term → Phase → Result) : Phase → Result
  | .ready (event :: restEvents) postponed timers t0q cancelled =>
    callHandleEvent dispatcher server state data state data event event restEvents [] [] false
      postponed timers t0q cancelled true next
  | .ready [] postponed timers t0q cancelled =>
    actT0q dispatcher server state data postponed timers cancelled next t0q
  | .entering prevState prevData current restEvents nextEventsR timeoutsR postpone postponed timers t0q cancelled =>
    let enterEvent : Event := ⟨.atom "enter", prevState, .untracked⟩
    callHandleEvent dispatcher server prevState prevData state data enterEvent current restEvents
      nextEventsR timeoutsR postpone postponed timers t0q cancelled false next

/-- Start a turn of the `gen_statem` loop with `Request.iterate`, preserving
the exact tuple layout `{ObservableState, Phase, Settles?, Recurs...}` that
`Lynx.Concurrent.Fair` and `Lynx.Servers.Counterexample` read. -/
@[expose] def iterating (callbacks : Callbacks) (fuel : Nat) (state data : Term) (phase : Phase)
    (next : Term → Result) : Result :=
  let observable := Term.tuple #[state, data]
  match callbacks.settles, callbacks.recurs with
  | none, [] => .request (.iterate fuel (.tuple #[observable, phase.toTerm])) next
  | some settles, [] =>
    let start (history : Term) : Result := do
      let verdict ← settles observable history
      .request (.iterate fuel (.tuple #[observable, phase.toTerm, verdict])) next
    if callbacks.histories then .get fun env => start (GenServer.historyOf env.recorded).1 else start .nil
  | settles, recurs =>
    let start (history : Term) : Result := do
      let verdict ← match settles with
        | some settles => settles observable history
        | none => .ok (.atom "true")
      GenServer.verdicts observable history recurs fun again =>
        .request (.iterate fuel (.tuple ⟨observable :: phase.toTerm :: verdict :: again⟩)) next
    if callbacks.histories then .get fun env => start (GenServer.historyOf env.recorded).1 else start .nil

/-- One turn of the `gen_statem` loop. -/
@[expose] def turn (dispatcher : Dispatcher) (server : Server) : Nat → Term → Result
  | 0, _ => .error .exhausted
  | bound + 1, .tuple ⟨(.tuple ⟨[state, data]⟩) :: phase :: _⟩ =>
    match Phase.ofTerm phase with
    | some phase =>
      act dispatcher server state data (fun state data phase =>
        iterating server.callbacks 0 state data phase (turn dispatcher server bound)) phase
    | none => .error .exhausted
  | _ + 1, _ => .error .exhausted

/-- Run the `gen_statem` loop for as many turns as `dispatcher`'s depth allows. -/
@[expose] def serve (dispatcher : Dispatcher) (server : Server) (state data : Term)
    (phase : Phase) : Result :=
  match GenServer.depth dispatcher with
  | fuel + 1 =>
    iterating server.callbacks fuel state data phase (turn dispatcher server (fuel + 1))
  | 0 => .error
    (Exception.exhaustedBy
      "the depth ran out, as each receive and each call of a function value takes one level; prove the law at a larger depth")

/-! ### Initialization (`enter`, `init_result`, `init_it`, `start`) -/

/-- Enter the `gen_statem` loop after `init/1` returned `{ok, State, Data [, Actions]}`
and `init_ack` was sent (`gen_statem:enter/8`). Calls `callback_mode/0`, runs
`init/1`'s actions (with `{postpone, false}` appended), and starts `serve`. -/
@[expose] def enter (dispatcher : Dispatcher) (module : Term) (callbacks : Callbacks)
    (parent self : PID) (state data actions : Term) : Result :=
  match appendProper (.cons (.tuple #[.atom "postpone", .atom "false"]) .nil) (listify actions) with
  | none => .error (.error (.atom "badarg"))
  | some actions1 =>
    let fallbackServer : Server := ⟨module, callbacks, parent, self, false⟩
    let onMode (returned : Term) : Result :=
      match parseCallbackMode returned with
      | .handleEventFunction stateEnter =>
        let server : Server := ⟨module, callbacks, parent, self, stateEnter⟩
        let initEvent : Event := ⟨.atom "internal", .atom "init_state", .untracked⟩
        processActions dispatcher server state data state data initEvent [] [] [] false [] [] [] []
          true true none (serve dispatcher server) actions1
      | .stateFunctions _ =>
        .error (Exception.exhaustedBy "gen_statem state_functions callback mode is not modeled")
      | .invalid =>
        terminate dispatcher fallbackServer state data
          (.error (.tuple #[.atom "bad_return_from_callback_mode", returned])) true
      | .improper =>
        .error (.error (.atom "function_clause"))
    Result.tryWith (GenServer.callback callbacks.«callback_mode/0» id) onMode fun
      | .throw returned => onMode returned
      | exception => terminate dispatcher fallbackServer state data exception false

/-- Act on what `init/1` returned (`gen_statem:init_result/8`). Checks `holds`
before sending `init_ack` with the child PID (`{ack, self(), {ok, self()}}`). -/
@[expose] def initialized (dispatcher : Dispatcher) (module : Term) (callbacks : Callbacks)
    (starter self : PID) (returned : Term) : Result := do
  match returned with
  | .tuple ⟨[.atom "ok", state, data]⟩ => holds callbacks state data none do
    let _ ← GenServer.reply dispatcher starter (.pid self) "ack" (.tuple #[.atom "ok", .pid self])
    enter dispatcher module callbacks starter self state data .nil
  | .tuple ⟨[.atom "ok", state, data, actions]⟩ => holds callbacks state data none do
    let _ ← GenServer.reply dispatcher starter (.pid self) "ack" (.tuple #[.atom "ok", .pid self])
    enter dispatcher module callbacks starter self state data actions
  | .tuple ⟨[.atom "stop", reason]⟩ => .error (.exit reason)
  | .tuple ⟨[.atom "error", _]⟩ | .atom "ignore" =>
    let _ ← GenServer.reply dispatcher starter (.pid self) "nack" returned
    .error (.exit (.atom "normal"))
  | returned =>
    if callbacks.hasFormatStatus.getD (hasFormatStatus dispatcher module) then
      .error (Exception.exhaustedBy "format_status callbacks are not modeled")
    else .error (.exit (.tuple #[.atom "bad_return_from_init", returned]))

/-- The `gen_statem` process, from `proc_lib:init_p/5` through
`gen_statem:init_it/6`. A throw from `init/1` is its return value. Other
exceptions call `proc_lib:init_fail(Starter, {error, Reason}, {Class, Reason, ST})`,
sending `nack` `{error, Reason}` keyed by the child PID and then exiting with the exception. -/
@[expose] def server (dispatcher : Dispatcher) (module : Term) (callbacks : Callbacks)
    (argument : Term) (starter : PID) (parent ancestors : Term) : Result :=
  .get fun env => .set { env with pdict := [(.atom "$initial_call", GenServer.initialCall module),
    (.atom "$ancestors", .cons parent ancestors)] } <|
  initializing dispatcher module callbacks argument starter env.currentPid
where
  initializing (dispatcher : Dispatcher) (module : Term) (callbacks : Callbacks) (argument : Term)
      (starter self : PID) : Result :=
    Result.tryWith (GenServer.callback callbacks.«init/1» (· argument))
      (initialized dispatcher module callbacks starter self) fun
      | .throw returned => initialized dispatcher module callbacks starter self returned
      | .error reason =>
        if callbacks.hasFormatStatus.getD (hasFormatStatus dispatcher module) then
          .error (Exception.exhaustedBy "format_status callbacks are not modeled")
        else do
          let _ ← GenServer.reply dispatcher starter (.pid self) "nack" (.tuple #[.atom "error", reason])
          .error (.exit (.tuple #[reason, .nil]))
      | .exit reason =>
        if callbacks.hasFormatStatus.getD (hasFormatStatus dispatcher module) then
          .error (Exception.exhaustedBy "format_status callbacks are not modeled")
        else do
          let _ ← GenServer.reply dispatcher starter (.pid self) "nack" (.tuple #[.atom "error", reason])
          .error (.exit reason)
      | .exhausted => .error .exhausted

/-- Select the server's startup answer, as `proc_lib:sync_start/2` does:
`{ack, Child, Return}`, `{nack, Child, Return}`, or
`{'DOWN', Monitor, process, Child, Reason}`. -/
@[expose] def answer (monitor : List Nat) (child : PID) : Term → Option GenServer.Started
  | .tuple ⟨[.atom "ack", .pid found, value]⟩ =>
    if Concurrent.Kernel.pidEq found child then some (.ack value) else none
  | .tuple ⟨[.atom "nack", .pid found, value]⟩ =>
    if Concurrent.Kernel.pidEq found child then some (.nack value) else none
  | .tuple ⟨[.atom "DOWN", .reference found, .atom "process", .pid source, reason]⟩ =>
    if Concurrent.Kernel.pidEq found monitor && Concurrent.Kernel.pidEq source child then
      some (.down reason)
    else none
  | _ => none

/-- Start a `gen_statem` linked to the caller, as `gen_statem:start_link/3`
with `[]` options does, returning `{ok, Pid}`, `ignore`, or `{error, Reason}`. -/
@[expose] def start (dispatcher : Dispatcher) (module : Term) (callbacks : Callbacks)
    (argument : Term) : Result :=
  match module with
  | .atom _ =>
    .get fun env =>
    let starter := env.currentPid
    spawning dispatcher module callbacks argument starter (starter ++ [env.refCounter + 1])
      (GenServer.ancestors env.pdict)
  | _ => .error (.error (.atom "badarg"))
where
  spawning (dispatcher : Dispatcher) (module : Term) (callbacks : Callbacks) (argument : Term)
      (starter monitor : PID) (ancestors : Term) : Result := do
    let name ← «process_info/2» dispatcher (.pid starter) (.atom "registered_name")
    match name with
    | .tuple ⟨[.atom "registered_name", parent]⟩ =>
      spawned dispatcher module callbacks argument starter monitor parent ancestors
    | _ => spawned dispatcher module callbacks argument starter monitor (.pid starter) ancestors
  spawned (dispatcher : Dispatcher) (module : Term) (callbacks : Callbacks) (argument : Term)
      (starter monitor : PID) (parent ancestors : Term) : Result :=
    .schedule { link := true, monitor := true, senders := callbacks.histories }
      (server dispatcher module callbacks argument starter parent ancestors) fun child =>
      .receive .infinity (fun _ _ => answer monitor child) fun
        | some (.ack value) => do
          let _ ← «demonitor/2» dispatcher (.reference monitor) (.cons (.atom "flush") .nil)
          pure value
        | some (.nack value) => do
          let _ ← GenServer.flushExit dispatcher child
          let _ ← GenServer.awaitDown monitor child
          pure value
        | some (.down reason) => do
          let _ ← GenServer.flushExit dispatcher child
          pure (.tuple #[.atom "error", reason])
        | none => .error .exhausted

/-- Start a `gen_statem` linked to the caller with runtime `options`, as
`gen_statem:start_link/3` does: empty `[]` delegates to `start`, non-empty
lists exhaust as unmodeled, and non-atom modules or non-list options raise
`badarg`. -/
@[expose] def startWithOptions (dispatcher : Dispatcher) (module : Term) (callbacks : Callbacks)
    (argument options : Term) : Result :=
  match module, options with
  | .atom _, .nil => start dispatcher module callbacks argument
  | .atom _, .cons _ _ =>
    .error (Exception.exhaustedBy "gen_statem:start_link/3 options are not modeled")
  | _, _ => .error (.error (.atom "badarg"))

/-! ### Client helpers (`Erlang.gen_statem`) -/

/-- Resolve a `gen_statem` server reference as `gen:do_for_proc/2` does,
raising `badarg` when a `{via, Module, Name}` reference has a non-atom
`Module` (as `Module:whereis_name(Name)` fails with `badarg` in OTP). -/
@[expose] def doForProc : Term → Except Exception Term
  | .pid pid => .ok (.pid pid)
  | .atom _ => .error (Exception.exhaustedBy "processes registered by name are not modeled")
  | .tuple ⟨[.atom "global", _]⟩ => .error
    (Exception.exhaustedBy "processes registered by name are not modeled")
  | .tuple ⟨[.atom "via", .atom _, _]⟩ => .error
    (Exception.exhaustedBy "processes registered by name are not modeled")
  | .tuple ⟨[.atom "via", _, _]⟩ => .error (.error (.atom "badarg"))
  | .tuple ⟨[name, .atom "nonode@nohost"]⟩ => doForProc name
  | .tuple ⟨[_, .atom _]⟩ => .error
    (Exception.exhaustedBy "processes registered by name are not modeled")
  | _ => .error (.error (.atom "function_clause"))

/-- Unwrap a `gen_statem:call/3` timeout (`infinity`, `{clean_timeout, T}`,
`{dirty_timeout, T}`, or plain `Timeout`), returning `none` for any other
2-tuple (which raises `badarg` before calling `gen:call/4`). -/
@[expose] def callTimeout : Term → Option Term
  | .atom "infinity" => some (.atom "infinity")
  | .tuple ⟨[.atom "dirty_timeout", inner]⟩ => some inner
  | .tuple ⟨[.atom "clean_timeout", inner]⟩ => some inner
  | .tuple ⟨[_, _]⟩ => none
  | timeout => some timeout

/-- `try gen:call(...) of {ok, Reply} -> Reply catch exit:Reason -> exit({Reason, {gen_statem, call, Args}})`,
as `gen_statem:call/4` does: only `exit` exceptions are wrapped; `error`
exceptions (such as `function_clause` or `timeout_value`) propagate unchanged. -/
@[expose] def statemCallCaught (call : Result) (arguments : List Term) : Result :=
  Result.tryWith call
    (fun
      | .tuple ⟨[.atom "ok", reply]⟩ => .ok reply
      | returned => .error (.error (.tuple #[.atom "try_clause", returned])))
    fun
      | .exit reason => .error (.exit (.tuple #[reason,
          .tuple #[.atom "gen_statem", .atom "call", GenServer.list arguments]]))
      | exception => .error exception

/-- Send a list of `{reply, From, Reply}` actions in order, as
`gen_statem:replies/1` does, returning `ok`. Any non-reply element, invalid `From`
caller, or improper list tail raises `function_clause` after preceding replies
have been sent and without recording the failing reply. -/
@[expose] def replyActions (dispatcher : Dispatcher) : Term → Result
  | .nil => pure (.atom "ok")
  | .cons (.tuple ⟨[.atom "reply", .tuple ⟨[to, tag]⟩, reply]⟩) rest => do
    let _ ← GenServer.respondRecorded dispatcher (.tuple #[to, tag]) reply
    replyActions dispatcher rest
  | _ => .error (.error (.atom "function_clause"))

end Lynx.Servers.GenStatem
