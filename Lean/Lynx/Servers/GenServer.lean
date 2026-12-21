module

public import Lynx.Modules.Erlang.erlang.Process
public import Lynx.Concurrent.Kernel

public section

/-! Generic servers started by `GenServer.start_link/2` with a module known at
compile time, and the calls and casts that reach them.
The translator replaces each call with `Lynx.Servers.GenServer.start`, passing the
callbacks the module defines as Lean functions, so the server calls them
directly instead of through the program table.

The starter and the server take the steps OTP's `proc_lib:start_link/5` and
`gen_server:init_it/6` take (OTP 30), from the same process operations, except
that neither has steps of its own to read or update its environment, as other
processes cannot observe them. Crash reports have no effect, and neither does
`format_status`, which OTP only calls for them.
Started servers handle calls with `handle_call/3`, casts with `handle_cast/2`,
other messages with `handle_info/2`, and continues with `handle_continue/2`,
and end with `terminate/2`, also when stopped; other system messages are not
modeled and do not return. -/

namespace Lynx.Servers.GenServer

open Lynx Erlang.erlang

/-- A law's collector of the servers' histories (`Lynx.Collector`): the
callbacks its module defines, and the argument of its `init/1`. -/
structure Collector where
  «init/1» : Option (Term → Result) := none
  «collect/2» : Option (Term → Term → Result) := none
  argument : Term := .nil

/-- The callbacks of a server's module the model uses, or `none` when the
module does not define them. The translator passes those the module defines,
and fills the fields this structure has. -/
structure Callbacks where
  «init/1» : Option (Term → Result) := none
  «handle_call/3» : Option (Term → Term → Term → Result) := none
  «handle_cast/2» : Option (Term → Term → Result) := none
  «handle_info/2» : Option (Term → Term → Result) := none
  «handle_continue/2» : Option (Term → Term → Result) := none
  «terminate/2» : Option (Term → Term → Result) := none
  /-- Not a callback: a law's invariant of the server's state and history,
  the events of its conversation, most recent first, or what the law's
  collector keeps of them (`holds`). -/
  invariant : Option (Term → Term → Result) := none
  /-- Not a callback: what a law states the server's state and history settle
  into (`eventually_always`), which the server returns at the start of each
  turn of its loop (`iterating`). -/
  settles : Option (Term → Term → Result) := none
  /-- Not a callback: what a law states the server's state and history return
  to again and again (`infinitely_often`), each apart, in order, which the
  server returns at the start of each turn of its loop (`iterating`). -/
  recurs : List (Term → Term → Result) := []
  /-- Not a callback: whether the server records its states for a law whose
  checks read them at the end (`holds`). -/
  publishes : Bool := false
  /-- Not a callback: whether the server keeps its history, for a law with
  `history:` (`holds`). -/
  histories : Bool := false
  /-- Not a callback: the law's collector of the server's history, when the
  law gives one (`history: {Collector, Argument}`). Without one, the history
  is the list of events, most recent first. -/
  collector : Option Collector := none

/-- Call a callback the module may not define: as in OTP, calling one it does
not define raises `undef`. -/
@[expose] def callback {α : Type 1} (function : Option α) (apply : α → Result) : Result :=
  match function with
  | some function => apply function
  | none => .error (.error (.atom "undef"))

/-- Record the state a callback returned, when the server `publishes`, in its
environment (`Environment.recorded`), out of reach of other processes and of
Erlang code, for the law's checks to read at the end, and continue. -/
@[expose] def observed (callbacks : Callbacks) (state : Term) (next : Result) : Result :=
  if callbacks.publishes then .request (.record state) fun _ => next
  else next

/-- The record of a server that keeps its history (`Callbacks.histories`):
`{lynx_server, State, History, Fresh}`, where `Fresh` holds the replies it sent
with `GenServer.reply/2` since its last callback ended, most recent first. -/
@[expose] def serverRecord (state history fresh : Term) : Term :=
  .tuple #[.atom "lynx_server", state, history, fresh]

/-- The history and fresh replies of a server's record (`serverRecord`), or
none before its first callback ends. In a law whose servers keep their
histories, a server records nothing else, until it ends as its invariant
rejects a callback (`rejectedRecord`). -/
@[expose] def historyOf : Option Term → Term × Term
  | some (.tuple ⟨[_, _, history, fresh]⟩) => (history, fresh)
  | _ => (.nil, .nil)

/-- A server's history before any event: its collector's `init/1` applied to
the collector's argument, or the empty list. -/
@[expose] def initialHistory (callbacks : Callbacks) : Result :=
  match callbacks.collector with
  | some collector => callback collector.«init/1» (· collector.argument)
  | none => .ok .nil

/-- A history with one more event: its collector's `collect/2`, or the event
in front of the list. -/
@[expose] def collect (callbacks : Callbacks) (history event : Term) : Result :=
  match callbacks.collector with
  | some collector => callback collector.«collect/2» (· event history)
  | none => .ok (.cons event history)

/-- A history with the replies of `fresh`, most recent first, collected
oldest first. -/
@[expose] def collectFresh (callbacks : Callbacks) (history : Term) : Term → Result
  | .cons reply rest => do
    let history ← collectFresh callbacks history rest
    collect callbacks history reply
  | _ => .ok history

/-- The verdict of two of a law's predicates of the same kind for a server,
as a law that gives a server several of them states it: the first's, unless it
is `true`, and the second's otherwise. -/
@[expose] def conjoin (first second : Result) : Result := do
  match ← first with
  | .atom "true" => second
  | verdict => .ok verdict

/-- Continue with `next` when the state a callback returned, and the history,
satisfy the law's invariant of the server (`Callbacks.invariant`), and
otherwise end the server at once with `{lynx_invariant, Value}`, where `Value`
is what the invariant returned, without calling `terminate/2`. The exit goes
through `rejected`, with which a server that keeps its history first records
what its invariant rejected (`holds`). An invariant that raises ends the
server with its exception. -/
@[expose] def checked (callbacks : Callbacks) (state history : Term) (next : Result)
    (rejected : Result → Result := id) : Result :=
  match callbacks.invariant with
  | none => next
  | some invariant => do
    match ← invariant state history with
    | .atom "true" => next
    | value => rejected (.error (.exit (.tuple #[.atom "lynx_invariant", value])))

/-- The replies of `fresh`, most recent first, put oldest first in front of
`collected`. -/
@[expose] def oldestFirst : Term → Term → Term
  | .cons reply rest, collected => oldestFirst rest (.cons reply collected)
  | _, collected => collected

/-- The events a callback collects, oldest first: its own, if it has one, and
then the replies of `fresh`, which holds them most recent first (`holds`). -/
@[expose] def collectedEvents (event : Option Term) (fresh : Term) : Term :=
  match event with
  | some event => .cons event (oldestFirst fresh .nil)
  | none => oldestFirst fresh .nil

/-- The record a server that keeps its history ends with when its invariant
rejects the state a callback returned and the history: `{lynx_rejected, State,
History, Events}`, with the events the callback collected, oldest first, for
counterexamples to show. -/
@[expose] def rejectedRecord (state history events : Term) : Term :=
  .tuple #[.atom "lynx_rejected", state, history, events]

/-- Check the law's invariant of the state a callback returned (`checked`)
and continue. A server that keeps its history starts it once the server's
`init/1` returns (`initialHistory`), collects each later callback's event
and then the replies it sent with `GenServer.reply/2` during it (`collect`),
and records its state and history in its environment, writing what it read,
so that reading and recording take one step (`Concurrent.Kernel.State.read`). The
collector and the invariant cannot change the environment in between, as
the translator rejects those that read or change the process. When the
invariant rejects them, the server records them instead with the events it
collected (`rejectedRecord`), which it publishes as it ends. Otherwise its
history is empty, and the state is recorded when the server `publishes`
(`observed`). Only the server's `init/1` has no event, and the replies it
sends are not collected, as the server has no record yet. -/
@[expose] def holds (callbacks : Callbacks) (state : Term) (event : Option Term) (next : Result) : Result :=
  if callbacks.histories then
    .get fun env => do
      let (history, fresh) := historyOf env.recorded
      let history ← match event with
        | some event => collect callbacks history event
        | none => initialHistory callbacks
      let history ← collectFresh callbacks history fresh
      checked callbacks state history (.set { env with recorded := some (serverRecord state history .nil) } next)
        fun failed => .set { env with recorded := some (rejectedRecord state history (collectedEvents event fresh)) }
          failed
  else checked callbacks state .nil (observed callbacks state next)

/-- A started server: its callback module and callbacks, the process that
started it, its own PID, and its state. -/
structure Server where
  module : Term
  callbacks : Callbacks
  parent : PID
  self : PID
  state : Term

/-- What a server does once started, from the action `init/1` returned. -/
inductive Action where
  /-- Wait for a message, also after `hibernate`, which changes nothing a
  process observes. -/
  | infinity
  /-- Wait for a message, or handle `timeout` after the given duration. -/
  | timeout (duration : Term)
  /-- Call `handle_continue/2` at once. -/
  | continue (continuation : Term)
  /-- Handle a message at once, as a timeout of `0` does. -/
  | message (message : Term)

/-- `$initial_call`, as `proc_lib:trans_init/3` computes it for `gen_server`.
The translator rejects `supervisor` and `supervisor_bridge`, which OTP names
differently, so the module is not compared at run time. -/
@[expose] def initialCall (module : Term) : Term :=
  .tuple #[module, .atom "init", .integer 1]

/-- A timeout action, as `gen_server:handle_timer/5` takes it once the time is
valid: `none` when OTP exits with `bad_return_value`. -/
@[expose] def timer (time message : Term) (absolute : Bool) :
    Option (Except Exception Action) :=
  match time, absolute with
  | .atom "infinity", _ => some (.ok .infinity)
  | .integer 0, false => some (.ok (.message message))
  | .integer duration, false => if duration > 0 then some (.error (Exception.exhaustedBy
      "gen_server timeouts other than 0 and infinity are not modeled")) else none
  | .integer _, true => some (.error (Exception.exhaustedBy
      "gen_server timeouts other than 0 and infinity are not modeled"))
  | _, _ => none

/-- Whether the options of a timeout action ask for an absolute time, as
`gen_server:handle_timeout/6` reads them: the last `{abs, Bool}` wins, and
anything else is invalid. -/
@[expose] def absolute (current : Bool) : Term → Option Bool
  | .nil => some current
  | .cons (.tuple ⟨[.atom "abs", .atom "true"]⟩) rest => absolute true rest
  | .cons (.tuple ⟨[.atom "abs", .atom "false"]⟩) rest => absolute false rest
  | _ => none

/-- The action of `{ok, State, Action}`, as `gen_server:handle_action/2` reads
it: `none` when OTP exits with `bad_return_value`. -/
@[expose] def action : Term → Option (Except Exception Action)
  | .tuple ⟨[.atom "continue", continuation]⟩ => some (.ok (.continue continuation))
  | .atom "hibernate" | .atom "infinity" => some (.ok .infinity)
  | .integer duration => if duration ≥ 0 then some (.ok (.timeout (.integer duration))) else none
  | .tuple ⟨[.atom "timeout", time, message]⟩
  | .tuple ⟨[.atom "hibernate", time, message]⟩ =>
    timer time message false
  | .tuple ⟨[.atom "timeout", time, message, options]⟩
  | .tuple ⟨[.atom "hibernate", time, message, options]⟩ =>
    absoluteTimer time message options
  | _ => none
where
  /-- Options as a list, as `listify/1` wraps a single option. -/
  listify (options : Term) : Term :=
    match options with
    | .nil | .cons .. => options
    | option => .cons option .nil
  /-- A timeout action with options. -/
  absoluteTimer (time message options : Term) : Option (Except Exception Action) :=
    (absolute false (listify options)).bind (timer time message)

/-- End the server, as `gen_server:terminate/9` does: call `terminate/2`, when
the module defines it, with the reason, or with `{Reason, Stacktrace}` for
errors, then exit with the exception, or with the one `terminate/2` raised.
A throw from `terminate/2` is its return value, which is ignored. With
`stacktrace`, OTP first reads the server's stack trace with
`process_info(self(), current_stacktrace)`, which is a request. -/
@[expose] def terminate (dispatcher : Dispatcher) (server : Server) (state : Term)
    (exception : Exception) (stacktrace : Bool) : Result := do
  if stacktrace then
    let _ ← «process_info/2» dispatcher (.pid server.self) (.atom "registered_name")
  callTerminate server.callbacks state exception
where
  /-- Call `terminate/2` with the exception's reason, then exit with the
  exception, or with the one `terminate/2` raised. -/
  callTerminate (callbacks : Callbacks) (state : Term) (exception : Exception) : Result :=
    match callbacks.«terminate/2» with
    | none => .error exception
    | some terminate =>
      let reason := match exception with
        | .error reason => .tuple #[reason, .nil]
        | exception => exception.reason
      Result.tryWith (terminate reason state) (fun _ => .error exception) fun
        | .throw _ => .error exception
        | raised => .error raised

/-- Act on what `handle_cast/2`, `handle_info/2`, or `handle_continue/2`
returned, as `gen_server:handle_common_reply/5` does, continuing with `next`. A
bad return or action ends the server with the state before the message or
continue. A returned state is first checked with `holds`. -/
@[expose] def replied (dispatcher : Dispatcher) (server : Server)
    (next : Term → Action → Result) (event : Term) (returned : Term) : Result :=
  match returned with
  | .tuple ⟨[.atom "noreply", state]⟩ =>
    holds server.callbacks state (some event) (next state .infinity)
  | .tuple ⟨[.atom "noreply", state, returnedAction]⟩ =>
    match action returnedAction with
    | some (.ok started) => holds server.callbacks state (some event) (next state started)
    | some (.error exception) => .error exception
    | none => terminate dispatcher server server.state
        (.exit (.tuple #[.atom "bad_return_value", returned])) true
  | .tuple ⟨[.atom "stop", reason, state]⟩ =>
    holds server.callbacks state (some event)
      (terminate dispatcher { server with state } state (.exit reason) true)
  | returned => terminate dispatcher server server.state
      (.exit (.tuple #[.atom "bad_return_value", returned])) true

/-- Reply to a caller, as `gen:reply/2` does: through the alias of a tag
`[alias | Alias]`, or by sending `{Tag, Reply}` to `To`, ignoring errors.
Callers that are not `{To, Tag}` raise `function_clause`. -/
@[expose] def respond (dispatcher : Dispatcher) (caller reply : Term) : Result :=
  match caller with
  | .tuple ⟨[to, tag]⟩ =>
    match tag with
    | .cons (.atom "alias") (.reference alias) => respondAlias dispatcher alias tag reply
    | .cons (.cons (.atom "alias") (.reference alias)) _ => respondAlias dispatcher alias tag reply
    | _ =>
      Result.tryWith («send/2» dispatcher to (.tuple #[tag, reply])) (fun _ => pure (.atom "ok"))
        fun _ => pure (.atom "ok")
  | _ => .error (.error (.atom "function_clause"))
where
  /-- Reply through the alias the tag carries. -/
  respondAlias (dispatcher : Dispatcher) (alias : List Nat) (tag reply : Term) : Result := do
    let _ ← «send/2» dispatcher (.reference alias) (.tuple #[tag, reply])
    pure (.atom "ok")

/-- Reply to a caller, as `gen_server:reply/2` does (`respond`). In a law whose
servers keep their histories (`Dispatcher.histories`), a server adds
`{reply, Caller, Reply}` to the replies of its current callback, which its
history takes in once the callback ends (`holds`). Other processes, such as
clients, record states of their own, so only a record tagged as a server's
(`serverRecord`) takes it in. Atoms named `lynx_*` are Lynx's, so no state of
theirs has this shape. -/
@[expose] def respondRecorded (dispatcher : Dispatcher) (caller reply : Term) : Result :=
  if !dispatcher.histories then respond dispatcher caller reply else
  .get fun env =>
    match env.recorded with
    | some (.tuple ⟨[.atom "lynx_server", state, history, fresh]⟩) =>
      .set { env with recorded := some (serverRecord state history
          (.cons (.tuple #[.atom "reply", caller, reply]) fresh)) }
        (respond dispatcher caller reply)
    | _ => respond dispatcher caller reply

/-- Without histories, replying records nothing (`respondRecorded`). -/
theorem respondRecorded_of_plain {dispatcher : Dispatcher} (plain : dispatcher.histories = false)
    (caller reply : Term) : respondRecorded dispatcher caller reply = respond dispatcher caller reply := by
  simp [respondRecorded, plain]

/-- Act on what `handle_call/3` returned, as `gen_server:handle_msg/3` does,
continuing with `next`. `{stop, Reason, Reply, State}` replies once
`terminate/2` ran, before the server exits. Returns without a reply are
handled as `handle_info/2` returns are. A returned state is first checked with
`holds`, before the reply. -/
@[expose] def called (dispatcher : Dispatcher) (server : Server)
    (next : Term → Action → Result) (caller request returned : Term) : Result :=
  let call (reply : Term) := some (.tuple #[.atom "call", request, reply, caller])
  match returned with
  | .tuple ⟨[.atom "reply", reply, state]⟩ => holds server.callbacks state (call reply) do
    let _ ← respond dispatcher caller reply
    next state .infinity
  | .tuple ⟨[.atom "reply", reply, state, returnedAction]⟩ =>
    match action returnedAction with
    | some (.ok started) => holds server.callbacks state (call reply) do
      let _ ← respond dispatcher caller reply
      next state started
    | some (.error exception) => .error exception
    | none => terminate dispatcher server server.state
        (.exit (.tuple #[.atom "bad_return_value", returned])) true
  | .tuple ⟨[.atom "stop", reason, reply, state]⟩ => holds server.callbacks state (call reply) <|
    -- `try terminate(...) after reply(From, Reply) end`.
    Result.tryWith (terminate dispatcher { server with state } state (.exit reason) true)
      (fun value => do
        let _ ← respond dispatcher caller reply
        pure value)
      fun exception => do
        let _ ← respond dispatcher caller reply
        .error exception
  | returned => replied dispatcher server next (.tuple #[.atom "noreply_call", request, caller]) returned

/-- Run a callback, as `gen_server:try_handle_*` do: a throw is its return
value, which `next` acts on, and other exceptions end the server. -/
@[expose] def run (dispatcher : Dispatcher) (server : Server) (call : Result)
    (next : Term → Result) : Result :=
  Result.tryWith call next fun
    | .throw returned => next returned
    | exception => terminate dispatcher server server.state exception false

/-- Call `handle_call/3`. -/
@[expose] def handleCall (callbacks : Callbacks) (request caller state : Term) : Result :=
  callback callbacks.«handle_call/3» (· request caller state)

/-- Call `handle_cast/2`. -/
@[expose] def handleCast (callbacks : Callbacks) (request state : Term) : Result :=
  callback callbacks.«handle_cast/2» (· request state)

/-- Call `handle_continue/2`. -/
@[expose] def handleContinue (callbacks : Callbacks) (continuation state : Term) : Result :=
  callback callbacks.«handle_continue/2» (· continuation state)

/-- The event a history records for a message: `{Tag, Payload, Pid}` for one
a process sent, and `{timer, Message}` for a timer's, which no process sends.
A server that keeps no history tracks no senders, and records nothing. -/
@[expose] def received (sender : Sender) (message : Term) (tag : String) (payload : Term) : Term :=
  match sender with
  | .process pid => .tuple #[.atom tag, payload, .pid pid]
  | .timer => .tuple #[.atom "timer", message]
  | .untracked => .tuple #[.atom tag, payload, .nil]

/-- The event a history records for a cast: a timer's records the message it
delivered. -/
@[expose] def castEvent (sender : Sender) (request : Term) : Term :=
  received sender (.tuple #[.atom "$gen_cast", request]) "cast" request

/-- Handle a message from `sender` with `handle_info/2`, continuing with
`next`. A server that does not define it keeps its state. -/
@[expose] def info (dispatcher : Dispatcher) (server : Server) (next : Term → Action → Result)
    (sender : Sender) (message : Term) : Result :=
  let event := received sender message "info" message
  match server.callbacks.«handle_info/2» with
  | none =>
    -- The state is unchanged, so only a server that keeps its history records.
    if server.callbacks.histories then holds server.callbacks server.state (some event) (next server.state .infinity)
    else next server.state .infinity
  | some handleInfo =>
    run dispatcher server (handleInfo message server.state) (replied dispatcher server next event)

/-- Handle a message, as `gen_server:decode_msg/6` and `gen_server:handle_msg/3`
do, continuing with `next`. An `EXIT` message from the parent, which arrives
when the server traps exits, ends it with its reason. Calls go to
`handle_call/3`, casts to `handle_cast/2`, and other messages to
`handle_info/2`; a server that does not define `handle_info/2` keeps its
state, while the other callbacks raise `undef`. The system message
`{terminate, Reason}`, which `sys:terminate/3` sends, replies `ok` and ends the
server with the reason. -/
@[expose] def handle (dispatcher : Dispatcher) (server : Server)
    (next : Term → Action → Result) (sender : Sender) (message : Term) : Result :=
  match message with
  | .tuple ⟨[.atom "system", caller, .tuple ⟨[.atom "terminate", reason]⟩]⟩ => do
    -- `sys:handle_system_msg/8` replies, then `gen_server:system_terminate/4`.
    let _ ← respond dispatcher caller (.atom "ok")
    terminate dispatcher server server.state (.exit reason) true
  | .tuple ⟨[.atom "system", _, _]⟩ => .error
    (Exception.exhaustedBy
      "system messages are not modeled")
  | .tuple ⟨[.atom "EXIT", .pid source, reason]⟩ =>
    if Concurrent.Kernel.pidEq source server.parent then
      terminate dispatcher server server.state (.exit reason) true
    else info dispatcher server next sender message
  | .tuple ⟨[.atom "$gen_call", caller, request]⟩ =>
    run dispatcher server (handleCall server.callbacks request caller server.state)
      (called dispatcher server next caller request)
  | .tuple ⟨[.atom "$gen_cast", request]⟩ =>
    run dispatcher server (handleCast server.callbacks request server.state)
      (replied dispatcher server next (castEvent sender request))
  | _ => info dispatcher server next sender message

/-- What the server loop does next, as a term: `infinity`, `{timeout, Duration}`,
`{continue, Continuation}` or `{message, Message}`. -/
@[expose] def Action.toTerm : Action → Term
  | .infinity => .atom "infinity"
  | .timeout duration => .tuple #[.atom "timeout", duration]
  | .continue continuation => .tuple #[.atom "continue", continuation]
  | .message received => .tuple #[.atom "message", received]

/-- The action a term from `Action.toTerm` stands for. -/
@[expose] def Action.ofTerm : Term → Option Action
  | .atom "infinity" => some .infinity
  | .tuple ⟨[.atom "timeout", duration]⟩ => some (.timeout duration)
  | .tuple ⟨[.atom "continue", continuation]⟩ => some (.continue continuation)
  | .tuple ⟨[.atom "message", received]⟩ => some (.message received)
  | _ => none

/-- The depth of a dispatcher: how many receives it runs down to. -/
@[expose] def depth : Dispatcher → Nat
  | ⟨_, _, _, some inner, _, _⟩ => depth inner + 1
  | _ => 0

/-- One action of the server loop, `gen_server:loop/4`, continuing with `next`.
A timeout handles the message `timeout`. A continue calls `handle_continue/2`
at once, which raises `undef` when the module does not define it, and its
return is handled as `handle_info/2`'s is. -/
@[expose] def act (dispatcher : Dispatcher) (server : Server) (next : Term → Action → Result) :
    Action → Result
  | .infinity => .receive .loop (fun _ sender message => some (sender, message)) fun
      | some (sender, received) => handle dispatcher server next sender received
      | none => .error .exhausted
  | .timeout duration => do
      let duration ← ReceiveTimeout.ofTerm duration
      .receive duration (fun _ sender message => some (sender, message)) fun
        | some (sender, received) => handle dispatcher server next sender received
        | none => handle dispatcher server next .timer (.atom "timeout")
  | .message message => handle dispatcher server next .timer message
  | .continue continuation =>
    run dispatcher server (handleContinue server.callbacks continuation server.state)
      (replied dispatcher server next (.tuple #[.atom "continue", continuation]))

/-- The verdicts of a law's predicates of a server's state and history, in
order, each what its predicate returned (`iterating`). -/
@[expose] def verdicts (state history : Term) : List (Term → Term → Result) → (List Term → Result) → Result
  | [], next => next []
  | predicate :: predicates, next => do
    let verdict ← predicate state history
    verdicts state history predicates fun rest => next (verdict :: rest)

/-- Start a turn of the server loop with the state and action the server
continues with, `{State, Action}`. For a law that states what the server's
states settle into (`Callbacks.settles`), the turn starts with what the
predicate returns of the state and the history the server keeps, if any,
`{State, Action, Verdict}`, which shows in the step
(`Lynx.Concurrent.Kernel.Event.unsettled`). For a law that states what they return to
again and again (`Callbacks.recurs`), it starts with what each of those
predicates returns too, in order, `{State, Action, Verdict, Recurs, ...}`, with
`true` for `Verdict` without the first (`Lynx.Concurrent.Kernel.Config.lapsed`). -/
@[expose] def iterating (callbacks : Callbacks) (fuel : Nat) (state : Term) (action : Action)
    (next : Term → Result) : Result :=
  match callbacks.settles, callbacks.recurs with
  | none, [] => .request (.iterate fuel (.tuple #[state, action.toTerm])) next
  | some settles, [] =>
    let start (history : Term) : Result := do
      let verdict ← settles state history
      .request (.iterate fuel (.tuple #[state, action.toTerm, verdict])) next
    if callbacks.histories then .get fun env => start (historyOf env.recorded).1 else start .nil
  | settles, recurs =>
    let start (history : Term) : Result := do
      let verdict ← match settles with
        | some settles => settles state history
        | none => .ok (.atom "true")
      verdicts state history recurs fun again =>
        .request (.iterate fuel (.tuple ⟨state :: action.toTerm :: verdict :: again⟩)) next
    if callbacks.histories then .get fun env => start (historyOf env.recorded).1 else start .nil

/-- A turn of the server loop, given `{State, Action}`, with the verdicts of
its law's predicates after them, if any (`iterating`): act, and start the next turn with the
state and action the server continues with. Each turn starts with
`Request.iterate`, so that a check compares servers between messages by their
states. The loop is bounded by `bound` turns, which `serve` makes enough for
its fuel. -/
@[expose] def turn (dispatcher : Dispatcher) (server : Server) : Nat → Term → Result
  | 0, _ => .error .exhausted
  | bound + 1, .tuple ⟨state :: action :: _⟩ =>
    match Action.ofTerm action with
    | some action =>
      act dispatcher { server with state } (fun state action =>
        iterating server.callbacks 0 state action (turn dispatcher server bound)) action
    | none => .error .exhausted
  | _ + 1, _ => .error .exhausted

/-- The server loop, `gen_server:loop/4`, as turns of a loop (`turn`). Each
callback runs with the dispatcher the loop started with, and the loop handles
as many messages, and continues as many times, as the dispatcher's depth, as
receives in translated code would, or as the run sets (`Lynx.Concurrent.Kernel.Loop.top`),
and then waits forever (`Loop.idle`), which no run of a law ends in
(`Lynx.Servers.settled`). -/
@[expose] def serve (dispatcher : Dispatcher) (server : Server) (action : Action) : Result :=
  match depth dispatcher with
  | fuel + 1 => iterating server.callbacks fuel server.state action (turn dispatcher server (fuel + 1))
  | 0 => .error
    (Exception.exhaustedBy
      "the depth ran out, as each receive and each call of a function value takes one level; prove the law at a larger depth")

/-- Send `{Kind, Tag, Return}` to the starter, as `proc_lib:init_ack/2` and
`proc_lib:init_fail/3` do. -/
@[expose] def reply (dispatcher : Dispatcher) (starter : PID) (tag : Term) (kind : String)
    (value : Term) : Result :=
  «send/2» dispatcher (.pid starter) (.tuple #[.atom kind, tag, value])

/-- Act on what `init/1` returned, as `gen_server:init_it/6` does. A returned
state is first checked with `holds`, before the starter is answered. -/
@[expose] def initialized (dispatcher : Dispatcher) (module : Term) (callbacks : Callbacks)
    (starter self : PID) (tag returned : Term) : Result := do
  match returned with
  | .tuple ⟨[.atom "ok", state]⟩ => holds callbacks state none do
    let _ ← reply dispatcher starter tag "ack" (.tuple #[.atom "ok", .pid self])
    serve dispatcher ⟨module, callbacks, starter, self, state⟩ .infinity
  | .tuple ⟨[.atom "ok", state, returnedAction]⟩ =>
    match action returnedAction with
    | some (.ok started) => holds callbacks state none do
      let _ ← reply dispatcher starter tag "ack" (.tuple #[.atom "ok", .pid self])
      serve dispatcher ⟨module, callbacks, starter, self, state⟩ started
    | some (.error exception) => .error exception
    | none => .error (.exit (.tuple #[.atom "bad_return_value", returned]))
  | .tuple ⟨[.atom "stop", reason]⟩ => .error (.exit reason)
  | .tuple ⟨[.atom "error", _]⟩ | .atom "ignore" =>
    let _ ← reply dispatcher starter tag "nack" returned
    .error (.exit (.atom "normal"))
  | returned => .error (.exit (.tuple #[.atom "bad_return_value", returned]))

/-- The server process, from `proc_lib:init_p/5` to `gen_server:init_it/6`. A
throw from `init/1` is its return value. Other exceptions end the server, as
`proc_lib:exit_p/3` does, with the reason of an uncaught exception. -/
@[expose] def server (dispatcher : Dispatcher) (module : Term) (callbacks : Callbacks)
    (argument : Term) (starter : PID) (tag parent ancestors : Term) : Result :=
  .get fun env => .set { env with pdict := [(.atom "$initial_call", initialCall module),
    (.atom "$ancestors", .cons parent ancestors)] } <|
  initializing dispatcher module callbacks argument starter env.currentPid tag
where
  /-- Call `init/1` in the server, `self`, and act on what it returned. -/
  initializing (dispatcher : Dispatcher) (module : Term) (callbacks : Callbacks) (argument : Term)
      (starter self : PID) (tag : Term) : Result :=
    Result.tryWith (callback callbacks.«init/1» (· argument))
      (initialized dispatcher module callbacks starter self tag) fun
      | .throw returned => initialized dispatcher module callbacks starter self tag returned
      | .error reason => .error (.exit (.tuple #[reason, .nil]))
      | exception => .error exception

/-- How the started server answered the starter. -/
inductive Started where
  | ack (value : Term)
  | nack (value : Term)
  | down (reason : Term)

/-- Select the server's answer, as `proc_lib:sync_start/3` does. The `DOWN`
message is OTP's tagged one, which the starter always consumes. -/
@[expose] def answer (tag monitor : List Nat) (child : PID) : Term → Option Started
  | .tuple ⟨[.atom "ack", .reference found, value]⟩ =>
    if Concurrent.Kernel.pidEq found tag then some (.ack value) else none
  | .tuple ⟨[.atom "nack", .reference found, value]⟩ =>
    if Concurrent.Kernel.pidEq found tag then some (.nack value) else none
  | .tuple ⟨[.atom "DOWN", .reference found, .atom "process", .pid source, reason]⟩ =>
    if Concurrent.Kernel.pidEq found monitor && Concurrent.Kernel.pidEq source child then
      some (.down reason)
    else none
  | _ => none

/-- Remove the link and any `EXIT` message from it, as `proc_lib:flush_EXIT/1` does. -/
@[expose] def flushExit (dispatcher : Dispatcher) (child : PID) : Result := do
  let _ ← «unlink/1» dispatcher (.pid child)
  .receive .immediate (fun _ _ message => match message with
      | .tuple ⟨[.atom "EXIT", .pid source, _]⟩ =>
        if Concurrent.Kernel.pidEq source child then some () else none
      | _ => none)
    fun _ => .ok (.atom "ok")

/-- Wait for the server's `DOWN` message, as `proc_lib:await_DOWN/3` does. -/
@[expose] def awaitDown (monitor : List Nat) (child : PID) : Result :=
  .receive .infinity (fun _ _ message => match message with
      | .tuple ⟨[.atom "DOWN", .reference found, .atom "process", .pid source, _]⟩ =>
        if Concurrent.Kernel.pidEq found monitor && Concurrent.Kernel.pidEq source child then
          some message
        else none
      | _ => none)
    fun
      | some message => .ok message
      | none => .error .exhausted

/-- The starter's `$ancestors`, or `[]` when it is not a list, as
`proc_lib:get_ancestors/0` reads it. -/
@[expose] def ancestors (pdict : List (Term × Term)) : Term :=
  match Term.mapLookup pdict (.atom "$ancestors") with
  | some .nil => .nil
  | some (.cons head tail) => .cons head tail
  | _ => .nil

/-- Start a server linked to the caller, as `GenServer.start_link/2` does, and
return `{ok, Pid}`, `ignore`, or `{error, Reason}`. The starter allocates the
tag, then the monitor's reference as it spawns the server. -/
@[expose] def start (dispatcher : Dispatcher) (module : Term) (callbacks : Callbacks)
    (argument : Term) : Result :=
  .get fun env =>
  let starter := env.currentPid
  .set { env with refCounter := env.refCounter + 1 } <|
  spawning dispatcher module callbacks argument starter (starter ++ [env.refCounter + 1])
    (starter ++ [env.refCounter + 2]) (ancestors env.pdict)
where
  /-- Find the starter's name, the server's parent, then spawn the server with
  the tag and the monitor's reference, and wait for its answer. -/
  spawning (dispatcher : Dispatcher) (module : Term) (callbacks : Callbacks) (argument : Term)
      (starter tagId monitor : PID) (ancestors : Term) : Result := do
    let name ← «process_info/2» dispatcher (.pid starter) (.atom "registered_name")
    match name with
    | .tuple ⟨[.atom "registered_name", parent]⟩ =>
      spawned dispatcher module callbacks argument starter tagId monitor parent ancestors
    | _ => spawned dispatcher module callbacks argument starter tagId monitor (.pid starter) ancestors
  /-- Spawn the server, and wait for its answer. -/
  spawned (dispatcher : Dispatcher) (module : Term) (callbacks : Callbacks) (argument : Term)
      (starter tagId monitor : PID) (parent ancestors : Term) : Result :=
    .schedule { link := true, monitor := true, senders := callbacks.histories }
      (server dispatcher module callbacks argument starter (.reference tagId) parent ancestors) fun child =>
      .receive .infinity (fun _ _ => answer tagId monitor child) fun
        | some (.ack value) => do
          let _ ← «demonitor/2» dispatcher (.reference monitor) (.cons (.atom "flush") .nil)
          pure value
        | some (.nack value) => do
          let _ ← flushExit dispatcher child
          let _ ← awaitDown monitor child
          pure value
        | some (.down reason) => do
          let _ ← flushExit dispatcher child
          pure (.tuple #[.atom "error", reason])
        | none => .error .exhausted

/-! The client side of `GenServer`: calls and casts from any process. -/

/-- A list of terms. -/
@[expose] def list (terms : List Term) : Term := terms.foldr .cons .nil

/-- A reply or a `DOWN` message for a call's monitor. -/
inductive Answer where
  | reply (reply : Term)
  | down (reason : Term)

/-- Select a call's reply, tagged with `tag`, or its monitor's `DOWN` message. -/
@[expose] def callAnswer (tag : Term) (monitor : List Nat) : Term → Option Answer
  | .tuple ⟨[found, reply]⟩ =>
    if Term.equalExact (Term.fuel found tag) found tag then some (.reply reply) else none
  | .tuple ⟨[.atom "DOWN", .reference found, _, _, reason]⟩ =>
    if Concurrent.Kernel.pidEq found monitor then some (.down reason) else none
  | _ => none

/-- Call a local process, as `gen:do_call/4` does, returning `{ok, Reply}`. A
call without a timeout tags its request with the monitor's reference. A call
with one tags it with an alias of the monitor, `[alias | Reference]`, so a
reply after the timeout is dropped, and takes a reply that arrived as the
monitor ended. The tag is built from the reference `monitor/2` or `monitor/3`
returns, so
proofs see its shape (`CallTag`). -/
@[expose] def doCall (dispatcher : Dispatcher) (server : PID) (label request timeout : Term) :
    Result :=
  .get fun env =>
  if Concurrent.Kernel.pidEq server env.currentPid then .error (.exit (.atom "calling_self")) else
  let caller := Term.pid env.currentPid
  match timeout with
  | .atom "infinity" => do
    let monitor ← «monitor/2» dispatcher (.atom "process") (.pid server)
    match monitor with
    | .reference reference => awaitReply dispatcher server label request caller monitor reference
    | _ => awaitReply dispatcher server label request caller monitor []
  | _ => do
    let monitor ← «monitor/3» dispatcher (.atom "process") (.pid server)
      (list [.tuple #[.atom "alias", .atom "demonitor"]])
    match monitor with
    | .reference reference =>
      awaitReplyFor dispatcher server label request timeout caller monitor reference
    | _ => awaitReplyFor dispatcher server label request timeout caller monitor []
where
  /-- Send the call tagged with the monitor's reference, and wait for its
  reply or the monitor's `DOWN` message. -/
  awaitReply (dispatcher : Dispatcher) (server : PID) (label request caller monitor : Term)
      (reference : List Nat) : Result := do
    let tag := Term.reference reference
    let _ ← «send/2» dispatcher (.pid server)
      (.tuple #[label, .tuple #[caller, tag], request])
    .receive .infinity (fun _ _ => callAnswer tag reference) fun
      | some (.reply reply) => do
        let _ ← «demonitor/2» dispatcher monitor (list [.atom "flush"])
        pure (.tuple #[.atom "ok", reply])
      | some (.down reason) => .error (.exit reason)
      | none => .error .exhausted
  /-- Send the call tagged with an alias of the monitor, and wait for its reply,
  the monitor's `DOWN` message, or the timeout. -/
  awaitReplyFor (dispatcher : Dispatcher) (server : PID) (label request timeout caller monitor : Term)
      (reference : List Nat) : Result := do
    let tag := Term.cons (.atom "alias") (.reference reference)
    -- `erlang:send/3` with `[noconnect]` sends as `!` does to a local process.
    let _ ← «send/2» dispatcher (.pid server) (.tuple #[label, .tuple #[caller, tag], request])
    Result.receiveWith timeout (fun _ => callAnswer tag reference) fun
      | some (.reply reply) => do
        let _ ← «demonitor/2» dispatcher monitor (list [.atom "flush"])
        pure (.tuple #[.atom "ok", reply])
      | some (.down (.atom "noconnection")) =>
        .error (.exit (.tuple #[.atom "nodedown", .atom "nonode@nohost"]))
      | some (.down reason) => .error (.exit reason)
      | none => do
        let _ ← «demonitor/2» dispatcher monitor (list [.atom "flush"])
        .receive .immediate (fun _ _ message => match callAnswer tag reference message with
            | some (.reply reply) => some reply
            | _ => none) fun
          | some reply => pure (.tuple #[.atom "ok", reply])
          | none => .error (.exit (.atom "timeout"))

/-- Call a server found, as Elixir's `GenServer.call/3` does once its timeout
is valid: exits of the call are wrapped as
`{Reason, {GenServer, call, [Server, Request, Timeout]}}`. -/
@[expose] def elixirCall (dispatcher : Dispatcher) (server request timeout : Term) : Result :=
  match server with
  | .pid pid =>
    Result.tryWith (doCall dispatcher pid (.atom "$gen_call") request timeout)
      (fun
        | .tuple ⟨[.atom "ok", reply]⟩ => .ok reply
        | returned => .error (.error (.tuple #[.atom "try_clause", returned])))
      fun
        | .exit reason => .error (.exit (.tuple #[reason, .tuple #[.atom "Elixir.GenServer",
            .atom "call", list [server, request, timeout]]]))
        | exception => .error exception
  | .atom _ | .tuple ⟨[.atom "global", _]⟩ | .tuple ⟨[.atom "via", _, _]⟩ =>
      .error (Exception.exhaustedBy "processes registered by name are not modeled")
  | .tuple ⟨[.atom _, .atom _]⟩ =>
      .error (Exception.exhaustedBy "processes registered by name are not modeled")
  | _ => .error (.error (.atom "function_clause"))

/-- A tag `doCall` names its caller with: a monitor's reference, or an alias of
it, `[alias | Reference]`. -/
@[expose] def CallTag : Term → Prop
  | .reference _ => True
  | .cons (.atom "alias") (.reference _) => True
  | _ => False

/-- The process a call reaches, as `gen:do_for_proc/2` finds it, or how the
call ends. `{Name, node()}` names `Name` on this node. -/
@[expose] def doForProc : Term → Except Exception Term
  | .pid pid => .ok (.pid pid)
  | .atom _ => .error (Exception.exhaustedBy "processes registered by name are not modeled")
  | .tuple ⟨[.atom "global", _]⟩ => .error
    (Exception.exhaustedBy
      "processes registered by name are not modeled")
  | .tuple ⟨[.atom "via", _, _]⟩ => .error
    (Exception.exhaustedBy
      "processes registered by name are not modeled")
  | .tuple ⟨[name, .atom "nonode@nohost"]⟩ => doForProc name
  | .tuple ⟨[_, .atom _]⟩ => .error
    (Exception.exhaustedBy
      "processes registered by name are not modeled")
  | _ => .error (.error (.atom "function_clause"))

/-- Call a process and wait for its reply, returning `{ok, Reply}`, as
`gen:call/4` does: the timeout is checked first, then the process found. -/
@[expose] def genCall (dispatcher : Dispatcher) (process label request timeout : Term) : Result :=
  match timeout with
  | .integer duration =>
    if duration ≥ 0 then callProcess dispatcher process label request timeout
    else .error (.error (.atom "function_clause"))
  | .atom "infinity" => callProcess dispatcher process label request timeout
  | _ => .error (.error (.atom "function_clause"))
where
  /-- Call the process found, once the timeout is valid. -/
  callProcess (dispatcher : Dispatcher) (process label request timeout : Term) : Result :=
    match doForProc process with
    | .ok (.pid pid) => doCall dispatcher pid label request timeout
    | .ok _ => .error .exhausted
    | .error exception => .error exception

/-- Send a request to a server without waiting, as `GenServer.cast/2` and
`gen_server:cast/2` both do, returning `ok`. -/
@[expose] def cast (dispatcher : Dispatcher) (server request : Term) : Result :=
  match server with
  | .tuple ⟨[.atom "global", _]⟩ | .tuple ⟨[.atom "via", _, _]⟩ => .error
    (Exception.exhaustedBy
      "processes registered by name are not modeled")
  | .tuple ⟨[.atom _, .atom _]⟩ | .atom _ => .error
    (Exception.exhaustedBy
      "processes registered by name are not modeled")
  | .pid pid => do
    let _ ← «send/2» dispatcher (.pid pid) (.tuple #[.atom "$gen_cast", request])
    pure (.atom "ok")
  | _ => .error (.error (.atom "function_clause"))

/-- What `catch` makes of an exception: a thrown value, or `{'EXIT', Reason}`,
with `{Reason, Stacktrace}` for errors. `exhausted` does not return, so `catch`
never sees it. -/
@[expose] def caught : Exception → Term
  | .throw value => value
  | .error reason => .tuple #[.atom "EXIT", .tuple #[reason, .nil]]
  | .exit reason => .tuple #[.atom "EXIT", reason]
  | .exhausted => .atom "exhausted"

/-- `case catch gen:call(...) of`, as `gen_server:call/2,3` do: the reply,
or an exit with `{Reason, {gen_server, call, Arguments}}`. -/
@[expose] def callCaught (call : Result) (arguments : List Term) : Result :=
  let answer (returned : Term) : Result :=
    match returned with
    | .tuple ⟨[.atom "ok", reply]⟩ => .ok reply
    | .tuple ⟨[.atom "EXIT", reason]⟩ => .error (.exit (.tuple #[reason,
        .tuple #[.atom "gen_server", .atom "call", list arguments]]))
    | returned => .error (.error (.tuple #[.atom "case_clause", returned]))
  Result.tryWith call answer fun
    | .exhausted => .error .exhausted
    | exception => answer (caught exception)

/-- Stop a process and wait for it to end, as `proc_lib:stop/3` does with an
infinite timeout, returning `ok`: it asks the process to end with `reason`
with `sys:terminate/3`, then waits for its `DOWN` message, raising the reason
it carries when it is another one. A reply other than `ok` raises
`{try_clause, Reply}`. A process that does not exist raises `noproc`, and other exits of the request are raised as
`{Reason, {sys, terminate, [Pid, StopReason, infinity]}}`. -/
@[expose] def procStop (dispatcher : Dispatcher) (process : PID) (reason : Term) : Result := do
  let monitor ← «monitor/2» dispatcher (.atom "process") (.pid process)
  match monitor with
  | .reference reference => stopWith dispatcher process reason monitor reference
  | _ => stopWith dispatcher process reason monitor []
where
  /-- Ask the process to end, and wait for its `DOWN` message. -/
  stopWith (dispatcher : Dispatcher) (process : PID) (reason monitor : Term) (reference : List Nat) : Result :=
    let flush := list [.atom "flush"]
    let await : Result :=
      .receive .infinity (fun _ _ message => match message with
          | .tuple ⟨[.atom "DOWN", .reference found, _, _, exited]⟩ =>
            if Concurrent.Kernel.pidEq found reference then some exited else none
          | _ => none) fun
        | some exited =>
          if Term.equalExact (Term.fuel exited reason) exited reason then pure (.atom "ok")
          else .error (.exit exited)
        | none => .error .exhausted
    let request := Term.tuple #[.atom "terminate", reason]
    -- `try sys:terminate(...) of ok -> ...`: other replies raise `try_clause`,
    -- leaving the monitor.
    Result.tryWith (genCall dispatcher (.pid process) (.atom "system") request (.atom "infinity"))
      (fun
        | .tuple ⟨[.atom "ok", .atom "ok"]⟩ => await
        | .tuple ⟨[_, reply]⟩ => .error (.error (.tuple #[.atom "try_clause", reply]))
        | returned => .error (.error (.tuple #[.atom "try_clause", returned]))) fun
      | .exit (.atom "noproc") => do
        let _ ← «demonitor/2» dispatcher monitor flush
        .error (.exit (.atom "noproc"))
      | .exit (.atom "timeout") => do
        let _ ← «demonitor/2» dispatcher monitor flush
        .error (.exit (.atom "timeout"))
      | .exit exited =>
        if Term.equalExact (Term.fuel exited reason) exited reason then await else do
        let _ ← «demonitor/2» dispatcher monitor flush
        .error (.exit (.tuple #[exited, .tuple #[.atom "sys", .atom "terminate",
          list [.pid process, reason, .atom "infinity"]]]))
      | exception => .error exception

end Lynx.Servers.GenServer
