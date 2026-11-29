module

public import Lynx.Modules.Erlang.erlang.Process
public import Lynx.Concurrent.Kernel

public section

/-! Generic servers started by `GenServer.start_link/2` with a module known at
compile time.
The translator replaces each call with `Lynx.GenServer.start`, passing the
callbacks the module defines as Lean functions, so the server calls them
directly instead of through the program table.

The starter and the server take the steps OTP's `proc_lib:start_link/5` and
`gen_server:init_it/6` take (OTP 30), from the same process operations, except
that neither has steps of its own to read or update its environment, as other
processes cannot observe them. Logging is not modeled: crash reports have no effect, and neither does
`format_status`, which OTP only calls for them. Started servers handle
messages with `handle_info/2` and end with `terminate/2`; calls, casts,
continues, and system messages are not modeled yet and do not return. -/

namespace Lynx.GenServer

open Lynx Erlang.erlang

/-- The callbacks of a server's module the model uses, or `none` when the
module does not define them. The translator passes those the module defines,
and fills the fields this structure has. -/
structure Callbacks where
  «init/1» : Option (Term → Result) := none
  «handle_info/2» : Option (Term → Term → Result) := none
  «terminate/2» : Option (Term → Term → Result) := none

/-- Call a callback the module may not define: as in OTP, calling one it does
not define raises `undef`. -/
@[expose] def callback {α : Type 1} (function : Option α) (apply : α → Result) : Result :=
  match function with
  | some function => apply function
  | none => .error (.error (.atom "undef"))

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
valid: `none` when OTP exits with `bad_return_value`. Times that start a timer
are not modeled and do not return. -/
@[expose] def timer (time message : Term) (absolute : Bool) :
    Option (Except Exception Action) :=
  match time, absolute with
  | .atom "infinity", _ => some (.ok .infinity)
  | .integer 0, false => some (.ok (.message message))
  | .integer duration, false => if duration > 0 then some (.error .exhausted) else none
  | .integer _, true => some (.error .exhausted)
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
  | .tuple ⟨[.atom "timeout", time, message]⟩ | .tuple ⟨[.atom "hibernate", time, message]⟩ =>
    timer time message false
  | .tuple ⟨[.atom "timeout", time, message, options]⟩
  | .tuple ⟨[.atom "hibernate", time, message, options]⟩ =>
    -- `listify/1` wraps a single option in a list.
    let options := match options with
      | .nil | .cons .. => options
      | option => .cons option .nil
    (absolute false options).bind (timer time message)
  | _ => none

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
  match server.callbacks.«terminate/2» with
  | none => .error exception
  | some terminate =>
    let reason := match exception with
      | .error reason => .tuple #[reason, .nil]
      | exception => exception.reason
    Result.tryWith (terminate reason state) (fun _ => .error exception) fun
      | .throw _ => .error exception
      | raised => .error raised

/-- Act on what `handle_info/2` returned, as `gen_server:handle_common_reply/5`
does, continuing with `next`. A bad return or action ends the server with the
state before the message. -/
@[expose] def replied (dispatcher : Dispatcher) (server : Server)
    (next : Server → Action → Result) (returned : Term) : Result :=
  match returned with
  | .tuple ⟨[.atom "noreply", state]⟩ => next { server with state } .infinity
  | .tuple ⟨[.atom "noreply", state, returnedAction]⟩ =>
    match action returnedAction with
    | some (.ok started) => next { server with state } started
    | some (.error exception) => .error exception
    | none => terminate dispatcher server server.state
        (.exit (.tuple #[.atom "bad_return_value", returned])) true
  | .tuple ⟨[.atom "stop", reason, state]⟩ =>
    terminate dispatcher { server with state } state (.exit reason) true
  | returned => terminate dispatcher server server.state
      (.exit (.tuple #[.atom "bad_return_value", returned])) true

/-- Handle a message, as `gen_server:decode_msg/6` and `gen_server:handle_msg/3`
do, continuing with `next`. An `EXIT` message from the parent, which arrives
when the server traps exits, ends it with its reason. Other messages go to
`handle_info/2`; a server that does not define it keeps its state. A throw is
the callback's return value, and other exceptions end the server. System
messages, calls, and casts are not modeled yet and do not return. -/
@[expose] def handle (dispatcher : Dispatcher) (server : Server)
    (next : Server → Action → Result) (message : Term) : Result :=
  let info : Result :=
    match server.callbacks.«handle_info/2» with
    | none => next server .infinity
    | some handleInfo =>
      Result.tryWith (handleInfo message server.state) (replied dispatcher server next) fun
        | .throw returned => replied dispatcher server next returned
        | exception => terminate dispatcher server server.state exception false
  match message with
  | .tuple ⟨[.atom "system", _, _]⟩ => .error .exhausted
  | .tuple ⟨[.atom "EXIT", .pid source, reason]⟩ =>
    if Concurrent.Kernel.pidEq source server.parent then
      terminate dispatcher server server.state (.exit reason) true
    else info
  | .tuple ⟨[.atom "$gen_call", _, _]⟩ | .tuple ⟨[.atom "$gen_cast", _]⟩ => .error .exhausted
  | _ => info

/-- The server loop, `gen_server:loop/4`. Each message handled takes the
dispatcher one level down, as receives in translated code do. A timeout
handles the message `timeout`. Continues are not modeled yet and do not
return. -/
@[expose] def serve (dispatcher : Dispatcher) (server : Server) (action : Action) : Result :=
  match dispatcher with
  | ⟨_, _, _, some inner⟩ =>
    match action with
    | .infinity => .receive .infinity (fun _ message => some message) fun
        | some message => handle dispatcher server (serve inner) message
        | none => .error .exhausted
    | .timeout duration => Result.receiveWith duration (fun _ message => some message) fun
        | some message => handle dispatcher server (serve inner) message
        | none => handle dispatcher server (serve inner) (.atom "timeout")
    | .message message => handle dispatcher server (serve inner) message
    | .continue _ => .error .exhausted
  | _ => .error .exhausted

/-- Send `{Kind, Tag, Return}` to the starter, as `proc_lib:init_ack/2` and
`proc_lib:init_fail/3` do. -/
@[expose] def reply (dispatcher : Dispatcher) (starter : PID) (tag : Term) (kind : String)
    (value : Term) : Result :=
  «send/2» dispatcher (.pid starter) (.tuple #[.atom kind, tag, value])

/-- Act on what `init/1` returned, as `gen_server:init_it/6` does. -/
@[expose] def initialized (dispatcher : Dispatcher) (module : Term) (callbacks : Callbacks)
    (starter self : PID) (tag returned : Term) : Result := do
  match returned with
  | .tuple ⟨[.atom "ok", state]⟩ =>
    let _ ← reply dispatcher starter tag "ack" (.tuple #[.atom "ok", .pid self])
    serve dispatcher ⟨module, callbacks, starter, self, state⟩ .infinity
  | .tuple ⟨[.atom "ok", state, returnedAction]⟩ =>
    match action returnedAction with
    | some (.ok started) =>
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
  Result.tryWith (callback callbacks.«init/1» (· argument))
    (initialized dispatcher module callbacks starter env.currentPid tag) fun
    | .throw returned => initialized dispatcher module callbacks starter env.currentPid tag returned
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
    if Concurrent.Kernel.pidEq found monitor && Concurrent.Kernel.pidEq source child then some (.down reason) else none
  | _ => none

/-- Remove the link and any `EXIT` message from it, as `proc_lib:flush_EXIT/1` does. -/
@[expose] def flushExit (dispatcher : Dispatcher) (child : PID) : Result := do
  let _ ← «unlink/1» dispatcher (.pid child)
  .receive .immediate (fun _ message => match message with
      | .tuple ⟨[.atom "EXIT", .pid source, _]⟩ => if Concurrent.Kernel.pidEq source child then some () else none
      | _ => none)
    fun _ => .ok (.atom "ok")

/-- Wait for the server's `DOWN` message, as `proc_lib:await_DOWN/3` does. -/
@[expose] def awaitDown (monitor : List Nat) (child : PID) : Result :=
  .receive .infinity (fun _ message => match message with
      | .tuple ⟨[.atom "DOWN", .reference found, .atom "process", .pid source, _]⟩ =>
        if Concurrent.Kernel.pidEq found monitor && Concurrent.Kernel.pidEq source child then some message else none
      | _ => none)
    fun
      | some message => .ok message
      | none => .error .exhausted

/-- The starter's `$ancestors`, or `[]` when it is not a list, as
`proc_lib:get_ancestors/0` reads it. -/
@[expose] def ancestors (pdict : List (Term × Term)) : Term :=
  match pdict.findSome? (fun (key, value) =>
      if Term.equalExact (Term.fuel key (.atom "$ancestors")) key (.atom "$ancestors")
      then some value else none : Term × Term → Option Term) with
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
  let tagId := starter ++ [env.refCounter + 1]
  let monitor := starter ++ [env.refCounter + 2]
  .set { env with refCounter := env.refCounter + 1 } <| do
  let name ← «process_info/2» dispatcher (.pid starter) (.atom "registered_name")
  let parent := match name with
    | .tuple ⟨[.atom "registered_name", name]⟩ => name
    | _ => .pid starter
  .schedule { link := true, monitor := true }
    (server dispatcher module callbacks argument starter (.reference tagId) parent
      (ancestors env.pdict)) fun child =>
    .receive .infinity (fun _ => answer tagId monitor child) fun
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

end Lynx.GenServer
