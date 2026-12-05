module

public import Lynx.Servers.GenServer

public section

/-! Calls, casts, replies, and stops of generic servers, as Elixir's `GenServer` implements
them on top of OTP's `gen`. Starting servers is modeled by
`Lynx.Servers.GenServer.start`, which the translator calls for
`GenServer.start_link/2`. -/

namespace Elixir.GenServer

open Lynx Lynx.Servers

/-- Call a server and wait for its reply, as `GenServer.call/3` does: invalid
timeouts raise `function_clause`, servers are found as `GenServer.whereis/1`
finds them, and exits of the call are wrapped as
`{Reason, {GenServer, call, [Server, Request, Timeout]}}`. Registered names
and distribution are not modeled, so calls to names do not return. -/
@[expose] def «call/3» (dispatcher : Dispatcher) (server request timeout : Term) : Result :=
  match timeout with
  | .integer duration =>
    if duration ≥ 0 then callServer dispatcher server request timeout
    else .error (.error (.atom "function_clause"))
  | .atom "infinity" => callServer dispatcher server request timeout
  | _ => .error (.error (.atom "function_clause"))
where
  /-- Call the server found, once the timeout is valid. -/
  callServer (dispatcher : Dispatcher) (server request timeout : Term) : Result :=
  match server with
  | .pid pid =>
    Result.tryWith (GenServer.doCall dispatcher pid (.atom "$gen_call") request timeout)
      (fun
        | .tuple ⟨[.atom "ok", reply]⟩ => .ok reply
        | returned => .error (.error (.tuple #[.atom "try_clause", returned])))
      fun
        | .exit reason => .error (.exit (.tuple #[reason, .tuple #[.atom "Elixir.GenServer",
            .atom "call", GenServer.list [server, request, timeout]]]))
        | exception => .error exception
  | .atom _ | .tuple ⟨[.atom "global", _]⟩ | .tuple ⟨[.atom "via", _, _]⟩ =>
      .error (Exception.exhaustedBy "processes registered by name are not modeled")
  | .tuple ⟨[.atom _, .atom _]⟩ =>
      .error (Exception.exhaustedBy "processes registered by name are not modeled")
  | _ => .error (.error (.atom "function_clause"))

/-- Call a server with the default timeout of 5 seconds, as
`GenServer.call/2` does. -/
@[expose] def «call/2» (dispatcher : Dispatcher) (server request : Term) : Result :=
  «call/3» dispatcher server request (.integer 5000)

/-- Send a request to a server without waiting, as `GenServer.cast/2` does,
returning `ok`. Registered names and distribution are not modeled, so casts to
names do not return. -/
@[expose] def «cast/2» (dispatcher : Dispatcher) (server request : Term) : Result :=
  GenServer.cast dispatcher server request

/-- Reply to a caller, as `GenServer.reply/2` does through `gen:reply/2`
(`Lynx.Servers.GenServer.respond`), returning `ok`. -/
@[expose] def «reply/2» (dispatcher : Dispatcher) (client reply : Term) : Result :=
  GenServer.respond dispatcher client reply

/-- Stop a server and wait for it to end, as `GenServer.stop/3` does,
returning `ok`: a server stopping itself exits with `calling_self`, and exits
of `proc_lib:stop/3` are wrapped as
`{Reason, {GenServer, stop, [Server, Reason, Timeout]}}`. Invalid timeouts
raise `function_clause` once `proc_lib:stop/3` monitored the server. Finite
timeouts are not modeled: `proc_lib:stop/3` measures the time left with the monotonic
clock. They do not return, nor do registered names and distribution. -/
@[expose] def «stop/3» (dispatcher : Dispatcher) (server reason timeout : Term) : Result :=
  let wrap (exited : Term) : Exception :=
    .exit (.tuple #[exited, .tuple #[.atom "Elixir.GenServer", .atom "stop",
      GenServer.list [server, reason, timeout]]])
  -- `proc_lib:stop/3` monitors before `gen:call/4` rejects the timeout.
  let invalid : Result := do
    let _ ← Erlang.erlang.«monitor/2» dispatcher (.atom "process") server
    .error (.error (.atom "function_clause"))
  match server with
  | .pid pid => .get fun env =>
    if Concurrent.Kernel.pidEq pid env.currentPid then .error (wrap (.atom "calling_self")) else
    match timeout with
    | .atom "infinity" =>
      Result.tryWith (GenServer.procStop dispatcher pid reason) .ok fun
        | .exit exited => .error (wrap exited)
        | exception => .error exception
    | .integer duration =>
      if duration ≥ 0 then .error
        (Exception.exhaustedBy
          "stop timeouts other than infinity are not modeled") else invalid
    | _ => invalid
  | .atom _ | .tuple ⟨[.atom "global", _]⟩ | .tuple ⟨[.atom "via", _, _]⟩ =>
      .error (Exception.exhaustedBy "processes registered by name are not modeled")
  | .tuple ⟨[.atom _, .atom _]⟩ =>
      .error (Exception.exhaustedBy "processes registered by name are not modeled")
  | _ => .error (.error (.atom "function_clause"))

/-- Stop a server with an infinite timeout, as `GenServer.stop/2` does. -/
@[expose] def «stop/2» (dispatcher : Dispatcher) (server reason : Term) : Result :=
  «stop/3» dispatcher server reason (.atom "infinity")

/-- Stop a server with reason `normal`, as `GenServer.stop/1` does. -/
@[expose] def «stop/1» (dispatcher : Dispatcher) (server : Term) : Result :=
  «stop/3» dispatcher server (.atom "normal") (.atom "infinity")

end Elixir.GenServer
