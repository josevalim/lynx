module

public import Lynx.Servers.GenServer

public section

/-! Calls, casts, replies, and stops of generic servers, as OTP 30's `gen_server` implements
them. Starting servers is modeled by `Lynx.Servers.GenServer.start`, which the
translator calls for `GenServer.start_link/2`. Registered names and
distribution are not modeled, so calls and casts to names do not return. -/

namespace Erlang.gen_server

open Lynx Lynx.Servers

/-- Call a server and wait for its reply, as `gen_server:call/3` does. -/
@[expose] def «call/3» (dispatcher : Dispatcher) (server request timeout : Term) : Result :=
  GenServer.callCaught (GenServer.genCall dispatcher server (.atom "$gen_call") request timeout)
    [server, request, timeout]

/-- Call a server with the default timeout of 5 seconds, as
`gen_server:call/2` does. -/
@[expose] def «call/2» (dispatcher : Dispatcher) (server request : Term) : Result :=
  GenServer.callCaught
    (GenServer.genCall dispatcher server (.atom "$gen_call") request (.integer 5000))
    [server, request]

/-- Send a request to a server without waiting, as `gen_server:cast/2` does,
returning `ok`. Registered names and distribution are not modeled, so casts to
names do not return. -/
@[expose] def «cast/2» (dispatcher : Dispatcher) (server request : Term) : Result :=
  GenServer.cast dispatcher server request

/-- Reply to a caller, as `gen_server:reply/2` does through `gen:reply/2`
(`Lynx.Servers.GenServer.respond`), returning `ok`. -/
@[expose] def «reply/2» (dispatcher : Dispatcher) (client reply : Term) : Result :=
  GenServer.respond dispatcher client reply

/-- Stop a server and wait for it to end, as `gen_server:stop/3` does through
`gen:stop/3`, returning `ok`. Invalid timeouts raise `function_clause`.
Finite timeouts are not modeled: `proc_lib:stop/3` measures the time left with
the monotonic clock. They do not return, nor do registered names and
distribution. -/
@[expose] def «stop/3» (dispatcher : Dispatcher) (server reason timeout : Term) : Result :=
  match timeout with
  | .atom "infinity" =>
    match GenServer.doForProc server with
    | .ok (.pid pid) => GenServer.procStop dispatcher pid reason
    | .ok _ => .error .exhausted
    | .error exception => .error exception
  | .integer duration => if duration ≥ 0 then .error
    (Exception.exhaustedBy
      "stop timeouts other than infinity are not modeled")
      else .error (.error (.atom "function_clause"))
  | _ => .error (.error (.atom "function_clause"))

/-- Stop a server with reason `normal`, as `gen_server:stop/1` does. -/
@[expose] def «stop/1» (dispatcher : Dispatcher) (server : Term) : Result :=
  «stop/3» dispatcher server (.atom "normal") (.atom "infinity")

end Erlang.gen_server
