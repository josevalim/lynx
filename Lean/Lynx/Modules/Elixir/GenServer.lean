module

public import Lynx.GenServer

public section

/-! Calls and casts to generic servers, as Elixir's `GenServer` implements
them on top of OTP's `gen`. Starting servers is modeled by
`Lynx.GenServer.start`, which the translator calls for
`GenServer.start_link/2`. -/

namespace Elixir.GenServer

open Lynx

/-- Call a server and wait for its reply, as `GenServer.call/3` does: invalid
timeouts raise `function_clause`, servers are found as `GenServer.whereis/1`
finds them, and exits of the call are wrapped as
`{Reason, {GenServer, call, [Server, Request, Timeout]}}`. Registered names
and distribution are not modeled, so calls to names do not return. -/
@[expose] def «call/3» (dispatcher : Dispatcher) (server request timeout : Term) : Result :=
  let valid := match timeout with
    | .integer duration => decide (duration ≥ 0)
    | .atom "infinity" => true
    | _ => false
  if !valid then .error (.error (.atom "function_clause")) else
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
  | .atom _ | .tuple ⟨[.atom "global", _]⟩ | .tuple ⟨[.atom "via", _, _]⟩ => .error .exhausted
  | .tuple ⟨[.atom _, .atom _]⟩ => .error .exhausted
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

end Elixir.GenServer
