module

public import Lynx.GenServer

public section

/-! Calls and casts to generic servers, as OTP 30's `gen_server` implements
them. Starting servers is modeled by `Lynx.GenServer.start`, which the
translator calls for `GenServer.start_link/2`. Registered names and
distribution are not modeled, so calls and casts to names do not return. -/

namespace Erlang.gen_server

open Lynx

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

end Erlang.gen_server
