module

public import Lynx
import Lynx.Runner.Elab
public import Lynx.Modules.Erlang.erlang

@[expose] public section

namespace Erlang.gen_servers

section

set_option «match».ignoreUnusedAlts true

def «init/1» (lynxDispatch : Lynx.Dispatcher) (_0 : Lynx.Term) : Lynx.Result Lynx.Term :=
  match _0 with
  | vParent@(Lynx.Term.pid _) => do
    let _ ← Erlang.erlang.«send/2» lynxDispatch vParent (Lynx.Term.atom "started")
    pure (Lynx.Term.tuple #[Lynx.Term.atom "ok", vParent])
  | vArg => pure (Lynx.Term.tuple #[Lynx.Term.atom "ok", vArg])

def «start/1» (lynxDispatch : Lynx.Dispatcher) (_0 : Lynx.Term) : Lynx.Result Lynx.Term :=
  Lynx.GenServer.start lynxDispatch (Lynx.Term.atom "gen_servers")
    (fun vlynx_gen_server_argument => «init/1» lynxDispatch vlynx_gen_server_argument) _0

end

end Erlang.gen_servers
