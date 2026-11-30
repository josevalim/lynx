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

def «handle_call/3» (_0 : Lynx.Term) (_1 : Lynx.Term) (_2 : Lynx.Term) :
    Except Lynx.Exception Lynx.Term :=
  pure (Lynx.Term.tuple #[Lynx.Term.atom "reply", _0, _2])

def «handle_cast/2» (_0 : Lynx.Term) (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  pure (Lynx.Term.tuple #[Lynx.Term.atom "noreply", _1])

def «handle_info/2» (_0 : Lynx.Term) (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  pure (Lynx.Term.tuple #[Lynx.Term.atom "noreply", _1])

def «start/1» (lynxDispatch : Lynx.Dispatcher) (_0 : Lynx.Term) : Lynx.Result Lynx.Term :=
  Lynx.Servers.GenServer.start lynxDispatch (Lynx.Term.atom "gen_servers")
    { «init/1» := Option.some (fun vlynx_callback_1 => «init/1» lynxDispatch vlynx_callback_1),
      «handle_call/3» :=
        Option.some
          (fun vlynx_callback_1 vlynx_callback_2 vlynx_callback_3 =>
            Lynx.Result.ofExcept
              («handle_call/3» vlynx_callback_1 vlynx_callback_2 vlynx_callback_3)),
      «handle_cast/2» :=
        Option.some
          (fun vlynx_callback_1 vlynx_callback_2 =>
            Lynx.Result.ofExcept («handle_cast/2» vlynx_callback_1 vlynx_callback_2)),
      «handle_info/2» :=
        Option.some
          (fun vlynx_callback_1 vlynx_callback_2 =>
            Lynx.Result.ofExcept («handle_info/2» vlynx_callback_1 vlynx_callback_2)) }
    _0

end

end Erlang.gen_servers
