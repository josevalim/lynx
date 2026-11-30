module

public import Lynx.Modules.Erlang.erlang

/-! The runtime helpers Elixir compiles `value.field` and `value.field()` to,
from `elixir_erl_pass.erl`. Deprecation warnings are logging, which is not
modeled. -/

public section

namespace Erlang.elixir_erl_pass

open Lynx

/-- `value.field` when `value` is not a map with the key: an atom calls
`Module.field()`, as `apply/3` does, and other values return the error to
raise, `{badmap, Value}` or, for a map without the key, `{badkey, Key, Map}`. -/
@[expose] def «no_parens_remote/2» {m : Type → Type u} [Monad m] [MonadExceptOf Exception m]
    [Dispatch m] (dispatcher : Dispatcher) (value key : Term) : m Term :=
  match value with
  | .atom "nil" | .atom "false" | .atom "true" =>
    pure (.tuple #[.atom "error", .tuple #[.atom "badmap", value]])
  | .atom _ => do
    let returned ← Erlang.erlang.«apply/3» dispatcher value key .nil
    pure (.tuple #[.atom "ok", returned])
  | .map _ => pure (.tuple #[.atom "error", .tuple #[.atom "badkey", key, value]])
  | _ => pure (.tuple #[.atom "error", .tuple #[.atom "badmap", value]])

/-- `map.field()` when `map` has the key: its value. -/
@[expose] def «parens_map_field/2» (_key value : Term) : Except Exception Term := .ok value

end Erlang.elixir_erl_pass
