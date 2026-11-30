module

public import Lynx.Term

/-! The runtime helpers Elixir compiles `value.field` and `value.field()` to,
from `elixir_erl_pass.erl`. Deprecation warnings are logging, which is not
modeled. -/

public section

namespace Erlang.elixir_erl_pass

open Lynx

/-- `value.field` when `value` is not a map with the key: values that are not
atoms return the error to raise, `{badmap, Value}` or, for a map, `{badkey,
Key, Map}`. Other atoms call `Module.field()`, a deprecated call, which is not
modeled and does not return, so that field access stays pure. -/
@[expose] def «no_parens_remote/2» (value key : Term) : Except Exception Term :=
  match value with
  | .atom "nil" | .atom "false" | .atom "true" =>
    .ok (.tuple #[.atom "error", .tuple #[.atom "badmap", value]])
  | .atom _ => .error .exhausted
  | .map _ => .ok (.tuple #[.atom "error", .tuple #[.atom "badkey", key, value]])
  | _ => .ok (.tuple #[.atom "error", .tuple #[.atom "badmap", value]])

/-- `map.field()` when `map` has the key: its value. -/
@[expose] def «parens_map_field/2» (_key value : Term) : Except Exception Term := .ok value

end Erlang.elixir_erl_pass
