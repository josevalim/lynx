module

public import Lynx.Term

/-! The runtime helpers Elixir compiles `value.field` and `value.field()` to,
from `elixir_erl_pass.erl`. Deprecation warnings are logging, which is not
modeled. -/

public section

namespace Erlang.elixir_erl_pass

open Lynx

/-- `value.field` when `value` is not a map with the key: the error to raise,
`{badkey, Key, Map}` for a map, and `{badmap, Value}` otherwise. Atoms are not
maps either, as future Elixir versions treat them, rather than calling the
deprecated `Module.field()`. -/
@[expose] def «no_parens_remote/2» (value key : Term) : Except Exception Term :=
  match value with
  | .map _ => .ok (.tuple #[.atom "error", .tuple #[.atom "badkey", key, value]])
  | _ => .ok (.tuple #[.atom "error", .tuple #[.atom "badmap", value]])

/-- `map.field()` when `map` has the key: its value. -/
@[expose] def «parens_map_field/2» (_key value : Term) : Except Exception Term := .ok value

end Erlang.elixir_erl_pass
