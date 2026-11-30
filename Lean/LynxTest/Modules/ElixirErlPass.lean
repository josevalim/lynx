module

import Lynx.Modules.Erlang.elixir_erl_pass

/-! Field access on values that are not maps with the field, as Elixir's
`elixir_erl_pass` runs it. -/

namespace LynxTest.Modules.ElixirErlPass
open Lynx Erlang.elixir_erl_pass

private def access (value : Term) : Except Exception Term :=
  «no_parens_remote/2» (Dispatcher.ofTable [] 1) value (.atom "field")

private def zero : Term.FunTable := [
  { module := "Elixir.Config", name := "field", arity := 0, entry := .pure fun _ _ => .ok (.integer 0) }]

/-- `nil`, booleans, and other values that are not atoms or maps are not maps. -/
theorem not_maps :
    access (.atom "nil") = .ok (.tuple #[.atom "error", .tuple #[.atom "badmap", .atom "nil"]]) ∧
    access (.atom "true") = .ok (.tuple #[.atom "error", .tuple #[.atom "badmap", .atom "true"]]) ∧
    access (.atom "false") = .ok (.tuple #[.atom "error", .tuple #[.atom "badmap", .atom "false"]]) ∧
    access (.tuple #[]) = .ok (.tuple #[.atom "error", .tuple #[.atom "badmap", .tuple #[]]]) ∧
    access (.integer 1) = .ok (.tuple #[.atom "error", .tuple #[.atom "badmap", .integer 1]]) := by
  repeat' apply And.intro
  all_goals rfl

/-- A map without the field is a missing key. -/
theorem missing_key :
    access (.map [(.atom "other", .nil)]) = .ok (.tuple #[.atom "error",
      .tuple #[.atom "badkey", .atom "field", .map [(.atom "other", .nil)]]]) := rfl

/-- Other atoms call the module's function of no arguments, which returns only
when the program can reach it. -/
theorem atom_calls :
    «no_parens_remote/2» (Dispatcher.ofTable zero 1) (.atom "Elixir.Config") (.atom "field") =
      (.ok (.tuple #[.atom "ok", .integer 0]) : Except Exception Term) ∧
    access (.atom "Elixir.Config") = .error .exhausted := by
  repeat' apply And.intro
  all_goals rfl

theorem parens_field_value : «parens_map_field/2» (.atom "field") (.integer 1) = .ok (.integer 1) := rfl

end LynxTest.Modules.ElixirErlPass
