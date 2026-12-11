module

import Lynx.Modules.Erlang.lists
meta import LynxTest.ProofAudit

namespace LynxTest.Modules.Lists
open Lynx Erlang.lists

theorem reverse_empty (tail : Term) : «reverse/2» .nil tail = .ok tail := rfl

theorem reverse_onto_tail (a b tail : Term) :
    «reverse/2» (.cons a (.cons b .nil)) tail = .ok (.cons b (.cons a tail)) := by
  simp [«reverse/2»]

theorem reverse_improper (a tail : Term) :
    «reverse/2» (.cons a (.atom "improper")) tail = .error (.error (.atom "badarg")) := by
  simp [«reverse/2»]

theorem reverse_lists (elements tail : List Term) :
    «reverse/2» (Term.list elements) .nil = .ok (Term.list elements.reverse) ∧
    «reverse/2» (Term.list elements) (Term.list tail) = .ok (Term.list (elements.reverse ++ tail)) ∧
    «reverse/2» (Term.list (elements ++ tail)) .nil =
      .ok (Term.list (tail.reverse ++ elements.reverse)) := by
  simp

theorem reverse_onto_any_tail (elements : List Term) (last : Term) :
    «reverse/2» (Term.list elements) last = .ok (elements.foldl (fun acc head => .cons head acc) last) :=
  «reverse/2_list» elements last

theorem keymember_finds_tuples :
    «keymember/3» (.atom "b") (.integer 1)
        (.cons (.atom "skipped") (.cons (.tuple #[.atom "b", .integer 2]) .nil)) = .ok Term.true ∧
    «keymember/3» (.atom "c") (.integer 1) (.cons (.tuple #[.atom "a"]) .nil) = .ok Term.false ∧
    «keymember/3» (.atom "c") (.integer 0) .nil = .error (.error (.atom "badarg")) := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

/-- The position must be a positive small integer, checked before the list. -/
theorem keyfind_position_small_integer :
    «keyfind/3» (.atom "a") (.integer (2 ^ 59)) (.cons (.tuple #[.atom "a"]) .nil) =
        .error (.error (.atom "badarg")) ∧
    «keyfind/3» (.atom "a") (.integer (2 ^ 59)) .nil = .error (.error (.atom "badarg")) ∧
    «keyfind/3» (.atom "a") (.integer (2 ^ 59 - 1)) (.cons (.tuple #[.atom "a"]) .nil) =
        .ok Term.false ∧
    «keyfind/3» (.atom "a") (.integer (2 ^ 59 - 1)) .nil = .ok Term.false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cbv

/-- Keys compare with `==`, so `2 ^ 53 + 1` does not find `2 ^ 53` as a float,
where OTP 29 does (erlang/otp#12070). -/
theorem keyfind_compares_equal :
    «keyfind/3» (.integer (2 ^ 53 + 1)) (.integer 1) (.cons (.tuple #[.float ⟨false, 1076, 0⟩]) .nil) =
        .ok Term.false ∧
    «keyfind/3» (.integer (2 ^ 53)) (.integer 1) (.cons (.tuple #[.float ⟨false, 1076, 0⟩]) .nil) =
        .ok (.tuple #[.float ⟨false, 1076, 0⟩]) := by
  refine ⟨?_, ?_⟩ <;> cbv

theorem reverse_non_list (tail : Term) :
    «reverse/2» (.integer 1) tail = .error (.error (.atom "badarg")) := rfl

theorem member_found (a : Term) :
    «member/2» (.atom "b") (.cons a (.cons (.atom "b") (.atom "improper"))) = .ok Term.true := by
  cases a <;> simp [«member/2»]

private def floatOne : Term.FiniteFloat :=
  ⟨false, 1023, 0⟩

/-- Membership uses exact equality, so an integer does not match an equal float. -/
theorem member_exact :
    «member/2» (.integer 1) (.cons (.float floatOne) .nil) = .ok Term.false := by
  simp [«member/2»]

theorem member_improper :
    «member/2» (.atom "c") (.cons (.atom "a") (.atom "b")) = .error (.error (.atom "badarg")) := by
  simp [«member/2»]

theorem member_non_list :
    «member/2» (.atom "a") (.atom "foo") = .error (.error (.atom "badarg")) := rfl

/-- Sorting is stable: `1.0` and `1` compare equal (`==`) and keep their order,
as `lists:sort([1.0, 1, 2, 1.0, 1])` returns `[1.0, 1, 1.0, 1, 2]` on OTP 29. -/
theorem sort_stable :
    «sort/1» (Term.list [.float floatOne, .integer 1, .integer 2, .float floatOne, .integer 1]) =
      .ok (Term.list [.float floatOne, .integer 1, .float floatOne, .integer 1, .integer 2]) ∧
    «sort/1» (Term.list [.integer 1, .float floatOne]) = .ok (Term.list [.integer 1, .float floatOne]) ∧
    «sort/1» (Term.list [.atom "b", .integer 3, .tuple #[], .nil]) =
      .ok (Term.list [.integer 3, .atom "b", .tuple #[], .nil]) := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

/-- `usort/1` keeps the first of the terms that compare equal (`==`):
`lists:usort([1.0, 1, 2, 1])` is `[1.0, 2]` and `lists:usort([1, 1.0])` is `[1]`. -/
theorem usort_keeps_first :
    «usort/1» (Term.list [.float floatOne, .integer 1, .integer 2, .integer 1]) =
      .ok (Term.list [.float floatOne, .integer 2]) ∧
    «usort/1» (Term.list [.integer 1, .float floatOne]) = .ok (Term.list [.integer 1]) ∧
    «usort/1» (Term.list [.atom "b", .atom "a", .atom "c", .atom "a"]) =
      .ok (Term.list [.atom "a", .atom "b", .atom "c"]) := by
  refine ⟨?_, ?_, ?_⟩ <;> cbv

/-- Improper lists and other terms raise `function_clause`, whatever their elements. -/
theorem sort_improper :
    «sort/1» (.cons (.integer 1) (.cons (.integer 2) (.integer 3))) = .error (.error (.atom "function_clause")) ∧
    «sort/1» (.atom "foo") = .error (.error (.atom "function_clause")) ∧
    «usort/1» (.cons (.integer 1) (.cons (.integer 1) (.atom "x"))) =
      .error (.error (.atom "function_clause")) ∧
    «usort/1» (.atom "foo") = .error (.error (.atom "function_clause")) ∧
    «sort/1» .nil = .ok .nil ∧ «usort/1» .nil = .ok .nil := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

-- Expected values from `lists:min/1` and `lists:max/1` on OTP 29.
theorem min_max_values :
    «min/1» (Term.list [.integer 3]) = .ok (.integer 3) ∧
    «max/1» (Term.list [.integer 3]) = .ok (.integer 3) ∧
    «min/1» (Term.list [.integer 3, .integer 1, .integer 2]) = .ok (.integer 1) ∧
    «max/1» (Term.list [.integer 3, .integer 1, .integer 2]) = .ok (.integer 3) ∧
    «min/1» (Term.list [.integer (-1), .integer (-5), .integer 0]) = .ok (.integer (-5)) ∧
    «max/1» (Term.list [.integer (-1), .integer (-5), .integer 0]) = .ok (.integer 0) ∧
    «min/1» (Term.list [.atom "a", .integer 1, .tuple #[]]) = .ok (.integer 1) ∧
    «max/1» (Term.list [.atom "a", .integer 1, .tuple #[]]) = .ok (.tuple #[]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

/-- Of terms that compare equal (`==`), the first wins: `lists:min([1, 1.0])` and
`lists:max([1, 1.0])` are `1`, and `lists:min([2, 1.0, 1])` is `1.0`. -/
theorem min_max_keep_first :
    «min/1» (Term.list [.integer 1, .float floatOne]) = .ok (.integer 1) ∧
    «max/1» (Term.list [.integer 1, .float floatOne]) = .ok (.integer 1) ∧
    «min/1» (Term.list [.float floatOne, .integer 1]) = .ok (.float floatOne) ∧
    «max/1» (Term.list [.float floatOne, .integer 1]) = .ok (.float floatOne) ∧
    «min/1» (Term.list [.integer 2, .float floatOne, .integer 1]) = .ok (.float floatOne) ∧
    «max/1» (Term.list [.integer 2, .float floatOne, .integer 1]) = .ok (.integer 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

/-- Empty lists, improper lists and other terms raise `function_clause`. -/
theorem min_max_raise :
    «min/1» .nil = .error (.error (.atom "function_clause")) ∧
    «max/1» .nil = .error (.error (.atom "function_clause")) ∧
    «min/1» (.cons (.integer 1) (.integer 2)) = .error (.error (.atom "function_clause")) ∧
    «max/1» (.cons (.integer 1) (.cons (.integer 2) (.integer 3))) =
      .error (.error (.atom "function_clause")) ∧
    «min/1» (.atom "foo") = .error (.error (.atom "function_clause")) ∧
    «max/1» (.integer 5) = .error (.error (.atom "function_clause")) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

theorem min_max_integers (x y z : Int) (xs : List Int) :
    «min/1» (Term.list [.integer x, .integer y, .integer z]) = .ok (.integer (min (min x y) z)) ∧
    «max/1» (Term.list [.integer x, .integer y, .integer z]) = .ok (.integer (max (max x y) z)) ∧
    «min/1» (.cons (.integer x) (Term.list (xs.map .integer))) = .ok (.integer (xs.foldl min x)) := by
  refine ⟨?_, ?_, by simp⟩
  · simpa using «min/1_integers» x [y, z]
  · simpa using «max/1_integers» x [y, z]

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Modules.Erlang.lists
  LynxTest.ProofAudit.checkModule `LynxTest.Modules.Lists

end LynxTest.Modules.Lists
