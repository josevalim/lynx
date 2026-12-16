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

/-- On a proper list of integers or atoms, membership is `∈`. -/
theorem member_lists (n : Int) (ns : List Int) (name : String) (names : List String) :
    «member/2» (.integer n) (Term.list (ns.map .integer)) =
        .ok (if n ∈ ns then Term.true else Term.false) ∧
    «member/2» (.atom name) (Term.list (names.map .atom)) =
        .ok (if name ∈ names then Term.true else Term.false) := by
  simp

/-- Membership in a proper list is still exact: no integer is a member of a list of floats. -/
theorem member_list_exact (n : Int) (floats : List Term.FiniteFloat) :
    «member/2» (.integer n) (Term.list (floats.map .float)) = .ok Term.false := by
  simp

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

private def pair (key value : Term) : Term := .tuple #[key, value]

/-- `keysort/2` orders by the key alone, stably: `1.0` and `1` compare equal
(`==`) and keep their order, as `lists:keysort(1, [{1.0, a}, {1, b}, {0, c},
{1.0, d}])` returns `[{0, c}, {1.0, a}, {1, b}, {1.0, d}]` on OTP 29. -/
theorem keysort_stable :
    «keysort/2» (.integer 1) (Term.list [pair (.float floatOne) (.atom "a"), pair (.integer 1) (.atom "b"),
        pair (.integer 0) (.atom "c"), pair (.float floatOne) (.atom "d")]) =
      .ok (Term.list [pair (.integer 0) (.atom "c"), pair (.float floatOne) (.atom "a"),
        pair (.integer 1) (.atom "b"), pair (.float floatOne) (.atom "d")]) ∧
    «keysort/2» (.integer 2) (Term.list [pair (.atom "x") (.integer 3), pair (.atom "y") (.integer 1),
        pair (.atom "z") (.integer 2)]) =
      .ok (Term.list [pair (.atom "y") (.integer 1), pair (.atom "z") (.integer 2),
        pair (.atom "x") (.integer 3)]) := by
  refine ⟨?_, ?_⟩ <;> cbv

/-- Tuples whose keys are the same keep their order, whatever else they hold,
which concrete evaluation cannot show for every term. -/
theorem keysort_same_keys (key first second : Term) :
    «keysort/2» (.integer 1) (Term.list [pair key first, pair key second]) =
      .ok (Term.list [pair key first, pair key second]) := by
  have sorted := «keysort/2_list» (index := 1) (pairs := [(key, pair key first), (key, pair key second)])
    (by decide) (by simp [pair])
  simpa [Term.sortLE, Term.compare_self] using sorted

/-- The position is checked first, and must be a positive integer, of any size.
Lists of fewer than two elements are returned as they are, other terms with
fewer than two elements raise `case_clause`. Longer lists are read in order:
an element that is not a tuple of at least that size raises `badarg`, and an
improper tail `function_clause`, whichever comes first, as on OTP 29. -/
theorem keysort_raises :
    «keysort/2» (.integer 0) .nil = .error (.error (.atom "function_clause")) ∧
    «keysort/2» (.atom "a") .nil = .error (.error (.atom "function_clause")) ∧
    «keysort/2» (.integer (2 ^ 70)) (.cons (.atom "a") .nil) = .ok (.cons (.atom "a") .nil) ∧
    «keysort/2» (.integer 1) (.atom "a") = .error (.error (.tuple #[.atom "case_clause", .atom "a"])) ∧
    «keysort/2» (.integer 1) (.cons (.tuple #[.integer 1]) (.atom "b")) =
      .error (.error (.tuple #[.atom "case_clause", .cons (.tuple #[.integer 1]) (.atom "b")])) ∧
    «keysort/2» (.integer 1) (.cons (.tuple #[.integer 1]) (.cons (.tuple #[.integer 2]) (.atom "b"))) =
      .error (.error (.atom "function_clause")) ∧
    «keysort/2» (.integer 1) (.cons (.tuple #[.integer 1]) (.cons (.atom "a") (.atom "b"))) =
      .error (.error (.atom "badarg")) ∧
    «keysort/2» (.integer 2) (Term.list [.tuple #[.integer 1], .tuple #[.integer 2]]) =
      .error (.error (.atom "badarg")) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Modules.Erlang.lists
  LynxTest.ProofAudit.checkModule `LynxTest.Modules.Lists

/-- `sort/1` returns any proper list in ascending order, and `usort/1` keeps,
for every term, one that compares equal to it, not necessarily the same term
(`usort_keeps_first`). -/
theorem sorted_lists (terms : List Term) :
    (∃ sorted, «sort/1» (Term.list terms) = .ok (Term.list sorted) ∧ Term.Ascending sorted) ∧
    ∃ kept, «usort/1» (Term.list terms) = .ok (Term.list kept) ∧
      ∀ term ∈ terms, ∃ other ∈ kept, Term.compare (Term.fuel other term) other term = .eq :=
  ⟨⟨_, by simp [«sort/1»], Term.ascending_sort terms⟩,
    ⟨_, by simp [«usort/1»], fun _ member => Term.usort_covers member⟩⟩

end LynxTest.Modules.Lists
