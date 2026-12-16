module

public meta import LynxTest.ProofAudit
public import Lynx.Term
import all Lynx.Term.Compare
import all Lynx.Term.FiniteFloat
import all Std
import all Init.Data.List.Basic
import all Init.Data.List.Control
import all Init.Data.Ord.String

namespace LynxTest.Term.Compare
open Lynx

private def floatOne : Term.FiniteFloat :=
  ⟨false, 1023, 0⟩

private def positiveZero : Term.FiniteFloat :=
  ⟨false, 0, 0⟩

private def negativeZero : Term.FiniteFloat :=
  ⟨true, 0, 0⟩

private theorem floatOne_toRat : floatOne.toRat = 1 := by
  simp [floatOne, Term.FiniteFloat.toRat, Term.FiniteFloat.magnitude]
  change (4503599627370496 : Rat) * 2 ^ (-52 : Int) = 1
  rw [show (-52 : Int) = -(52 : Int) by rfl, Rat.zpow_neg]
  change (2 : Rat) ^ (52 : Nat) * ((2 : Rat) ^ (52 : Nat))⁻¹ = 1
  exact Rat.mul_inv_cancel _ (by decide)

-- Strictly increasing across every represented category. The order between
-- different references, functions, and process identifiers is unspecified, so
-- one of each stands for its category. Tuples compare arity
-- before elements; maps compare size, all keys, then values. Includes nested
-- tuples/maps, Unicode atoms, large integers, improper tails, and list prefixes.
@[expose] public def orderedTerms : List Term := [
  .integer (-1000000000000000000000000000000), .integer (-1), .integer 0,
  .integer 1000000000000000000000000000000,
  .atom "", .atom "a", .atom "aa", .atom "b", .atom "é", .atom "λ", .atom "😀",
  .reference [1, 0],
  .function false "a" "f" 1 #[],
  .pid [1, 0],
  .tuple #[],
  .tuple #[.integer (-1)], .tuple #[.integer 0], .tuple #[.atom "a"],
  .tuple #[.tuple #[]], .tuple #[(Term.map [])], .tuple #[.nil],
  .tuple #[.integer (-100), .integer 0],
  .tuple #[.integer 0, .integer 0], .tuple #[.integer 0, .integer 1],
  .tuple #[.integer 1, .integer 0],
  (Term.map []),
  Term.map [(.integer 0, .integer 0)],
  Term.map [(.integer 0, .integer 1)],
  Term.map [(.integer 1, .integer (-99))],
  Term.map [(.atom "a", .nil)],
  Term.map [(.tuple #[], .nil)],
  Term.map [((Term.map []), .nil)],
  Term.map [(.atom "a", .integer 99), (.atom "b", .integer 0)],
  Term.map [(.atom "a", .integer 0), (.atom "c", .integer 0)],
  Term.map [(.atom "a", .integer 0), (.atom "c", .integer 1)],
  Term.map [(.integer 0, .nil), (.integer 1, .nil), (.integer 2, .nil)],
  .nil,
  .cons (.integer (-1)) .nil,
  .cons (.integer 0) (.integer (-1)),
  .cons (.integer 0) (.atom "a"),
  .cons (.integer 0) .nil,
  .cons (.integer 0) (.cons (.integer 0) .nil),
  .cons (.integer 0) (.cons (.integer 1) .nil),
  .cons (.integer 0) (.cons (.cons (.integer 0) .nil) .nil),
  .cons (.integer 1) .nil,
  .cons (.atom "a") .nil,
  .cons .nil .nil,
  .cons (.cons (.integer 0) .nil) .nil]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
public theorem ordered_terms :
    orderedTerms.Pairwise (fun a b =>
      Term.compare (Term.fuel a b) a b = .lt ∧ Term.compare (Term.fuel b a) b a = .gt) := by decide +kernel

theorem closure_captures_comparison :
    Term.compare (Term.fuel (.function false "a" "f" 1 #[.integer 10]) (.function false "a" "f" 1 #[.integer 20])) (.function false "a" "f" 1 #[.integer 10]) (.function false "a" "f" 1 #[.integer 20]) = .lt ∧
    Term.compare (Term.fuel (.function false "a" "f" 1 #[.integer 20]) (.function false "a" "f" 1 #[.integer 10])) (.function false "a" "f" 1 #[.integer 20]) (.function false "a" "f" 1 #[.integer 10]) = .gt ∧
    Term.compareExact (Term.fuel (.function false "a" "f" 1 #[.integer 10]) (.function false "a" "f" 1 #[.integer 20])) (.function false "a" "f" 1 #[.integer 10]) (.function false "a" "f" 1 #[.integer 20]) ≠ .eq ∧
    Term.compareExact (Term.fuel (.function false "a" "f" 1 #[.integer 10]) (.function false "a" "f" 1 #[.integer 10])) (.function false "a" "f" 1 #[.integer 10]) (.function false "a" "f" 1 #[.integer 10]) = .eq := by
  decide

/-- Identities are equal when they are the same, while the order between
different ones is unspecified. -/
theorem identities_equal_only_when_same :
    Term.equalExact (Term.fuel (.pid [1]) (.pid [1])) (.pid [1]) (.pid [1]) = true ∧
    Term.equalExact (Term.fuel (.pid [1]) (.pid [2])) (.pid [1]) (.pid [2]) = false ∧
    Term.equalExact (Term.fuel (.reference [1, 1]) (.reference [1, 1])) (.reference [1, 1]) (.reference [1, 1]) = true ∧
    Term.equalExact (Term.fuel (.reference [1, 1]) (.reference [1, 2])) (.reference [1, 1]) (.reference [1, 2]) = false ∧
    Term.equal (Term.fuel (.function false "a" "f" 1 #[]) (.function false "a" "g" 1 #[]))
      (.function false "a" "f" 1 #[]) (.function false "a" "g" 1 #[]) = false := by
  decide

/-- `fun f/0` and `fun m:f/0` are different functions, even though both call `m:f/0`. -/
theorem local_and_external_functions_differ :
    Term.equalExact (Term.fuel (.function false "m" "f" 0 #[]) (.function true "m" "f" 0 #[]))
      (.function false "m" "f" 0 #[]) (.function true "m" "f" 0 #[]) = false := by
  decide

theorem numeric_and_exact_comparison :
    Term.compare (Term.fuel (.integer 1) (.float floatOne)) (.integer 1) (.float floatOne) = .eq ∧
    Term.compareExact (Term.fuel (.integer 1) (.float floatOne)) (.integer 1) (.float floatOne) = .lt ∧
    Term.compare (Term.fuel (.tuple #[.integer 1]) (.tuple #[.float floatOne])) (.tuple #[.integer 1]) (.tuple #[.float floatOne]) = .eq ∧
    Term.compareExact (Term.fuel (.tuple #[.integer 1]) (.tuple #[.float floatOne])) (.tuple #[.integer 1]) (.tuple #[.float floatOne]) = .lt ∧
    Term.compare (Term.fuel (.map [(.atom "key", .integer 1)]) (.map [(.atom "key", .float floatOne)])) (.map [(.atom "key", .integer 1)])
      (.map [(.atom "key", .float floatOne)]) = .eq ∧
    Term.compare (Term.fuel (.map [(.integer 1, .nil)]) (.map [(.float floatOne, .nil)])) (.map [(.integer 1, .nil)])
      (.map [(.float floatOne, .nil)]) = .lt := by
  simp [Term.compare_tuple, Term.compareExact_tuple, Term.compare_singleton_map,
    List.compareLex_cons_cons, List.compareLex_nil_nil, floatOne_toRat]

theorem signed_zero_comparison :
    Term.compare (Term.fuel (.float positiveZero) (.float negativeZero)) (.float positiveZero) (.float negativeZero) = .eq ∧
    Term.compareExact (Term.fuel (.float positiveZero) (.float negativeZero)) (.float positiveZero) (.float negativeZero) ≠ .eq := by
  simp [positiveZero, negativeZero]

/-- Captures compare as the outer comparison does, as in OTP: for
`mk(X) -> fun() -> X end`, `mk(1) == mk(1.0)` holds and `mk(1) =:= mk(1.0)` does not. -/
theorem captures_compare_as_outer :
    Term.compare (Term.fuel (.function false "m" "-mk/1-fun-0-" 0 #[.integer 1])
        (.function false "m" "-mk/1-fun-0-" 0 #[.float floatOne]))
      (.function false "m" "-mk/1-fun-0-" 0 #[.integer 1])
      (.function false "m" "-mk/1-fun-0-" 0 #[.float floatOne]) = .eq ∧
    Term.compareExact (Term.fuel (.function false "m" "-mk/1-fun-0-" 0 #[.integer 1])
        (.function false "m" "-mk/1-fun-0-" 0 #[.float floatOne]))
      (.function false "m" "-mk/1-fun-0-" 0 #[.integer 1])
      (.function false "m" "-mk/1-fun-0-" 0 #[.float floatOne]) = .lt := by
  constructor
  · rw [Term.compare_step]
    simp only [Term.Compare.compareStep, List.compareLex_cons_cons, List.compareLex_nil_nil,
      numeric_and_exact_comparison.1]
    decide
  · decide

/-- Size counts effective keys; key comparison precedes every value comparison. -/
theorem association_list_order :
    let a := Term.atom "a"
    let b := Term.atom "b"
    let c := Term.atom "c"
    Term.compare (Term.fuel (.map [(a, .nil), (a, .integer 99)]) (.map [(b, .nil), (a, .nil)])) (.map [(a, .nil), (a, .integer 99)])
      (.map [(b, .nil), (a, .nil)]) = .lt ∧
    Term.compare (Term.fuel (.map [(b, .integer 0), (a, .integer 99)]) (.map [(c, .integer 0), (a, .integer 0)])) (.map [(b, .integer 0), (a, .integer 99)])
      (.map [(c, .integer 0), (a, .integer 0)]) = .lt ∧
    Term.compare (Term.fuel (.map [(b, .integer 0), (a, .integer 99)]) (.map [(a, .integer 99), (b, .integer 1)])) (.map [(b, .integer 0), (a, .integer 99)])
      (.map [(a, .integer 99), (b, .integer 1)]) = .lt ∧
    Term.compare (Term.fuel (.map [(b, .nil), (a, .integer 1), (a, .integer 99)]) (.map [(a, .integer 1), (b, .nil)])) (.map [(b, .nil), (a, .integer 1), (a, .integer 99)])
      (.map [(a, .integer 1), (b, .nil)]) = .eq := by decide

/-- Comparison reaches map keys and values through every recursive constructor. -/
theorem nested_map_order :
    let x := Term.map [(.integer 1, .nil), (.integer 0, .nil)]
    let y := Term.map [(.integer 0, .nil), (.integer 1, .nil), (.integer 1, .integer 99)]
    Term.compare (Term.fuel (.map [(x, .tuple #[.cons y x])]) (.map [(y, .tuple #[.cons x y])])) (.map [(x, .tuple #[.cons y x])])
      (.map [(y, .tuple #[.cons x y])]) = .eq ∧
    Term.compare (Term.fuel (.map [(x, .integer 0), (y, .integer 99)]) (.map [(y, .integer 1)])) (.map [(x, .integer 0), (y, .integer 99)])
      (.map [(y, .integer 1)]) = .lt := by decide

/-- Constructor rank and tuple arity decide without comparing children. -/
theorem comparison_short_circuit (a b : Term) :
    Term.compare (Term.fuel (.integer 0) (.map [(a,b)])) (.integer 0) (.map [(a,b)]) = .lt ∧
    Term.compare (Term.fuel (.tuple #[a,b]) (.tuple #[b])) (.tuple #[a,b]) (.tuple #[b]) = .gt ∧
    Term.compare (Term.fuel (.map [(a,b)]) (.map [])) (.map [(a,b)]) (.map []) = .gt := by
  refine ⟨Term.compare_integer_map 0 [(a,b)], ?_, Term.compare_singleton_map_empty a b⟩
  rw [Term.compare_tuple]
  rfl

/-- A decisive head/key comparison makes the tails/values irrelevant. -/
theorem comparison_keys_before_values (k l v w : Term)
    (head : Term.compare (Term.fuel k l) k l = .lt) (key : Term.compareExact (Term.fuel k l) k l = .lt) :
    Term.compare (Term.fuel (.cons k v) (.cons l w)) (.cons k v) (.cons l w) = .lt ∧
    Term.compare (Term.fuel (.map [(k,v)]) (.map [(l,w)])) (.map [(k,v)]) (.map [(l,w)]) = .lt := by
  simp [Term.compare_cons, Term.compare_singleton_map, head, key]

/-- Lists exactly compare their heads first. -/
theorem exact_comparison_heads_first (a as b bs : Term) (head : Term.compareExact (Term.fuel a b) a b = .lt) :
    Term.compareExact (Term.fuel (.cons a as) (.cons b bs)) (.cons a as) (.cons b bs) = .lt := by
  simp [Term.compareExact_cons, head]

/-- Shadowed bindings do not affect exact map equality. -/
theorem exact_map_equality_by_lookup (k v w : Term) :
    Term.compareExact (Term.fuel (.map [(k, v), (k, w)]) (.map [(k, v)])) (.map [(k, v), (k, w)]) (.map [(k, v)]) = .eq := by
  apply Term.map_compareExact_eq_of_lookup
  intro q
  by_cases same : Term.compareExact (Term.fuel q k) q k = .eq <;> simp [Term.mapLookup, same]

/-- Exactly equal maps bind the same keys. -/
theorem exact_map_equality_lookup (k v : Term) :
    Term.compareExact (Term.fuel (.map [(k, v)]) (.map [])) (.map [(k, v)]) (.map []) ≠ .eq := by
  intro equal
  have rel := Term.lookup_of_map_compareExact_eq _ _ equal k
  simp [Term.mapLookup] at rel

/-- Semantically equal maps bind the same keys. -/
theorem map_equality_lookup (k v : Term) :
    Term.compare (Term.fuel (.map [(k, v)]) (.map [])) (.map [(k, v)]) (.map []) ≠ .eq := by
  intro equal
  have rel := Term.lookup_of_map_compare_eq _ _ equal k
  simp [Term.mapLookup] at rel

/-- Binaries are never exactly equal to other kinds of terms, such as `[]` or `%{}`. -/
theorem binary_exact_kinds (bytes : ByteArray) :
    Term.compareExact (Term.fuel (.bitstring bytes 0 (Term.Bitstring.valid_aligned _)) .nil) (.bitstring bytes 0 (Term.Bitstring.valid_aligned _)) .nil ≠ .eq ∧
    Term.compareExact (Term.fuel (.bitstring bytes 0 (Term.Bitstring.valid_aligned _)) (.map [])) (.bitstring bytes 0 (Term.Bitstring.valid_aligned _)) (.map []) ≠ .eq := by
  constructor <;> intro equal <;>
    obtain ⟨_, _, _, kind⟩ := Term.bitstring_compareExact_eq _ _ _ _ equal <;> cases kind

/-- Nonempty lists are never exactly equal to `[]` or `%{}`. -/
theorem list_exact_kinds (head tail : Term) :
    Term.compareExact (Term.fuel (.cons head tail) .nil) (.cons head tail) .nil ≠ .eq ∧ Term.compareExact (Term.fuel (.cons head tail) (.map [])) (.cons head tail) (.map []) ≠ .eq := by
  constructor <;> intro equal <;>
    obtain ⟨_, _, kind⟩ := Term.cons_compareExact_eq _ _ _ equal <;> cases kind

/-- Binaries are exactly equal when their bytes are. -/
theorem binary_exact_bytes :
    Term.compareExact (Term.fuel (.bitstring ⟨#[1, 2]⟩ 0 (Term.Bitstring.valid_aligned _)) (.bitstring ⟨#[1, 2]⟩ 0 (Term.Bitstring.valid_aligned _))) (.bitstring ⟨#[1, 2]⟩ 0 (Term.Bitstring.valid_aligned _))
        (.bitstring ⟨#[1, 2]⟩ 0 (Term.Bitstring.valid_aligned _)) = .eq ∧
      Term.compareExact (Term.fuel (.bitstring ⟨#[1, 2]⟩ 0 (Term.Bitstring.valid_aligned _)) (.bitstring ⟨#[1]⟩ 0 (Term.Bitstring.valid_aligned _))) (.bitstring ⟨#[1, 2]⟩ 0 (Term.Bitstring.valid_aligned _))
        (.bitstring ⟨#[1]⟩ 0 (Term.Bitstring.valid_aligned _)) ≠ .eq := by
  refine ⟨(Term.binary_compareExact_eq _ _).mpr rfl, fun equal => ?_⟩
  have := (Term.binary_compareExact_eq _ _).mp equal
  simp [ByteArray.mk.injEq] at this

/-- `1 == 1.0`, so the term order places them alike against any term, while
exact order keeps them apart: `compareExact` has `1` before `1.0`, so exact
comparisons with `1` and `1.0` differ. -/
theorem integer_float_congruence (c : Term) :
    Term.compare (Term.fuel (.float floatOne) c) (.float floatOne) c =
      Term.compare (Term.fuel (.integer 1) c) (.integer 1) c ∧
    (Term.compare (Term.fuel (.integer 1) c) (.integer 1) c = .lt →
      Term.compare (Term.fuel (.float floatOne) c) (.float floatOne) c = .lt) ∧
    (Term.compare (Term.fuel c (.integer 1)) c (.integer 1) = .lt →
      Term.compare (Term.fuel c (.float floatOne)) c (.float floatOne) = .lt) ∧
    (Term.compare (Term.fuel (.integer 1) c) (.integer 1) c = .gt →
      Term.compare (Term.fuel c (.float floatOne)) c (.float floatOne) = .lt) ∧
    (Term.compare (Term.fuel c (.float floatOne)) c (.float floatOne) = .gt ↔
      Term.compare (Term.fuel (.integer 1) c) (.integer 1) c = .lt) ∧
    Term.compareExact (Term.fuel (.integer 1) (.float floatOne)) (.integer 1) (.float floatOne) = .lt ∧
    Term.compareExact (Term.fuel (.float floatOne) (.integer 1)) (.float floatOne) (.integer 1) ≠
      Term.compareExact (Term.fuel (.integer 1) (.integer 1)) (.integer 1) (.integer 1) := by
  have equal : Term.compare (Term.fuel (.float floatOne) (.integer 1)) (.float floatOne) (.integer 1) = .eq := by
    simp [floatOne_toRat]
  have equal' := Term.compare_eq_symm equal
  refine ⟨Term.compare_congr_left equal, fun less => Term.compare_lt_of_eq_of_lt equal less,
    fun less => Term.compare_lt_of_lt_of_eq less equal', fun greater => ?_, ?_, by simp, by simp⟩
  · exact Term.compare_lt_of_lt_of_eq (Term.compare_lt_of_gt greater) equal'
  · rw [Term.compare_gt_iff_lt, Term.compare_congr_left equal]

/-- Exact order chains through exactly equal terms that are not the same
term, such as maps with shadowed bindings, by every law of a total order. -/
theorem shadowed_map_order (k v w c d e : Term)
    (bc : Term.compareExact (Term.fuel (.map [(k, v)]) c) (.map [(k, v)]) c = .lt)
    (dc : Term.compareExact (Term.fuel d c) d c = .gt) (de : Term.compareExact (Term.fuel d e) d e = .eq) :
    let a := Term.map [(k, v), (k, w)]
    a ≠ .map [(k, v)] ∧
    Term.compareExact (Term.fuel a c) a c = Term.compareExact (Term.fuel (.map [(k, v)]) c) (.map [(k, v)]) c ∧
    Term.compareExact (Term.fuel a e) a e = .lt ∧ Term.compareExact (Term.fuel e a) e a = .gt ∧
    Term.compareExact (Term.fuel (.map [(k, v)]) e) (.map [(k, v)]) e = .lt ∧
    Term.compareExact (Term.fuel c a) c a = .gt ∧ (Term.compareExact (Term.fuel a d) a d).isLE ∧
    Term.compareExact (Term.fuel a e) a e = (Term.compareExact (Term.fuel e a) e a).swap := by
  intro a
  have ab := exact_map_equality_by_lookup k v w
  have cd := Term.compareExact_lt_of_gt dc
  have ac := Term.compareExact_lt_of_eq_of_lt ab bc
  have bd := Term.compareExact_lt_trans bc cd
  have ad : Term.compareExact (Term.fuel a d) a d = .lt :=
    Term.compareExact_lt_of_isLE_of_lt (by rw [ab]; rfl) bd
  have ce : (Term.compareExact (Term.fuel c e) c e).isLE :=
    Term.compareExact_isLE_trans (by rw [cd]; rfl) (by rw [de]; rfl)
  have ae := Term.compareExact_lt_of_lt_of_isLE ac ce
  have ea := Term.compareExact_gt_of_eq_of_gt (Term.compareExact_eq_symm de)
    (Term.compareExact_gt_trans dc (Term.compareExact_gt_of_lt ac))
  refine ⟨by simp [a], Term.compareExact_congr_left ab, ae, ea,
    Term.compareExact_lt_of_lt_of_eq bd de, Term.compareExact_gt_iff_lt.mpr ac, by rw [ad]; rfl,
    Term.compareExact_swap a e⟩

/-- Numeric and exact equality agree on terms without numbers: atoms by name,
`[]`, binaries by bytes, references and pids by identity, closed functions,
and `%{}`, unlike `1 == 1.0` (`numeric_and_exact_comparison`). -/
theorem equalities_agree (x y : String) (s t : ByteArray) (i j : List Nat) (term : Term)
    (entries : List (Term × Term)) :
    Term.compare (Term.fuel (.atom x) (.atom y)) (.atom x) (.atom y) =
      Term.compareExact (Term.fuel (.atom x) (.atom y)) (.atom x) (.atom y) ∧
    (Term.compare (Term.fuel .nil term) .nil term = .eq ↔ term = .nil) ∧
    (Term.compare (Term.fuel term (.atom x)) term (.atom x) = .eq ↔ term = .atom x) ∧
    (Term.compare (Term.fuel (.bitstring s 0 (Term.Bitstring.valid_aligned _)) (.bitstring t 0 (Term.Bitstring.valid_aligned _)))
        (.bitstring s 0 (Term.Bitstring.valid_aligned _)) (.bitstring t 0 (Term.Bitstring.valid_aligned _)) = .eq ↔ s = t) ∧
    (Term.compare (Term.fuel (.reference i) (.reference j)) (.reference i) (.reference j) = .eq ↔
      Term.compareExact (Term.fuel (.reference i) (.reference j)) (.reference i) (.reference j) = .eq) ∧
    (Term.compare (Term.fuel (.pid i) (.pid j)) (.pid i) (.pid j) = .eq ↔
      Term.compareExact (Term.fuel (.pid i) (.pid j)) (.pid i) (.pid j) = .eq) ∧
    (Term.compareExact (Term.fuel term (.function true "m" "f" 0 #[])) term (.function true "m" "f" 0 #[]) = .eq ↔
      term = .function true "m" "f" 0 #[]) ∧
    (Term.compare (Term.fuel (.map entries) (.map [])) (.map entries) (.map []) = .eq ↔
      Term.compareExact (Term.fuel (.map entries) (.map [])) (.map entries) (.map []) = .eq) := by
  refine ⟨by rw [Term.compare_atoms, Term.compareExact_atoms], Term.nil_compare_eq term,
    Term.compare_eq_atom term x, Term.binary_compare_eq s t,
    by rw [Term.compare_reference, Term.compareExact_reference],
    by rw [Term.compare_pid, Term.compareExact_pid], Term.compareExact_eq_closed_function _ _ _ _ _,
    ⟨fun equal => ?_, fun equal => ?_⟩⟩
  · rw [(Term.compare_map_empty entries).mp equal]
    exact Term.compareExact_self _
  · rw [Term.map_compareExact_empty entries equal]
    exact Term.compare_self _

/-- Integers compare by value, and floats exactly by value first: `1.0` is
exactly before `1.5`, as `1` is before `2`, while `-0.0` and `0.0`, of equal
value, are exactly apart (`signed_zero_comparison`). -/
theorem numbers_by_value (m n : Int) (smaller : m < n) :
    Term.compare (Term.fuel (.integer m) (.integer n)) (.integer m) (.integer n) = .lt ∧
    Term.compareExact (Term.fuel (.float floatOne) (.float ⟨false, 1023, 2 ^ 51⟩))
      (.float floatOne) (.float ⟨false, 1023, 2 ^ 51⟩) = .lt ∧
    (Term.compare (Term.fuel (.float positiveZero) (.float negativeZero))
      (.float positiveZero) (.float negativeZero) = .eq) := by
  refine ⟨by simp [Int.compare_eq_lt.mpr smaller], ?_, by simp [positiveZero, negativeZero]⟩
  rw [Term.compareExact_floats]
  apply Term.Compare.exactFloatCompare_of_toRat_lt
  simp [floatOne, Term.FiniteFloat.toRat, Term.FiniteFloat.magnitude]
  decide +kernel

end LynxTest.Term.Compare

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Term.Compare
  LynxTest.ProofAudit.checkModule `LynxTest.Term.Compare
