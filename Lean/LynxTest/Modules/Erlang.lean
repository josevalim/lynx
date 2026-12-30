module

meta import LynxTest.ProofAudit
-- Import implementation modules here to audit their private declarations as well.
import all Lynx.Modules.Erlang.erlang
import Lynx.Modules.Erlang.maps
import Lynx.Term.Bitstring.Construction
import LynxTest.Term.Compare
import all Lynx.Term
import all Lynx.Term.DataTypes
import all Lynx.Term.FiniteFloat
import all Lynx.Term.Compare
import all Lynx.Term.Dispatch
import all Lynx.Term.Runner
import all Lynx.Modules.Erlang.erlang.Guards
import all Lynx.Modules.Erlang.erlang.Process
import all Std
import all Init.Data.List.Basic
import all Init.Data.List.Control
import all Init.Data.Ord.String
import all Init.Data.Rat.Basic

namespace LynxTest.Modules.Erlang
open Lynx
open Erlang.erlang
open LynxTest.Term.Compare (orderedTerms ordered_terms)

theorem make_tuple_replicates (n : Nat) (value : Term) (bound : n ≤ 16777215) :
    «make_tuple/2» (.integer n) value = .ok (.tuple (Array.replicate n value)) := by
  have limit : (n : Int) ≤ 16777215 := by omega
  simp [«make_tuple/2», limit]

theorem make_tuple_bad_size (n : Int) (value : Term) (invalid : n < 0 ∨ 16777215 < n) :
    «make_tuple/2» (.integer n) value = .error (.error (.atom "badarg")) := by
  have : ¬ (0 ≤ n ∧ n ≤ 16777215) := by omega
  simp [«make_tuple/2», this]

theorem setelement_read (entries : Array Term) (i : Nat) (value : Term)
    (valid : i < entries.size) :
    (do
      let updated ← «setelement/3» (.integer (i + 1)) (.tuple entries) value
      «element/2» (.integer (i + 1)) updated) = .ok value := by
  have lower : (1 : Int) ≤ i + 1 := by omega
  have upper : (i : Int) + 1 ≤ entries.size := by omega
  simp [«setelement/3», «element/2», lower, upper, valid]

theorem setelement_bad_index (entries : Array Term) (n : Int) (value : Term)
    (invalid : n < 1 ∨ entries.size < n) :
    «setelement/3» (.integer n) (.tuple entries) value = .error (.error (.atom "badarg")) := by
  have : ¬ (1 ≤ n ∧ n ≤ entries.size) := by omega
  simp [«setelement/3», this]

theorem delete_element_removes (before after : List Term) (value : Term) :
    «delete_element/2» (.integer (before.length + 1)) (.tuple ⟨before ++ value :: after⟩) =
      .ok (.tuple ⟨before ++ after⟩) := by
  have lower : (1 : Int) ≤ before.length + 1 := by omega
  have upper : (before.length : Int) + 1 ≤ before.length + (after.length + 1) := by omega
  simp [«delete_element/2», lower, upper, List.eraseIdx_append_of_length_le]

theorem delete_element_bad_index (entries : Array Term) (n : Int)
    (invalid : n < 1 ∨ entries.size < n) :
    «delete_element/2» (.integer n) (.tuple entries) = .error (.error (.atom "badarg")) := by
  have : ¬ (1 ≤ n ∧ n ≤ entries.size) := by omega
  simp [«delete_element/2», this]

theorem delete_element_values :
    «delete_element/2» (.integer 2) (.tuple #[.atom "a", .atom "b", .atom "c"]) =
      .ok (.tuple #[.atom "a", .atom "c"]) ∧
    «delete_element/2» (.integer 1) (.tuple #[.atom "a"]) = .ok (.tuple #[]) ∧
    «delete_element/2» (.float ⟨false, 1023, 0⟩) (.tuple #[.atom "a"]) =
      .error (.error (.atom "badarg")) ∧
    «delete_element/2» (.integer 1) (Term.list [.atom "a"]) = .error (.error (.atom "badarg")) :=
  ⟨rfl, rfl, rfl, rfl⟩

private def identityFun (args : Array Term) : Result :=
  match args.toList with
  | [value] => .ok value
  | _ => .error (.error (.atom "unexpected_arguments"))

private def firstFun (args : Array Term) : Result :=
  match args.toList with
  | [left, _] => .ok left
  | _ => .error (.error (.atom "unexpected_arguments"))

private def rememberSelf (dispatcher : Dispatcher) : Result := do
  let pid ← «self/0» dispatcher
  let _ ← «put/2» dispatcher (.atom "pid") pid
  .ok pid

private def rememberSelfFun (dispatcher : Dispatcher) (args : Array Term) : Result :=
  match args.toList with
  | [] => rememberSelf dispatcher
  | _ => .error (.error (.atom "unexpected_arguments"))

/-- A function of the test module. -/
private def define (name : String) (arity : Nat) (entry : Term.FunEntry) : Term.FunDef :=
  { module := "test", name, arity, entry }

/-- A function value of the test module. -/
private def fn (name : String) (arity : Nat) (captures : Array Term := #[]) : Term :=
  .function false "test" name arity captures

private def functions : Term.FunTable := [define "identity" 1 <| .effectful fun _ _ => identityFun,
  define "first" 2 <| .effectful fun _ _ => firstFun,
  define "remember" 0 <| .effectful fun dispatcher _ => rememberSelfFun dispatcher]

private def floatOne : Term.FiniteFloat :=
  ⟨false, 1023, 0⟩

private def floatOneAndHalf : Term.FiniteFloat :=
  ⟨false, 1023, 2 ^ 51⟩

theorem nonfinite_float_results_rejected :
    Term.FiniteFloat.ofModel (Float.Model.ofBits 0x7ff0000000000000) = none ∧
    Term.FiniteFloat.ofModel (Float.Model.ofBits 0xfff0000000000000) = none ∧
    Term.FiniteFloat.ofModel (Float.Model.ofBits 0x7ff8000000000001) = none := by
  exact ⟨rfl, rfl, rfl⟩

theorem addition_numeric_types :
    «+/2» (.integer 2) (.integer 3) = .ok (.integer 5) ∧
    «+/2» (.float floatOne) (.float floatOneAndHalf) =
      .ok (.float ⟨false, 1024, 2 ^ 50⟩) ∧
    «+/2» (.integer 1) (.float floatOneAndHalf) =
      .ok (.float ⟨false, 1024, 2 ^ 50⟩) ∧
    «+/2» (.float floatOneAndHalf) (.integer 1) =
      .ok (.float ⟨false, 1024, 2 ^ 50⟩) ∧
    «+/2» (.float floatOneAndHalf) (.integer (-2)) =
      .ok (.float ⟨true, 1022, 0⟩) := by
  repeat' first | apply And.intro | rfl

-- Halfway sums choose the even significand; rounding may carry into the exponent.
theorem addition_rounding :
    «+/2» (.float ⟨false, 1023, 0⟩) (.float ⟨false, 970, 0⟩) =
      .ok (.float ⟨false, 1023, 0⟩) ∧
    «+/2» (.float ⟨false, 1023, 1⟩) (.float ⟨false, 970, 0⟩) =
      .ok (.float ⟨false, 1023, 2⟩) ∧
    «+/2» (.float ⟨false, 1023, 2 ^ 52 - 1⟩) (.float ⟨false, 970, 0⟩) =
      .ok (.float ⟨false, 1024, 0⟩) ∧
    -- Integer conversion rounds before addition, rather than rounding the exact sum.
    «+/2» (.integer (2 ^ 53 + 1)) (.float floatOne) =
      .ok (.float ⟨false, 1076, 0⟩) ∧
    «+/2» (.float ⟨true, 1076, 0⟩) (.integer (2 ^ 53 + 1)) =
      .ok (.float ⟨false, 0, 0⟩) := by
  repeat' first | apply And.intro | rfl

theorem addition_subnormals_and_zero :
    «+/2» (.float ⟨false, 0, 1⟩) (.float ⟨false, 0, 1⟩) =
      .ok (.float ⟨false, 0, 2⟩) ∧
    «+/2» (.float ⟨false, 0, 2 ^ 52 - 1⟩) (.float ⟨false, 0, 1⟩) =
      .ok (.float ⟨false, 1, 0⟩) ∧
    «+/2» (.float ⟨false, 1, 0⟩) (.float ⟨true, 0, 2 ^ 52 - 1⟩) =
      .ok (.float ⟨false, 0, 1⟩) ∧
    «+/2» (.float ⟨true, 0, 0⟩) (.float ⟨true, 0, 0⟩) =
      .ok (.float ⟨true, 0, 0⟩) ∧
    «+/2» (.float ⟨true, 0, 0⟩) (.float ⟨false, 0, 0⟩) =
      .ok (.float ⟨false, 0, 0⟩) ∧
    «+/2» (.integer 0) (.float ⟨true, 0, 0⟩) =
      .ok (.float ⟨false, 0, 0⟩) := by
  repeat' first | apply And.intro | rfl

set_option exponentiation.threshold 2048 in
set_option maxRecDepth 4096 in
theorem addition_overflow :
    «+/2» (.float ⟨false, 2046, 2 ^ 52 - 1⟩) (.float ⟨false, 2046, 0⟩) =
      .error (.error (.atom "badarith")) ∧
    «+/2» (.float ⟨true, 2046, 2 ^ 52 - 1⟩) (.float ⟨true, 2046, 0⟩) =
      .error (.error (.atom "badarith")) ∧
    -- Rounding at the overflow boundary, and a sum just below it.
    «+/2» (.float ⟨false, 2046, 2 ^ 52 - 1⟩) (.float ⟨false, 1993, 0⟩) =
      .error (.error (.atom "badarith")) ∧
    «+/2» (.float ⟨false, 2046, 2 ^ 52 - 1⟩) (.float ⟨false, 1992, 0⟩) =
      .ok (.float ⟨false, 2046, 2 ^ 52 - 1⟩) ∧
    -- Conversion must fail even if exact addition would cancel the large integer.
    «+/2» (.integer (2 ^ 1024)) (.float ⟨true, 2046, 0⟩) =
      .error (.error (.atom "badarith")) ∧
    «+/2» (.float ⟨false, 2046, 0⟩) (.integer (-(2 ^ 1024))) =
      .error (.error (.atom "badarith")) := by
  repeat' first | apply And.intro | rfl

theorem addition_rejects_nonnumeric (input other : Term)
    (hi : ∀ n, input ≠ .integer n) (hf : ∀ f, input ≠ .float f) :
    «+/2» input other = .error (.error (.atom "badarith")) ∧
    «+/2» other input = .error (.error (.atom "badarith")) := by
  cases input <;> cases other <;> simp_all [«+/2»]

theorem tuple_access (first second : Term) :
    «tuple_size/1» (.tuple #[]) = .ok (.integer 0) ∧
    «tuple_size/1» (.tuple #[first, second]) = .ok (.integer 2) ∧
    «element/2» (.integer 1) (.tuple #[first, second]) = .ok first ∧
    «element/2» (.integer 2) (.tuple #[first, second]) = .ok second := by
  repeat' first | apply And.intro | rfl

theorem tuple_access_invalid_indices (value : Term) :
    «element/2» (.integer 0) (.tuple #[value]) = .error (.error (.atom "badarg")) ∧
    «element/2» (.integer (-1)) (.tuple #[value]) = .error (.error (.atom "badarg")) ∧
    «element/2» (.integer 2) (.tuple #[value]) = .error (.error (.atom "badarg")) ∧
    «element/2» (.integer 1) (.tuple #[]) = .error (.error (.atom "badarg")) ∧
    «element/2» (.float floatOne) (.tuple #[value]) = .error (.error (.atom "badarg")) := by
  repeat' first | apply And.intro | rfl

theorem tuple_access_rejects_nontuples (input index : Term)
    (valid : ∀ entries, input ≠ .tuple entries) :
    «tuple_size/1» input = .error (.error (.atom "badarg")) ∧
    «element/2» index input = .error (.error (.atom "badarg")) := by
  cases input <;> cases index <;> simp_all [«tuple_size/1», «element/2»]

theorem multiplication_numeric_types :
    «*/2» (.integer (-7)) (.integer (2 ^ 100)) = .ok (.integer (-7 * 2 ^ 100)) ∧
    «*/2» (.float floatOneAndHalf) (.float floatOneAndHalf) =
      .ok (.float ⟨false, 1024, 2 ^ 49⟩) ∧
    «*/2» (.integer 2) (.float floatOneAndHalf) = .ok (.float ⟨false, 1024, 2 ^ 51⟩) ∧
    «*/2» (.float floatOneAndHalf) (.integer (-2)) = .ok (.float ⟨true, 1024, 2 ^ 51⟩) := by
  repeat' first | apply And.intro | rfl

-- Rounding happens during integer conversion before multiplication.
theorem multiplication_rounding_and_underflow :
    «*/2» (.integer (2 ^ 53 + 1)) (.float floatOne) =
      .ok (.float ⟨false, 1076, 0⟩) ∧
    «*/2» (.float ⟨false, 0, 1⟩) (.float ⟨false, 1022, 0⟩) =
      .ok (.float ⟨false, 0, 0⟩) ∧
    «*/2» (.float ⟨true, 0, 3⟩) (.float ⟨false, 1022, 0⟩) =
      .ok (.float ⟨true, 0, 2⟩) ∧
    «*/2» (.float ⟨true, 0, 0⟩) (.float floatOne) =
      .ok (.float ⟨true, 0, 0⟩) := by
  repeat' first | apply And.intro | rfl

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 2048 in
theorem multiplication_overflow :
    «*/2» (.float ⟨false, 2046, 2 ^ 52 - 1⟩) (.integer 2) =
      .error (.error (.atom "badarith")) ∧
    -- Conversion overflows even though multiplication by zero would be finite.
    «*/2» (.integer (2 ^ 1024)) (.float ⟨false, 0, 0⟩) =
      .error (.error (.atom "badarith")) ∧
    «*/2» (.float ⟨false, 0, 0⟩) (.integer (2 ^ 1024)) =
      .error (.error (.atom "badarith")) := by
  repeat' first | apply And.intro | rfl

theorem multiplication_rejects_nonnumeric (input other : Term)
    (hi : ∀ n, input ≠ .integer n) (hf : ∀ f, input ≠ .float f) :
    «*/2» input other = .error (.error (.atom "badarith")) ∧
    «*/2» other input = .error (.error (.atom "badarith")) := by
  cases input <;> cases other <;> simp_all [«*/2»]

theorem remainder_signs_and_zero :
    «rem/2» (.integer 7) (.integer 3) = .ok (.integer 1) ∧
    «rem/2» (.integer (-7)) (.integer 3) = .ok (.integer (-1)) ∧
    «rem/2» (.integer 7) (.integer (-3)) = .ok (.integer 1) ∧
    «rem/2» (.integer (-7)) (.integer (-3)) = .ok (.integer (-1)) ∧
    «rem/2» (.integer 7) (.integer 0) = .error (.error (.atom "badarith")) := by
  repeat' first | apply And.intro | rfl

theorem bitwise_and_signs :
    «band/2» (.integer 10) (.integer 12) = .ok (.integer 8) ∧
    «band/2» (.integer 10) (.integer (-4)) = .ok (.integer 8) ∧
    «band/2» (.integer (-4)) (.integer 10) = .ok (.integer 8) ∧
    «band/2» (.integer (-10)) (.integer (-12)) = .ok (.integer (-12)) ∧
    «band/2» (.integer (2 ^ 100 + 3)) (.integer (-2)) = .ok (.integer (2 ^ 100 + 2)) := by
  repeat' first | apply And.intro | rfl

theorem shifts_signed_values_and_counts :
    «bsr/2» (.integer (-7)) (.integer 1) = .ok (.integer (-4)) ∧
    «bsr/2» (.integer (-7)) (.integer (-2)) = .ok (.integer (-28)) ∧
    «bsl/2» (.integer (-7)) (.integer 2) = .ok (.integer (-28)) ∧
    «bsl/2» (.integer (-7)) (.integer (-1)) = .ok (.integer (-4)) ∧
    «bsr/2» (.integer (-7)) (.integer 100) = .ok (.integer (-1)) ∧
    «bsl/2» (.integer 7) (.integer (-100)) = .ok (.integer 0) ∧
    «bsl/2» (.integer 7) (.integer 100) = .ok (.integer (7 * 2 ^ 100)) ∧
    «bsr/2» (.integer 7) (.integer 0) = .ok (.integer 7) := by
  repeat' first | apply And.intro | rfl

theorem integer_operations_reject_nonintegers (input other : Term)
    (hi : ∀ n, input ≠ .integer n) :
    «rem/2» input other = .error (.error (.atom "badarith")) ∧
    «rem/2» other input = .error (.error (.atom "badarith")) ∧
    «band/2» input other = .error (.error (.atom "badarith")) ∧
    «band/2» other input = .error (.error (.atom "badarith")) ∧
    «bsr/2» input other = .error (.error (.atom "badarith")) ∧
    «bsr/2» other input = .error (.error (.atom "badarith")) ∧
    «bsl/2» input other = .error (.error (.atom "badarith")) ∧
    «bsl/2» other input = .error (.error (.atom "badarith")) := by
  cases input <;> cases other <;> simp_all [«rem/2», «band/2», «bsr/2», «bsl/2»]

-- Word masking and signed shifts expose arithmetic equations through the public API.
theorem word_mask (n bits : Nat) :
    «band/2» (.integer n) (.integer (2 ^ bits - 1)) =
      .ok (.integer ((n : Int) % 2 ^ bits)) := by
  exact «band/2_mask» n bits (Int.natCast_nonneg n)

theorem right_shift_is_floor_division (value : Int) (bits : Nat) :
    «bsr/2» (.integer value) (.integer bits) =
      .ok (.integer (value / 2 ^ bits)) := by
  simp [«bsr/2», Int.shiftRight_eq_div_pow]

-- Elixir: <<>>, <<1::1>>, <<1::7>>, <<1>>, <<1, 1::1>>.
-- Partial bytes store their meaningful bits at the most significant end.
private def bitstrings : List Term := [
  .bitstring ⟨#[]⟩ 0, .bitstring ⟨#[128]⟩ 1,
  .bitstring ⟨#[2]⟩ 7, .bitstring ⟨#[1]⟩ 0,
  .bitstring ⟨#[1, 128]⟩ 1]

theorem bitstring_guards :
    bitstrings.map «is_binary/1» =
      [.ok Term.true, .ok Term.false, .ok Term.false, .ok Term.true, .ok Term.false] ∧
    bitstrings.map «is_bitstring/1» = List.replicate 5 (.ok Term.true) ∧
    bitstrings.map «bit_size/1» =
      [.ok (.integer 0), .ok (.integer 1), .ok (.integer 7),
       .ok (.integer 8), .ok (.integer 9)] ∧
    bitstrings.map «byte_size/1» =
      [.ok (.integer 0), .ok (.integer 1), .ok (.integer 1),
       .ok (.integer 1), .ok (.integer 2)] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- After a case split, `simp` decides the type tests that also look inside
-- their argument: a binary has no partial byte, and a boolean is one of two atoms.
theorem binary_guard_hypothesis (input : Term) (binary : «is_binary/1» input = .ok Term.true) :
    ∃ bytes valid, input = .bitstring bytes 0 valid := by
  cases input <;> simp at binary
  subst binary
  exact ⟨_, _, rfl⟩

theorem boolean_guard_hypothesis (input : Term) (boolean : «is_boolean/1» input = .ok Term.true) :
    input = Term.true ∨ input = Term.false := by
  cases input <;> simp [Term.true, Term.false] at boolean ⊢
  exact Classical.or_iff_not_imp_left.mpr boolean

theorem guards_on_literals :
    «is_binary/1» (.bitstring ⟨#[128]⟩ 1 (by decide)) = .ok Term.false ∧
    «is_binary/1» (.bitstring ⟨#[]⟩ 0 (by decide)) = .ok Term.true ∧
    «is_boolean/1» (.atom "ok") = .ok Term.false ∧
    «is_boolean/1» (.atom "false") = .ok Term.true := by
  simp

theorem all_partial_byte_sizes :
    ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).map
      (fun bits => «bit_size/1» (.bitstring ⟨#[255, 0]⟩ bits (by
        have valid : ∀ bits : Fin 8, Term.Bitstring.Valid ⟨#[255, 0]⟩ bits := by decide
        exact valid bits))) =
    [16, 9, 10, 11, 12, 13, 14, 15].map (fun n => .ok (.integer n)) := rfl

theorem non_bitstrings_rejected (input : Term)
    (h : ∀ bytes bits valid, input ≠ .bitstring bytes bits valid) :
    «is_binary/1» input = .ok Term.false ∧
    «is_bitstring/1» input = .ok Term.false ∧
    «bit_size/1» input = .error (.error (.atom "badarg")) ∧
    «byte_size/1» input = .error (.error (.atom "badarg")) := by
  cases input with
  | bitstring bytes bits valid => exact False.elim (h bytes bits valid rfl)
  | _ => simp [«bit_size/1», «byte_size/1»]

theorem bitstring_comparison :
    -- A proper prefix sorts first; significant bits take precedence over length.
    «</2» (.bitstring ⟨#[128]⟩ 1) (.bitstring ⟨#[128]⟩ 0) = .ok Term.true ∧
    «>/2» (.bitstring ⟨#[128]⟩ 1) (.bitstring ⟨#[127]⟩ 0) = .ok Term.true ∧
    «</2» (.cons (.integer 1) .nil) (.bitstring ⟨#[]⟩ 0) = .ok Term.true ∧
    -- Canonical partial bytes support ordinary and exact equality.
    «==/2» (.bitstring ⟨#[128]⟩ 1) (Term.Bitstring.ofBits [true]) = .ok Term.true ∧
    «=:=/2» (.bitstring ⟨#[128]⟩ 1) (Term.Bitstring.ofBits [true]) = .ok Term.true ∧
    «=:=/2» (.bitstring ⟨#[128]⟩ 1) (.bitstring ⟨#[128]⟩ 2) = .ok Term.false ∧
    «=:=/2» (.map [(.bitstring ⟨#[128]⟩ 1, .integer 42)])
      (.map [(Term.Bitstring.ofBits [true], .integer 42)]) = .ok Term.true := by
  repeat' first | apply And.intro | rfl

theorem bitstring_exact_equality_reduces_on_packed_storage
    (left right : ByteArray) (leftBits rightBits : Fin 8)
    (leftValid : Term.Bitstring.Valid left leftBits)
    (rightValid : Term.Bitstring.Valid right rightBits) :
    «=:=/2» (.bitstring left leftBits leftValid) (.bitstring right rightBits rightValid) =
      .ok (if leftBits == rightBits && left.data.toList == right.data.toList
        then Term.true else Term.false) := rfl

theorem empty_bitstring_has_zero_lastBits (bits : Fin 8)
    (valid : Term.Bitstring.Valid ⟨#[]⟩ bits) :
    bits = 0 ∧
    «is_binary/1» (.bitstring ⟨#[]⟩ bits valid) = .ok Term.true ∧
    «bit_size/1» (.bitstring ⟨#[]⟩ bits valid) = .ok (.integer 0) ∧
    «byte_size/1» (.bitstring ⟨#[]⟩ bits valid) = .ok (.integer 0) := by
  have zero := valid.1 rfl
  subst bits
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem floatOne_toRat : floatOne.toRat = 1 := by
  simp [floatOne, Term.FiniteFloat.toRat, Term.FiniteFloat.magnitude]
  change (4503599627370496 : Rat) * 2 ^ (-52 : Int) = 1
  rw [show (-52 : Int) = -(52 : Int) by rfl, Rat.zpow_neg]
  change (2 : Rat) ^ (52 : Nat) * ((2 : Rat) ^ (52 : Nat))⁻¹ = 1
  exact Rat.mul_inv_cancel _ (by decide)

private def applyWith (table : Term.FunTable) (function arguments : Term) : Result :=
  «apply/2» (Dispatcher.ofTable table 1) function arguments

theorem dynamic_apply_2 :
    applyWith functions (fn "identity" 1) (.cons (.integer 7) .nil) = .ok (.integer 7) ∧
    applyWith functions (fn "first" 2)
      (.cons (.atom "left") (.cons (.atom "right") .nil)) = .ok (.atom "left") ∧
    applyWith functions (fn "identity" 1) (.cons (.integer 7) (.atom "improper")) =
      .error (.error (.atom "badarg")) := by
  repeat' apply And.intro
  all_goals first | exact rfl | (cbv <;> rfl)

/-- Native argument arrays preserve both the dispatch result and error payloads. -/
theorem dynamic_apply_array :
    (Dispatcher.ofTable functions 1).call (fn "identity" 1) #[.integer 7] =
      .ok (.integer 7) ∧
    (Dispatcher.ofTable functions 1).call (.atom "not_a_fun") #[] =
      .error (.error (.tuple #[.atom "badfun", .atom "not_a_fun"])) ∧
    (Dispatcher.ofTable functions 1).call (fn "identity" 0) #[.integer 7, .atom "last"] =
      .error (.error (.tuple #[.atom "badarity", .tuple #[fn "identity" 0,
        .cons (.integer 7) (.cons (.atom "last") .nil)]])) ∧
    («apply/2» (Dispatcher.ofTable functions 1) (fn "identity" 0)
        (.cons (.integer 7) (.atom "improper")) : Result) =
      .error (.error (.atom "badarg")) := by
  repeat' apply And.intro
  all_goals cbv

private def closureFunctions : Term.FunTable := [
  define "add" 1 <| .effectful fun _ captures args =>
    match captures.toList, args.toList with
    | [captured], [argument] => Result.ofExcept («+/2» captured argument)
    | _, _ => .error (.error (.atom "badarg"))
]

theorem dynamic_apply_captures :
    applyWith closureFunctions (fn "add" 1 #[.integer 10]) (.cons (.integer 7) .nil) =
      .ok (.integer 17) ∧
    applyWith closureFunctions (fn "add" 1 #[.integer 20]) (.cons (.integer 7) .nil) =
      .ok (.integer 27) ∧
    applyWith closureFunctions (fn "add" 1) (.cons (.integer 7) .nil) =
      .error (.error (.atom "badarg")) := by
  repeat' apply And.intro
  all_goals first | exact rfl | (cbv <;> rfl)

theorem dynamic_apply_2_errors :
    applyWith functions (.atom "not_a_fun") .nil =
        .error (.error (.tuple #[.atom "badfun", .atom "not_a_fun"])) ∧
    applyWith functions (fn "missing" 0) .nil =
        .error (.error (.tuple #[.atom "badfun", fn "missing" 0])) ∧
    applyWith functions (fn "identity" 1) .nil =
        .error (.error (.tuple #[.atom "badarity", .tuple #[fn "identity" 1, .nil]])) := by
  repeat' apply And.intro
  all_goals first | exact rfl | (cbv <;> rfl)

theorem float_equality_guards :
    «is_float/1» (.float floatOneAndHalf) = .ok Term.true ∧
    «==/2» (.integer 1) (.float floatOne) = .ok Term.true ∧
    «/=/2» (.integer 1) (.float floatOne) = .ok Term.false ∧
    «=:=/2» (.integer 1) (.float floatOne) = .ok Term.false ∧
    «=/=/2» (.integer 1) (.float floatOne) = .ok Term.true := by
  simp [«==/2», «/=/2», «=:=/2», «=/=/2»,
    floatOne_toRat]

theorem append_reduces (head tail right : Term) :
    «++/2» (.cons head tail) right =
      («++/2» tail right >>= fun rest => .ok (.cons head rest)) :=
  rfl

theorem append_lists (left right : List Term) :
    «++/2» (Term.list left) (Term.list right) = .ok (Term.list (left ++ right)) ∧
    «++/2» (Term.list left) .nil = .ok (Term.list left) := by
  simp

theorem append_any_tail (left : List Term) (last : Term) :
    «++/2» (Term.list left) last = .ok (left.foldr .cons last) :=
  «++/2_list» left last

theorem append_returns_proper (left right : Term)
    (appended : «++/2» left right = .ok .nil) : left = .nil ∧ right = .nil := by
  obtain ⟨elements, rfl, empty⟩ := «++/2_eq_ok».mp appended
  cases elements <;> simp_all

theorem append_improper :
    «++/2» (.cons (.integer 1) (.atom "tail")) .nil = .error (.error (.atom "badarg")) := by
  simp [«++/2»]

/-- List subtraction removes the first exactly equal element for each subtracted one,
and both arguments must be proper lists. -/
theorem list_subtraction :
    «--/2» (Term.list [.integer 1, .integer 2, .integer 1, .integer 3]) (Term.list [.integer 1, .integer 3]) =
      .ok (Term.list [.integer 2, .integer 1]) ∧
    «--/2» (Term.list [.integer 1, .integer 2]) (Term.list [.integer 3, .integer 2, .integer 2]) =
      .ok (Term.list [.integer 1]) ∧
    «--/2» (Term.list [.integer 1]) (Term.list [.float floatOne]) = .ok (Term.list [.integer 1]) ∧
    «--/2» (Term.list [.float floatOne, .integer 1]) (Term.list [.integer 1]) = .ok (Term.list [.float floatOne]) ∧
    «--/2» (.cons (.atom "a") (.atom "b")) .nil = .error (.error (.atom "badarg")) ∧
    «--/2» .nil (.cons (.atom "a") (.atom "b")) = .error (.error (.atom "badarg")) ∧
    «--/2» (.atom "a") .nil = .error (.error (.atom "badarg")) := by
  repeat' apply And.intro
  all_goals first | exact rfl | (cbv <;> rfl) | decide

theorem ordered_operators :
    orderedTerms.Pairwise (fun a b =>
      «</2» a b = .ok (.atom "true") ∧
      «>/2» a b = .ok (.atom "false") ∧
      «=</2» a b = .ok (.atom "true") ∧
      «>=/2» a b = .ok (.atom "false") ∧
      «</2» b a = .ok (.atom "false") ∧
      «>/2» b a = .ok (.atom "true") ∧
      «=</2» b a = .ok (.atom "false") ∧
      «>=/2» b a = .ok (.atom "true")) := by
  apply List.Pairwise.imp (R := fun a b => Term.compare (Term.fuel a b) a b = .lt ∧ Term.compare (Term.fuel b a) b a = .gt)
    (fun {a b} h => ?_) ordered_terms
  simp [«</2», «>/2», «=</2», «>=/2», h.1, h.2]

theorem reflexive_operators (a : Term) :
    «</2» a a = .ok (.atom "false") ∧
    «>/2» a a = .ok (.atom "false") ∧
    «=</2» a a = .ok (.atom "true") ∧
    «>=/2» a a = .ok (.atom "true") := by
  simp [«</2», «>/2», «=</2», «>=/2»]

/-- `==` chains through `=:=`, in either order of the operands, so `/=` and
`=/=` follow. The converse fails: `1 == 1.0` while `1 =/= 1.0`
(`float_equality_guards`). -/
theorem equality_laws (a b c d : Term) (ab : «==/2» a b = .ok Term.true)
    (cb : «=:=/2» c b = .ok Term.true) (bd : «=:=/2» b d = .ok Term.true) :
    «==/2» c a = .ok Term.true ∧ «/=/2» a c ≠ .ok Term.true ∧ «=/=/2» c c ≠ .ok Term.true ∧
    «=:=/2» d c = .ok Term.true := by
  have ba : «==/2» b a = .ok Term.true := «==/2_comm» a b ▸ ab
  have ca := «==/2_trans» («==/2_of_=:=/2» cb) ba
  refine ⟨ca, ?_, ?_, «=:=/2_comm» c d ▸ «=:=/2_trans» cb bd⟩
  · rw [Ne, «/=/2_iff», «==/2_comm»]
    exact fun ne => ne ca
  · rw [Ne, «=/=/2_iff»]
    simp

/-- `<` chains through `=<` on either side, and `>` and `>=` are `<` and `=<`
swapped. `=<` alone does not chain into `<`: `1 =< 1.0 =< 1` (`=</2_iff`, by
`==`) and `1 < 1` is false. -/
theorem order_laws (a b c d : Term) (ab : «=</2» a b = .ok Term.true) (cb : «>/2» c b = .ok Term.true)
    (cd : «=</2» c d = .ok Term.true) :
    «</2» a d = .ok Term.true ∧ «</2» c a ≠ .ok Term.true ∧ «>=/2» c a = .ok Term.true ∧
    («</2» d a = .ok Term.true ∨ «==/2» d a = .ok Term.true ∨ «</2» a d = .ok Term.true) ∧
    «=</2» (.integer 1) (.float floatOne) = .ok Term.true ∧
    «=</2» (.float floatOne) (.integer 1) = .ok Term.true ∧
    «</2» (.integer 1) (.integer 1) = .ok Term.false := by
  have bc : «</2» b c = .ok Term.true := «>/2_eq» c b ▸ cb
  have ac := «</2_of_=</2_of_</2» ab bc
  have equal : «==/2» (.integer 1) (.float floatOne) = .ok Term.true := by
    simp [«==/2», floatOne_toRat]
  refine ⟨«</2_of_</2_of_=</2» ac cd, fun ca => ?_, ?_, «</2_trichotomy» d a,
    («=</2_iff» _ _).mpr (.inr equal), («=</2_iff» _ _).mpr (.inr («==/2_comm» _ _ ▸ equal)),
    «</2_irrefl» _⟩
  · have := («</2_irrefl» a).symm.trans («</2_trans» ac ca)
    simp [Term.true, Term.false] at this
  · rw [«>=/2_eq», «=</2_iff»]
    exact .inl ac

/-- Remainders and quotients of nonnegative dividends are Euclidean, so
`omega` bounds them. Negative dividends truncate instead
(`remainder_signs_and_zero`, `«div/2_signs»`). -/
theorem nonneg_division (x q r : Int) (nonnegative : 0 ≤ x)
    (quotient : «div/2» (.integer x) (.integer 3) = .ok (.integer q))
    (remainder : «rem/2» (.integer x) (.integer 3) = .ok (.integer r)) :
    0 ≤ r ∧ r < 3 ∧ 3 * q + r = x := by
  simp [nonnegative] at quotient remainder
  omega

/-- A sum with a float operand is never an integer, and an integer beyond the
float range does not convert, so adding it to any float is `badarith`, while
smaller ones round (`addition_rounding`). -/
theorem mixed_sums (value : Term.FiniteFloat) (other : Term) (n : Int) :
    «+/2» (.float value) other ≠ .ok (.integer n) ∧
    «+/2» other (.float value) ≠ .ok (.integer n) ∧
    «+/2» (.integer (2 ^ 1024)) (.float value) = .error (.error (.atom "badarith")) ∧
    «+/2» (.float value) (.integer (2 ^ 1024)) = .error (.error (.atom "badarith")) := by
  have beyond : «float/1» (.integer (2 ^ 1024)) = .error (.error (.atom "badarg")) :=
    («float/1_integer_error_iff» _).mpr (by decide +kernel)
  refine ⟨by simp, by simp, ?_, ?_⟩
  · simp only [«+/2_integer_float», beyond]
  · simp only [«+/2_float_integer», beyond]

/-- The other operators convert an integer operand as `float/1` does, and raise
`badarith` for an integer beyond the float range, even when both operands of a
quotient are integers. -/
theorem mixed_operands (value : Term.FiniteFloat) :
    «*/2» (.integer 3) (.float value) = «*/2» (.float ⟨false, 1024, 2 ^ 51⟩) (.float value) ∧
    «-/2» (.integer (2 ^ 1024)) (.float value) = .error (.error (.atom "badarith")) ∧
    «-/2» (.float value) (.integer (2 ^ 1024)) = .error (.error (.atom "badarith")) ∧
    «*/2» (.float value) (.integer (2 ^ 1024)) = .error (.error (.atom "badarith")) ∧
    «//2» (.integer (2 ^ 1024)) (.float value) = .error (.error (.atom "badarith")) ∧
    «//2» (.float value) (.integer (2 ^ 1024)) = .error (.error (.atom "badarith")) ∧
    «//2» (.integer 1) (.integer (2 ^ 1024)) = .error (.error (.atom "badarith")) := by
  have three : «float/1» (.integer 3) = .ok (.float ⟨false, 1024, 2 ^ 51⟩) := by rfl
  have beyond : «float/1» (.integer (2 ^ 1024)) = .error (.error (.atom "badarg")) :=
    («float/1_integer_error_iff» _).mpr (by decide +kernel)
  have one : «float/1» (.integer 1) = .ok (.float ⟨false, 1023, 0⟩) := by rfl
  refine ⟨by simp only [«*/2_integer_float», three], by simp only [«-/2_integer_float», beyond],
    by simp only [«-/2_float_integer», beyond], by simp only [«*/2_float_integer», beyond],
    by simp only [«//2_integer_float», beyond], by simp only [«//2_float_integer», beyond],
    by simp only [«//2_integers», one, beyond]⟩

private def tenth : Term.FiniteFloat := ⟨false, 1019, 0x999999999999A⟩
private def three : Term.FiniteFloat := ⟨false, 1024, 2 ^ 51⟩
private def largest : Term.FiniteFloat := ⟨false, 2046, 2 ^ 52 - 1⟩

/-- Integers convert to floats exactly up to `2^53` and keep their sign beyond.
`2^53 + 1` lies halfway between `2^53` and `2^53 + 2`, and the tie goes to the
even significand, so it does not convert to `2^53 + 2`. -/
theorem integer_conversion :
    (∀ n : Int, n.natAbs ≤ 2 ^ 53 → ∃ c, «float/1» (.integer n) = .ok (.float c) ∧ c.toRat = n) ∧
    (∀ n : Int, 0 < n → n < 2 ^ 60 → ∃ c, «float/1» (.integer n) = .ok (.float c) ∧ c.negative = false) ∧
    «float/1» (.integer (2 ^ 53 + 1)) ≠ .ok (.float ⟨false, 1076, 1⟩) := by
  refine ⟨fun n small => «float/1_integer_exact» n small, fun n positive below => ?_,
    fun converted => ?_⟩
  · have bound : (n : Rat).abs < 2 ^ 1024 - 2 ^ 970 := by
      rw [Rat.abs_of_nonneg (Rat.intCast_nonneg.mpr (Int.le_of_lt positive))]
      exact Std.lt_of_lt_of_le (Rat.intCast_lt_intCast.mpr below) (by decide +kernel)
    obtain ⟨c, h⟩ := («float/1_integer_ok_iff» n).mpr bound
    refine ⟨c, h, ?_⟩
    rw [(«float/1_integer_bounds» h).2.2]
    simp [Int.not_lt.mpr (Int.le_of_lt positive)]
  · have := («float/1_integer_nearest» converted ⟨false, 1076, 0⟩).2 (by decide +kernel)
      (by decide +kernel)
    exact absurd this (by decide)

private def fifth : Term.FiniteFloat := ⟨false, 1020, 0x999999999999A⟩
private def threeTenths : Term.FiniteFloat := ⟨false, 1021, 0x3333333333333⟩

/-- Sums and differences round the exact result to nearest: `0.1 + 0.2` lies
halfway between two floats and takes the even one, `0.30000000000000004`, not
the float nearest `0.3`, and `0.3 - 0.1` is not the float nearest `0.2`, as a
float represents the exact difference. The largest float plus or minus
`2 ^ 970`, the tie with `2 ^ 1024`, overflows, and plus or minus `2 ^ 969`
returns. A float minus itself is positive zero, even when it is negative. -/
theorem float_sums :
    «+/2» (.float tenth) (.float fifth) ≠ .ok (.float threeTenths) ∧
    «-/2» (.float threeTenths) (.float tenth) ≠ .ok (.float fifth) ∧
    «+/2» (.float largest) (.float ⟨false, 1993, 0⟩) = .error (.error (.atom "badarith")) ∧
    (∃ s, «+/2» (.float largest) (.float ⟨false, 1992, 0⟩) = .ok (.float s)) ∧
    «-/2» (.float largest) (.float ⟨true, 1993, 0⟩) = .error (.error (.atom "badarith")) ∧
    (∃ d, «-/2» (.float largest) (.float ⟨true, 1992, 0⟩) = .ok (.float d)) ∧
    «-/2» (.float ⟨true, 0, 0⟩) (.float ⟨true, 0, 0⟩) = .ok (.float ⟨false, 0, 0⟩) ∧
    «-/2» (.float { floatOneAndHalf with negative := true })
      (.float { floatOneAndHalf with negative := true }) = .ok (.float ⟨false, 0, 0⟩) := by
  refine ⟨fun sum => ?_, fun difference => ?_,
    («+/2_floats_error_iff» _ _).mpr (by decide +kernel), («+/2_floats_ok_iff» _ _).mpr (by decide +kernel),
    («-/2_floats_error_iff» _ _).mpr (by decide +kernel), («-/2_floats_ok_iff» _ _).mpr (by decide +kernel),
    «-/2_floats_self» _, «-/2_floats_self» _⟩
  · have := («+/2_floats_nearest» sum ⟨false, 1021, 0x3333333333334⟩).2 (by decide +kernel)
      (by decide +kernel)
    exact absurd this (by decide)
  · exact absurd («-/2_floats_nearest» difference ⟨false, 1020, 0x9999999999999⟩).1 (by decide +kernel)

/-- An integer result needs integer operands: a float or another term gives a
float or `badarith`. -/
theorem integer_results (value : Term.FiniteFloat) (other : Term) (n : Int) :
    «-/2» (.float value) other ≠ .ok (.integer n) ∧
    «-/2» other (.float value) ≠ .ok (.integer n) ∧
    «*/2» (.float value) other ≠ .ok (.integer n) ∧
    «*/2» other (.atom "one") ≠ .ok (.integer n) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

/-- Products round the exact product to nearest: `0.1 * 3.0` lies halfway
between two floats and takes the even one, `0.30000000000000004`, not the
float nearest `0.3`. A product keeps the sign of its operands, the largest
float times `1.0` is itself, and times `2.0` overflows. -/
theorem float_products :
    «*/2» (.float tenth) (.float three) ≠ .ok (.float ⟨false, 1021, 0x3333333333333⟩) ∧
    (∃ p, «*/2» (.float { tenth with negative := true }) (.float three) = .ok (.float p) ∧
      p.negative = true) ∧
    (∃ p, «*/2» (.float largest) (.float floatOne) = .ok (.float p) ∧ p.toRat = largest.toRat) ∧
    «*/2» (.float largest) (.float ⟨false, 1024, 0⟩) = .error (.error (.atom "badarith")) := by
  refine ⟨fun product => ?_, ?_, ?_, («*/2_floats_error_iff» _ _).mpr (by decide +kernel)⟩
  · have := («*/2_floats_nearest» product ⟨false, 1021, 0x3333333333334⟩).2 (by decide +kernel)
      (by decide +kernel)
    exact absurd this (by decide)
  · obtain ⟨p, h⟩ := («*/2_floats_ok_iff» { tenth with negative := true } three).mpr (by decide +kernel)
    exact ⟨p, h, by rw [(«*/2_floats_bounds» h (by decide +kernel)).2.2]; rfl⟩
  · obtain ⟨p, h⟩ := («*/2_floats_ok_iff» largest floatOne).mpr (by decide +kernel)
    exact ⟨p, h, «*/2_floats_exact» h largest (by decide +kernel)⟩

/-- Quotients round the exact quotient to nearest: `1.0 / 3.0` is the float
below one third, which is nearer than the one above. The largest float divided
by `2.0` returns, divided by `0.5` overflows, and divided by `-0.0` raises
`badarith`. -/
theorem float_quotients :
    «//2» (.float floatOne) (.float three) ≠ .ok (.float ⟨false, 1021, 0x5555555555556⟩) ∧
    (∃ q, «//2» (.float largest) (.float ⟨false, 1024, 0⟩) = .ok (.float q)) ∧
    «//2» (.float largest) (.float ⟨false, 1022, 0⟩) = .error (.error (.atom "badarith")) ∧
    «//2» (.float largest) (.float ⟨true, 0, 0⟩) = .error (.error (.atom "badarith")) := by
  refine ⟨fun quotient => ?_, («//2_floats_ok_iff» _ _).mpr ⟨by decide +kernel, by decide +kernel⟩,
    («//2_floats_error_iff» _ _).mpr (.inr (by decide +kernel)),
    («//2_floats_error_iff» _ _).mpr (.inl (by decide +kernel))⟩
  exact absurd («//2_floats_nearest» quotient ⟨false, 1021, 0x5555555555555⟩).1 (by decide +kernel)

/-- The literal `0.1` is the float nearest one tenth, above it, not the float
below. -/
theorem decimal_literal :
    Term.FiniteFloat.ofScientific false 1 (-1) ≠ some ⟨false, 1019, 0x9999999999999⟩ := by
  intro h
  exact absurd (Term.FiniteFloat.ofScientific_nearest h tenth).1 (by decide +kernel)

/-- Callers remain in direct style even when the helper they invoke spawns. -/
private def spawnFromHelper (dispatcher : Dispatcher) : Result :=
  «spawn/1» dispatcher (fn "remember" 0)

private def spawnCaller (dispatcher : Dispatcher) : Result := do
  let childPid ← spawnFromHelper dispatcher
  let parentPid ← rememberSelf dispatcher
  pure (.tuple #[childPid, parentPid])

theorem spawn_schedules_child_or_parent_first :
    let final : Environment := {
      pdict := [(.atom "pid", .pid [])] }
    (spawnCaller (Dispatcher.ofTable functions 1)).run {} [.swap [1]] =
      (.ok (.tuple #[.pid [1], .pid []]), final) ∧
    (spawnCaller (Dispatcher.ofTable functions 1)).run {} [.current] =
      (.ok (.tuple #[.pid [1], .pid []]), final) := by
  cbv

private def nestedSpawnFun (dispatcher : Dispatcher) (args : Array Term) : Result :=
  match args.toList with
  | [] => «spawn/1» dispatcher (fn "remember" 0)
  | _ => .error (.error (.atom "unexpected_arguments"))

private def nestedSpawnCaller (dispatcher : Dispatcher) : Result :=
  «spawn/1» dispatcher (fn "nested" 0)

private def nestedFunctions : Term.FunTable :=
  functions ++ [define "nested" 0 <| .effectful fun dispatcher _ => nestedSpawnFun dispatcher]

theorem completed_nested_processes_are_removed :
    let final : Environment := {}
    (nestedSpawnCaller (Dispatcher.ofTable nestedFunctions 2)).run
        {} [.swap [1], .swap [1, 1]] =
      (.ok (.pid [1]), final) ∧
    (nestedSpawnCaller (Dispatcher.ofTable nestedFunctions 2)).run
        {} [.current, .current] =
      (.ok (.pid [1]), final) := by
  cbv

/-- Only function values and `{Module, Function}` tuples spawn. A function value
of another arity spawns a child that exits with `badarity`, which
`LynxTest.Modules.Signals` checks. -/
theorem spawn_rejects_invalid_fun :
    Lynx.sequential («spawn/1» (Dispatcher.ofTable functions 100) (.atom "not_a_fun")) =
      .error (.error (.atom "badarg")) ∧
    Lynx.sequential («spawn/1» (Dispatcher.ofTable functions 100)
        (.tuple #[.atom "lists", .integer 1])) =
      .error (.error (.atom "badarg")) ∧
    Lynx.sequential («spawn/1» (Dispatcher.ofTable functions 100) (fn "identity" 1)) =
      .ok (.pid [1]) := by
  repeat' apply And.intro
  all_goals cbv

/-- A function value that names no table entry fails in the child, as calling it would. -/
theorem spawn_unknown_fun_fails_in_child :
    Lynx.sequential («spawn/1» (Dispatcher.ofTable functions 100) (fn "missing" 0)) =
      .ok (.pid [1]) := by
  cbv

/-- Process-dictionary operations make no dynamic calls. -/
private def noFunctions : Dispatcher := Dispatcher.ofTable [] 0

theorem tuple_equality :
    «==/2» (.tuple #[]) (.tuple #[]) = .ok Term.true ∧
    «==/2» (.tuple #[.integer 1]) (.tuple #[.integer 1, .nil]) = .ok Term.false ∧
    «==/2» (.tuple #[.integer 1, .atom "a"])
      (.tuple #[.atom "a", .integer 1]) = .ok Term.false ∧
    «==/2» (.tuple #[.tuple #[.nil], .cons (.atom "a") .nil])
      (.tuple #[.tuple #[.nil], .cons (.atom "a") .nil]) = .ok Term.true ∧
    «==/2» (.tuple #[]) (Term.map []) = .ok Term.false := by
  repeat' first | apply And.intro | rfl

theorem map_equality :
    «==/2» (Term.map []) (Term.map []) = .ok Term.true ∧
    «==/2» (Term.map [(.atom "a", .integer 1), (.atom "b", .integer 2)])
      (Term.map [(.atom "b", .integer 2), (.atom "a", .integer 1)]) = .ok Term.true ∧
    «==/2» (Term.map [(.atom "a", .integer 1)])
      (Term.map [(.atom "a", .integer 2)]) = .ok Term.false ∧
    «==/2» (Term.map [(.atom "a", .integer 1)])
      (Term.map [(.atom "b", .integer 1)]) = .ok Term.false ∧
    «==/2» (Term.map []) (Term.map [(.atom "a", .nil)]) = .ok Term.false ∧
    «==/2» (Term.map [(.tuple #[(Term.map [])], .tuple #[.nil])])
      (Term.map [(.tuple #[Term.map []], .tuple #[.nil])]) = .ok Term.true := by
  repeat' first | apply And.intro | rfl

theorem semantic_comparison_operators :
    let a := Term.map [(.integer 1, .nil), (.integer 0, .nil)]
    let b := Term.map [(.integer 0, .nil), (.integer 1, .nil), (.integer 1, .integer 99)]
    «==/2» a b = .ok Term.true ∧
    «</2» a b = .ok Term.false ∧
    «>/2» a b = .ok Term.false ∧
    «=</2» a b = .ok Term.true ∧
    «>=/2» a b = .ok Term.true := by
  repeat' first | apply And.intro | rfl

theorem process_dictionary_empty :
    Lynx.sequential («get/0» noFunctions) = .ok .nil ∧
    Lynx.sequential («get/1» noFunctions (.atom "missing")) = .ok (.atom "undefined") ∧
    Lynx.sequential («get_keys/0» noFunctions) = .ok .nil ∧
    Lynx.sequential («erase/0» noFunctions) = .ok .nil := by
  repeat' first | apply And.intro | rfl

theorem process_dictionary_put_replace_erase :
    Lynx.sequential (do
      let missing ← «put/2» noFunctions (.atom "key") (.integer 1)
      let previous ← «put/2» noFunctions (.atom "key") (.integer 2)
      let found ← «get/1» noFunctions (.atom "key")
      let erased ← «erase/1» noFunctions (.atom "key")
      let absent ← «get/1» noFunctions (.atom "key")
      Result.ok (Term.tuple #[missing, previous, found, erased, absent])) =
      .ok (Term.tuple #[.atom "undefined", .integer 1, .integer 2,
        .integer 2, .atom "undefined"]) := by
  rfl

theorem process_dictionary_numeric_types_are_distinct :
    Result.run (do
      let _ ← «put/2» noFunctions (.integer 1) (.atom "integer")
      let _ ← «put/2» noFunctions (.float floatOne) (.atom "float")
      let integer ← «get/1» noFunctions (.integer 1)
      let float ← «get/1» noFunctions (.float floatOne)
      Result.ok (Term.tuple #[integer, float])) {} =
      (.ok (Term.tuple #[.atom "integer", .atom "float"]), { pdict :=
            [(.integer 1, .atom "integer"), (.float floatOne, .atom "float")] }) := by
  rfl

theorem process_dictionary_queries :
    let env : Environment := {
      pdict := [(.atom "a", .integer 1), (.atom "b", .integer 1)] }
    («get/0» noFunctions) env = (.ok (.cons (.tuple #[.atom "a", .integer 1])
      (.cons (.tuple #[.atom "b", .integer 1]) .nil)), env) ∧
    («get_keys/0» noFunctions) env = (.ok (.cons (.atom "a") (.cons (.atom "b") .nil)), env) ∧
    «get_keys/1» noFunctions (.integer 1) env =
      (.ok (.cons (.atom "a") (.cons (.atom "b") .nil)), env) ∧
    («erase/0» noFunctions) env = (.ok (.cons (.tuple #[.atom "a", .integer 1])
      (.cons (.tuple #[.atom "b", .integer 1]) .nil)), {}) := by
  repeat' first | apply And.intro | rfl

section
set_option maxRecDepth 4096
set_option exponentiation.threshold 2048

-- Boundary results checked against the installed Erlang/OTP 28.1.1.
private def half : Term.FiniteFloat := ⟨false, 1022, 0⟩
private def minusOneHalf : Term.FiniteFloat := ⟨true, 1023, 2 ^ 51⟩

theorem «hd/1_cons» (head tail : Term) :
    «hd/1» (.cons head tail) = .ok head := by rfl

theorem «tl/1_cons» (head tail : Term) :
    «tl/1» (.cons head tail) = .ok tail := by rfl

theorem «length/1_two_elements» (first second : Term) :
    «length/1» (.cons first (.cons second .nil)) = .ok (.integer 2) := by
  simp [«length/1»]

theorem «length/1_lists» (left right : List Term) :
    («++/2» (Term.list left) (Term.list right) >>= «length/1») =
      .ok (.integer (left.length + right.length)) := by
  simp

/-- On proper lists of integers, `erlang:'--'/2` erases the right list's elements one at a time. -/
theorem «--/2_integers» (left right : List Int) :
    «--/2» (Term.list (left.map .integer)) (Term.list (right.map .integer)) =
      .ok (Term.list ((right.foldl List.erase left).map .integer)) := by
  simp only [«--/2», Term.properList?_list, Term.equalExact_eq_decide]
  congr 2
  induction right generalizing left with
  | nil => simp
  | cons head rest ih =>
    simp only [List.foldl_cons, List.map_cons, ← ih]
    congr 1
    rw [List.eraseP_map, List.erase_eq_eraseP]
    congr 2
    funext x
    by_cases same : x = head
    · simp [same]
    · simp [same, Ne.symm same]

/-- `erlang:'--'/2` erases only exactly equal elements, so floats do not erase integers. -/
theorem «--/2_lists_exact» (integers : List Int) (floats : List Term.FiniteFloat) :
    «--/2» (Term.list (integers.map .integer)) (Term.list (floats.map .float)) =
      .ok (Term.list (integers.map .integer)) := by
  simp only [«--/2», Term.properList?_list, Term.equalExact_eq_decide]
  congr 2
  induction floats with
  | nil => rfl
  | cons head rest ih =>
    rw [List.map_cons, List.foldl_cons, List.eraseP_of_forall_not (by simp)]
    exact ih

theorem «length/1_returns_proper» (list : Term) (count : Int)
    (counted : «length/1» list = .ok (.integer count)) : 0 ≤ count ∧ Term.properList? list ≠ none := by
  obtain ⟨elements, rfl, returned⟩ := «length/1_eq_ok».mp counted
  simp_all

theorem list_guards_invalid :
    «hd/1» .nil = .error (.error (.atom "badarg")) ∧
    «tl/1» .nil = .error (.error (.atom "badarg")) ∧
    «length/1» (.cons (.integer 1) (.atom "tail")) = .error (.error (.atom "badarg")) := by
  simp [«hd/1», «tl/1», «length/1»]

theorem «is_function/2_arity» (external : Bool) (module name : String) (arity : Nat)
    (captures : Array Term) :
    «is_function/2» (.function external module name arity captures) (.integer arity) = .ok Term.true := by
  simp [«is_function/2»]

theorem «is_function/2_invalid_arity» (input : Term) :
    «is_function/2» input (.integer (-1)) = .error (.error (.atom "badarg")) ∧
    «is_function/2» input (.atom "arity") = .error (.error (.atom "badarg")) := by
  simp [«is_function/2»]

theorem «is_function/2_mismatch» :
    «is_function/2» (fn "first" 2) (.integer 1) = .ok Term.false ∧
    «is_function/2» (.atom "not_fun") (.integer 999) = .ok Term.false := by
  repeat' first | apply And.intro | (with_unfolding_all rfl)

/-- A record is a tuple of its size whose first element is its tag. -/
theorem «is_record/3_tuple» (tag : String) (fields : List Term) (small : fields.length + 1 < 2 ^ 59) :
    «is_record/3» (.tuple ⟨.atom tag :: fields⟩) (.atom tag) (.integer (fields.length + 1)) =
      .ok Term.true := by
  have : ¬((fields.length : Int) + 1 < -2 ^ 59 ∨ 2 ^ 59 ≤ (fields.length : Int) + 1) := by omega
  simp only [«is_record/3», this, ite_false]
  simp

theorem «is_record/3_mismatch» :
    «is_record/3» (.tuple #[.atom "a", .atom "b"]) (.atom "a") (.integer 1) = .ok Term.false ∧
    «is_record/3» (.tuple #[.atom "a", .atom "b"]) (.atom "b") (.integer 2) = .ok Term.false ∧
    «is_record/3» (.tuple #[]) (.atom "a") (.integer 0) = .ok Term.false ∧
    «is_record/3» (.atom "a") (.atom "a") (.integer 1) = .ok Term.false ∧
    «is_record/3» (.tuple #[.atom "a"]) (.atom "a") (.integer (2 ^ 59 - 1)) = .ok Term.false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [«is_record/3»]

/-- A native record's name, an atom, is never a tuple's size. -/
theorem «is_record/3_native» (input : Term) (tag name : String) :
    «is_record/3» input (.atom tag) (.atom name) = .ok Term.false := by
  simp [«is_record/3»]

/-- The size must be a small integer and the tag an atom. -/
theorem «is_record/3_badarg» (input : Term) :
    «is_record/3» input (.atom "a") (.integer (2 ^ 59)) = .error (.error (.atom "badarg")) ∧
    «is_record/3» input (.atom "a") (.integer (-2 ^ 59 - 1)) = .error (.error (.atom "badarg")) ∧
    «is_record/3» input (.atom "a") .nil = .error (.error (.atom "badarg")) ∧
    «is_record/3» input (.integer 1) (.integer 1) = .error (.error (.atom "badarg")) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [«is_record/3»]

theorem «map_get/2_after_put» (entries : List (Term × Term)) (key value : Term) :
    (Erlang.maps.«put/3» key value (.map entries) >>= «map_get/2» key) = .ok value := by
  simp [Erlang.maps.«put/3», «map_get/2», Term.mapLookup_mapPut]

/-- `map_get/2` looks keys up exactly: the integer `1` does not find the key `1.0`. -/
theorem «map_get/2_exact» (value : Term) :
    «map_get/2» (.integer 1) (.map [(.float ⟨false, 1023, 0⟩, value)]) =
      .error (.error (.tuple #[.atom "badkey", .integer 1])) := by
  simp [«map_get/2», Term.mapLookup]

theorem «map_size/1_shadowed_and_exact_keys» :
    «map_size/1» (.map [(.integer 1, .nil), (.integer 1, .atom "new"),
      (.float ⟨false, 1023, 0⟩, .nil)]) = .ok (.integer 2) ∧
    «map_size/1» (.map []) = .ok (.integer 0) ∧
    «is_map_key/2» (.integer 1) (.map [(.float ⟨false, 1023, 0⟩, .nil)]) = .ok Term.false ∧
    «is_map_key/2» (.integer 1) (.map [(.integer 1, .nil)]) = .ok Term.true := by
  repeat' first | apply And.intro | (with_unfolding_all rfl)

theorem map_guards_errors (key : Term) :
    «map_get/2» key (.map []) = .error (.error (.tuple #[.atom "badkey", key])) ∧
    «map_get/2» key .nil = .error (.error (.tuple #[.atom "badmap", .nil])) ∧
    «is_map_key/2» key .nil = .error (.error (.tuple #[.atom "badmap", .nil])) ∧
    «map_size/1» .nil = .error (.error (.tuple #[.atom "badmap", .nil])) := by
  simp [«map_get/2», Term.mapLookup, «is_map_key/2», «map_size/1»]

theorem numeric_rounding :
    «round/1» (.float half) = .ok (.integer 1) ∧
    «round/1» (.float { half with negative := true }) = .ok (.integer (-1)) ∧
    «round/1» (.float floatOneAndHalf) = .ok (.integer 2) ∧
    «round/1» (.float minusOneHalf) = .ok (.integer (-2)) ∧
    «floor/1» (.float minusOneHalf) = .ok (.integer (-2)) ∧
    «ceil/1» (.float minusOneHalf) = .ok (.integer (-1)) ∧
    «trunc/1» (.float minusOneHalf) = .ok (.integer (-1)) ∧
    «floor/1» (.float half) = .ok (.integer 0) ∧
    «ceil/1» (.float half) = .ok (.integer 1) := by
  repeat' first | apply And.intro | (with_unfolding_all rfl)

theorem numeric_conversion_boundaries :
    «abs/1» (.float ⟨true, 0, 0⟩) = .ok (.float ⟨false, 0, 0⟩) ∧
    «float/1» (.integer (2 ^ 53 + 1)) = .ok (.float ⟨false, 1076, 0⟩) ∧
    «float/1» (.integer (2 ^ 1024)) = .error (.error (.atom "badarg")) ∧
    -- The midpoint between the largest finite float and `2 ^ 1024` ties to `2 ^ 1024`.
    «float/1» (.integer (2 ^ 1024 - 2 ^ 970)) = .error (.error (.atom "badarg")) ∧
    «float/1» (.integer (2 ^ 1024 - 2 ^ 970 - 1)) = .ok (.float ⟨false, 2046, 2 ^ 52 - 1⟩) ∧
    «//2» (.integer (2 ^ 1024 - 2 ^ 970)) (.float ⟨false, 1023, 0⟩) =
      .error (.error (.atom "badarith")) ∧
    «//2» (.integer (2 ^ 1024 - 2 ^ 970 - 1)) (.float ⟨false, 1023, 0⟩) =
      .ok (.float ⟨false, 2046, 2 ^ 52 - 1⟩) ∧
    -- `6004799503160661.0 * 3.0 * 2 ^ 970` is exactly that midpoint, and overflows.
    «*/2» (.float ⟨false, 1075, 1501199875790165⟩) (.float ⟨false, 1994, 2 ^ 51⟩) =
      .error (.error (.atom "badarith")) ∧
    «*/2» (.float ⟨false, 1075, 1501199875790164⟩) (.float ⟨false, 1994, 2 ^ 51⟩) =
      .ok (.float ⟨false, 2046, 2 ^ 52 - 2⟩) ∧
    «trunc/1» (.float ⟨false, 0, 1⟩) = .ok (.integer 0) ∧
    «floor/1» (.float ⟨true, 0, 1⟩) = .ok (.integer (-1)) := by
  repeat' first | apply And.intro | (with_unfolding_all rfl)

theorem numeric_guards_integer_identity (n : Int) :
    «round/1» (.integer n) = .ok (.integer n) ∧
    «floor/1» (.integer n) = .ok (.integer n) ∧
    «ceil/1» (.integer n) = .ok (.integer n) ∧
    «trunc/1» (.integer n) = .ok (.integer n) ∧
    «abs/1» (.integer n) = .ok (.integer n.natAbs) := by
  simp [«round/1», «floor/1», «ceil/1», «trunc/1», «abs/1»]

theorem numeric_guards_invalid :
    ([«round/1», «floor/1», «ceil/1», «trunc/1», «abs/1», «float/1»].map
      (fun operation => operation .nil)) =
      List.replicate 6 (.error (.error (.atom "badarg"))) := by rfl

theorem integer_range_guard (n lo hi : Int) :
    «is_integer/3» (.integer n) (.integer lo) (.integer hi) =
      .ok (if lo ≤ n ∧ n ≤ hi then Term.true else Term.false) := by rfl

theorem arithmetic_boundaries :
    «-/1» (.float ⟨false, 0, 0⟩) = .ok (.float ⟨true, 0, 0⟩) ∧
    «+/1» (.float ⟨true, 0, 0⟩) = .ok (.float ⟨true, 0, 0⟩) ∧
    «-/2» (.float floatOneAndHalf) (.integer 1) = .ok (.float half) ∧
    «-/2» (.integer 1) (.float floatOneAndHalf) = .ok (.float { half with negative := true }) ∧
    «//2» (.integer 3) (.integer 2) = .ok (.float floatOneAndHalf) ∧
    «//2» (.float floatOneAndHalf) (.integer 3) = .ok (.float half) ∧
    «//2» (.integer 3) (.float floatOneAndHalf) = .ok (.float ⟨false, 1024, 0⟩) ∧
    «//2» (.integer 1) (.float ⟨true, 0, 0⟩) = .error (.error (.atom "badarith")) ∧
    «//2» (.integer 0) (.integer 0) = .error (.error (.atom "badarith")) ∧
    «-/2» (.float ⟨false, 2046, 2 ^ 52 - 1⟩) (.float ⟨true, 2046, 2 ^ 52 - 1⟩) =
      .error (.error (.atom "badarith")) ∧
    -- Negative zero minus positive zero is negative zero (`float_sums` for `x - x`).
    «-/2» (.float ⟨true, 0, 0⟩) (.float ⟨false, 0, 0⟩) = .ok (.float ⟨true, 0, 0⟩) := by
  repeat' first | apply And.intro | (with_unfolding_all rfl)

theorem «div/2_signs» :
    «div/2» (.integer 7) (.integer (-3)) = .ok (.integer (-2)) ∧
    «div/2» (.integer (-7)) (.integer 3) = .ok (.integer (-2)) ∧
    «div/2» (.integer (-7)) (.integer (-3)) = .ok (.integer 2) ∧
    «div/2» (.integer 7) (.integer 0) = .error (.error (.atom "badarith")) := by
  repeat' first | apply And.intro | (with_unfolding_all rfl)

theorem bitwise_signs :
    «bor/2» (.integer 10) (.integer 12) = .ok (.integer 14) ∧
    «bor/2» (.integer (-10)) (.integer 12) = .ok (.integer (-2)) ∧
    «bor/2» (.integer 10) (.integer (-12)) = .ok (.integer (-2)) ∧
    «bor/2» (.integer (-10)) (.integer (-12)) = .ok (.integer (-10)) ∧
    «bxor/2» (.integer 10) (.integer 12) = .ok (.integer 6) ∧
    «bxor/2» (.integer (-10)) (.integer 12) = .ok (.integer (-6)) ∧
    «bxor/2» (.integer 10) (.integer (-12)) = .ok (.integer (-2)) ∧
    «bxor/2» (.integer (-10)) (.integer (-12)) = .ok (.integer 2) ∧
    «bnot/1» (.integer (-10)) = .ok (.integer 9) := by
  repeat' first | apply And.intro | (with_unfolding_all rfl)

theorem «bnot/1_involution» (n : Int) :
    («bnot/1» (.integer n) >>= «bnot/1») = .ok (.integer n) := by
  simp [«bnot/1»]
  omega

theorem arithmetic_invalid :
    «+/1» .nil = .error (.error (.atom "badarith")) ∧
    «-/1» .nil = .error (.error (.atom "badarith")) ∧
    ([«-/2», «//2», «div/2», «bor/2», «bxor/2»].map
      (fun operation => operation (.integer 1) .nil)) =
      List.replicate 5 (.error (.error (.atom "badarith"))) ∧
    «bnot/1» (.float half) = .error (.error (.atom "badarith")) := by
  repeat' first | apply And.intro | (with_unfolding_all rfl)

theorem «xor/2_booleans» :
    «xor/2» Term.true Term.false = .ok Term.true ∧
    «xor/2» Term.false Term.true = .ok Term.true ∧
    «xor/2» Term.true Term.true = .ok Term.false ∧
    «xor/2» Term.false Term.false = .ok Term.false ∧
    «xor/2» Term.true (.integer 0) = .error (.error (.atom "badarg")) := by
  repeat' first | apply And.intro | (with_unfolding_all rfl)

theorem min_max_equal_returns_first :
    «min/2» (.integer 1) (.float ⟨false, 1023, 0⟩) = .ok (.integer 1) ∧
    «max/2» (.float ⟨false, 1023, 0⟩) (.integer 1) = .ok (.float ⟨false, 1023, 0⟩) ∧
    «min/2» (.atom "a") (.integer 1) = .ok (.integer 1) ∧
    «max/2» (.integer 1) (.atom "a") = .ok (.atom "a") := by
  repeat' first | apply And.intro | (with_unfolding_all rfl)

/-- Clamping integers simplifies to Lean's `min` and `max`. -/
theorem min_max_integers_clamp (x low high : Int) :
    («max/2» (.integer x) (.integer low) >>= fun raised => «min/2» raised (.integer high)) =
      .ok (.integer (min (max x low) high)) := by
  simp

theorem local_node (pid : PID) (reference : List Nat) (resource : Option Resource) (input : Term) :
    «node/1» (.pid pid) = «node/0» ∧
    «node/1» (.reference reference resource) = «node/0» ∧
    «node/1» .nil = .error (.error (.atom "badarg")) ∧
    «is_port/1» input = .ok Term.false := by
  simp [«node/1»]

private def bytes : ByteArray := ⟨#[1, 2, 3]⟩

theorem «binary_part/3_ranges» :
    «binary_part/3» (.bitstring bytes 0) (.integer 1) (.integer 2) =
      .ok (.bitstring ⟨#[2, 3]⟩ 0) ∧
    «binary_part/2» (.bitstring bytes 0) (.tuple #[.integer 3, .integer (-2)]) =
      .ok (.bitstring ⟨#[2, 3]⟩ 0) ∧
    «binary_part/3» (.bitstring bytes 0) (.integer 3) (.integer 0) =
      .ok (.bitstring ⟨#[]⟩ 0) ∧
    «binary_part/3» (.bitstring bytes 0) (.integer 2) (.integer 2) =
      .error (.error (.atom "badarg")) ∧
    «binary_part/3» (.bitstring bytes 0) (.integer 1) (.integer (-2)) =
      .error (.error (.atom "badarg")) ∧
    «binary_part/3» (.bitstring ⟨#[1, 2, 0]⟩ 1) (.integer 0) (.integer 0) =
      .error (.error (.atom "badarg")) ∧
    «binary_part/2» (.bitstring bytes 0) (.tuple #[.integer 1]) =
      .error (.error (.atom "badarg")) := by
  repeat' first | apply And.intro | (with_unfolding_all rfl)

theorem «size/1_complete_bytes» :
    «size/1» (.bitstring ⟨#[1, 2, 0]⟩ 1) = .ok (.integer 2) ∧
    «byte_size/1» (.bitstring ⟨#[1, 2, 0]⟩ 1) = .ok (.integer 3) ∧
    «size/1» (.tuple #[.nil, .nil]) = .ok (.integer 2) ∧
    «size/1» .nil = .error (.error (.atom "badarg")) := by
  repeat' first | apply And.intro | (with_unfolding_all rfl)


end

end LynxTest.Modules.Erlang

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.Modules.Erlang
  LynxTest.ProofAudit.checkModule `Lynx.Modules.Erlang.erlang
  LynxTest.ProofAudit.checkModule `Lynx.Modules.Erlang.erlang.Guards
  LynxTest.ProofAudit.checkModule `Lynx.Modules.Erlang.erlang.Process
  LynxTest.ProofAudit.checkModule `Lynx.Term.FiniteFloat
  LynxTest.ProofAudit.checkModule `Lynx.Term.FiniteFloat.Rounding
  LynxTest.ProofAudit.checkModule `Lynx.Term.FiniteFloat.Sqrt
