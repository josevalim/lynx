module

import Lynx.Term.FiniteFloat.Rounding
import Lynx.Term.FiniteFloat.Arithmetic
import Lynx.Term.FiniteFloat.Sqrt

@[expose] public section

namespace Lynx.Term

/-- A finite IEEE binary64 value, stored in its canonical encoded fields.
Exponent 2047 is reserved for infinities and NaNs and is unrepresentable here. -/
public structure FiniteFloat where
  negative : Bool
  exponent : Fin 2047
  fraction : Fin (2 ^ 52)
deriving Repr

/-- Floats are equal when their fields are, which the kernel decides, as it
does when it evaluates a run that compares them. -/
public instance instDecidableEqFiniteFloat : DecidableEq FiniteFloat := fun a b =>
  if same : a.negative = b.negative ∧ a.exponent = b.exponent ∧ a.fraction = b.fraction then
    isTrue (by cases a; cases b; simp_all)
  else
    isFalse fun equal => same (by subst equal; exact ⟨rfl, rfl, rfl⟩)

namespace FiniteFloat

private def toModel (value : FiniteFloat) : Float.Model :=
  Float.Model.ofBits (UInt64.ofNat
    ((if value.negative then 2 ^ 63 else 0) +
      value.exponent.val * 2 ^ 52 + value.fraction.val))

/-- Exponent 2047 rejects both infinities and NaNs. -/
private def ofModel (value : Float.Model) : Option FiniteFloat :=
  let bits := value.toBits.toNat
  let exponent := bits / 2 ^ 52 % 2048
  if h : exponent < 2047 then
    some ⟨bits / 2 ^ 63 != 0, ⟨exponent, h⟩,
      ⟨bits % 2 ^ 52, Nat.mod_lt _ (by decide)⟩⟩
  else none

/-- Convert with binary64 rounding, failing if the integer overflows. -/
public def ofInt (value : Int) : Option FiniteFloat :=
  let bits := (Float.Model.ofInt value).toBits.toNat
  let exponent := bits / 2 ^ 52 % 2048
  if h : exponent < 2047 then
    some ⟨bits / 2 ^ 63 != 0, ⟨exponent, h⟩,
      ⟨bits % 2 ^ 52, Nat.mod_lt _ (by decide)⟩⟩
  else none

/-- IEEE binary16, which Lean's float model does not predefine. -/
public abbrev binary16 : Float.Model.Format where
  mantissaBitsWithoutImplicit := 10
  exponentBits := 5

/-- Round to the encoding of a narrower IEEE format, to nearest with ties to
even. Values beyond the format's range overflow to infinity. -/
public def narrow (spec : Float.Model.Format) (value : FiniteFloat) : Nat :=
  let sign : Float.Model.UnpackedFloat.Sign := if value.negative then .negative else .positive
  let rounded : Float.Model.UnpackedFloat :=
    if value.exponent.val = 0 then
      if value.fraction.val = 0 then .zero sign
      else .round spec sign value.fraction.val (-1074)
    else .round spec sign (2 ^ 52 + value.fraction.val) (Int.ofNat value.exponent.val - 1075)
  (Float.Model.UnpackedFloat.pack spec rounded).toNat

/-- Round an integer directly to the encoding of an IEEE format, overflowing to
infinity. Zero is positive. -/
public def narrowInt (spec : Float.Model.Format) (value : Int) : Nat :=
  (Float.Model.UnpackedFloat.pack spec (.ofInt spec value)).toNat

/-- Convert an encoding of a narrower IEEE format exactly to binary64, failing
on infinities and NaNs. -/
public def widen (spec : Float.Model.Format) (bits : Nat) : Option FiniteFloat :=
  let unpacked := Float.Model.UnpackedFloat.unpack spec (BitVec.ofNat _ bits)
  let packed : Option Float.Model.UnpackedFloat := match unpacked with
    | .zero sign => some (.zero sign)
    | .finite sign mantissa exponent _ => some (.round .binary64 sign mantissa exponent)
    | _ => none
  packed.bind fun packed =>
    let bits := (Float.Model.UnpackedFloat.pack .binary64 packed).toNat
    let exponent := bits / 2 ^ 52 % 2048
    if h : exponent < 2047 then
      some ⟨bits / 2 ^ 63 != 0, ⟨exponent, h⟩,
        ⟨bits % 2 ^ 52, Nat.mod_lt _ (by decide)⟩⟩
    else none

-- Arithmetic and parsing go through the IEEE binary64 model, which stays hidden
-- (`no_expose`): exposed, checking proofs about floats unfolds the model until
-- the kernel recurses too deep.

/-- Round `mantissa * 10 ^ exponent` to binary64 with the given sign, failing on
overflow. -/
@[no_expose] public def ofScientific (negative : Bool) (mantissa : Nat) (exponent : Int) :
    Option FiniteFloat :=
  let value := Float.Model.ofScientific mantissa exponent
  ofModel (if negative then value.neg else value)

/-- IEEE binary64 addition, failing on any non-finite result. -/
@[no_expose] public def add (left right : FiniteFloat) : Option FiniteFloat :=
  ofModel (left.toModel + right.toModel)

/-- IEEE binary64 multiplication, failing on any non-finite result. -/
@[no_expose] public def mul (left right : FiniteFloat) : Option FiniteFloat :=
  ofModel (left.toModel * right.toModel)

/-- IEEE binary64 subtraction, failing on any non-finite result. -/
@[no_expose] public def sub (left right : FiniteFloat) : Option FiniteFloat :=
  ofModel (left.toModel - right.toModel)

/-- IEEE binary64 division, failing on zero divisors and non-finite results. -/
@[no_expose] public def div (left right : FiniteFloat) : Option FiniteFloat :=
  ofModel (left.toModel / right.toModel)

/-- IEEE binary64 square root, failing on values below zero, whose root is NaN.
Lean's model takes the integer square root of the significand, shifted to give
the root the 53 bits of a binary64 significand, and rounds it by comparing the
remainder with the root, which places the exact root against the root plus one
half. Negative zero is its own root. -/
@[no_expose] public def sqrt (value : FiniteFloat) : Option FiniteFloat :=
  ofModel value.toModel.sqrt

/-- The nonnegative mathematical magnitude of a finite binary64 value. -/
public def magnitude (value : FiniteFloat) : Rat :=
  if value.exponent.val = 0 then
    if value.fraction.val = 0 then 0
    else (value.fraction.val : Rat) * (2 : Rat) ^ (-1074 : Int)
  else
    ((2 ^ 52 + value.fraction.val : Nat) : Rat) *
      (2 : Rat) ^ (Int.ofNat value.exponent.val - 1075)

private theorem magnitude_grid (value : FiniteFloat) :
    ∃ F : Nat, ∃ Ef : Int, F < 2 ^ 53 ∧ value.magnitude = F * 2 ^ Ef := by
  have := value.fraction.isLt
  unfold magnitude
  split
  · split
    · exact ⟨0, 0, by decide, by rw [Rat.natCast_ofNat (a := 0), Rat.zero_mul]⟩
    · exact ⟨value.fraction.val, -1074, by omega, rfl⟩
  · exact ⟨2 ^ 52 + value.fraction.val, Int.ofNat value.exponent.val - 1075, by omega, rfl⟩

private theorem magnitude_nonneg (value : FiniteFloat) : 0 ≤ value.magnitude := by
  obtain ⟨F, Ef, -, h⟩ := magnitude_grid value
  rw [h]
  exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.zpow_pos (by decide)))

/-- The exact mathematical value represented by this binary64 encoding.
Positive and negative zero have the same value but remain distinct structures. -/
public def toRat (value : FiniteFloat) : Rat :=
  if value.negative then -value.magnitude else value.magnitude

/-- `value` is the binary64 value nearest `x`, the one with an even significand when two
are equally near. -/
public def Nearest (x : Rat) (value : FiniteFloat) : Prop :=
  ∀ other : FiniteFloat,
    (value.toRat - x) * (value.toRat - x) ≤ (other.toRat - x) * (other.toRat - x) ∧
    ((value.toRat - x) * (value.toRat - x) = (other.toRat - x) * (other.toRat - x) →
      other.toRat ≠ value.toRat → value.fraction.val % 2 = 0)

@[simp] public theorem toRat_zero (negative : Bool) :
    toRat ⟨negative, 0, 0⟩ = 0 := by
  cases negative <;> rfl

public theorem toRat_eq_zero (value : FiniteFloat) :
    value.toRat = 0 ↔ value.exponent.val = 0 ∧ value.fraction.val = 0 := by
  have magnitude_zero : value.magnitude = 0 ↔ value.exponent.val = 0 ∧ value.fraction.val = 0 := by
    by_cases exp0 : value.exponent.val = 0
    · by_cases frac0 : value.fraction.val = 0
      · simp [Lynx.Term.FiniteFloat.magnitude, exp0, frac0]
      · have nonzero : (value.fraction.val : Rat) * (2 : Rat) ^ (-1074 : Int) ≠ 0 :=
          Rat.ne_of_gt (Rat.mul_pos (Rat.natCast_pos.mpr (by omega)) (Rat.zpow_pos (by decide)))
        simp only [Lynx.Term.FiniteFloat.magnitude, ite_eq_left exp0, ite_eq_right frac0]
        exact ⟨fun h => False.elim (nonzero h), fun h => False.elim (frac0 h.2)⟩
    · have nonzero : ((2 ^ 52 + value.fraction.val : Nat) : Rat) *
          (2 : Rat) ^ ((value.exponent.val : Int) - 1075) ≠ 0 :=
        Rat.ne_of_gt (Rat.mul_pos (Rat.natCast_pos.mpr (by omega)) (Rat.zpow_pos (by decide)))
      simp only [Lynx.Term.FiniteFloat.magnitude, ite_eq_right exp0]
      exact ⟨fun h => False.elim (nonzero h), fun h => False.elim (exp0 h.1)⟩
  unfold Lynx.Term.FiniteFloat.toRat
  cases hn : value.negative
  · simpa only [hn, Bool.false_eq_true, ↓reduceIte] using magnitude_zero
  · simp only [↓reduceIte]
    have neg_zero : -value.magnitude = 0 ↔ value.magnitude = 0 := by
      constructor
      · intro h
        have := congrArg Neg.neg h
        simpa only [Rat.neg_neg, Rat.neg_zero] using this
      · intro h; rw [h, Rat.neg_zero]
    exact neg_zero.trans magnitude_zero

/-- A binary64 value with no fractional bit positions represents an integer. -/
public theorem toRat_integral_of_exponent (value : FiniteFloat) (large : 1075 ≤ value.exponent.val) :
    ∃ n : Int, value.toRat = (n : Rat) := by
  let n : Nat := (2 ^ 52 + value.fraction.val) * 2 ^ (value.exponent.val - 1075)
  have exp0 : value.exponent.val ≠ 0 := by omega
  have exponent : (value.exponent.val : Int) - 1075 = ((value.exponent.val - 1075 : Nat) : Int) := by omega
  have magnitude : value.magnitude = (n : Rat) := by
    simp [Lynx.Term.FiniteFloat.magnitude, exp0, exponent, n, Rat.natCast_mul,
      Rat.natCast_pow, Rat.zpow_natCast]
  cases sign : value.negative
  · exact ⟨n, by simp [Lynx.Term.FiniteFloat.toRat, sign, magnitude, Rat.intCast_natCast]⟩
  · exact ⟨-(n : Int), by simp [Lynx.Term.FiniteFloat.toRat, sign, magnitude, Rat.intCast_natCast, Rat.intCast_neg]⟩

private theorem ofModel_bits {value : Float.Model} {n : Nat} (bits : value.toBits.toNat = n)
    (finite : n / 2 ^ 52 % 2048 < 2047) :
    ofModel value = some ⟨n / 2 ^ 63 != 0, ⟨n / 2 ^ 52 % 2048, finite⟩,
      ⟨n % 2 ^ 52, Nat.mod_lt _ (by decide)⟩⟩ := by
  unfold ofModel
  simp only [bits]
  rw [dite_eq_left finite]

/-- Converting `mantissa * 10 ^ exponent` depends only on its value. -/
public theorem ofScientific_congr {negative : Bool} {m₁ m₂ : Nat} {e₁ e₂ : Int}
    (h : (m₁ : Rat) * 10 ^ e₁ = m₂ * 10 ^ e₂) :
    ofScientific negative m₁ e₁ = ofScientific negative m₂ e₂ := by
  simp only [ofScientific, Rounding.model_ofScientific_congr h]

/-- A negative sign negates the converted value. -/
public theorem ofScientific_neg {m : Nat} {e : Int} {value : FiniteFloat}
    (h : ofScientific false m e = some value) :
    ofScientific true m e = some { value with negative := !value.negative } := by
  simp only [ofScientific, Bool.false_eq_true, ite_false, ite_true] at h ⊢
  generalize Float.Model.ofScientific m e = model at h ⊢
  have lt := model.toBits.toNat_lt
  generalize bits : model.toBits.toNat = n at lt
  by_cases finite : n / 2 ^ 52 % 2048 < 2047
  · rw [ofModel_bits bits finite] at h
    cases h
    have neg := Rounding.toNat_neg model (by rw [bits]; exact finite)
    rw [bits] at neg
    rw [ofModel_bits neg (by omega)]
    simp only [Option.some.injEq, FiniteFloat.mk.injEq]
    refine ⟨?_, Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩
    by_cases high : n / 2 ^ 63 = 0
    · have : (n + 2 ^ 63) % 2 ^ 64 / 2 ^ 63 = 1 := by omega
      simp [this, high]
    · have : (n + 2 ^ 63) % 2 ^ 64 / 2 ^ 63 = 0 := by omega
      simp [this, high]
  · unfold ofModel at h
    simp only [bits] at h
    rw [dite_eq_right finite] at h
    cases h

/-- Converting the exact value of a finite float gives the float back. -/
public theorem ofScientific_magnitude (value : FiniteFloat) {m : Nat} {e : Int}
    (h : (m : Rat) * 10 ^ e = value.magnitude) : ofScientific value.negative m e = some value := by
  obtain ⟨negative, ⟨exponent, elt⟩, ⟨fraction, flt⟩⟩ := value
  have positive : ofScientific false m e = some ⟨false, ⟨exponent, elt⟩, ⟨fraction, flt⟩⟩ := by
    simp only [ofScientific, Bool.false_eq_true, ite_false]
    simp only [magnitude] at h
    by_cases e0 : exponent = 0
    · subst e0
      by_cases f0 : fraction = 0
      · subst f0
        simp only [ite_true] at h
        have m0 : m = 0 := by
          have p : (0 : Rat) < 10 ^ e := Rat.zpow_pos (by decide)
          rcases Rat.mul_eq_zero.mp h with z | z
          · exact_mod_cast z
          · exact absurd z (Rat.ne_of_gt p)
        subst m0
        rw [ofModel_bits (Rounding.toNat_ofScientific_zero e) (by decide)]
        rfl
      · simp only [ite_true, ite_eq_right f0] at h
        rw [ofModel_bits (Rounding.toNat_ofScientific_subnormal (by omega) flt h) (by omega)]
        simp only [Option.some.injEq, FiniteFloat.mk.injEq]
        refine ⟨by simp; omega, Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩
    · simp only [ite_eq_right e0] at h
      have toNat := Rounding.toNat_ofScientific_normal (F := 2 ^ 52 + fraction)
        (E := (exponent : Int) - 1075) (by omega) (by omega) (by omega) (by omega) h
      rw [ofModel_bits toNat (by omega)]
      simp only [Option.some.injEq, FiniteFloat.mk.injEq]
      refine ⟨by simp; omega, Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩
  cases negative
  · exact positive
  · exact ofScientific_neg positive

private theorem magnitude_fields (value : FiniteFloat) :
    value.magnitude = Rounding.fieldsValue value.exponent.val value.fraction.val := by
  unfold magnitude Rounding.fieldsValue
  by_cases e0 : value.exponent.val = 0
  · rw [ite_eq_left e0, ite_eq_left e0, ite_eq_left e0]
    by_cases r0 : value.fraction.val = 0
    · rw [ite_eq_left r0, r0, Rat.natCast_ofNat (a := 0), Rat.zero_mul]
    · rw [ite_eq_right r0]
  · rw [ite_eq_right e0, ite_eq_right e0, ite_eq_right e0]
    rfl

private theorem ofModel_fields {value : Float.Model} {S : Bool} {E R : Nat}
    (bits : value.toBits.toNat = (if S then 2 ^ 63 else 0) + E * 2 ^ 52 + R) (he : E < 2048)
    (hr : R < 2 ^ 52) :
    (∀ finite : E < 2047, ofModel value = some ⟨S, ⟨E, finite⟩, ⟨R, hr⟩⟩) ∧
      (2047 ≤ E → ofModel value = none) := by
  have exponent : value.toBits.toNat / 2 ^ 52 % 2048 = E := by rw [bits]; cases S <;> simp <;> omega
  refine ⟨fun finite => ?_, fun big => ?_⟩
  · rw [ofModel_bits bits (by rw [← bits, exponent]; exact finite)]
    simp only [Option.some.injEq, FiniteFloat.mk.injEq]
    refine ⟨by cases S <;> simp <;> omega, Fin.ext (by cases S <;> simp <;> omega),
      Fin.ext (by cases S <;> simp <;> omega)⟩
  · unfold ofModel
    rw [dite_eq_right (by rw [exponent]; omega)]

/-- The product of two floats as fields: finite below exponent field 2047, with the
guarantees of rounding the product of the magnitudes. -/
private theorem mul_cases (left right : FiniteFloat) :
    ∃ E R : Nat, ∃ hr : R < 2 ^ 52,
      (∀ finite : E < 2047,
        left.mul right = some ⟨left.negative ^^ right.negative, ⟨E, finite⟩, ⟨R, hr⟩⟩) ∧
      (2047 ≤ E → left.mul right = none) ∧
      Rounding.Outcome (left.magnitude * right.magnitude) E R := by
  obtain ⟨E, R, bits, he, hr, outcome⟩ := Rounding.toNat_mul (s₁ := left.negative)
    (s₂ := right.negative) rfl left.exponent.isLt left.fraction.isLt rfl right.exponent.isLt
    right.fraction.isLt
  obtain ⟨finite, infinite⟩ := ofModel_fields (value := left.toModel * right.toModel) bits he hr
  rw [magnitude_fields, magnitude_fields]
  exact ⟨E, R, hr, finite, infinite, outcome⟩

/-- An integer as fields: finite below exponent field 2047, with the guarantees of rounding
its magnitude. -/
private theorem ofInt_cases (value : Int) :
    ∃ E R : Nat, ∃ hr : R < 2 ^ 52,
      (∀ finite : E < 2047, ofInt value = some ⟨decide (value < 0), ⟨E, finite⟩, ⟨R, hr⟩⟩) ∧
      (2047 ≤ E → ofInt value = none) ∧
      Rounding.Outcome value.natAbs E R ∧
      (E < 2047 → (2 ^ 53 - 1) * (value.natAbs : Rat) ≤ 2 ^ 53 * Rounding.fieldsValue E R ∧
        2 ^ 53 * Rounding.fieldsValue E R ≤ (2 ^ 53 + 1) * (value.natAbs : Rat) ∧
        (value.natAbs ≤ 2 ^ 53 → Rounding.fieldsValue E R = value.natAbs)) := by
  obtain ⟨E, R, bits, he, hr, outcome⟩ := Rounding.toNat_ofInt value
  obtain ⟨finite, infinite⟩ := ofModel_fields (value := Float.Model.ofInt value) bits he hr
  exact ⟨E, R, hr, finite, infinite, outcome⟩

private theorem magnitude_canonical (value : FiniteFloat) :
    ∃ F : Nat, ∃ Ef : Int, F < 2 ^ 53 ∧ -1074 ≤ Ef ∧ value.magnitude = F * 2 ^ Ef := by
  have := value.fraction.isLt
  unfold magnitude
  split
  · split
    · exact ⟨0, 0, by decide, by decide, by rw [Rat.natCast_ofNat (a := 0), Rat.zero_mul]⟩
    · exact ⟨value.fraction.val, -1074, by omega, by decide, rfl⟩
  · exact ⟨2 ^ 52 + value.fraction.val, Int.ofNat value.exponent.val - 1075, by omega,
      by simp only [Int.ofNat_eq_natCast]; omega, rfl⟩

private theorem div_cases (left right : FiniteFloat) :
    ∃ S : Bool, ∃ E R : Nat, ∃ hr : R < 2 ^ 52,
      (∀ finite : E < 2047, left.div right = some ⟨S, ⟨E, finite⟩, ⟨R, hr⟩⟩) ∧
      (2047 ≤ E → left.div right = none) ∧
      (right.magnitude = 0 → 2047 ≤ E) ∧
      (right.magnitude ≠ 0 → S = (left.negative ^^ right.negative) ∧
        Rounding.Outcome (left.magnitude / right.magnitude) E R) := by
  obtain ⟨S, E, R, bits, he, hr, zero, outcome⟩ := Rounding.toNat_div (s₁ := left.negative)
    (s₂ := right.negative) rfl left.exponent.isLt left.fraction.isLt rfl right.exponent.isLt
    right.fraction.isLt
  obtain ⟨finite, infinite⟩ := ofModel_fields (value := left.toModel / right.toModel) bits he hr
  rw [magnitude_fields, magnitude_fields]
  exact ⟨S, E, R, hr, finite, infinite, zero, outcome⟩

private theorem scientific_cases (negative : Bool) (mantissa : Nat) (exponent : Int) :
    ∃ S : Bool, ∃ E R : Nat, ∃ hr : R < 2 ^ 52,
      (∀ finite : E < 2047, ofScientific negative mantissa exponent = some ⟨S, ⟨E, finite⟩, ⟨R, hr⟩⟩) ∧
      (2047 ≤ E → ofScientific negative mantissa exponent = none) ∧ (E < 2047 → S = negative) ∧
      Rounding.Outcome ((mantissa : Rat) * 10 ^ exponent) E R := by
  obtain ⟨S, E, R, bits, he, hr, sign, outcome⟩ := Rounding.toNat_ofScientific negative mantissa exponent
  obtain ⟨finite, infinite⟩ := ofModel_fields bits he hr
  exact ⟨S, E, R, hr, finite, infinite, sign, outcome⟩

private theorem toRat_sign (value : FiniteFloat) :
    value.toRat = if value.negative then -value.magnitude else value.magnitude := rfl

/-- The sum of two floats as fields: finite below exponent field 2047, with the guarantees
of rounding the magnitude `X` of the exact sum, and its sign. -/
private theorem add_cases (left right : FiniteFloat) :
    ∃ S : Bool, ∃ E R : Nat, ∃ hr : R < 2 ^ 52, ∃ X : Rat,
      (∀ finite : E < 2047, left.add right = some ⟨S, ⟨E, finite⟩, ⟨R, hr⟩⟩) ∧
      (2047 ≤ E → left.add right = none) ∧ 0 ≤ X ∧ Rounding.Outcome X E R ∧
      left.toRat + right.toRat = (if S then -X else X) ∧
      (X = 0 → S = (left.negative && right.negative)) := by
  obtain ⟨S, E, R, X, bits, he, hr, nonneg, outcome, value, zero⟩ :=
    Rounding.toNat_add (s₁ := left.negative) (s₂ := right.negative) rfl left.exponent.isLt
      left.fraction.isLt rfl right.exponent.isLt right.fraction.isLt
  obtain ⟨finite, infinite⟩ := ofModel_fields (value := left.toModel + right.toModel) bits he hr
  refine ⟨S, E, R, hr, X, finite, infinite, nonneg, outcome, ?_, zero⟩
  rw [toRat_sign, toRat_sign, magnitude_fields, magnitude_fields]
  exact value

/-- The difference of two floats as fields, as `add_cases` gives the sum. -/
private theorem sub_cases (left right : FiniteFloat) :
    ∃ S : Bool, ∃ E R : Nat, ∃ hr : R < 2 ^ 52, ∃ X : Rat,
      (∀ finite : E < 2047, left.sub right = some ⟨S, ⟨E, finite⟩, ⟨R, hr⟩⟩) ∧
      (2047 ≤ E → left.sub right = none) ∧ 0 ≤ X ∧ Rounding.Outcome X E R ∧
      left.toRat - right.toRat = (if S then -X else X) ∧
      (X = 0 → S = (left.negative && !right.negative)) := by
  obtain ⟨S, E, R, X, bits, he, hr, nonneg, outcome, value, zero⟩ :=
    Rounding.toNat_sub (s₁ := left.negative) (s₂ := right.negative) rfl left.exponent.isLt
      left.fraction.isLt rfl right.exponent.isLt right.fraction.isLt
  obtain ⟨finite, infinite⟩ := ofModel_fields (value := left.toModel - right.toModel) bits he hr
  refine ⟨S, E, R, hr, X, finite, infinite, nonneg, outcome, ?_, zero⟩
  rw [toRat_sign, toRat_sign, magnitude_fields, magnitude_fields]
  exact value

private theorem abs_signed (S : Bool) {X : Rat} (nonneg : 0 ≤ X) :
    (if S then -X else X).abs = X := by
  cases S
  · exact Rat.abs_of_nonneg nonneg
  · rw [ite_eq_left rfl, Rat.abs_neg, Rat.abs_of_nonneg nonneg]

private theorem int_sign (value : Int) :
    (value : Rat) = if decide (value < 0) then -(value.natAbs : Rat) else value.natAbs := by
  by_cases negative : value < 0
  · rw [decide_eq_true negative]
    show (value : Rat) = -(value.natAbs : Rat)
    conv => lhs; rw [show value = -(value.natAbs : Int) by omega]
    rw [Rat.intCast_neg, Rat.intCast_natCast]
  · rw [decide_eq_false negative]
    show (value : Rat) = (value.natAbs : Rat)
    conv => lhs; rw [show value = (value.natAbs : Int) by omega]
    rw [Rat.intCast_natCast]

private theorem mul_sign (left right : FiniteFloat) :
    left.toRat * right.toRat = if (left.negative ^^ right.negative) then
      -(left.magnitude * right.magnitude) else left.magnitude * right.magnitude := by
  unfold toRat
  generalize left.negative = a
  generalize right.negative = b
  cases a <;> cases b <;> simp <;> grind

private theorem div_sign (left right : FiniteFloat) :
    left.toRat / right.toRat = if (left.negative ^^ right.negative) then
      -(left.magnitude / right.magnitude) else left.magnitude / right.magnitude := by
  unfold toRat
  generalize left.negative = a
  generalize right.negative = b
  cases a <;> cases b <;> simp <;> grind

private theorem abs_mul (left right : FiniteFloat) :
    (left.toRat * right.toRat).abs = left.magnitude * right.magnitude := by
  rw [mul_sign]
  exact abs_signed _ (Rat.mul_nonneg (magnitude_nonneg left) (magnitude_nonneg right))

private theorem abs_div (left right : FiniteFloat) :
    (left.toRat / right.toRat).abs = left.magnitude / right.magnitude := by
  rw [div_sign]
  refine abs_signed _ ?_
  rw [Rat.div_def]
  rcases Rat.le_iff_lt_or_eq.mp (magnitude_nonneg right) with positive | zero
  · exact Rat.mul_nonneg (magnitude_nonneg left) (Rat.le_of_lt (Rat.inv_pos.mpr positive))
  · rw [← zero, Rat.inv_zero, Rat.mul_zero]
    exact Rat.le_refl

private theorem abs_int (value : Int) : (value : Rat).abs = value.natAbs := by
  rw [int_sign]
  exact abs_signed _ Rat.natCast_nonneg

private theorem magnitude_ne_zero {value : FiniteFloat} :
    value.magnitude ≠ 0 ↔ value.toRat ≠ 0 := by
  rw [toRat_sign]
  cases value.negative
  · exact Iff.rfl
  · simp only [↓reduceIte]
    exact ⟨fun h z => h (by rw [← Rat.neg_neg value.magnitude, z, Rat.neg_zero]),
      fun h z => h (by rw [z, Rat.neg_zero])⟩

/-- A float whose fields round `X ≥ 0` to nearest, ties to even, is nearest `X` with the
float's sign. -/
private theorem nearest_fields {x X : Rat} {value : FiniteFloat} (nonneg : 0 ≤ X)
    (hx : x = if value.negative then -X else X)
    (near : Rounding.NearestFields X value.exponent.val value.fraction.val) : Nearest x value := by
  intro other
  obtain ⟨F, Ef, hF, emin, hO⟩ := magnitude_canonical other
  obtain ⟨le, tied⟩ := near F Ef hF emin
  obtain ⟨le0, tied0⟩ := near 0 0 (by decide) (by decide)
  rw [← magnitude_fields, ← hO] at le tied
  rw [← magnitude_fields, Rat.natCast_ofNat (a := 0), Rat.zero_mul] at le0 tied0
  have hV := magnitude_nonneg value
  have hOn := magnitude_nonneg other
  rw [toRat_sign value, toRat_sign other, hx]
  generalize value.magnitude = V at *
  generalize other.magnitude = O at *
  generalize value.negative = a
  generalize other.negative = b
  have p1 := Rat.mul_nonneg hOn nonneg
  have p2 := Rat.mul_nonneg hOn hOn
  cases a <;> cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
    refine ⟨by grind, fun eq ne => ?_⟩
  · exact tied (by grind) (fun h => ne (by grind))
  · have : O * O = 0 := by grind
    have O0 : O = 0 := by rcases Rat.mul_eq_zero.mp this with h | h <;> exact h
    subst O0
    exact tied0 (by grind) (fun h => ne (by grind))
  · have : O * O = 0 := by grind
    have O0 : O = 0 := by rcases Rat.mul_eq_zero.mp this with h | h <;> exact h
    subst O0
    exact tied0 (by grind) (fun h => ne (by grind))
  · exact tied (by grind) (fun h => ne (by grind))

set_option exponentiation.threshold 1024 in
private theorem natCast_lt_midpoint {n : Nat} (small : n ≤ 2 ^ 53) :
    (n : Rat) < 2 ^ 1024 - 2 ^ 970 := by
  have : (n : Rat) ≤ 2 ^ 53 := by exact_mod_cast small
  grind

/-- Integers below `2 ^ 1024 - 2 ^ 970` in magnitude, halfway between the largest finite
value and `2 ^ 1024`, convert to a finite float. -/
public theorem ofInt_isSome (value : Int) (small : (value : Rat).abs < 2 ^ 1024 - 2 ^ 970) :
    (ofInt value).isSome := by
  rw [abs_int] at small
  obtain ⟨E, R, hr, finite, -, outcome, -⟩ := ofInt_cases value
  rw [finite (outcome.1.mp small)]
  rfl

/-- An integer that converts to a float is below `2 ^ 1024 - 2 ^ 970` in magnitude: from
there, ties included, the conversion overflows. -/
public theorem ofInt_lt {value : Int} {converted : FiniteFloat}
    (h : ofInt value = some converted) : (value : Rat).abs < 2 ^ 1024 - 2 ^ 970 := by
  rw [abs_int]
  obtain ⟨E, R, hr, finite, infinite, outcome, -⟩ := ofInt_cases value
  by_cases he : E < 2047
  · exact outcome.1.mpr he
  · rw [infinite (by omega)] at h
    cases h

/-- An integer converts to a float with its sign, within a relative `2 ^ -53` of it. -/
public theorem ofInt_bounds {value : Int} {converted : FiniteFloat}
    (h : ofInt value = some converted) :
    (2 ^ 53 - 1) * (value : Rat).abs ≤ 2 ^ 53 * converted.magnitude ∧
    2 ^ 53 * converted.magnitude ≤ (2 ^ 53 + 1) * (value : Rat).abs ∧
    converted.negative = decide (value < 0) := by
  rw [abs_int]
  obtain ⟨E, R, hr, finite, infinite, -, ints⟩ := ofInt_cases value
  by_cases he : E < 2047
  · rw [finite he] at h
    cases h
    obtain ⟨low, high, -⟩ := ints he
    rw [magnitude_fields]
    exact ⟨low, high, rfl⟩
  · rw [infinite (by omega)] at h
    cases h

/-- Integers up to `2 ^ 53` in magnitude convert exactly. -/
public theorem ofInt_exact (value : Int) (small : value.natAbs ≤ 2 ^ 53) :
    ∃ converted, ofInt value = some converted ∧ converted.toRat = value := by
  obtain ⟨E, R, hr, finite, -, outcome, ints⟩ := ofInt_cases value
  have he := outcome.1.mp (natCast_lt_midpoint small)
  refine ⟨_, finite he, ?_⟩
  obtain ⟨-, -, exact⟩ := ints he
  have magnitude := (magnitude_fields ⟨decide (value < 0), ⟨E, he⟩, ⟨R, hr⟩⟩).trans (exact small)
  rw [toRat_sign, magnitude, int_sign value]

/-- Products below `2 ^ 1024 - 2 ^ 970` in magnitude, halfway between the largest finite
value and `2 ^ 1024`, are finite. -/
public theorem mul_isSome_of_lt (left right : FiniteFloat)
    (small : (left.toRat * right.toRat).abs < 2 ^ 1024 - 2 ^ 970) : (left.mul right).isSome := by
  rw [abs_mul] at small
  obtain ⟨E, R, hr, finite, -, outcome⟩ := mul_cases left right
  rw [finite (outcome.1.mp small)]
  rfl

/-- A finite product is below `2 ^ 1024 - 2 ^ 970` in magnitude: from there, ties included,
the product overflows. -/
public theorem mul_lt {left right product : FiniteFloat} (h : left.mul right = some product) :
    (left.toRat * right.toRat).abs < 2 ^ 1024 - 2 ^ 970 := by
  rw [abs_mul]
  obtain ⟨E, R, hr, finite, infinite, outcome⟩ := mul_cases left right
  by_cases he : E < 2047
  · exact outcome.1.mpr he
  · rw [infinite (by omega)] at h
    cases h

/-- A product from the smallest normal magnitude up is within a relative `2 ^ -53` of
the exact product, and its sign is the exclusive or of the operands' signs. -/
public theorem mul_bounds {left right product : FiniteFloat} (h : left.mul right = some product)
    (normal : 2 ^ (-1022 : Int) ≤ left.magnitude * right.magnitude) :
    (2 ^ 53 - 1) * (left.magnitude * right.magnitude) ≤ 2 ^ 53 * product.magnitude ∧
    2 ^ 53 * product.magnitude ≤ (2 ^ 53 + 1) * (left.magnitude * right.magnitude) ∧
    product.negative = (left.negative ^^ right.negative) := by
  obtain ⟨E, R, hr, finite, infinite, -, outcome⟩ := mul_cases left right
  by_cases he : E < 2047
  · rw [finite he] at h
    cases h
    obtain ⟨bounds, -, -⟩ := outcome he
    rw [magnitude_fields ⟨left.negative ^^ right.negative, ⟨E, he⟩, ⟨R, hr⟩⟩]
    exact ⟨(bounds normal).1, (bounds normal).2, rfl⟩
  · rw [infinite (by omega)] at h
    cases h

/-- A product that a float represents is that float's value. -/
public theorem mul_exact {left right product : FiniteFloat} (h : left.mul right = some product)
    (exact : FiniteFloat) (value : left.toRat * right.toRat = exact.toRat) :
    product.toRat = exact.toRat := by
  obtain ⟨E, R, hr, finite, infinite, -, outcome⟩ := mul_cases left right
  by_cases he : E < 2047
  · rw [finite he] at h
    cases h
    obtain ⟨-, represented, -⟩ := outcome he
    have l := magnitude_nonneg left
    have r := magnitude_nonneg right
    have e := magnitude_nonneg exact
    have lr := Rat.mul_nonneg l r
    have same : left.magnitude * right.magnitude = exact.magnitude := by
      unfold toRat at value
      generalize left.negative = a at value
      generalize right.negative = b at value
      generalize exact.negative = c at value
      cases a <;> cases b <;> cases c <;> simp at value <;> grind
    obtain ⟨F, Ef, hF, emin, hx⟩ := magnitude_canonical exact
    have magnitude := (magnitude_fields ⟨left.negative ^^ right.negative, ⟨E, he⟩, ⟨R, hr⟩⟩).trans
      (represented F Ef hF emin (same.trans hx))
    rw [← value]
    unfold toRat
    rw [magnitude]
    show (if (left.negative ^^ right.negative) = true then _ else _) = _
    generalize left.negative = a
    generalize right.negative = b
    cases a <;> cases b <;> simp <;> grind
  · rw [infinite (by omega)] at h
    cases h

/-- Integer conversion rounds to nearest, ties to even. -/
public theorem ofInt_nearest {value : Int} {converted : FiniteFloat}
    (h : ofInt value = some converted) : Nearest value converted := by
  obtain ⟨E, R, hr, finite, infinite, outcome, -⟩ := ofInt_cases value
  by_cases he : E < 2047
  · rw [finite he] at h
    cases h
    exact nearest_fields Rat.natCast_nonneg (int_sign value) (outcome.2 he).2.2
  · rw [infinite (by omega)] at h
    cases h

/-- A product rounds to nearest, ties to even. -/
public theorem mul_nearest {left right product : FiniteFloat} (h : left.mul right = some product) :
    Nearest (left.toRat * right.toRat) product := by
  obtain ⟨E, R, hr, finite, infinite, outcome⟩ := mul_cases left right
  by_cases he : E < 2047
  · rw [finite he] at h
    cases h
    exact nearest_fields (Rat.mul_nonneg (magnitude_nonneg left) (magnitude_nonneg right))
      (mul_sign left right) (outcome.2 he).2.2
  · rw [infinite (by omega)] at h
    cases h

/-- A quotient rounds to nearest, ties to even. -/
public theorem div_nearest {left right quotient : FiniteFloat} (h : left.div right = some quotient) :
    Nearest (left.toRat / right.toRat) quotient := by
  obtain ⟨S, E, R, hr, finite, infinite, zero, outcome⟩ := div_cases left right
  by_cases he : E < 2047
  · rw [finite he] at h
    cases h
    have nonzero : right.magnitude ≠ 0 := fun z => absurd (zero z) (by omega)
    obtain ⟨sign, quotient⟩ := outcome nonzero
    subst sign
    have positive : 0 < right.magnitude := Rat.lt_of_le_of_ne (magnitude_nonneg right) nonzero.symm
    have nonneg : 0 ≤ left.magnitude / right.magnitude := by
      rw [Rat.div_def]
      exact Rat.mul_nonneg (magnitude_nonneg left) (Rat.le_of_lt (Rat.inv_pos.mpr positive))
    exact nearest_fields nonneg (div_sign left right) (quotient.2 he).2.2
  · rw [infinite (by omega)] at h
    cases h

/-- Quotients below `2 ^ 1024 - 2 ^ 970` in magnitude, halfway between the largest finite
value and `2 ^ 1024`, by a nonzero divisor are finite. -/
public theorem div_isSome_of_lt (left right : FiniteFloat) (nonzero : right.toRat ≠ 0)
    (small : (left.toRat / right.toRat).abs < 2 ^ 1024 - 2 ^ 970) : (left.div right).isSome := by
  obtain ⟨S, E, R, hr, finite, -, -, outcome⟩ := div_cases left right
  rw [abs_div] at small
  obtain ⟨-, top, -⟩ := outcome (magnitude_ne_zero.mpr nonzero)
  rw [finite (top.mp small)]
  rfl

/-- A finite quotient has a nonzero divisor and is below `2 ^ 1024 - 2 ^ 970` in magnitude:
from there, ties included, the quotient overflows. -/
public theorem div_lt {left right quotient : FiniteFloat} (h : left.div right = some quotient) :
    right.toRat ≠ 0 ∧ (left.toRat / right.toRat).abs < 2 ^ 1024 - 2 ^ 970 := by
  obtain ⟨S, E, R, hr, finite, infinite, zero, outcome⟩ := div_cases left right
  by_cases he : E < 2047
  · have nonzero : right.magnitude ≠ 0 := fun z => absurd (zero z) (by omega)
    rw [abs_div]
    exact ⟨magnitude_ne_zero.mp nonzero, (outcome nonzero).2.1.mpr he⟩
  · rw [infinite (by omega)] at h
    cases h

/-- A sum rounds to nearest, ties to even. -/
public theorem add_nearest {left right sum : FiniteFloat} (h : left.add right = some sum) :
    Nearest (left.toRat + right.toRat) sum := by
  obtain ⟨S, E, R, hr, X, finite, infinite, nonneg, outcome, value, -⟩ := add_cases left right
  by_cases he : E < 2047
  · rw [finite he] at h
    cases h
    exact nearest_fields nonneg value (outcome.2 he).2.2
  · rw [infinite (by omega)] at h
    cases h

/-- Sums below `2 ^ 1024 - 2 ^ 970` in magnitude, halfway between the largest finite value
and `2 ^ 1024`, are finite. -/
public theorem add_isSome_of_lt (left right : FiniteFloat)
    (small : (left.toRat + right.toRat).abs < 2 ^ 1024 - 2 ^ 970) : (left.add right).isSome := by
  obtain ⟨S, E, R, hr, X, finite, -, nonneg, outcome, value, -⟩ := add_cases left right
  rw [value, abs_signed S nonneg] at small
  rw [finite (outcome.1.mp small)]
  rfl

/-- A finite sum is below `2 ^ 1024 - 2 ^ 970` in magnitude: from there, ties included, the
sum overflows. -/
public theorem add_lt {left right sum : FiniteFloat} (h : left.add right = some sum) :
    (left.toRat + right.toRat).abs < 2 ^ 1024 - 2 ^ 970 := by
  obtain ⟨S, E, R, hr, X, finite, infinite, nonneg, outcome, value, -⟩ := add_cases left right
  rw [value, abs_signed S nonneg]
  by_cases he : E < 2047
  · exact outcome.1.mpr he
  · rw [infinite (by omega)] at h
    cases h

/-- A difference rounds to nearest, ties to even. -/
public theorem sub_nearest {left right difference : FiniteFloat}
    (h : left.sub right = some difference) : Nearest (left.toRat - right.toRat) difference := by
  obtain ⟨S, E, R, hr, X, finite, infinite, nonneg, outcome, value, -⟩ := sub_cases left right
  by_cases he : E < 2047
  · rw [finite he] at h
    cases h
    exact nearest_fields nonneg value (outcome.2 he).2.2
  · rw [infinite (by omega)] at h
    cases h

/-- Differences below `2 ^ 1024 - 2 ^ 970` in magnitude, halfway between the largest finite
value and `2 ^ 1024`, are finite. -/
public theorem sub_isSome_of_lt (left right : FiniteFloat)
    (small : (left.toRat - right.toRat).abs < 2 ^ 1024 - 2 ^ 970) : (left.sub right).isSome := by
  obtain ⟨S, E, R, hr, X, finite, -, nonneg, outcome, value, -⟩ := sub_cases left right
  rw [value, abs_signed S nonneg] at small
  rw [finite (outcome.1.mp small)]
  rfl

/-- A finite difference is below `2 ^ 1024 - 2 ^ 970` in magnitude: from there, ties
included, the difference overflows. -/
public theorem sub_lt {left right difference : FiniteFloat} (h : left.sub right = some difference) :
    (left.toRat - right.toRat).abs < 2 ^ 1024 - 2 ^ 970 := by
  obtain ⟨S, E, R, hr, X, finite, infinite, nonneg, outcome, value, -⟩ := sub_cases left right
  rw [value, abs_signed S nonneg]
  by_cases he : E < 2047
  · exact outcome.1.mpr he
  · rw [infinite (by omega)] at h
    cases h

/-- A float minus itself is positive zero, whatever its sign. -/
public theorem sub_self (value : FiniteFloat) : value.sub value = some ⟨false, 0, 0⟩ := by
  obtain ⟨S, E, R, hr, X, finite, -, -, outcome, difference, zero⟩ := sub_cases value value
  have X0 : X = 0 := by
    rw [Rat.sub_self] at difference
    cases S
    · exact difference.symm
    · rw [ite_eq_left rfl] at difference
      rw [← Rat.neg_neg X, ← difference, Rat.neg_zero]
  have S0 : S = false := by
    rw [zero X0]
    cases value.negative <;> rfl
  have he : E < 2047 := outcome.1.mp (by
    rw [X0, ← Rat.natCast_ofNat (a := 0)]
    exact natCast_lt_midpoint (by decide))
  have fields : Rounding.fieldsValue E R = 0 := by
    rw [← X0]
    exact (outcome.2 he).2.1 0 0 (by decide) (by decide) (by
      rw [X0, Rat.natCast_ofNat (a := 0), Rat.zero_mul])
  obtain ⟨E0, R0⟩ := (toRat_eq_zero ⟨false, ⟨E, he⟩, ⟨R, hr⟩⟩).mp
    ((magnitude_fields ⟨false, ⟨E, he⟩, ⟨R, hr⟩⟩).trans fields)
  rw [finite he, S0]
  simp only at E0 R0
  subst E0 R0
  rfl

/-- `mantissa * 10 ^ exponent` rounds to nearest, ties to even, with the given sign. -/
public theorem ofScientific_nearest {negative : Bool} {mantissa : Nat} {exponent : Int}
    {value : FiniteFloat} (h : ofScientific negative mantissa exponent = some value) :
    Nearest (if negative then -((mantissa : Rat) * 10 ^ exponent) else (mantissa : Rat) * 10 ^ exponent)
      value := by
  obtain ⟨S, E, R, hr, finite, infinite, sign, outcome⟩ := scientific_cases negative mantissa exponent
  by_cases he : E < 2047
  · rw [finite he] at h
    cases h
    have sign := sign he
    subst sign
    exact nearest_fields (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.zpow_pos (by decide))))
      rfl (outcome.2 he).2.2
  · rw [infinite (by omega)] at h
    cases h

/-- Values below `2 ^ 1024 - 2 ^ 970`, halfway between the largest finite value and
`2 ^ 1024`, convert to a finite float. -/
public theorem ofScientific_isSome (negative : Bool) (mantissa : Nat) (exponent : Int)
    (small : (mantissa : Rat) * 10 ^ exponent < 2 ^ 1024 - 2 ^ 970) :
    (ofScientific negative mantissa exponent).isSome := by
  obtain ⟨S, E, R, hr, finite, -, -, outcome⟩ := scientific_cases negative mantissa exponent
  rw [finite (outcome.1.mp small)]
  rfl

/-- A value that converts to a finite float is below `2 ^ 1024 - 2 ^ 970`: from there, ties
included, the conversion overflows. -/
public theorem ofScientific_lt {negative : Bool} {mantissa : Nat} {exponent : Int}
    {value : FiniteFloat} (h : ofScientific negative mantissa exponent = some value) :
    (mantissa : Rat) * 10 ^ exponent < 2 ^ 1024 - 2 ^ 970 := by
  obtain ⟨S, E, R, hr, finite, infinite, -, outcome⟩ := scientific_cases negative mantissa exponent
  by_cases he : E < 2047
  · exact outcome.1.mpr he
  · rw [infinite (by omega)] at h
    cases h

private theorem toRat_grid (value : FiniteFloat) (nonneg : 0 ≤ value.toRat) :
    ∃ F : Nat, ∃ Ef : Int, F < 2 ^ 53 ∧ value.toRat = F * 2 ^ Ef := by
  unfold toRat at nonneg ⊢
  cases negative : value.negative
  · simpa only [Bool.false_eq_true, ↓reduceIte] using magnitude_grid value
  · simp only [negative, ↓reduceIte] at nonneg ⊢
    have := magnitude_nonneg value
    refine ⟨0, 0, by decide, ?_⟩
    rw [Rat.natCast_ofNat (a := 0), Rat.zero_mul]
    have zero : value.magnitude = 0 := Rat.le_antisymm (by
      have := Rat.neg_le_neg nonneg
      rwa [Rat.neg_neg, Rat.neg_zero] at this) this
    rw [zero, Rat.neg_zero]

/-- The cases of `sqrt`: zeros are their own roots, values below zero have none, and
positive values have a positive normal root, nearest their square root. -/
private theorem sqrt_cases (value : FiniteFloat) :
    (value.toRat = 0 ∧ value.sqrt = some value) ∨
    (value.toRat < 0 ∧ value.sqrt = none) ∨
    (0 < value.toRat ∧ value.negative = false ∧ ∃ root : FiniteFloat, value.sqrt = some root ∧
      root.negative = false ∧ 0 < root.toRat ∧
      (∀ (f : Rat) (F : Nat) (Ef : Int), F < 2 ^ 53 → f = F * 2 ^ Ef →
        (f < root.toRat → (f + root.toRat) * (f + root.toRat) ≤ 4 * value.toRat) ∧
        (root.toRat < f → 4 * value.toRat ≤ (f + root.toRat) * (f + root.toRat))) ∧
      (2 ^ 53 - 1) * (2 ^ 53 - 1) * value.toRat ≤ 2 ^ 106 * (root.toRat * root.toRat) ∧
      2 ^ 106 * (root.toRat * root.toRat) ≤ (2 ^ 53 + 1) * (2 ^ 53 + 1) * value.toRat) := by
  have nonneg := magnitude_nonneg value
  have zero := toRat_eq_zero value
  obtain ⟨negative, ⟨E, he⟩, ⟨R, hr⟩⟩ := value
  simp only at zero
  by_cases isZero : E = 0 ∧ R = 0
  · obtain ⟨rfl, rfl⟩ := isZero
    refine Or.inl ⟨zero.mpr ⟨rfl, rfl⟩, ?_⟩
    show ofModel (Float.Model.ofBits
      (UInt64.ofNat ((if negative then 2 ^ 63 else 0) + 0 * 2 ^ 52 + 0))).sqrt = _
    have bits := Rounding.toNat_sqrt_zero (n := (if negative then 2 ^ 63 else 0) + 0 * 2 ^ 52 + 0)
      (negative := negative) rfl
    rw [ofModel_bits bits (by cases negative <;> decide)]
    cases negative <;> rfl
  · have nonzero : 0 < E ∨ 0 < R := by omega
    have positive : 0 < magnitude ⟨negative, ⟨E, he⟩, ⟨R, hr⟩⟩ :=
      Rat.lt_of_le_of_ne nonneg (fun h => isZero (zero.mp (by
        unfold toRat
        cases negative
        · exact h.symm
        · simp only [↓reduceIte]
          rw [← h, Rat.neg_zero])))
    cases negative
    · right; right
      have valueToRat : toRat ⟨false, ⟨E, he⟩, ⟨R, hr⟩⟩ =
          magnitude ⟨false, ⟨E, he⟩, ⟨R, hr⟩⟩ := rfl
      obtain ⟨E', R', bits, e'pos, e'lt, r'lt, laws⟩ := Rounding.toNat_sqrt_positive
        (n := (if false then 2 ^ 63 else 0) + E * 2 ^ 52 + R) rfl rfl he hr nonzero
      refine ⟨valueToRat ▸ positive, rfl, ⟨false, ⟨E', e'lt⟩, ⟨R', r'lt⟩⟩, ?_, rfl, ?_⟩
      · show ofModel (Float.Model.ofBits
          (UInt64.ofNat ((if false then 2 ^ 63 else 0) + E * 2 ^ 52 + R))).sqrt = _
        rw [ofModel_bits bits (by omega)]
        simp only [Option.some.injEq, FiniteFloat.mk.injEq]
        refine ⟨by simp; omega, Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩
      · have rootValue : toRat ⟨false, ⟨E', e'lt⟩, ⟨R', r'lt⟩⟩ =
            ((2 ^ 52 + R' : Nat) : Rat) * 2 ^ ((E' : Int) - 1075) := by
          simp only [toRat, Bool.false_eq_true, ↓reduceIte, magnitude]
          rw [ite_eq_right (by omega)]
          rfl
        have rootPositive : 0 < toRat ⟨false, ⟨E', e'lt⟩, ⟨R', r'lt⟩⟩ := by
          rw [rootValue]
          exact Rat.mul_pos (Rat.natCast_pos.mpr (by omega)) (Rat.zpow_pos (by decide))
        refine ⟨rootPositive, laws _ _ ?_ ?_ rootValue⟩
        · intro e0
          subst e0
          rw [valueToRat]
          simp only [magnitude, ↓reduceIte]
          rw [ite_eq_right (show ¬R = 0 by omega)]
        · intro e0
          rw [valueToRat]
          simp only [magnitude]
          rw [ite_eq_right (show ¬E = 0 by omega)]
          rfl
    · right; left
      refine ⟨?_, ?_⟩
      · show -magnitude _ < 0
        have := Rat.neg_lt_neg positive
        rwa [Rat.neg_zero] at this
      · show ofModel (Float.Model.ofBits
          (UInt64.ofNat ((if true then 2 ^ 63 else 0) + E * 2 ^ 52 + R))).sqrt = _
        have nan := Rounding.toNat_sqrt_negative
          (n := (if true then 2 ^ 63 else 0) + E * 2 ^ 52 + R) rfl rfl he hr nonzero
        unfold ofModel
        rw [dite_eq_right (by rw [nan]; decide)]

/-- Both zeros are their own roots. -/
public theorem sqrt_zero (negative : Bool) : sqrt ⟨negative, 0, 0⟩ = some ⟨negative, 0, 0⟩ := by
  rcases sqrt_cases ⟨negative, 0, 0⟩ with ⟨-, h⟩ | ⟨lt, -⟩ | ⟨lt, -⟩
  · exact h
  · rw [toRat_zero] at lt
    exact absurd lt Rat.lt_irrefl
  · rw [toRat_zero] at lt
    exact absurd lt Rat.lt_irrefl

/-- Exactly the values below zero have no root. -/
public theorem sqrt_eq_none (value : FiniteFloat) : value.sqrt = none ↔ value.toRat < 0 := by
  rcases sqrt_cases value with ⟨zero, h⟩ | ⟨lt, h⟩ | ⟨lt, -, root, h, -⟩
  · rw [h, zero]
    exact ⟨fun h => (nomatch h), fun h => absurd h Rat.lt_irrefl⟩
  · exact ⟨fun _ => lt, fun _ => h⟩
  · rw [h]
    exact ⟨fun h => (nomatch h),
      fun h => absurd (Std.lt_of_lt_of_le h (Rat.le_of_lt lt)) Rat.lt_irrefl⟩

/-- A root has the sign of its operand, and is zero only for a zero. -/
public theorem sqrt_sign {value root : FiniteFloat} (h : value.sqrt = some root) :
    root.negative = value.negative ∧ (root.toRat = 0 ↔ value.toRat = 0) := by
  rcases sqrt_cases value with ⟨-, eq⟩ | ⟨-, eq⟩ | ⟨lt, sign, root', eq, rootSign, rootPositive, -⟩
  · rw [eq] at h
    cases h
    exact ⟨rfl, Iff.rfl⟩
  · rw [eq] at h
    cases h
  · rw [eq] at h
    cases h
    exact ⟨rootSign.trans sign.symm, ⟨fun z => absurd (z ▸ rootPositive) Rat.lt_irrefl,
      fun z => absurd (z ▸ lt) Rat.lt_irrefl⟩⟩

/-- The root is the binary64 value nearest the square root of `value`, stated
without the square root: the midpoint of the root and any other nonnegative
value is at most the square root when that value is below the root, and at
least the square root when it is above. -/
public theorem sqrt_nearest {value root : FiniteFloat} (h : value.sqrt = some root)
    (other : FiniteFloat) (nonneg : 0 ≤ other.toRat) :
    (other.toRat < root.toRat →
      (other.toRat + root.toRat) * (other.toRat + root.toRat) ≤ 4 * value.toRat) ∧
    (root.toRat < other.toRat →
      4 * value.toRat ≤ (other.toRat + root.toRat) * (other.toRat + root.toRat)) := by
  rcases sqrt_cases value with ⟨zero, eq⟩ | ⟨-, eq⟩ | ⟨-, -, root', eq, -, -, nearest, -⟩
  · rw [eq] at h
    cases h
    rw [zero]
    refine ⟨fun lt => absurd (Std.lt_of_le_of_lt nonneg lt) Rat.lt_irrefl, fun _ => ?_⟩
    rw [Rat.mul_zero, Rat.add_zero]
    exact Rat.mul_nonneg nonneg nonneg
  · rw [eq] at h
    cases h
  · rw [eq] at h
    cases h
    obtain ⟨F, Ef, hF, hf⟩ := toRat_grid other nonneg
    exact nearest _ F Ef hF hf

/-- The root is within a relative `2 ^ -53` of the square root of `value`. -/
public theorem sqrt_bounds {value root : FiniteFloat} (h : value.sqrt = some root) :
    (2 ^ 53 - 1) * (2 ^ 53 - 1) * value.toRat ≤ 2 ^ 106 * (root.toRat * root.toRat) ∧
    2 ^ 106 * (root.toRat * root.toRat) ≤ (2 ^ 53 + 1) * (2 ^ 53 + 1) * value.toRat := by
  rcases sqrt_cases value with ⟨zero, eq⟩ | ⟨-, eq⟩ | ⟨-, -, root', eq, -, -, -, bounds⟩
  · rw [eq] at h
    cases h
    rw [zero]
    simp only [Rat.mul_zero]
    exact ⟨Rat.le_refl, Rat.le_refl⟩
  · rw [eq] at h
    cases h
  · rw [eq] at h
    cases h
    exact bounds

/-- The root of the square of a binary64 value is that value. -/
public theorem sqrt_exact {value root : FiniteFloat} (h : value.sqrt = some root)
    (other : FiniteFloat) (nonneg : 0 ≤ other.toRat)
    (square : value.toRat = other.toRat * other.toRat) : root.toRat = other.toRat := by
  have rootNonneg : 0 ≤ root.toRat := by
    rcases sqrt_cases value with ⟨zero, eq⟩ | ⟨-, eq⟩ | ⟨-, -, root', eq, -, positive, -⟩
    · rw [eq] at h
      cases h
      rw [zero]
      exact Rat.le_refl
    · rw [eq] at h
      cases h
    · rw [eq] at h
      cases h
      exact Rat.le_of_lt positive
  have below (a b : Rat) (nonneg : 0 ≤ a) (lt : a < b) : a * a < b * b :=
    Std.lt_of_le_of_lt (Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt lt) nonneg)
      (Rat.mul_lt_mul_of_pos_right lt (Std.lt_of_le_of_lt nonneg lt))
  obtain ⟨low, high⟩ := sqrt_nearest h other nonneg
  rw [square] at low high
  by_cases lt : other.toRat < root.toRat
  · have := below (other.toRat + other.toRat) (other.toRat + root.toRat)
      (Rat.add_nonneg nonneg nonneg) (Rat.add_lt_add_left.mpr lt)
    have := low lt
    grind
  by_cases gt : root.toRat < other.toRat
  · have := below (other.toRat + root.toRat) (other.toRat + other.toRat)
      (Rat.add_nonneg nonneg rootNonneg) (Rat.add_lt_add_left.mpr gt)
    have := high gt
    grind
  exact Rat.le_antisymm (Rat.not_lt.mp lt) (Rat.not_lt.mp gt)

end FiniteFloat
end Lynx.Term

end
