module

import all Lynx.Term.FiniteFloat.Rounding

/-! Facts about rounding in integer conversion, multiplication, addition, subtraction,
division and decimal conversion in Lean's `Float.Model`. -/

namespace Lynx.Term.Rounding

open Float.Model Float.Model.UnpackedFloat

/-- The rounded mantissa is within one half of the value its extended mantissa describes. -/
theorem describes_rounded {y : Rat} {em : ExtendedMantissa} (d : Describes y em) :
    em.mantissa ≤ em.roundedMantissa ∧ em.roundedMantissa ≤ em.mantissa + 1 ∧
      2 * (em.roundedMantissa : Rat) ≤ 2 * y + 1 ∧ 2 * y ≤ 2 * (em.roundedMantissa : Rat) + 1 := by
  obtain ⟨m, r, s⟩ := em
  obtain ⟨low, high, round, sticky⟩ := d
  simp only at low high round sticky
  cases r <;> cases s <;>
    simp only [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
      Accuracy.roundToNearestEven, Bool.false_eq_true, false_iff, true_iff, ite_true, ite_false,
      Nat.le_refl, Nat.le_succ, true_and, Rat.natCast_add] at round sticky ⊢
  · grind
  · grind
  · rcases Nat.mod_two_eq_zero_or_one m with h | h <;> rw [h] <;> simp <;> grind
  · grind

/-- A rounded mantissa one half away from the value it rounds is even. -/
theorem describes_tie {y : Rat} {em : ExtendedMantissa} (d : Describes y em)
    (tie : 2 * y = 2 * (em.roundedMantissa : Rat) + 1 ∨ 2 * y + 1 = 2 * (em.roundedMantissa : Rat)) :
    em.roundedMantissa % 2 = 0 := by
  obtain ⟨m, r, s⟩ := em
  obtain ⟨low, high, round, sticky⟩ := d
  simp only at low high round sticky
  cases r <;> cases s <;>
    simp only [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
      Accuracy.roundToNearestEven, Bool.false_eq_true, false_iff, true_iff, ite_true, ite_false,
      Rat.natCast_add] at round sticky tie ⊢
  · exfalso
    grind
  · exfalso
    grind
  · omega
  · exfalso
    grind

/-- The second stage of rounding a mantissa `r` of at most `2 ^ 53` at exponent `T`, with its
leading bit set unless `T` is the minimum, gives zero or `r * 2 ^ T` in canonical form. -/
theorem finish_cases (sign : Sign) (em : ExtendedMantissa) {T : Int} (tmin : -1074 ≤ T)
    (high : em.roundedMantissa ≤ 2 ^ 53) (lead : 2 ^ 52 ≤ em.roundedMantissa ∨ T = -1074) :
    (em.roundedMantissa = 0 ∧ finish .binary64 sign em T = .zero sign) ∨
      ∃ F E h, finish .binary64 sign em T = .finite sign F E h ∧
        (F : Rat) * 2 ^ E = em.roundedMantissa * 2 ^ T ∧ E ≤ T + 1 ∧
        ((2 ^ 52 ≤ F ∧ F < 2 ^ 53 ∧ -1074 ≤ E) ∨ (0 < F ∧ F < 2 ^ 52 ∧ E = -1074)) ∧
        (F = em.roundedMantissa ∨ F = 2 ^ 52) := by
  have exponent := shift_exponent em.roundedMantissa T .exact
  have mantissa : (shiftToTargetExponent .binary64 em.roundedMantissa T .exact).1.mantissa =
      em.roundedMantissa /
        2 ^ ((shiftToTargetExponent .binary64 em.roundedMantissa T .exact).2 - T).toNat := by
    simp only [shiftToTargetExponent, shiftToExponent]
    rw [shift_mantissa, mantissa_ofMantissaAndAccuracy]
    congr 2
    omega
  simp only [finish]
  generalize shiftToTargetExponent .binary64 em.roundedMantissa T .exact = p at exponent mantissa
  obtain ⟨fem, fe⟩ := p
  simp only at exponent mantissa ⊢
  generalize em.roundedMantissa = r at high lead exponent mantissa ⊢
  by_cases carry : r = 2 ^ 53
  · subst carry
    rw [Nat.log2_two_pow] at exponent
    have fe1 : fe = T + 1 := by omega
    rw [show (fe - T).toNat = 1 by omega] at mantissa
    have m : fem.mantissa = 2 ^ 52 := by rw [mantissa]
    rw [dite_eq_right (by omega)]
    right
    refine ⟨_, _, by omega, rfl, ?_, by omega, Or.inl ⟨by omega, by omega, by omega⟩, Or.inr m⟩
    rw [m, fe1, natCast_two_pow, natCast_two_pow, ← two_zpow_add, ← two_zpow_add]
    congr 1
    omega
  · have log : r.log2 ≤ 52 := by
      rcases Nat.eq_zero_or_pos r with z | z
      · simp [z]
      · exact Nat.lt_succ_iff.mp ((Nat.log2_lt (by omega)).mpr (by omega))
    have fe0 : fe = T := by omega
    rw [show (fe - T).toNat = 0 by omega, Nat.pow_zero, Nat.div_one] at mantissa
    by_cases zero : r = 0
    · left
      subst zero
      exact ⟨rfl, by rw [dite_eq_left mantissa]⟩
    · right
      rw [dite_eq_right (by omega)]
      refine ⟨_, _, by omega, rfl, by rw [mantissa, fe0], by omega, ?_⟩
      refine ⟨?_, Or.inl mantissa⟩
      by_cases big : 2 ^ 52 ≤ r
      · exact Or.inl ⟨by omega, by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega, by omega⟩

/-- Rounding an input gives zero or a canonical `r * 2 ^ T`, where `T` is the exponent the
format gives `x`, and `r * 2 ^ T` is within `2 ^ T / 2` of `x`. -/
theorem round_cases (sign : Sign) {x : Rat} {n : Nat} {t : Int} {a : Accuracy}
    (input : Input .binary64 x n t a) :
    ∃ r : Nat, ∃ T : Int, Good .binary64 x T ∧
      2 * ((r : Rat) * 2 ^ T) ≤ 2 * x + 2 ^ T ∧ 2 * x ≤ 2 * ((r : Rat) * 2 ^ T) + 2 ^ T ∧
      ((2 * x = 2 * ((r : Rat) * 2 ^ T) + 2 ^ T ∨ 2 * x + 2 ^ T = 2 * ((r : Rat) * 2 ^ T)) →
        r % 2 = 0) ∧
      ((r = 0 ∧ roundWithAccuracy .binary64 sign n t a = .zero sign) ∨
        ∃ F E h, roundWithAccuracy .binary64 sign n t a = .finite sign F E h ∧
          (F : Rat) * 2 ^ E = r * 2 ^ T ∧ E ≤ T + 1 ∧
          ((2 ^ 52 ≤ F ∧ F < 2 ^ 53 ∧ -1074 ≤ E) ∨ (0 < F ∧ F < 2 ^ 52 ∧ E = -1074)) ∧
          (F = r ∨ F = 2 ^ 52)) := by
  obtain ⟨d, eq, good⟩ := shape input
  rw [roundWithAccuracy_finish, eq]
  generalize (shiftToTargetExponent .binary64 n t a).1 = em at d
  generalize Format.binary64.targetExponent (totalExponent n t) = T at d good ⊢
  refine ⟨em.roundedMantissa, T, good, ?_⟩
  have tie := describes_tie d
  obtain ⟨low, rhigh, below, above⟩ := describes_rounded d
  obtain ⟨mlow, mhigh, -, -⟩ := d
  obtain ⟨tmin, xhigh, lead⟩ := good
  rw [minExponent_binary64] at tmin lead
  rw [show Format.binary64.mantissaBits = 53 from rfl] at xhigh lead
  have p := two_zpow_pos T
  have hx : x = x / 2 ^ T * 2 ^ T := (Rat.div_mul_cancel (Rat.ne_of_gt p)).symm
  rw [hx, two_zpow_add] at xhigh
  rw [show T + ((53 : Nat) : Int) - 1 = T + 52 by omega, two_zpow_add] at lead
  rw [hx] at lead ⊢
  generalize x / 2 ^ T = y at mlow mhigh below above xhigh lead tie
  have y53 : y < 2 ^ ((53 : Nat) : Int) := Rat.lt_of_mul_lt_mul_right
    (by rw [Rat.mul_comm (2 ^ ((53 : Nat) : Int))]; exact xhigh) (Rat.le_of_lt p)
  rw [← natCast_two_pow] at y53
  have m53 : em.mantissa < 2 ^ 53 := Rat.natCast_lt_natCast.mp (Std.lt_of_le_of_lt mlow y53)
  have lead : 2 ^ 52 ≤ em.roundedMantissa ∨ T = -1074 := by
    rcases lead with lead | lead
    · exact Or.inr lead
    · have y52 : ((2 ^ 52 : Nat) : Rat) ≤ y := by
        rw [natCast_two_pow]
        exact Rat.le_of_mul_le_mul_left (by rw [Rat.mul_comm _ y]; exact lead) p
      have : 2 ^ 52 < em.mantissa + 1 := by
        have := Std.lt_of_le_of_lt y52 mhigh
        rw [← Rat.natCast_ofNat (a := 1), ← Rat.natCast_add] at this
        exact Rat.natCast_lt_natCast.mp this
      exact Or.inl (by omega)
  have scale (a b : Rat) (h : a ≤ b) : a * 2 ^ T ≤ b * 2 ^ T :=
    Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt p)
  have cancel (a b : Rat) (h : a * 2 ^ T = b * 2 ^ T) : a = b := by
    have := congrArg (· / 2 ^ T) h
    simp only [Rat.mul_div_cancel (Rat.ne_of_gt p)] at this
    exact this
  refine ⟨by have := scale _ _ below; grind, by have := scale _ _ above; grind, fun h => tie ?_,
    finish_cases sign em tmin (by omega) lead⟩
  rcases h with h | h
  · exact Or.inl (cancel _ _ (by grind))
  · exact Or.inr (cancel _ _ (by grind))

/-- The magnitude a binary64 exponent field `E` and fraction `R` encode. -/
@[expose] public def fieldsValue (E R : Nat) : Rat :=
  ((if E = 0 then R else 2 ^ 52 + R : Nat) : Rat) *
    2 ^ (if E = 0 then (-1074 : Int) else (E : Int) - 1075)

theorem fieldsValue_zero : fieldsValue 0 0 = 0 := by
  rw [fieldsValue, ite_eq_left rfl, Rat.natCast_ofNat (a := 0), Rat.zero_mul]

/-- The fields `E` and `R` encode the value nearest `x ≥ 0` among the nonnegative binary64
values `F * 2 ^ Ef`, with an even fraction when another is equally near. -/
@[expose] public def NearestFields (x : Rat) (E R : Nat) : Prop :=
  ∀ (F : Nat) (Ef : Int), F < 2 ^ 53 → -1074 ≤ Ef →
    (fieldsValue E R - x) * (fieldsValue E R - x) ≤ (F * 2 ^ Ef - x) * (F * 2 ^ Ef - x) ∧
    ((fieldsValue E R - x) * (fieldsValue E R - x) = (F * 2 ^ Ef - x) * (F * 2 ^ Ef - x) →
      (F : Rat) * 2 ^ Ef ≠ fieldsValue E R → R % 2 = 0)

/-- What rounding `x ≥ 0` to the fields `E` and `R` guarantees: the result is finite exactly
below `2 ^ 1024 - 2 ^ 970`, halfway between the largest finite value and `2 ^ 1024`, and a
finite result is within a relative `2 ^ -53` of `x` from the smallest normal magnitude up, is
`x` when a float represents `x`, and is nearest `x`, ties to even. -/
@[expose] public def Outcome (x : Rat) (E R : Nat) : Prop :=
  (x < 2 ^ 1024 - 2 ^ 970 ↔ E < 2047) ∧
    (E < 2047 → (2 ^ (-1022 : Int) ≤ x →
        (2 ^ 53 - 1) * x ≤ 2 ^ 53 * fieldsValue E R ∧ 2 ^ 53 * fieldsValue E R ≤ (2 ^ 53 + 1) * x) ∧
      (∀ (F : Nat) (Ef : Int), F < 2 ^ 53 → -1074 ≤ Ef → x = F * 2 ^ Ef → fieldsValue E R = x) ∧
      NearestFields x E R)

theorem sign_bit (S : Bool) :
    (if S then Sign.negative else .positive).toBitVec.toNat * 2 ^ 63 = if S then 2 ^ 63 else 0 := by
  cases S <;> rfl

theorem pack_zero (S : Bool) :
    (UnpackedFloat.pack .binary64 (.zero (if S then .negative else .positive))).toNat =
      (if S then 2 ^ 63 else 0) + 0 * 2 ^ 52 + 0 := by
  simp only [UnpackedFloat.pack, packedZero, toNat_packComponents, sign_bit]
  rfl

theorem pack_infinity (S : Bool) :
    (UnpackedFloat.pack .binary64 (.infinity (if S then .negative else .positive))).toNat =
      (if S then 2 ^ 63 else 0) + 2047 * 2 ^ 52 + 0 := by
  simp only [UnpackedFloat.pack, packedInfinity, toNat_packComponents, sign_bit]
  rfl

/-- The midpoint between the largest finite value and `2 ^ 1024`, in integer powers. -/
theorem midpoint_zpow : (2 : Rat) ^ (1024 : Int) - 2 ^ (970 : Int) = 2 ^ 1024 - 2 ^ 970 := by
  rw [show (1024 : Int) = ((1024 : Nat) : Int) from rfl,
    show (970 : Int) = ((970 : Nat) : Int) from rfl, Rat.zpow_natCast, Rat.zpow_natCast]

theorem midpoint_pos : (0 : Rat) < 2 ^ 1024 - 2 ^ 970 := by
  rw [← midpoint_zpow]
  have := two_zpow_lt (show (970 : Int) < 1024 by omega)
  grind

/-- A canonical `F * 2 ^ E` packs to fields encoding it, or to infinity above exponent 971. -/
theorem pack_canonical (S : Bool) {F : Nat} {E : Int} (h : 0 < F)
    (canon : (2 ^ 52 ≤ F ∧ F < 2 ^ 53 ∧ -1074 ≤ E) ∨ (0 < F ∧ F < 2 ^ 52 ∧ E = -1074)) :
    ∃ Ef R : Nat, (UnpackedFloat.pack .binary64
        (.finite (if S then .negative else .positive) F E h)).toNat =
        (if S then 2 ^ 63 else 0) + Ef * 2 ^ 52 + R ∧ Ef < 2048 ∧ R < 2 ^ 52 ∧
      (E ≤ 971 → Ef < 2047 ∧ fieldsValue Ef R = F * 2 ^ E ∧ R % 2 = F % 2) ∧
      (971 < E → Ef = 2047) := by
  have bias : Format.binary64.exponentBias = 1023 := by decide
  simp only [UnpackedFloat.pack, bias]
  by_cases top : 971 < E
  · rw [ite_eq_left (by omega)]
    simp only [packedInfinity, toNat_packComponents, sign_bit]
    exact ⟨2047, 0, rfl, by decide, by decide, fun h => absurd h (by omega), fun _ => rfl⟩
  · rw [ite_eq_right (by omega)]
    rcases canon with ⟨low, high, emin⟩ | ⟨pos, high, emin⟩
    · have log : F.log2 = 52 := by
        have a := (Nat.le_log2 (k := 52) (by omega)).mpr low
        have b := (Nat.log2_lt (k := 53) (by omega)).mpr high
        omega
      rw [ite_eq_left (by simp only [log, Format.mantissaBits])]
      simp only [toNat_packComponents, sign_bit, BitVec.toNat_ofNat]
      refine ⟨(E + 1075).toNat, F - 2 ^ 52, by omega, by omega, by omega,
        fun _ => ⟨by omega, ?_, by omega⟩, fun h => absurd h top⟩
      rw [fieldsValue, ite_eq_right (by omega), ite_eq_right (by omega), show 2 ^ 52 + (F - 2 ^ 52) = F by omega]
      congr 2
      omega
    · have log : F.log2 < 52 := (Nat.log2_lt (by omega)).mpr high
      rw [ite_eq_right (by simp only [Format.mantissaBits]; omega)]
      simp only [toNat_packComponents, sign_bit, BitVec.toNat_ofNat]
      refine ⟨0, F, by omega, by omega, by omega, fun _ => ⟨by omega, ?_, rfl⟩,
        fun h => absurd h top⟩
      rw [fieldsValue, ite_eq_left rfl, ite_eq_left rfl, emin]

/-- From the smallest normal magnitude up, `x` reaches the leading bit of its exponent. -/
theorem good_lead {x : Rat} {T : Int} (good : Good .binary64 x T)
    (normal : 2 ^ (-1022 : Int) ≤ x) : 2 ^ (T + 52) ≤ x := by
  obtain ⟨-, -, lead⟩ := good
  rw [minExponent_binary64, show Format.binary64.mantissaBits = 53 from rfl] at lead
  rcases lead with lead | lead
  · rw [lead]
    exact normal
  · rwa [show T + ((53 : Nat) : Int) - 1 = T + 52 by omega] at lead

/-- Below `2 ^ 1024 - 2 ^ 970`, a canonical `F * 2 ^ E` that rounding picks for `x`, at most
one exponent above the format's `T`, has exponent at most 971: at 972, `x` would be at least
the midpoint. -/
theorem round_top {x : Rat} {r F : Nat} {T E : Int} (good : Good .binary64 x T)
    (below : 2 * ((r : Rat) * 2 ^ T) ≤ 2 * x + 2 ^ T) (value : (F : Rat) * 2 ^ E = r * 2 ^ T)
    (top : E ≤ T + 1)
    (canon : (2 ^ 52 ≤ F ∧ F < 2 ^ 53 ∧ -1074 ≤ E) ∨ (0 < F ∧ F < 2 ^ 52 ∧ E = -1074))
    (small : x < 2 ^ (1024 : Int) - 2 ^ (970 : Int)) : E ≤ 971 := by
  obtain ⟨-, -, lead⟩ := good
  rw [minExponent_binary64, show Format.binary64.mantissaBits = 53 from rfl] at lead
  have p := two_zpow_pos 970
  have least : T ≤ 971 := by
    rcases lead with lead | lead
    · omega
    · apply Int.not_lt.mp
      intro big
      have := two_zpow_le (show (1024 : Int) ≤ T + ((53 : Nat) : Int) - 1 by omega)
      grind
  apply Int.not_lt.mp
  intro big
  rcases canon with ⟨normal, -, -⟩ | ⟨-, -, sub⟩
  · obtain rfl : E = 972 := by omega
    obtain rfl : T = 971 := by omega
    rw [← value] at below
    have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr normal)
      (Rat.le_of_lt (two_zpow_pos 972))
    rw [natCast_two_pow, ← two_zpow_add, show ((52 : Nat) : Int) + 972 = 1024 from rfl] at this
    have := two_zpow_split (a := 971) (b := 970) 1 rfl
    grind
  · omega

/-- A value within `2 ^ T / 2` of `x`, from `2 ^ (T + 52)` up, is within a relative
`2 ^ -53` of it. -/
theorem near_bounds {x v : Rat} {T : Int} (lead : 2 ^ (T + 52) ≤ x)
    (below : 2 * v ≤ 2 * x + 2 ^ T) (above : 2 * x ≤ 2 * v + 2 ^ T) :
    (2 ^ 53 - 1) * x ≤ 2 ^ 53 * v ∧ 2 ^ 53 * v ≤ (2 ^ 53 + 1) * x := by
  rw [two_zpow_add, show (52 : Int) = ((52 : Nat) : Int) from rfl, Rat.zpow_natCast] at lead
  generalize (2 : Rat) ^ T = p at lead below above
  constructor <;> grind

/-- A multiple of `2 ^ T` within `2 ^ T / 2` of a value a float represents is that value. -/
theorem near_exact {x : Rat} {r : Nat} {T : Int} (good : Good .binary64 x T)
    (below : 2 * ((r : Rat) * 2 ^ T) ≤ 2 * x + 2 ^ T)
    (above : 2 * x ≤ 2 * ((r : Rat) * 2 ^ T) + 2 ^ T)
    {F : Nat} {Ef : Int} (hF : F < 2 ^ 53) (emin : -1074 ≤ Ef) (hx : x = F * 2 ^ Ef) :
    (r : Rat) * 2 ^ T = x := by
  have multiple : ∃ k : Nat, x = k * 2 ^ T := by
    obtain ⟨tmin, -, lead⟩ := good
    rw [minExponent_binary64, show Format.binary64.mantissaBits = 53 from rfl] at lead
    rcases lead with lead | lead
    · refine ⟨F * 2 ^ (Ef - T).toNat, ?_⟩
      rw [hx, Rat.natCast_mul, natCast_two_pow, Rat.mul_assoc, ← two_zpow_add]
      congr 2
      omega
    · rw [show T + ((53 : Nat) : Int) - 1 = T + 52 by omega, hx] at lead
      rw [hx]
      exact grid hF lead
  obtain ⟨k, hk⟩ := multiple
  rw [hk] at below above ⊢
  have p := two_zpow_pos T
  have cancel (a b : Rat) (h : a * 2 ^ T ≤ b * 2 ^ T) : a ≤ b :=
    Rat.le_of_mul_le_mul_left (by rw [Rat.mul_comm _ a, Rat.mul_comm _ b]; exact h) p
  have le : 2 * (r : Rat) ≤ 2 * k + 1 := cancel _ _ (by grind)
  have ge : 2 * (k : Rat) ≤ 2 * r + 1 := cancel _ _ (by grind)
  have le : 2 * r ≤ 2 * k + 1 := by exact_mod_cast le
  have ge : 2 * k ≤ 2 * r + 1 := by exact_mod_cast ge
  rw [show r = k by omega]

/-- A value `a` within `p / 2` of `x` is at least as near `x` as a value `b` at least `p`
away from it, and as near only when `x` is halfway between `a` and a neighbour. -/
theorem far_square {a b x p : Rat} (hp : 0 < p) (below : 2 * a ≤ 2 * x + p)
    (above : 2 * x ≤ 2 * a + p) (far : a + p ≤ b ∨ b + p ≤ a) :
    (a - x) * (a - x) ≤ (b - x) * (b - x) ∧
      ((a - x) * (a - x) = (b - x) * (b - x) → 2 * x = 2 * a + p ∨ 2 * x + p = 2 * a) := by
  have diff : (b - x) * (b - x) - (a - x) * (a - x) = (b - a) * (b + a - 2 * x) := by grind
  rcases far with far | far
  · have h1 : 0 < b - a := by grind
    have h2 : 0 ≤ b + a - 2 * x := by grind
    have := Rat.mul_nonneg (Rat.le_of_lt h1) h2
    refine ⟨by grind, fun eq => Or.inl ?_⟩
    rcases Rat.mul_eq_zero.mp (show (b - a) * (b + a - 2 * x) = 0 by grind) with h | h <;> grind
  · have := Rat.mul_nonneg (show 0 ≤ a - b by grind) (show 0 ≤ 2 * x - b - a by grind)
    refine ⟨by grind, fun eq => Or.inr ?_⟩
    rcases Rat.mul_eq_zero.mp (show (b - a) * (b + a - 2 * x) = 0 by grind) with h | h <;> grind

/-- The multiple `r * 2 ^ T` that rounding picks is nearest `x` among the multiples of
`2 ^ T`, and even when another is as near. -/
theorem grid_nearest {x : Rat} {r k : Nat} {T : Int}
    (below : 2 * ((r : Rat) * 2 ^ T) ≤ 2 * x + 2 ^ T)
    (above : 2 * x ≤ 2 * ((r : Rat) * 2 ^ T) + 2 ^ T)
    (tie : (2 * x = 2 * ((r : Rat) * 2 ^ T) + 2 ^ T ∨ 2 * x + 2 ^ T = 2 * ((r : Rat) * 2 ^ T)) →
      r % 2 = 0) :
    ((r : Rat) * 2 ^ T - x) * ((r : Rat) * 2 ^ T - x) ≤ ((k : Rat) * 2 ^ T - x) * ((k : Rat) * 2 ^ T - x) ∧
      (((r : Rat) * 2 ^ T - x) * ((r : Rat) * 2 ^ T - x) =
          ((k : Rat) * 2 ^ T - x) * ((k : Rat) * 2 ^ T - x) →
        (k : Rat) * 2 ^ T ≠ r * 2 ^ T → r % 2 = 0) := by
  by_cases same : k = r
  · subst same
    exact ⟨Rat.le_refl, fun _ ne => absurd rfl ne⟩
  have p := two_zpow_pos T
  have scale (a b : Nat) (h : a ≤ b) : (a : Rat) * 2 ^ T ≤ b * 2 ^ T :=
    Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h) (Rat.le_of_lt p)
  have far : (r : Rat) * 2 ^ T + 2 ^ T ≤ k * 2 ^ T ∨ (k : Rat) * 2 ^ T + 2 ^ T ≤ r * 2 ^ T := by
    rcases Nat.lt_or_gt_of_ne same with lt | gt
    · have := scale (k + 1) r lt
      rw [Rat.natCast_add, Rat.add_mul, Rat.natCast_ofNat (a := 1), Rat.one_mul] at this
      exact Or.inr this
    · have := scale (r + 1) k gt
      rw [Rat.natCast_add, Rat.add_mul, Rat.natCast_ofNat (a := 1), Rat.one_mul] at this
      exact Or.inl this
  obtain ⟨le, eq⟩ := far_square p below above far
  exact ⟨le, fun h _ => tie (eq h)⟩

/-- The multiple `r * 2 ^ T` that rounding picks is nearest `x` among the nonnegative
binary64 values, and even when another is as near. -/
theorem round_nearest {x : Rat} {r : Nat} {T : Int} (good : Good .binary64 x T)
    (below : 2 * ((r : Rat) * 2 ^ T) ≤ 2 * x + 2 ^ T)
    (above : 2 * x ≤ 2 * ((r : Rat) * 2 ^ T) + 2 ^ T)
    (tie : (2 * x = 2 * ((r : Rat) * 2 ^ T) + 2 ^ T ∨ 2 * x + 2 ^ T = 2 * ((r : Rat) * 2 ^ T)) →
      r % 2 = 0)
    {F : Nat} {Ef : Int} (hF : F < 2 ^ 53) (emin : -1074 ≤ Ef) :
    ((r : Rat) * 2 ^ T - x) * ((r : Rat) * 2 ^ T - x) ≤ (F * 2 ^ Ef - x) * (F * 2 ^ Ef - x) ∧
      (((r : Rat) * 2 ^ T - x) * ((r : Rat) * 2 ^ T - x) = (F * 2 ^ Ef - x) * (F * 2 ^ Ef - x) →
        (F : Rat) * 2 ^ Ef ≠ r * 2 ^ T → r % 2 = 0) := by
  obtain ⟨tmin, -, lead⟩ := good
  rw [minExponent_binary64, show Format.binary64.mantissaBits = 53 from rfl] at lead
  by_cases onGrid : ∃ k : Nat, (F : Rat) * 2 ^ Ef = k * 2 ^ T
  · obtain ⟨k, hk⟩ := onGrid
    rw [hk]
    exact grid_nearest below above tie
  have low : T ≠ -1074 := fun low => onGrid ⟨F * 2 ^ (Ef - T).toNat, by
    rw [Rat.natCast_mul, natCast_two_pow, Rat.mul_assoc, ← two_zpow_add]
    congr 2
    omega⟩
  rw [show T + ((53 : Nat) : Int) - 1 = T + 52 by omega] at lead
  rcases lead with lead | lead
  · exact absurd lead low
  have big : ¬(2 : Rat) ^ (T + 52) ≤ F * 2 ^ Ef := fun big => onGrid (grid hF big)
  -- Below `2 ^ (T + 52)`, a value is farther than `2 ^ 52 * 2 ^ T`, a multiple of `2 ^ T`.
  have floor : ((2 ^ 52 : Nat) : Rat) * 2 ^ T = 2 ^ (T + 52) := by
    rw [natCast_two_pow, ← two_zpow_add, Int.add_comm]
    rfl
  obtain ⟨near, -⟩ := grid_nearest (k := 2 ^ 52) below above tie
  rw [floor] at near
  have nb := Rat.not_le.mp big
  have diff : (F * 2 ^ Ef - x) * (F * 2 ^ Ef - x) - (2 ^ (T + 52) - x) * (2 ^ (T + 52) - x) =
      (2 ^ (T + 52) - F * 2 ^ Ef) * (2 * x - F * 2 ^ Ef - 2 ^ (T + 52)) := by grind
  have pos := Rat.mul_pos (show (0 : Rat) < 2 ^ (T + 52) - F * 2 ^ Ef by grind)
    (show (0 : Rat) < 2 * x - F * 2 ^ Ef - 2 ^ (T + 52) by grind)
  exact ⟨by grind, fun eq => by grind⟩

/-- Rounding an input and packing it gives fields with the guarantees of `Outcome`. -/
theorem pack_round (S : Bool) {x : Rat} {n : Nat} {t : Int} {a : Accuracy}
    (input : Input .binary64 x n t a) :
    ∃ E R : Nat, (UnpackedFloat.pack .binary64
        (roundWithAccuracy .binary64 (if S then .negative else .positive) n t a)).toNat =
      (if S then 2 ^ 63 else 0) + E * 2 ^ 52 + R ∧ E < 2048 ∧ R < 2 ^ 52 ∧ Outcome x E R := by
  -- From the midpoint up the result is infinite, so a finite result is below it.
  have overflow (E R : Nat) (bits : (UnpackedFloat.pack .binary64
      (roundWithAccuracy .binary64 (if S then .negative else .positive) n t a)).toNat =
      (if S then 2 ^ 63 else 0) + E * 2 ^ 52 + R) (hr : R < 2 ^ 52) (finite : E < 2047) :
      x < 2 ^ 1024 - 2 ^ 970 := by
    rw [← midpoint_zpow]
    apply Rat.not_le.mp
    intro big
    rw [pack_overflow input big, show packedInfinity .binary64 (if S then .negative else .positive) =
      UnpackedFloat.pack .binary64 (.infinity (if S then .negative else .positive)) from rfl,
      pack_infinity] at bits
    split at bits <;> omega
  obtain ⟨r, T, good, below, above, tie, cases⟩ :=
    round_cases (if S then .negative else .positive) input
  have exact (F : Nat) (Ef : Int) (hF : F < 2 ^ 53) (emin : -1074 ≤ Ef) (hx : x = F * 2 ^ Ef) :=
    near_exact good below above hF emin hx
  rcases cases with ⟨r0, eq⟩ | ⟨F, E, h, eq, value, top, canon, parity⟩
  · refine ⟨0, 0, by rw [eq]; exact pack_zero S, by decide, by decide,
      ⟨fun _ => by decide, overflow 0 0 (by rw [eq]; exact pack_zero S) (by decide)⟩,
      fun _ => ⟨fun normal => ?_, fun F Ef hF emin hx => ?_, fun F Ef hF emin => ?_⟩⟩
    · exfalso
      have lead := good_lead good normal
      rw [r0] at above
      rw [two_zpow_add, show (52 : Int) = ((52 : Nat) : Int) from rfl, Rat.zpow_natCast] at lead
      have p := two_zpow_pos T
      generalize (2 : Rat) ^ T = p at lead above p
      grind
    · rw [fieldsValue_zero, ← exact F Ef hF emin hx, r0]
      simp
    · obtain ⟨near, -⟩ := round_nearest good below above tie hF emin
      rw [r0, Rat.natCast_ofNat (a := 0), Rat.zero_mul] at near
      rw [fieldsValue_zero]
      exact ⟨near, fun _ _ => rfl⟩
  · obtain ⟨Ef, R, bits, he, hr, fin, inf⟩ := pack_canonical S h canon
    refine ⟨Ef, R, by rw [eq]; exact bits, he, hr,
      ⟨fun small => (fin (round_top good below value top canon (by rwa [midpoint_zpow]))).1,
        overflow Ef R (by rw [eq]; exact bits) hr⟩, fun finite => ?_⟩
    have le : E ≤ 971 := Int.not_lt.mp fun big => by have := inf big; omega
    obtain ⟨-, fv, even⟩ := fin le
    refine ⟨fun normal => ?_, fun F Ef hF emin hx => ?_, fun F Ef hF emin => ?_⟩
    · rw [fv, value]
      exact near_bounds (good_lead good normal) below above
    · rw [fv, value]
      exact exact F Ef hF emin hx
    · obtain ⟨near, tied⟩ := round_nearest good below above tie hF emin
      rw [fv, value]
      refine ⟨near, fun eq ne => ?_⟩
      rw [even]
      rcases parity with parity | parity
      · rw [parity]
        exact tied eq ne
      · rw [parity]

theorem outcome_zero : Outcome 0 0 0 := by
  refine ⟨iff_of_true midpoint_pos (by decide), fun _ => ⟨fun normal => ?_, fun _ _ _ _ _ => fieldsValue_zero,
    fun F Ef _ _ => ⟨?_, fun _ _ => rfl⟩⟩⟩
  · exact absurd normal (Rat.not_le.mpr (two_zpow_pos _))
  · rw [fieldsValue_zero]
    have f : 0 ≤ (F : Rat) * 2 ^ Ef := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (two_zpow_pos _))
    have := Rat.mul_nonneg f f
    grind

/-! ### Products -/

theorem sign_mul (s₁ s₂ : Bool) :
    (if s₁ then Sign.negative else .positive) * (if s₂ then .negative else .positive) =
      if (s₁ ^^ s₂) then .negative else .positive := by
  cases s₁ <;> cases s₂ <;> rfl

/-- Bits assembled from a sign, an exponent field below 2047 and a fraction unpack to zero or
to a canonical `m * 2 ^ e` of the magnitude they encode. -/
theorem operand_cases {n E R : Nat} {s : Bool}
    (bits : n = (if s then 2 ^ 63 else 0) + E * 2 ^ 52 + R) (he : E < 2047) (hr : R < 2 ^ 52) :
    (fieldsValue E R = 0 ∧
        unpack .binary64 (UInt64.ofNat n).toBitVec = .zero (if s then .negative else .positive)) ∨
      ∃ m e h, unpack .binary64 (UInt64.ofNat n).toBitVec =
          .finite (if s then .negative else .positive) m e h ∧ fieldsValue E R = m * 2 ^ e ∧
        ((2 ^ 52 ≤ m ∧ m < 2 ^ 53 ∧ -1074 ≤ e) ∨ (0 < m ∧ m < 2 ^ 52 ∧ e = -1074)) := by
  obtain ⟨eq, -⟩ := toNat_fields bits he hr
  obtain ⟨zero, subnormal, normal⟩ :=
    unpack_fields (b := (UInt64.ofNat n).toBitVec) (eq.trans bits) he hr
  rcases Nat.eq_zero_or_pos E with e0 | e0
  · subst e0
    rcases Nat.eq_zero_or_pos R with r0 | r0
    · subst r0
      exact Or.inl ⟨fieldsValue_zero, zero rfl rfl⟩
    · exact Or.inr ⟨R, -1074, r0, subnormal rfl r0,
        by rw [fieldsValue, ite_eq_left rfl, ite_eq_left rfl], Or.inr ⟨r0, hr, rfl⟩⟩
  · exact Or.inr ⟨2 ^ 52 + R, (E : Int) - 1075, by omega, normal e0 _,
      by rw [fieldsValue, ite_eq_right (by omega), ite_eq_right (by omega)],
      Or.inl ⟨by omega, by omega, by omega⟩⟩

/-- The product of finite values comes from `pack` and `unpack` of their bits. -/
theorem mul_ofBits (u v : UInt64) (fu : u.toNat / 2 ^ 52 % 2048 < 2047)
    (fv : v.toNat / 2 ^ 52 % 2048 < 2047) :
    (Float.Model.ofBits u * Float.Model.ofBits v).toBits.toNat =
      (UnpackedFloat.pack .binary64 (UnpackedFloat.mul .binary64
        (UnpackedFloat.unpack .binary64 u.toBitVec) (UnpackedFloat.unpack .binary64 v.toBitVec))).toNat := by
  have ru := pack_unpack u.toBitVec fu
  have rv := pack_unpack v.toBitVec fv
  show (UInt64.ofBitVec (UnpackedFloat.pack .binary64 (UnpackedFloat.mul .binary64
    (UnpackedFloat.unpack .binary64 (UInt64.ofBitVec (UnpackedFloat.pack .binary64
      (UnpackedFloat.unpack .binary64 u.toBitVec))).toBitVec)
    (UnpackedFloat.unpack .binary64 (UInt64.ofBitVec (UnpackedFloat.pack .binary64
      (UnpackedFloat.unpack .binary64 v.toBitVec))).toBitVec)))).toNat = _
  simp only [ru, rv, UInt64.toNat_ofBitVec]

/-- The exact product of canonical values is an input to rounding. -/
theorem product_input {m₁ m₂ : Nat} {e₁ e₂ : Int}
    (c₁ : (2 ^ 52 ≤ m₁ ∧ m₁ < 2 ^ 53 ∧ -1074 ≤ e₁) ∨ (0 < m₁ ∧ m₁ < 2 ^ 52 ∧ e₁ = -1074))
    (c₂ : (2 ^ 52 ≤ m₂ ∧ m₂ < 2 ^ 53 ∧ -1074 ≤ e₂) ∨ (0 < m₂ ∧ m₂ < 2 ^ 52 ∧ e₂ = -1074)) :
    Input .binary64 ((m₁ : Rat) * 2 ^ e₁ * (m₂ * 2 ^ e₂)) (m₁ * m₂) (e₁ + e₂) .exact := by
  have value : (m₁ : Rat) * 2 ^ e₁ * (m₂ * 2 ^ e₂) / 2 ^ (e₁ + e₂) = ((m₁ * m₂ : Nat) : Rat) := by
    rw [two_zpow_add, Rat.natCast_mul]
    have p₁ := two_zpow_pos e₁
    have p₂ := two_zpow_pos e₂
    rw [show (m₁ : Rat) * 2 ^ e₁ * (m₂ * 2 ^ e₂) = m₁ * m₂ * (2 ^ e₁ * 2 ^ e₂) by grind,
      Rat.mul_div_cancel (Rat.ne_of_gt (Rat.mul_pos p₁ p₂))]
  refine ⟨by rw [value]; exact describes_exact _, ?_⟩
  simp only [Format.targetExponent, totalExponent, minExponent_binary64]
  rw [show Format.binary64.mantissaBits = 53 from rfl]
  have pos₁ : 0 < m₁ := by omega
  have pos₂ : 0 < m₂ := by omega
  by_cases big : 2 ^ 52 ≤ m₁ * m₂
  · have := log2_le_of_pow_le big
    omega
  · have : m₁ ≤ m₁ * m₂ := Nat.le_mul_of_pos_right _ pos₂
    have : m₂ ≤ m₁ * m₂ := Nat.le_mul_of_pos_left _ pos₁
    omega

/-- The bits of the product of two finite values: the exclusive or of their signs, and fields
with the guarantees of rounding the product of their magnitudes. -/
public theorem toNat_mul {n₁ n₂ E₁ R₁ E₂ R₂ : Nat} {s₁ s₂ : Bool}
    (bits₁ : n₁ = (if s₁ then 2 ^ 63 else 0) + E₁ * 2 ^ 52 + R₁) (he₁ : E₁ < 2047)
    (hr₁ : R₁ < 2 ^ 52)
    (bits₂ : n₂ = (if s₂ then 2 ^ 63 else 0) + E₂ * 2 ^ 52 + R₂) (he₂ : E₂ < 2047)
    (hr₂ : R₂ < 2 ^ 52) :
    ∃ E R : Nat,
      (Float.Model.ofBits (UInt64.ofNat n₁) * Float.Model.ofBits (UInt64.ofNat n₂)).toBits.toNat =
        (if s₁ ^^ s₂ then 2 ^ 63 else 0) + E * 2 ^ 52 + R ∧ E < 2048 ∧ R < 2 ^ 52 ∧
      Outcome (fieldsValue E₁ R₁ * fieldsValue E₂ R₂) E R := by
  obtain ⟨-, f₁⟩ := toNat_fields bits₁ he₁ hr₁
  obtain ⟨-, f₂⟩ := toNat_fields bits₂ he₂ hr₂
  rw [mul_ofBits _ _ f₁ f₂]
  rcases operand_cases bits₁ he₁ hr₁ with ⟨z₁, u₁⟩ | ⟨m₁, e₁, h₁, u₁, v₁, c₁⟩ <;>
  rcases operand_cases bits₂ he₂ hr₂ with ⟨z₂, u₂⟩ | ⟨m₂, e₂, h₂, u₂, v₂, c₂⟩ <;>
  rw [u₁, u₂] <;> simp only [UnpackedFloat.mul, sign_mul]
  · rw [z₁, Rat.zero_mul]
    exact ⟨0, 0, pack_zero _, by decide, by decide, outcome_zero⟩
  · rw [z₁, Rat.zero_mul]
    exact ⟨0, 0, pack_zero _, by decide, by decide, outcome_zero⟩
  · rw [z₂, Rat.mul_zero]
    exact ⟨0, 0, pack_zero _, by decide, by decide, outcome_zero⟩
  · rw [v₁, v₂]
    exact pack_round (s₁ ^^ s₂) (product_input c₁ c₂)

/-! ### Integers -/

/-- `round` shifts a positive mantissa left to an input describing its value. -/
theorem round_input {m : Nat} (hm : 0 < m) (e : Int) :
    Input .binary64 ((m : Rat) * 2 ^ e)
      (decreaseExponent m e (Format.binary64.targetExponent (totalExponent m e))).1
      (decreaseExponent m e (Format.binary64.targetExponent (totalExponent m e))).2 .exact := by
  simp only [decreaseExponent, Nat.shiftLeft_eq]
  generalize target : Format.binary64.targetExponent (totalExponent m e) = t
  have value : (m : Rat) * 2 ^ e / 2 ^ (e - ((e - t).toNat : Nat)) =
      ((m * 2 ^ (e - t).toNat : Nat) : Rat) := by
    rw [Rat.natCast_mul, natCast_two_pow]
    generalize (e - t).toNat = k
    rw [show (2 : Rat) ^ e = 2 ^ (k : Int) * 2 ^ (e - k) by rw [← two_zpow_add]; congr 1; omega,
      ← Rat.mul_assoc, Rat.mul_div_cancel (Rat.ne_of_gt (two_zpow_pos _))]
  refine ⟨by rw [value]; exact describes_exact _, ?_⟩
  have log := log2_le_of_pow_le (n := m * 2 ^ (e - t).toNat) (k := m.log2 + (e - t).toNat)
    (by rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ (Nat.log2_self_le (by omega)))
  simp only [Format.targetExponent, totalExponent, minExponent_binary64] at target ⊢
  omega

/-- What rounding an integer's magnitude to the fields `E` and `R` guarantees. -/
theorem int_outcome {k E R : Nat} (outcome : Outcome k E R) :
    E < 2047 → (2 ^ 53 - 1) * (k : Rat) ≤ 2 ^ 53 * fieldsValue E R ∧
      2 ^ 53 * fieldsValue E R ≤ (2 ^ 53 + 1) * (k : Rat) ∧ (k ≤ 2 ^ 53 → fieldsValue E R = k) := by
  intro he
  obtain ⟨bounds, exact, -⟩ := outcome.2 he
  have integer (h : k < 2 ^ 53) : fieldsValue E R = k :=
    exact k 0 h (by omega) (by rw [Rat.zpow_zero, Rat.mul_one])
  rcases Nat.eq_zero_or_pos k with k0 | k0
  · subst k0
    rw [integer (by decide), Rat.natCast_ofNat (a := 0)]
    refine ⟨?_, ?_, fun _ => rfl⟩ <;> simp only [Rat.mul_zero, Rat.le_refl]
  · have normal : 2 ^ (-1022 : Int) ≤ (k : Rat) := by
      have := two_zpow_le (show (-1022 : Int) ≤ 0 by omega)
      rw [Rat.zpow_zero] at this
      exact Rat.le_trans this (by exact_mod_cast k0)
    refine ⟨(bounds normal).1, (bounds normal).2, fun le => ?_⟩
    by_cases top : k = 2 ^ 53
    · refine exact (2 ^ 52) 1 (by decide) (by omega) ?_
      rw [top, natCast_two_pow, natCast_two_pow, ← two_zpow_add]
      rfl
    · exact integer (by omega)

/-- The bits of a converted integer: its sign, and fields with the guarantees of rounding
its magnitude, which for integers hold without the normal-range hypothesis. Zero converts
to positive zero. -/
public theorem toNat_ofInt (value : Int) :
    ∃ E R : Nat, (Float.Model.ofInt value).toBits.toNat =
        (if decide (value < 0) then 2 ^ 63 else 0) + E * 2 ^ 52 + R ∧ E < 2048 ∧ R < 2 ^ 52 ∧
      Outcome value.natAbs E R ∧
      (E < 2047 → (2 ^ 53 - 1) * (value.natAbs : Rat) ≤ 2 ^ 53 * fieldsValue E R ∧
        2 ^ 53 * fieldsValue E R ≤ (2 ^ 53 + 1) * (value.natAbs : Rat) ∧
        (value.natAbs ≤ 2 ^ 53 → fieldsValue E R = value.natAbs)) := by
  rw [show (Float.Model.ofInt value).toBits.toNat =
      (UnpackedFloat.pack .binary64 (UnpackedFloat.ofInt .binary64 value)).toNat from
    UInt64.toNat_ofBitVec]
  suffices ∃ E R : Nat, (UnpackedFloat.pack .binary64 (UnpackedFloat.ofInt .binary64 value)).toNat =
      (if decide (value < 0) then 2 ^ 63 else 0) + E * 2 ^ 52 + R ∧ E < 2048 ∧ R < 2 ^ 52 ∧
      Outcome value.natAbs E R from
    let ⟨E, R, bits, he, hr, outcome⟩ := this; ⟨E, R, bits, he, hr, outcome, int_outcome outcome⟩
  have magnitude : (value.natAbs : Rat) = (value.natAbs : Rat) * 2 ^ (0 : Int) := by
    rw [Rat.zpow_zero, Rat.mul_one]
  simp only [UnpackedFloat.ofInt, normalize]
  rcases Int.lt_trichotomy value 0 with negative | zero | positive
  · rw [Int.compare_eq_lt.mpr negative, decide_eq_true negative, show (-value).toNat = value.natAbs by omega]
    rw [magnitude]
    exact pack_round true (round_input (by omega) 0)
  · subst zero
    exact ⟨0, 0, pack_zero false, by decide, by decide, outcome_zero⟩
  · rw [Int.compare_eq_gt.mpr positive, decide_eq_false (Int.not_lt.mpr (Int.le_of_lt positive)),
      show value.toNat = value.natAbs by omega]
    rw [magnitude]
    exact pack_round false (round_input (by omega) 0)

/-! ### Sums -/

theorem apply_sign (s : Bool) (n : Int) :
    (if s then Sign.negative else .positive).apply n = if s then -n else n := by
  cases s <;> rfl

/-- A mantissa shifted left to a smaller exponent keeps its value. -/
theorem shift_value (m : Nat) {e t : Int} (le : t ≤ e) :
    ((m * 2 ^ (e - t).toNat : Nat) : Rat) * 2 ^ t = m * 2 ^ e := by
  rw [Rat.natCast_mul, natCast_two_pow, Rat.mul_assoc, ← two_zpow_add]
  congr 2
  omega

/-- The sum of two operands that `operand_cases` describes, with values `v₁` and `v₂`: the
fields have the guarantees of rounding the magnitude `X` of the exact sum, the sign bit is
its sign, and an exact zero is negative only when both operands are. -/
theorem sum_cases {s₁ s₂ : Bool} {v₁ v₂ : Rat} {u₁ u₂ : UnpackedFloat}
    (o₁ : (v₁ = 0 ∧ u₁ = .zero (if s₁ then .negative else .positive)) ∨
      ∃ m e h, u₁ = .finite (if s₁ then .negative else .positive) m e h ∧ v₁ = m * 2 ^ e ∧
        ((2 ^ 52 ≤ m ∧ m < 2 ^ 53 ∧ -1074 ≤ e) ∨ (0 < m ∧ m < 2 ^ 52 ∧ e = -1074)))
    (o₂ : (v₂ = 0 ∧ u₂ = .zero (if s₂ then .negative else .positive)) ∨
      ∃ m e h, u₂ = .finite (if s₂ then .negative else .positive) m e h ∧ v₂ = m * 2 ^ e ∧
        ((2 ^ 52 ≤ m ∧ m < 2 ^ 53 ∧ -1074 ≤ e) ∨ (0 < m ∧ m < 2 ^ 52 ∧ e = -1074))) :
    ∃ S : Bool, ∃ E R : Nat, ∃ X : Rat,
      (UnpackedFloat.pack .binary64 (UnpackedFloat.add .binary64 u₁ u₂)).toNat =
        (if S then 2 ^ 63 else 0) + E * 2 ^ 52 + R ∧ E < 2048 ∧ R < 2 ^ 52 ∧
      0 ≤ X ∧ Outcome X E R ∧
      (if s₁ then -v₁ else v₁) + (if s₂ then -v₂ else v₂) = (if S then -X else X) ∧
      (X = 0 → S = (s₁ && s₂)) := by
  have finite (s : Bool) {m : Nat} {e : Int} (h : 0 < m)
      (canon : (2 ^ 52 ≤ m ∧ m < 2 ^ 53 ∧ -1074 ≤ e) ∨ (0 < m ∧ m < 2 ^ 52 ∧ e = -1074)) :
      ∃ E R : Nat, (UnpackedFloat.pack .binary64
          (.finite (if s then .negative else .positive) m e h)).toNat =
        (if s then 2 ^ 63 else 0) + E * 2 ^ 52 + R ∧ E < 2048 ∧ R < 2 ^ 52 ∧
        Outcome ((m : Rat) * 2 ^ e) E R := by
    rw [← round_exact _ h canon]
    exact pack_round s (exact_input canon)
  have positive (m : Nat) (e : Int) (h : 0 < m) : (0 : Rat) < m * 2 ^ e :=
    Rat.mul_pos (by exact_mod_cast h) (two_zpow_pos e)
  rcases o₁ with ⟨rfl, rfl⟩ | ⟨m₁, e₁, h₁, rfl, rfl, c₁⟩ <;>
  rcases o₂ with ⟨rfl, rfl⟩ | ⟨m₂, e₂, h₂, rfl, rfl, c₂⟩
  · have zero : UnpackedFloat.add .binary64 (.zero (if s₁ then .negative else .positive))
        (.zero (if s₂ then .negative else .positive)) =
        .zero (if s₁ && s₂ then .negative else .positive) := by
      cases s₁ <;> cases s₂ <;> rfl
    rw [zero]
    exact ⟨s₁ && s₂, 0, 0, 0, pack_zero _, by decide, by decide, Rat.le_refl, outcome_zero,
      by cases s₁ <;> cases s₂ <;> simp [Rat.neg_zero, Rat.add_zero], fun _ => rfl⟩
  · obtain ⟨E, R, bits, he, hr, outcome⟩ := finite s₂ h₂ c₂
    exact ⟨s₂, E, R, _, bits, he, hr, Rat.le_of_lt (positive m₂ e₂ h₂), outcome,
      by cases s₁ <;> cases s₂ <;> simp [Rat.neg_zero, Rat.zero_add], fun z => absurd z (Rat.ne_of_gt (positive m₂ e₂ h₂))⟩
  · obtain ⟨E, R, bits, he, hr, outcome⟩ := finite s₁ h₁ c₁
    exact ⟨s₁, E, R, _, bits, he, hr, Rat.le_of_lt (positive m₁ e₁ h₁), outcome,
      by cases s₁ <;> cases s₂ <;> simp [Rat.neg_zero, Rat.add_zero], fun z => absurd z (Rat.ne_of_gt (positive m₁ e₁ h₁))⟩
  · simp only [UnpackedFloat.add, decreaseExponent, apply_sign, Nat.shiftLeft_eq, normalize]
    have v₁ := shift_value m₁ (Int.min_le_left e₁ e₂)
    have v₂ := shift_value m₂ (Int.min_le_right e₁ e₂)
    generalize min e₁ e₂ = t at v₁ v₂ ⊢
    generalize m₁ * 2 ^ (e₁ - t).toNat = a at v₁ ⊢
    generalize m₂ * 2 ^ (e₂ - t).toNat = b at v₂ ⊢
    have pa := positive m₁ e₁ h₁
    have pb := positive m₂ e₂ h₂
    have pt := two_zpow_pos t
    have value : (if s₁ then -((m₁ : Rat) * 2 ^ e₁) else (m₁ : Rat) * 2 ^ e₁) +
        (if s₂ then -((m₂ : Rat) * 2 ^ e₂) else (m₂ : Rat) * 2 ^ e₂) =
        (((if s₁ then -(a : Int) else a) + (if s₂ then -(b : Int) else b) : Int) : Rat) * 2 ^ t := by
      rw [← v₁, ← v₂]
      cases s₁ <;> cases s₂ <;>
        simp only [Bool.false_eq_true, ite_true, ite_false, Rat.intCast_add, Rat.intCast_neg,
          Rat.intCast_natCast, Rat.add_mul, Rat.neg_mul]
    have nat_pos (n : Nat) (h : 0 < (n : Rat) * 2 ^ t) : 0 < n :=
      Rat.natCast_pos.mp ((Rat.mul_pos_iff_of_pos_right pt).mp h)
    have a0 := nat_pos a (v₁ ▸ pa)
    have b0 := nat_pos b (v₂ ▸ pb)
    generalize hM : (if s₁ then -(a : Int) else a) + (if s₂ then -(b : Int) else b) = M at value ⊢
    have scaled (n : Nat) (h : 0 < n) : (0 : Rat) < n * 2 ^ t := positive n t h
    rcases Int.lt_trichotomy M 0 with neg | zero | pos
    · rw [Int.compare_eq_lt.mpr neg]
      obtain ⟨E, R, bits, he, hr, outcome⟩ := pack_round true (round_input (m := (-M).toNat) (by omega) t)
      have cast : ((-M).toNat : Rat) = -(M : Rat) := by
        rw [← Rat.intCast_natCast, Int.toNat_of_nonneg (by omega), Rat.intCast_neg]
      refine ⟨true, E, R, _, bits, he, hr, Rat.le_of_lt (scaled _ (by omega)), outcome, ?_,
        fun z => absurd z (Rat.ne_of_gt (scaled _ (by omega)))⟩
      rw [value, cast, ite_eq_left rfl, Rat.neg_mul, Rat.neg_neg]
    · subst zero
      refine ⟨false, 0, 0, 0, pack_zero false, by decide, by decide, Rat.le_refl, outcome_zero,
        by rw [value]; simp, fun _ => ?_⟩
      cases s₁ <;> cases s₂ <;> simp at hM ⊢ <;> omega
    · rw [Int.compare_eq_gt.mpr pos]
      obtain ⟨E, R, bits, he, hr, outcome⟩ := pack_round false (round_input (m := M.toNat) (by omega) t)
      have cast : (M.toNat : Rat) = (M : Rat) := by
        rw [← Rat.intCast_natCast, Int.toNat_of_nonneg (by omega)]
      refine ⟨false, E, R, _, bits, he, hr, Rat.le_of_lt (scaled _ (by omega)), outcome, ?_,
        fun z => absurd z (Rat.ne_of_gt (scaled _ (by omega)))⟩
      rw [value, cast, ite_eq_right Bool.false_ne_true]

/-- The sum of finite values comes from `pack` and `unpack` of their bits. -/
theorem add_ofBits (u v : UInt64) (fu : u.toNat / 2 ^ 52 % 2048 < 2047)
    (fv : v.toNat / 2 ^ 52 % 2048 < 2047) :
    (Float.Model.ofBits u + Float.Model.ofBits v).toBits.toNat =
      (UnpackedFloat.pack .binary64 (UnpackedFloat.add .binary64
        (UnpackedFloat.unpack .binary64 u.toBitVec) (UnpackedFloat.unpack .binary64 v.toBitVec))).toNat := by
  have ru := pack_unpack u.toBitVec fu
  have rv := pack_unpack v.toBitVec fv
  show (UInt64.ofBitVec (UnpackedFloat.pack .binary64 (UnpackedFloat.add .binary64
    (UnpackedFloat.unpack .binary64 (UInt64.ofBitVec (UnpackedFloat.pack .binary64
      (UnpackedFloat.unpack .binary64 u.toBitVec))).toBitVec)
    (UnpackedFloat.unpack .binary64 (UInt64.ofBitVec (UnpackedFloat.pack .binary64
      (UnpackedFloat.unpack .binary64 v.toBitVec))).toBitVec)))).toNat = _
  simp only [ru, rv, UInt64.toNat_ofBitVec]

/-- The difference of finite values comes from `pack` and `unpack` of their bits. -/
theorem sub_ofBits (u v : UInt64) (fu : u.toNat / 2 ^ 52 % 2048 < 2047)
    (fv : v.toNat / 2 ^ 52 % 2048 < 2047) :
    (Float.Model.ofBits u - Float.Model.ofBits v).toBits.toNat =
      (UnpackedFloat.pack .binary64 (UnpackedFloat.sub .binary64
        (UnpackedFloat.unpack .binary64 u.toBitVec) (UnpackedFloat.unpack .binary64 v.toBitVec))).toNat := by
  have ru := pack_unpack u.toBitVec fu
  have rv := pack_unpack v.toBitVec fv
  show (UInt64.ofBitVec (UnpackedFloat.pack .binary64 (UnpackedFloat.sub .binary64
    (UnpackedFloat.unpack .binary64 (UInt64.ofBitVec (UnpackedFloat.pack .binary64
      (UnpackedFloat.unpack .binary64 u.toBitVec))).toBitVec)
    (UnpackedFloat.unpack .binary64 (UInt64.ofBitVec (UnpackedFloat.pack .binary64
      (UnpackedFloat.unpack .binary64 v.toBitVec))).toBitVec)))).toNat = _
  simp only [ru, rv, UInt64.toNat_ofBitVec]

/-- Subtraction adds the negated operand. -/
theorem sub_eq_add_neg (a b : UnpackedFloat) :
    UnpackedFloat.sub .binary64 a b = UnpackedFloat.add .binary64 a b.neg := by
  have neg_apply (s : Sign) (n : Int) : (-s).apply n = -(s.apply n) := by
    cases s
    · exact (Int.neg_neg n).symm
    · rfl
  cases a <;> cases b <;>
    simp only [UnpackedFloat.sub, UnpackedFloat.add, UnpackedFloat.neg, neg_apply, Int.sub_eq_add_neg]

/-- The bits of the sum of two finite values: fields with the guarantees of rounding the
magnitude `X` of the exact sum, with its sign. An exact zero is negative only when both
operands are. -/
public theorem toNat_add {n₁ n₂ E₁ R₁ E₂ R₂ : Nat} {s₁ s₂ : Bool}
    (bits₁ : n₁ = (if s₁ then 2 ^ 63 else 0) + E₁ * 2 ^ 52 + R₁) (he₁ : E₁ < 2047)
    (hr₁ : R₁ < 2 ^ 52)
    (bits₂ : n₂ = (if s₂ then 2 ^ 63 else 0) + E₂ * 2 ^ 52 + R₂) (he₂ : E₂ < 2047)
    (hr₂ : R₂ < 2 ^ 52) :
    ∃ S : Bool, ∃ E R : Nat, ∃ X : Rat,
      (Float.Model.ofBits (UInt64.ofNat n₁) + Float.Model.ofBits (UInt64.ofNat n₂)).toBits.toNat =
        (if S then 2 ^ 63 else 0) + E * 2 ^ 52 + R ∧ E < 2048 ∧ R < 2 ^ 52 ∧
      0 ≤ X ∧ Outcome X E R ∧
      (if s₁ then -fieldsValue E₁ R₁ else fieldsValue E₁ R₁) +
        (if s₂ then -fieldsValue E₂ R₂ else fieldsValue E₂ R₂) = (if S then -X else X) ∧
      (X = 0 → S = (s₁ && s₂)) := by
  obtain ⟨-, f₁⟩ := toNat_fields bits₁ he₁ hr₁
  obtain ⟨-, f₂⟩ := toNat_fields bits₂ he₂ hr₂
  rw [add_ofBits _ _ f₁ f₂]
  exact sum_cases (operand_cases bits₁ he₁ hr₁) (operand_cases bits₂ he₂ hr₂)

/-- The bits of the difference of two finite values: fields with the guarantees of rounding
the magnitude `X` of the exact difference, with its sign. An exact zero is negative only
when the first operand is and the second is not. -/
public theorem toNat_sub {n₁ n₂ E₁ R₁ E₂ R₂ : Nat} {s₁ s₂ : Bool}
    (bits₁ : n₁ = (if s₁ then 2 ^ 63 else 0) + E₁ * 2 ^ 52 + R₁) (he₁ : E₁ < 2047)
    (hr₁ : R₁ < 2 ^ 52)
    (bits₂ : n₂ = (if s₂ then 2 ^ 63 else 0) + E₂ * 2 ^ 52 + R₂) (he₂ : E₂ < 2047)
    (hr₂ : R₂ < 2 ^ 52) :
    ∃ S : Bool, ∃ E R : Nat, ∃ X : Rat,
      (Float.Model.ofBits (UInt64.ofNat n₁) - Float.Model.ofBits (UInt64.ofNat n₂)).toBits.toNat =
        (if S then 2 ^ 63 else 0) + E * 2 ^ 52 + R ∧ E < 2048 ∧ R < 2 ^ 52 ∧
      0 ≤ X ∧ Outcome X E R ∧
      (if s₁ then -fieldsValue E₁ R₁ else fieldsValue E₁ R₁) -
        (if s₂ then -fieldsValue E₂ R₂ else fieldsValue E₂ R₂) = (if S then -X else X) ∧
      (X = 0 → S = (s₁ && !s₂)) := by
  obtain ⟨-, f₁⟩ := toNat_fields bits₁ he₁ hr₁
  obtain ⟨-, f₂⟩ := toNat_fields bits₂ he₂ hr₂
  rw [sub_ofBits _ _ f₁ f₂, sub_eq_add_neg]
  have negated : (fieldsValue E₂ R₂ = 0 ∧ (unpack .binary64 (UInt64.ofNat n₂).toBitVec).neg =
        .zero (if !s₂ then .negative else .positive)) ∨
      ∃ m e h, (unpack .binary64 (UInt64.ofNat n₂).toBitVec).neg =
          .finite (if !s₂ then .negative else .positive) m e h ∧ fieldsValue E₂ R₂ = m * 2 ^ e ∧
        ((2 ^ 52 ≤ m ∧ m < 2 ^ 53 ∧ -1074 ≤ e) ∨ (0 < m ∧ m < 2 ^ 52 ∧ e = -1074)) := by
    rcases operand_cases bits₂ he₂ hr₂ with ⟨z, u⟩ | ⟨m, e, h, u, v, c⟩
    · exact .inl ⟨z, by rw [u]; cases s₂ <;> rfl⟩
    · exact .inr ⟨m, e, h, by rw [u]; cases s₂ <;> rfl, v, c⟩
  obtain ⟨S, E, R, X, bits, he, hr, nonneg, outcome, value, zero⟩ :=
    sum_cases (operand_cases bits₁ he₁ hr₁) negated
  refine ⟨S, E, R, X, bits, he, hr, nonneg, outcome, ?_, zero⟩
  rw [← value]
  cases s₂ <;> simp [Rat.sub_eq_add_neg]

/-! ### Quotients -/

theorem sign_div (s₁ s₂ : Bool) :
    (if s₁ then Sign.negative else .positive) / (if s₂ then .negative else .positive) =
      if (s₁ ^^ s₂) then .negative else .positive := by
  cases s₁ <;> cases s₂ <;> rfl

theorem pack_nan :
    (UnpackedFloat.pack .binary64 .notANumber).toNat =
      (if false then 2 ^ 63 else 0) + 2047 * 2 ^ 52 + 2 ^ 51 := by
  simp only [UnpackedFloat.pack, packedNaN, toNat_packComponents]
  rfl

/-- The quotient of finite values comes from `pack` and `unpack` of their bits. -/
theorem div_ofBits (u v : UInt64) (fu : u.toNat / 2 ^ 52 % 2048 < 2047)
    (fv : v.toNat / 2 ^ 52 % 2048 < 2047) :
    (Float.Model.ofBits u / Float.Model.ofBits v).toBits.toNat =
      (UnpackedFloat.pack .binary64 (UnpackedFloat.div .binary64
        (UnpackedFloat.unpack .binary64 u.toBitVec) (UnpackedFloat.unpack .binary64 v.toBitVec))).toNat := by
  have ru := pack_unpack u.toBitVec fu
  have rv := pack_unpack v.toBitVec fv
  show (UInt64.ofBitVec (UnpackedFloat.pack .binary64 (UnpackedFloat.div .binary64
    (UnpackedFloat.unpack .binary64 (UInt64.ofBitVec (UnpackedFloat.pack .binary64
      (UnpackedFloat.unpack .binary64 u.toBitVec))).toBitVec)
    (UnpackedFloat.unpack .binary64 (UInt64.ofBitVec (UnpackedFloat.pack .binary64
      (UnpackedFloat.unpack .binary64 v.toBitVec))).toBitVec)))).toNat = _
  simp only [ru, rv, UInt64.toNat_ofBitVec]

/-- `divCore` of positive mantissas is an input to rounding describing their quotient. -/
theorem quotient_input {m₁ m₂ : Nat} {e₁ e₂ : Int} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    Input .binary64 ((m₁ : Rat) * 2 ^ e₁ / (m₂ * 2 ^ e₂)) (divCore .binary64 m₁ e₁ m₂ e₂).1
      (divCore .binary64 m₁ e₁ m₂ e₂).2.1 (divCore .binary64 m₁ e₁ m₂ e₂).2.2 := by
  simp only [divCore, Nat.shiftLeft_eq]
  generalize target : min (e₁ - e₂)
    (Format.binary64.targetExponent (totalExponent m₁ e₁ - totalExponent m₂ e₂)) = t
  have value : (m₁ : Rat) * 2 ^ e₁ / (m₂ * 2 ^ e₂) / 2 ^ t =
      ((m₁ * 2 ^ (e₁ - e₂ - t).toNat : Nat) : Rat) / (m₂ : Nat) := by
    rw [Rat.natCast_mul, natCast_two_pow]
    have le : t ≤ e₁ - e₂ := by omega
    rw [show (2 : Rat) ^ e₁ = 2 ^ (((e₁ - e₂ - t).toNat : Nat) : Int) * (2 ^ e₂ * 2 ^ t) by
      rw [← two_zpow_add, ← two_zpow_add]; congr 1; omega]
    have := two_zpow_pos e₂
    have := two_zpow_pos t
    have : (0 : Rat) < m₂ := by exact_mod_cast hm₂
    grind
  refine ⟨by rw [value]; exact describes_fraction _ m₂ hm₂, ?_⟩
  have low₁ := Nat.log2_self_le (n := m₁) (by omega)
  have high₂ := Nat.lt_log2_self (n := m₂)
  simp only [Format.targetExponent, totalExponent, minExponent_binary64] at target ⊢
  rw [show Format.binary64.mantissaBits = 53 from rfl] at target ⊢
  by_cases capped : (m₁.log2 : Int) + 1 + e₁ - (m₂.log2 + 1 + e₂) - ((53 : Nat) : Int) ≤ -1074
  · omega
  · -- The shift leaves at least 53 bits in the quotient.
    have shift : m₂.log2 + 53 ≤ m₁.log2 + (e₁ - e₂ - t).toNat := by omega
    have enough : 2 ^ 52 * m₂ ≤ m₁ * 2 ^ (e₁ - e₂ - t).toNat :=
      calc 2 ^ 52 * m₂ ≤ 2 ^ 52 * 2 ^ (m₂.log2 + 1) := Nat.mul_le_mul_left _ (Nat.le_of_lt high₂)
        _ = 2 ^ (m₂.log2 + 53) := by rw [← Nat.pow_add]; congr 1; omega
        _ ≤ 2 ^ (m₁.log2 + (e₁ - e₂ - t).toNat) := Nat.pow_le_pow_right (by decide) shift
        _ = 2 ^ m₁.log2 * 2 ^ (e₁ - e₂ - t).toNat := Nat.pow_add _ _ _
        _ ≤ m₁ * 2 ^ (e₁ - e₂ - t).toNat := Nat.mul_le_mul_right _ low₁
    have quotient : 2 ^ 52 ≤ m₁ * 2 ^ (e₁ - e₂ - t).toNat / m₂ :=
      (Nat.le_div_iff_mul_le hm₂).mpr enough
    have := log2_le_of_pow_le quotient
    omega

/-- The bits of the quotient of two finite values. A zero divisor gives an infinity or a NaN,
both with exponent field 2047; otherwise the sign is the exclusive or of the operands' signs,
and the fields have the guarantees of rounding the quotient of their magnitudes. -/
public theorem toNat_div {n₁ n₂ E₁ R₁ E₂ R₂ : Nat} {s₁ s₂ : Bool}
    (bits₁ : n₁ = (if s₁ then 2 ^ 63 else 0) + E₁ * 2 ^ 52 + R₁) (he₁ : E₁ < 2047)
    (hr₁ : R₁ < 2 ^ 52)
    (bits₂ : n₂ = (if s₂ then 2 ^ 63 else 0) + E₂ * 2 ^ 52 + R₂) (he₂ : E₂ < 2047)
    (hr₂ : R₂ < 2 ^ 52) :
    ∃ S : Bool, ∃ E R : Nat,
      (Float.Model.ofBits (UInt64.ofNat n₁) / Float.Model.ofBits (UInt64.ofNat n₂)).toBits.toNat =
        (if S then 2 ^ 63 else 0) + E * 2 ^ 52 + R ∧ E < 2048 ∧ R < 2 ^ 52 ∧
      (fieldsValue E₂ R₂ = 0 → 2047 ≤ E) ∧
      (fieldsValue E₂ R₂ ≠ 0 → S = (s₁ ^^ s₂) ∧ Outcome (fieldsValue E₁ R₁ / fieldsValue E₂ R₂) E R) := by
  obtain ⟨-, f₁⟩ := toNat_fields bits₁ he₁ hr₁
  obtain ⟨-, f₂⟩ := toNat_fields bits₂ he₂ hr₂
  rw [div_ofBits _ _ f₁ f₂]
  have positive (m : Nat) (e : Int) (h : 0 < m) : (m : Rat) * 2 ^ e ≠ 0 :=
    Rat.ne_of_gt (Rat.mul_pos (by exact_mod_cast h) (two_zpow_pos e))
  rcases operand_cases bits₁ he₁ hr₁ with ⟨z₁, u₁⟩ | ⟨m₁, e₁, h₁, u₁, v₁, c₁⟩ <;>
  rcases operand_cases bits₂ he₂ hr₂ with ⟨z₂, u₂⟩ | ⟨m₂, e₂, h₂, u₂, v₂, c₂⟩ <;>
  rw [u₁, u₂] <;> simp only [UnpackedFloat.div, sign_div]
  · exact ⟨false, 2047, 2 ^ 51, pack_nan, by decide, by decide, fun _ => by decide,
      fun ne => absurd z₂ ne⟩
  · refine ⟨s₁ ^^ s₂, 0, 0, pack_zero _, by decide, by decide,
      fun z => absurd (v₂ ▸ z) (positive m₂ e₂ h₂), fun _ => ⟨rfl, ?_⟩⟩
    rw [z₁, Rat.div_def, Rat.zero_mul]
    exact outcome_zero
  · exact ⟨s₁ ^^ s₂, 2047, 0, pack_infinity _, by decide, by decide, fun _ => by decide,
      fun ne => absurd z₂ ne⟩
  · obtain ⟨E, R, bits, he, hr, outcome⟩ := pack_round (s₁ ^^ s₂) (quotient_input h₁ h₂)
    refine ⟨s₁ ^^ s₂, E, R, bits, he, hr, fun z => absurd (v₂ ▸ z) (positive m₂ e₂ h₂),
      fun _ => ⟨rfl, ?_⟩⟩
    rw [v₁, v₂]
    exact outcome

/-! ### Decimal conversion -/

/-- What rounding a value below half the smallest subnormal to zero guarantees. -/
theorem outcome_underflow {x : Rat} (nonneg : 0 ≤ x) (small : x < 2 ^ (-1075 : Int)) :
    Outcome x 0 0 := by
  have half : (2 : Rat) ^ (-1074 : Int) = 2 * 2 ^ (-1075 : Int) := by
    rw [show (-1074 : Int) = 1 + -1075 by omega, two_zpow_add, Rat.zpow_one]
  have p := two_zpow_pos (-1075)
  -- A nonzero float is at least the smallest subnormal, farther from `x` than zero.
  have far (F : Nat) (Ef : Int) (hF : 0 < F) (emin : -1074 ≤ Ef) :
      2 * 2 ^ (-1075 : Int) ≤ (F : Rat) * 2 ^ Ef := by
    rw [← half]
    have := two_zpow_le emin
    have : (1 : Rat) ≤ F := by exact_mod_cast hF
    have := Rat.mul_le_mul_of_nonneg_right this (Rat.le_of_lt (two_zpow_pos Ef))
    grind
  refine ⟨iff_of_true ?_ (by decide), fun _ => ⟨fun normal => ?_, fun F Ef _ emin hx => ?_,
    fun F Ef _ emin => ?_⟩⟩
  · rw [← midpoint_zpow, two_zpow_split (a := 1024) (b := 970) 54 rfl]
    have := two_zpow_lt (show (-1075 : Int) < 970 by omega)
    grind
  · have := two_zpow_le (show (-1075 : Int) ≤ -1022 by omega)
    exact absurd (Std.lt_of_lt_of_le small this) (Rat.not_lt.mpr normal)
  · rw [fieldsValue_zero]
    rcases Nat.eq_zero_or_pos F with F0 | F0
    · rw [hx, F0, Rat.natCast_ofNat (a := 0), Rat.zero_mul]
    · have := far F Ef F0 emin
      grind
  · rw [fieldsValue_zero]
    rcases Nat.eq_zero_or_pos F with F0 | F0
    · rw [F0, Rat.natCast_ofNat (a := 0), Rat.zero_mul]
      exact ⟨Rat.le_refl, fun _ ne => absurd rfl ne⟩
    · have := far F Ef F0 emin
      have diff : ((F : Rat) * 2 ^ Ef - x) * ((F : Rat) * 2 ^ Ef - x) - (0 - x) * (0 - x) =
          (F * 2 ^ Ef) * (F * 2 ^ Ef - 2 * x) := by grind
      have := Rat.mul_pos (show (0 : Rat) < F * 2 ^ Ef by grind)
        (show (0 : Rat) < F * 2 ^ Ef - 2 * x by grind)
      exact ⟨by grind, fun eq => by grind⟩

/-- Negating a value with exponent field 2047, an infinity or a NaN, keeps that field. -/
theorem neg_nonfinite (a : Float.Model) (top : a.toBits.toNat / 2 ^ 52 % 2048 = 2047) :
    a.neg.toBits.toNat / 2 ^ 52 % 2048 = 2047 := by
  have bv : a.toBits.toBitVec.toNat = a.toBits.toNat := rfl
  simp only [Float.Model.neg, Float.Model.pack, Float.Model.unpack, UInt64.toNat_ofBitVec]
  generalize a.toBits.toBitVec = b at bv
  obtain ⟨-, fe, -⟩ := fields b
  have exponent : unpackExponent (spec := .binary64) b = -1#11 :=
    BitVec.eq_of_toNat_eq (by rw [fe, bv]; exact top)
  simp only [UnpackedFloat.unpack, exponent, ite_true]
  split
  · simp only [UnpackedFloat.neg, UnpackedFloat.pack, packedInfinity, toNat_packComponents]
    exact exponent_field _ _ _ (BitVec.isLt _) (BitVec.isLt _)
  · simp only [UnpackedFloat.neg, UnpackedFloat.pack, packedNaN, toNat_packComponents]
    exact exponent_field _ _ _ (BitVec.isLt _) (BitVec.isLt _)

/-- The bits `ofScientific` gives `m * 10 ^ e`, negated when `negative`: a finite result has
that sign, and the fields have the guarantees of rounding `m * 10 ^ e`. -/
public theorem toNat_ofScientific (negative : Bool) (m : Nat) (e : Int) :
    ∃ S : Bool, ∃ E R : Nat,
      (if negative then (Float.Model.ofScientific m e).neg
        else Float.Model.ofScientific m e).toBits.toNat =
        (if S then 2 ^ 63 else 0) + E * 2 ^ 52 + R ∧ E < 2048 ∧ R < 2 ^ 52 ∧
      (E < 2047 → S = negative) ∧ Outcome ((m : Rat) * 10 ^ e) E R := by
  have model : ∃ E R : Nat, (Float.Model.ofScientific m e).toBits.toNat =
      (if false then 2 ^ 63 else 0) + E * 2 ^ 52 + R ∧ E < 2048 ∧ R < 2 ^ 52 ∧
      Outcome ((m : Rat) * 10 ^ e) E R := by
    rw [show (Float.Model.ofScientific m e).toBits.toNat =
        (UnpackedFloat.pack .binary64 (UnpackedFloat.ofScientific .binary64 m e)).toNat from
      UInt64.toNat_ofBitVec]
    rcases Nat.eq_zero_or_pos m with m0 | m0
    · subst m0
      rw [ofScientific_zero, Rat.natCast_ofNat (a := 0), Rat.zero_mul]
      exact ⟨0, 0, pack_zero false, by decide, by decide, outcome_zero⟩
    have nonneg : (0 : Rat) ≤ (m : Rat) * 10 ^ e :=
      Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.zpow_pos (by decide)))
    rcases ofScientific_cases (m := m) (e := e) (by omega) with ⟨big, eq⟩ | ⟨small, eq⟩ | ⟨n, t, a, input, eq⟩
    · rw [eq]
      refine ⟨2047, 0, pack_infinity false, by decide, by decide,
        iff_of_false (fun small => ?_) (by decide), fun h => absurd h (by decide)⟩
      rw [← midpoint_zpow] at small
      have := two_zpow_pos 970
      grind
    · rw [eq]
      exact ⟨0, 0, pack_zero false, by decide, by decide, outcome_underflow nonneg small⟩
    · rw [eq]
      exact pack_round false input
  obtain ⟨E, R, bits, he, hr, outcome⟩ := model
  cases negative
  · exact ⟨false, E, R, bits, he, hr, fun _ => rfl, outcome⟩
  · simp only [ite_true]
    by_cases finite : E < 2047
    · refine ⟨true, E, R, ?_, he, hr, fun _ => rfl, outcome⟩
      rw [toNat_neg _ (by rw [bits]; simp; omega), bits]
      simp
      omega
    · have top := neg_nonfinite _ (by rw [bits]; simp; omega)
      have lt := (Float.Model.ofScientific m e).neg.toBits.toNat_lt
      refine ⟨(Float.Model.ofScientific m e).neg.toBits.toNat / 2 ^ 63 != 0, 2047,
        (Float.Model.ofScientific m e).neg.toBits.toNat % 2 ^ 52, ?_, by decide, Nat.mod_lt _ (by decide),
        fun h => absurd h (by decide), ?_⟩
      · have := fields_sum _ lt
        generalize (Float.Model.ofScientific m e).neg.toBits.toNat = N at this top lt ⊢
        rw [show (2048 : Nat) = 2 ^ 11 from rfl] at top
        rw [top] at this
        by_cases high : N / 2 ^ 63 = 0
        · simp [high]
          omega
        · simp [high]
          omega
      · exact ⟨iff_of_false (fun small => finite (outcome.1.mp small)) (by decide),
          fun h => absurd h (by decide)⟩

end Lynx.Term.Rounding
