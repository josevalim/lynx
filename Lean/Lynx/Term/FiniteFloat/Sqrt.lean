module

import all Lynx.Term.FiniteFloat.Rounding

/-! Facts about the square root in Lean's `Float.Model`. -/

namespace Lynx.Term.Rounding

open Float.Model Float.Model.UnpackedFloat

/-- The root of a finite value comes from `pack` and `unpack` of its bits. -/
theorem sqrt_ofBits (u : UInt64) (finite : u.toNat / 2 ^ 52 % 2048 < 2047) :
    (Float.Model.ofBits u).sqrt.toBits.toNat =
      (UnpackedFloat.pack .binary64 (UnpackedFloat.sqrt .binary64
        (UnpackedFloat.unpack .binary64 u.toBitVec))).toNat := by
  have ru := pack_unpack u.toBitVec finite
  show (UInt64.ofBitVec (UnpackedFloat.pack .binary64 (UnpackedFloat.sqrt .binary64
    (UnpackedFloat.unpack .binary64 (UInt64.ofBitVec (UnpackedFloat.pack .binary64
      (UnpackedFloat.unpack .binary64 u.toBitVec))).toBitVec)))).toNat = _
  simp only [ru, UInt64.toNat_ofBitVec]

/-- `sqrtCore` writes a positive operand `m * 2 ^ e` as `M * 2 ^ (2 * T)` with `M` of 105
or 106 bits, whose root has 53. -/
theorem sqrtCore_eq {m : Nat} {e : Int} (pos : 0 < m) (high : m < 2 ^ 53) (emin : -1074 ≤ e)
    (emax : e ≤ 971) :
    ∃ s : Nat, ∃ T : Int, e = 2 * T + s ∧ -589 ≤ T ∧ T ≤ 459 ∧
      2 ^ 104 ≤ m * 2 ^ s ∧ m * 2 ^ s < 2 ^ 106 ∧
      sqrtCore .binary64 m e = (Nat.sqrt (m * 2 ^ s), T,
        if m * 2 ^ s - Nat.sqrt (m * 2 ^ s) * Nat.sqrt (m * 2 ^ s) = 0 then .exact
        else .inexact (if m * 2 ^ s - Nat.sqrt (m * 2 ^ s) * Nat.sqrt (m * 2 ^ s) ≤
          Nat.sqrt (m * 2 ^ s) then .lt else .gt)) := by
  have log := (Nat.log2_lt (n := m) (k := 53) (by omega)).mpr high
  have lowBit := Nat.log2_self_le (n := m) (by omega)
  have highBit := Nat.lt_log2_self (n := m)
  have target : min (e.ediv 2) (Format.binary64.targetExponent ((totalExponent m e + 1).ediv 2)) =
      ((m.log2 : Int) + 1 + e + 1) / 2 - 53 := by
    simp only [Format.targetExponent, totalExponent, minExponent_binary64, Format.mantissaBits]
    show min (e / 2) (max (((m.log2 : Int) + 1 + e + 1) / 2 - ((1 + 52 : Nat) : Int)) (-1074)) = _
    omega
  have sum : 104 ≤ m.log2 + (e - 2 * (((m.log2 : Int) + 1 + e + 1) / 2 - 53)).toNat ∧
      m.log2 + (e - 2 * (((m.log2 : Int) + 1 + e + 1) / 2 - 53)).toNat ≤ 105 := by omega
  refine ⟨(e - 2 * (((m.log2 : Int) + 1 + e + 1) / 2 - 53)).toNat,
    ((m.log2 : Int) + 1 + e + 1) / 2 - 53, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · generalize (e - 2 * (((m.log2 : Int) + 1 + e + 1) / 2 - 53)).toNat = s at sum
    refine Nat.le_trans (Nat.pow_le_pow_right (by decide) sum.1) ?_
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ lowBit
  · generalize (e - 2 * (((m.log2 : Int) + 1 + e + 1) / 2 - 53)).toNat = s at sum
    refine Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right highBit (Nat.two_pow_pos s)) ?_
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · simp only [sqrtCore, target, Nat.shiftLeft_eq]

/-- An integer from `2 ^ 104` to below `2 ^ 106` has a 53-bit root. -/
theorem root_bounds {M : Nat} (low : 2 ^ 104 ≤ M) (high : M < 2 ^ 106) :
    2 ^ 52 ≤ M.sqrt ∧ M.sqrt < 2 ^ 53 := by
  have le := Nat.sqrt_le M
  have lt := Nat.lt_succ_sqrt M
  constructor
  · apply Nat.le_of_not_lt
    intro h
    have := Nat.mul_le_mul (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt h)
    rw [← Nat.pow_add] at this
    omega
  · apply Nat.lt_of_not_le
    intro h
    have := Nat.mul_le_mul h h
    rw [← Nat.pow_add] at this
    omega

/-- The second stage of rounding, when it leaves a nonzero mantissa. -/
theorem finish_shift (sign : Sign) (em : ExtendedMantissa) (e : Int)
    (nonzero : (shiftToTargetExponent .binary64 em.roundedMantissa e .exact).1.mantissa ≠ 0) :
    ∃ h, finish .binary64 sign em e =
      .finite sign (shiftToTargetExponent .binary64 em.roundedMantissa e .exact).1.mantissa
        (shiftToTargetExponent .binary64 em.roundedMantissa e .exact).2 h := by
  simp only [finish]
  generalize shiftToTargetExponent .binary64 em.roundedMantissa e .exact = p at nonzero
  obtain ⟨fem, fe⟩ := p
  simp only at nonzero ⊢
  rw [dite_eq_right nonzero]
  exact ⟨Nat.pos_of_ne_zero nonzero, rfl⟩

/-- A 53-bit mantissa rounds at its own exponent, renormalizing a carry into a 54th bit. -/
theorem round_root {r : Nat} {T : Int} {a : Accuracy} (low : 2 ^ 52 ≤ r) (high : r < 2 ^ 53)
    (tmin : -1074 ≤ T) :
    ∃ F k : Nat, ∃ h : 0 < F,
      roundWithAccuracy .binary64 .positive r T a = .finite .positive F (T + k) h ∧
      2 ^ 52 ≤ F ∧ F < 2 ^ 53 ∧ F * 2 ^ k = a.roundToNearestEven r ∧ k ≤ 1 := by
  have first : shiftToTargetExponent .binary64 r T a = (.ofMantissaAndAccuracy r a, T) := by
    have target := canonical_target (F := r) (E := T) (Or.inl ⟨low, high, tmin⟩)
    simp only [shiftToTargetExponent, shiftToExponent, target, Int.sub_self]
    rw [show Int.toNat 0 = 0 from rfl, Int.ofNat_zero, Int.add_zero]
    rfl
  have rounded : (ExtendedMantissa.ofMantissaAndAccuracy r a).roundedMantissa =
      a.roundToNearestEven r := by
    cases a with
    | exact => rfl
    | inexact o => cases o <;> rfl
  have bounds : r ≤ a.roundToNearestEven r ∧ a.roundToNearestEven r ≤ r + 1 := by
    cases a with
    | exact => simp [Accuracy.roundToNearestEven]
    | inexact o => cases o <;> simp [Accuracy.roundToNearestEven] <;> omega
  rw [roundWithAccuracy_finish, first]
  simp only
  generalize ExtendedMantissa.ofMantissaAndAccuracy r a = em at rounded
  rw [← rounded] at bounds ⊢
  clear rounded first
  have exponent := shift_exponent em.roundedMantissa T .exact
  have mantissa : (shiftToTargetExponent .binary64 em.roundedMantissa T .exact).1.mantissa =
      em.roundedMantissa /
        2 ^ ((shiftToTargetExponent .binary64 em.roundedMantissa T .exact).2 - T).toNat := by
    simp only [shiftToTargetExponent, shiftToExponent]
    rw [shift_mantissa, mantissa_ofMantissaAndAccuracy]
    congr 2
    omega
  have shape : (em.roundedMantissa.log2 = 52 ∧ em.roundedMantissa < 2 ^ 53) ∨
      (em.roundedMantissa.log2 = 53 ∧ em.roundedMantissa = 2 ^ 53) := by
    by_cases carry : em.roundedMantissa < 2 ^ 53
    · have a := (Nat.le_log2 (n := em.roundedMantissa) (k := 52) (by omega)).mpr (by omega)
      have b := (Nat.log2_lt (n := em.roundedMantissa) (k := 53) (by omega)).mpr carry
      exact Or.inl ⟨by omega, carry⟩
    · have eq : em.roundedMantissa = 2 ^ 53 := by omega
      exact Or.inr ⟨by rw [eq, Nat.log2_two_pow], eq⟩
  have value : (shiftToTargetExponent .binary64 em.roundedMantissa T .exact).1.mantissa *
        2 ^ ((shiftToTargetExponent .binary64 em.roundedMantissa T .exact).2 - T).toNat =
        em.roundedMantissa ∧
      2 ^ 52 ≤ (shiftToTargetExponent .binary64 em.roundedMantissa T .exact).1.mantissa ∧
      (shiftToTargetExponent .binary64 em.roundedMantissa T .exact).1.mantissa < 2 ^ 53 ∧
      ((shiftToTargetExponent .binary64 em.roundedMantissa T .exact).2 - T).toNat ≤ 1 := by
    rcases shape with ⟨log, carry⟩ | ⟨log, eq⟩
    · have : ((shiftToTargetExponent .binary64 em.roundedMantissa T .exact).2 - T).toNat = 0 := by
        omega
      rw [mantissa, this]
      simp only [Nat.pow_zero, Nat.div_one, Nat.mul_one]
      exact ⟨trivial, by omega, carry, by omega⟩
    · have : ((shiftToTargetExponent .binary64 em.roundedMantissa T .exact).2 - T).toNat = 1 := by
        omega
      rw [mantissa, this, eq]
      decide
  obtain ⟨h, eq⟩ := finish_shift .positive em T (by omega)
  rw [eq]
  exact ⟨_, _, h, finite_congr rfl (by omega), value.2.1, value.2.2.1, value.1, value.2.2.2⟩

/-- The root `r` of `M` and its rounding `n` bracket the root of `M`: the midpoint of `r`
and `n` is at most it, and `n` plus one half at least it. -/
theorem root_rounding (M : Nat) :
    let a : Accuracy := if M - M.sqrt * M.sqrt = 0 then .exact
      else .inexact (if M - M.sqrt * M.sqrt ≤ M.sqrt then .lt else .gt)
    M.sqrt ≤ a.roundToNearestEven M.sqrt ∧ a.roundToNearestEven M.sqrt ≤ M.sqrt + 1 ∧
      (M.sqrt + a.roundToNearestEven M.sqrt) * (M.sqrt + a.roundToNearestEven M.sqrt) ≤ 4 * M ∧
      4 * M ≤ (2 * a.roundToNearestEven M.sqrt + 1) * (2 * a.roundToNearestEven M.sqrt + 1) := by
  intro a
  simp only [a]
  have le := Nat.sqrt_le M
  have lt := Nat.lt_succ_sqrt M
  generalize M.sqrt = r at le lt ⊢
  have e1 : (r + r) * (r + r) = 4 * (r * r) := by grind
  have e2 : (2 * r + 1) * (2 * r + 1) = 4 * (r * r) + 4 * r + 1 := by grind
  have e3 : (r + (r + 1)) * (r + (r + 1)) = 4 * (r * r) + 4 * r + 1 := by grind
  have e4 : (2 * (r + 1) + 1) * (2 * (r + 1) + 1) = 4 * (r * r) + 12 * r + 9 := by grind
  have e5 : Nat.succ r * Nat.succ r = r * r + 2 * r + 1 := by grind
  split
  · simp only [Accuracy.roundToNearestEven]
    omega
  · split <;> simp only [Accuracy.roundToNearestEven] <;> omega

theorem square_le {a b : Rat} (nonneg : 0 ≤ a) (h : a ≤ b) : a * a ≤ b * b :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h nonneg)
    (Rat.mul_le_mul_of_nonneg_right h (Rat.le_trans nonneg h))

/-- The midpoint of `n * 2 ^ T` and a nonnegative binary64 value below it is at most the
root of `M * 2 ^ (2 * T)`, and the midpoint with one above it at least that root. -/
theorem nearest {x v f : Rat} {n low M F : Nat} {T Ef : Int}
    (hx : x = M * (2 ^ T * 2 ^ T)) (hv : v = n * 2 ^ T) (hf : f = F * 2 ^ Ef) (hF : F < 2 ^ 53)
    (big : 2 ^ 52 ≤ low) (hlow : low ≤ n) (hn : n ≤ low + 1)
    (below : (low + n) * (low + n) ≤ 4 * M) (above : 4 * M ≤ (2 * n + 1) * (2 * n + 1)) :
    (f < v → (f + v) * (f + v) ≤ 4 * x) ∧ (v < f → 4 * x ≤ (f + v) * (f + v)) := by
  have w := two_zpow_pos T
  have ww : 0 ≤ (2 : Rat) ^ T * 2 ^ T := Rat.le_of_lt (Rat.mul_pos w w)
  have fnonneg : 0 ≤ f := by
    rw [hf]
    exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (two_zpow_pos Ef))
  have vnonneg : 0 ≤ v := by
    rw [hv]
    exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt w)
  have scale (a b : Nat) (h : a ≤ b) : (a : Rat) * 2 ^ T ≤ b * 2 ^ T :=
    Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h) (Rat.le_of_lt w)
  have unscale (a b : Nat) (h : (a : Rat) * 2 ^ T < b * 2 ^ T) : a < b :=
    Nat.lt_of_not_le fun hle => Rat.lt_irrefl (Std.lt_of_lt_of_le h (scale b a hle))
  have floor : (2 : Rat) ^ (T + 52) ≤ low * 2 ^ T := by
    have : ((2 ^ 52 : Nat) : Rat) * 2 ^ T ≤ low * 2 ^ T := scale _ _ big
    rwa [natCast_two_pow, ← two_zpow_add, Int.add_comm] at this
  have square (a : Nat) :
      ((a : Rat) * 2 ^ T) * ((a : Rat) * 2 ^ T) = ((a * a : Nat) : Rat) * (2 ^ T * 2 ^ T) := by
    rw [Rat.natCast_mul]
    grind
  have fourx : 4 * x = ((4 * M : Nat) : Rat) * (2 ^ T * 2 ^ T) := by
    rw [hx, Rat.natCast_mul]
    grind
  constructor
  · intro lt
    have fle : f ≤ low * 2 ^ T := by
      by_cases g : (2 : Rat) ^ (T + 52) ≤ f
      · obtain ⟨k, hk⟩ := grid hF (hf ▸ g)
        rw [← hf] at hk
        rw [hk, hv] at lt
        rw [hk]
        exact scale _ _ (by have := unscale _ _ lt; omega)
      · exact Rat.le_of_lt (Std.lt_of_lt_of_le (Rat.not_le.mp g) floor)
    have sum : f + v ≤ ((low + n : Nat) : Rat) * 2 ^ T := by
      rw [hv, Rat.natCast_add, Rat.add_mul]
      exact Rat.add_le_add_right.mpr fle
    have := square_le (Rat.add_nonneg fnonneg vnonneg) sum
    rw [square] at this
    rw [fourx]
    exact Rat.le_trans this (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr below) ww)
  · intro lt
    have g : (2 : Rat) ^ (T + 52) ≤ f :=
      Rat.le_of_lt (Std.lt_of_le_of_lt (Rat.le_trans floor (hv ▸ scale _ _ hlow)) lt)
    obtain ⟨k, hk⟩ := grid hF (hf ▸ g)
    rw [← hf] at hk
    rw [hk, hv] at lt
    have more := unscale _ _ lt
    have sum : ((2 * n + 1 : Nat) : Rat) * 2 ^ T ≤ f + v := by
      have := scale (2 * n + 1) (k + n) (by omega)
      rw [hk, hv]
      rw [Rat.natCast_add k n, Rat.add_mul] at this
      exact this
    have := square_le (Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt w)) sum
    rw [square] at this
    rw [fourx]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr above) ww) this

/-- `n * 2 ^ T` is within a relative `2 ^ -53` of the root of `M * 2 ^ (2 * T)`. -/
theorem bounds {x v : Rat} {n low M : Nat} {T : Int}
    (hx : x = M * (2 ^ T * 2 ^ T)) (hv : v = n * 2 ^ T)
    (big : 2 ^ 52 ≤ low) (hlow : low ≤ n) (hn : n ≤ low + 1)
    (below : (low + n) * (low + n) ≤ 4 * M) (above : 4 * M ≤ (2 * n + 1) * (2 * n + 1)) :
    (2 ^ 53 - 1) * (2 ^ 53 - 1) * x ≤ 2 ^ 106 * (v * v) ∧
      2 ^ 106 * (v * v) ≤ (2 ^ 53 + 1) * (2 ^ 53 + 1) * x := by
  have lower : (2 ^ 53 - 1) * (2 ^ 53 - 1) * M ≤ 2 ^ 106 * (n * n) := by
    have step : (2 ^ 53 - 1) * (2 * n + 1) ≤ 2 ^ 54 * n := by omega
    have square := Nat.mul_self_le_mul_self step
    rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm (2 ^ 54)] at square
    have := Nat.mul_le_mul_left ((2 ^ 53 - 1) * (2 ^ 53 - 1)) above
    omega
  have upper : 2 ^ 106 * (n * n) ≤ (2 ^ 53 + 1) * (2 ^ 53 + 1) * M := by
    have step : 2 ^ 54 * n ≤ (2 ^ 53 + 1) * (low + n) := by omega
    have square := Nat.mul_self_le_mul_self step
    rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm (2 ^ 53 + 1)] at square
    have := Nat.mul_le_mul_left ((2 ^ 53 + 1) * (2 ^ 53 + 1)) below
    omega
  have ww : 0 ≤ (2 : Rat) ^ T * 2 ^ T :=
    Rat.le_of_lt (Rat.mul_pos (two_zpow_pos T) (two_zpow_pos T))
  have minus : (((2 ^ 53 - 1 : Nat) : Rat)) = 2 ^ 53 - 1 := by
    have : ((2 ^ 53 - 1 : Nat) : Rat) + 1 = 2 ^ 53 := by
      rw [← Rat.natCast_ofNat (a := 1), ← Rat.natCast_add, Nat.sub_add_cancel Nat.one_le_two_pow,
        Rat.natCast_pow, Rat.natCast_ofNat]
    grind
  have powers : (((2 ^ 106 : Nat)) : Rat) = 2 ^ 106 := by
    rw [Rat.natCast_pow, Rat.natCast_ofNat]
  have plus : (((2 ^ 53 + 1 : Nat)) : Rat) = 2 ^ 53 + 1 := by
    rw [Rat.natCast_add, Rat.natCast_pow, Rat.natCast_ofNat, Rat.natCast_ofNat (a := 1)]
  have lower := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr lower) ww
  have upper := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr upper) ww
  simp only [Rat.natCast_mul, minus, powers, plus] at lower upper
  rw [hx, hv]
  constructor
  · grind
  · grind

/-- Both zeros are their own roots. -/
public theorem toNat_sqrt_zero {n : Nat} {negative : Bool}
    (bits : n = (if negative then 2 ^ 63 else 0) + 0 * 2 ^ 52 + 0) :
    (Float.Model.ofBits (UInt64.ofNat n)).sqrt.toBits.toNat = n := by
  obtain ⟨eq, finite⟩ := toNat_fields bits (by decide) (by decide)
  rw [sqrt_ofBits _ finite]
  have zero := (unpack_fields (b := (UInt64.ofNat n).toBitVec) (eq.trans bits) (by decide)
    (by decide)).1 rfl rfl
  rw [zero]
  show (UnpackedFloat.pack .binary64 (.zero _)).toNat = n
  rw [← zero, pack_unpack _ (by rw [UInt64.toNat_toBitVec]; exact finite), eq]

/-- Values below zero have a NaN root, whose exponent field is 2047. -/
public theorem toNat_sqrt_negative {n E R : Nat} {negative : Bool}
    (bits : n = (if negative then 2 ^ 63 else 0) + E * 2 ^ 52 + R) (sign : negative = true)
    (he : E < 2047) (hr : R < 2 ^ 52) (nonzero : 0 < E ∨ 0 < R) :
    (Float.Model.ofBits (UInt64.ofNat n)).sqrt.toBits.toNat / 2 ^ 52 % 2048 = 2047 := by
  obtain ⟨eq, finite⟩ := toNat_fields bits he hr
  rw [sqrt_ofBits _ finite]
  obtain ⟨-, subnormal, normal⟩ :=
    unpack_fields (b := (UInt64.ofNat n).toBitVec) (eq.trans bits) he hr
  subst sign
  have nan : UnpackedFloat.sqrt .binary64
      (UnpackedFloat.unpack .binary64 (UInt64.ofNat n).toBitVec) = .notANumber := by
    rcases Nat.eq_zero_or_pos E with e0 | e0
    · rw [subnormal e0 (by omega)]
      rfl
    · rw [normal e0 (by omega)]
      rfl
  rw [nan]
  decide

/-- A positive value has a positive normal root, the binary64 value nearest its square root,
which is within a relative `2 ^ -53` of it. Nearest is stated without the square root: the
midpoint of the root and any nonnegative binary64 value below it is at most the square root,
and the midpoint with one above it at least the square root. -/
public theorem toNat_sqrt_positive {n E R : Nat} {negative : Bool}
    (bits : n = (if negative then 2 ^ 63 else 0) + E * 2 ^ 52 + R) (sign : negative = false)
    (he : E < 2047) (hr : R < 2 ^ 52) (nonzero : 0 < E ∨ 0 < R) :
    ∃ E' R' : Nat, (Float.Model.ofBits (UInt64.ofNat n)).sqrt.toBits.toNat = E' * 2 ^ 52 + R' ∧
      0 < E' ∧ E' < 2047 ∧ R' < 2 ^ 52 ∧
      ∀ x v : Rat, (E = 0 → x = R * 2 ^ (-1074 : Int)) →
        (0 < E → x = ((2 ^ 52 + R : Nat) : Rat) * 2 ^ ((E : Int) - 1075)) →
        v = ((2 ^ 52 + R' : Nat) : Rat) * 2 ^ ((E' : Int) - 1075) →
        (∀ (f : Rat) (F : Nat) (Ef : Int), F < 2 ^ 53 → f = F * 2 ^ Ef →
          (f < v → (f + v) * (f + v) ≤ 4 * x) ∧ (v < f → 4 * x ≤ (f + v) * (f + v))) ∧
        (2 ^ 53 - 1) * (2 ^ 53 - 1) * x ≤ 2 ^ 106 * (v * v) ∧
        2 ^ 106 * (v * v) ≤ (2 ^ 53 + 1) * (2 ^ 53 + 1) * x := by
  obtain ⟨eq, finite⟩ := toNat_fields bits he hr
  rw [sqrt_ofBits _ finite]
  obtain ⟨-, subnormal, normal⟩ :=
    unpack_fields (b := (UInt64.ofNat n).toBitVec) (eq.trans bits) he hr
  subst sign
  have operand : ∃ m e h, UnpackedFloat.unpack .binary64 (UInt64.ofNat n).toBitVec =
      .finite .positive m e h ∧ m < 2 ^ 53 ∧ -1074 ≤ e ∧ e ≤ 971 ∧
      ∀ x : Rat, (E = 0 → x = R * 2 ^ (-1074 : Int)) →
        (0 < E → x = ((2 ^ 52 + R : Nat) : Rat) * 2 ^ ((E : Int) - 1075)) → x = m * 2 ^ e := by
    rcases Nat.eq_zero_or_pos E with e0 | e0
    · exact ⟨R, -1074, by omega, subnormal e0 (by omega), by omega, by omega, by omega,
        fun x hx _ => hx e0⟩
    · exact ⟨2 ^ 52 + R, (E : Int) - 1075, by omega, normal e0 (by omega), by omega, by omega,
        by omega, fun x _ hx => by rw [hx e0, Rat.natCast_add, Rat.natCast_pow, Rat.natCast_ofNat]⟩
  obtain ⟨m, e, h, unpacked, mhigh, emin, emax, value⟩ := operand
  rw [unpacked]
  obtain ⟨s, T, split, tmin, tmax, Mlow, Mhigh, core⟩ := sqrtCore_eq h mhigh emin emax
  have root : UnpackedFloat.sqrt .binary64 (.finite .positive m e h) =
      roundWithAccuracy .binary64 .positive (sqrtCore .binary64 m e).1 (sqrtCore .binary64 m e).2.1
        (sqrtCore .binary64 m e).2.2 := rfl
  rw [root, core]
  dsimp only
  have facts := root_rounding (m * 2 ^ s)
  simp only at facts
  generalize (if m * 2 ^ s - (m * 2 ^ s).sqrt * (m * 2 ^ s).sqrt = 0 then Accuracy.exact
    else .inexact (if m * 2 ^ s - (m * 2 ^ s).sqrt * (m * 2 ^ s).sqrt ≤ (m * 2 ^ s).sqrt then .lt
      else .gt)) = a at facts ⊢
  obtain ⟨rlow, rhigh⟩ := root_bounds Mlow Mhigh
  obtain ⟨F, k, hF, rounded, Flow, Fhigh, Fvalue, kle⟩ :=
    round_root (T := T) (a := a) rlow rhigh (by omega)
  rw [rounded, pack_normal hF Flow Fhigh (by omega) (by omega)]
  refine ⟨(T + k + 1075).toNat, F - 2 ^ 52, rfl, by omega, by omega, by omega, ?_⟩
  intro x v hsub hnorm hv
  have hx : x = ((m * 2 ^ s : Nat) : Rat) * (2 ^ T * 2 ^ T) := by
    rw [value x hsub hnorm, Rat.natCast_mul, natCast_two_pow, Rat.mul_assoc, ← two_zpow_add,
      ← two_zpow_add, split]
    congr 2
    omega
  have hv' : v = (a.roundToNearestEven (m * 2 ^ s).sqrt : Nat) * 2 ^ T := by
    rw [hv, ← Fvalue, Rat.natCast_mul, natCast_two_pow, Rat.mul_assoc, ← two_zpow_add,
      show 2 ^ 52 + (F - 2 ^ 52) = F by omega]
    congr 2
    omega
  obtain ⟨nlow, nhigh, below, above⟩ := facts
  exact ⟨fun _ _ _ hF hf => nearest hx hv' hf hF rlow nlow nhigh below above,
    bounds hx hv' rlow nlow nhigh below above⟩

end Lynx.Term.Rounding
