module

import all Lynx.Modules.Erlang.math
import all Lynx.Term.FiniteFloat
meta import LynxTest.ProofAudit

namespace LynxTest.Modules.Math
open Lynx

theorem floor_signed_zero (negative : Bool) :
    Erlang.math.«floor/1» (.float ⟨negative, 0, 0⟩) = .ok (.float ⟨negative, 0, 0⟩) := by
  simp [Erlang.math.floor_float, Term.FiniteFloat.toRat, Term.FiniteFloat.magnitude, Rat.floor]

theorem ceil_signed_zero (negative : Bool) :
    Erlang.math.«ceil/1» (.float ⟨negative, 0, 0⟩) = .ok (.float ⟨negative, 0, 0⟩) := by
  simp [Erlang.math.ceil_float, Term.FiniteFloat.toRat, Term.FiniteFloat.magnitude, Rat.ceil]

theorem floor_unit_interval (value : Term.FiniteFloat)
    (lower : (0 : Rat) ≤ value.toRat) (upper : value.toRat < 1) :
    Erlang.math.«floor/1» (.float value) = .ok (.float ⟨value.negative, 0, 0⟩) := by
  have lo : 0 ≤ value.toRat.floor := Rat.le_floor_iff.mpr (by simpa using lower)
  have hi : value.toRat.floor < 1 := Rat.floor_lt_iff.mpr (by simpa using upper)
  have rounded : value.toRat.floor = 0 := by omega
  by_cases large : 1075 ≤ value.exponent.val
  · obtain ⟨n, exact⟩ := Term.FiniteFloat.toRat_integral_of_exponent value large
    have integer : value.toRat.floor = n := by simp [exact]
    have zero : n = 0 := by omega
    have valueZero : value.toRat = 0 := by simpa [zero] using exact
    have fields := (Term.FiniteFloat.toRat_eq_zero value).mp valueZero
    omega
  · simp [Erlang.math.floor_float, large, rounded]

theorem ceil_negative_unit_interval (value : Term.FiniteFloat)
    (lower : (-1 : Rat) < value.toRat) (upper : value.toRat ≤ 0) :
    Erlang.math.«ceil/1» (.float value) = .ok (.float ⟨value.negative, 0, 0⟩) := by
  have lo : -1 < value.toRat.ceil := Rat.lt_ceil_iff.mpr (by simpa using lower)
  have hi : value.toRat.ceil ≤ 0 := Rat.ceil_le_iff.mpr (by simpa using upper)
  have rounded : value.toRat.ceil = 0 := by omega
  by_cases large : 1075 ≤ value.exponent.val
  · obtain ⟨n, exact⟩ := Term.FiniteFloat.toRat_integral_of_exponent value large
    have integer : value.toRat.ceil = n := by simp [exact]
    have zero : n = 0 := by omega
    have valueZero : value.toRat = 0 := by simpa [zero] using exact
    have fields := (Term.FiniteFloat.toRat_eq_zero value).mp valueZero
    omega
  · simp [Erlang.math.ceil_float, large, rounded]

theorem large_values_are_fixed_and_integral (value : Term.FiniteFloat)
    (large : 1075 ≤ value.exponent.val) :
    Erlang.math.«floor/1» (.float value) = .ok (.float value) ∧
    Erlang.math.«ceil/1» (.float value) = .ok (.float value) ∧
    (value.toRat.floor : Rat) = value.toRat ∧ (value.toRat.ceil : Rat) = value.toRat := by
  obtain ⟨n, exact⟩ := Term.FiniteFloat.toRat_integral_of_exponent value large
  simp [Erlang.math.floor_large value large, Erlang.math.ceil_large value large, exact]

/-- `2 ^ 1024`, a power of two beyond binary64, written out because `cbv`
unfolds `^` one step at a time. -/
private def beyond : Int :=
  179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767893424865485276302219601246094119453082952085005768838150682342462881473913110540827237163350510684586298239947245938479716304835356329624224137216

/-- `pow/2` converts its arguments in order, raising `badarg` for other terms,
and does not return where the C standard leaves the result to the C library. -/
theorem pow_arguments :
    Erlang.math.«pow/2» (.atom "a") (.integer beyond) = .error (.error (.atom "badarg")) ∧
    Erlang.math.«pow/2» (.float ⟨false, 1024, 0⟩) (.atom "a") = .error (.error (.atom "badarg")) ∧
    Erlang.math.«pow/2» (.integer 2) (.integer 10) = .error .exhausted ∧
    Erlang.math.«pow/2» (.float ⟨true, 1024, 0⟩) (.float ⟨false, 1024, 0⟩) = .error .exhausted := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cbv

/-- A zero exponent gives `1.0` for any base (C17 F.10.4.4). -/
theorem pow_zero_exponent (base : Term.FiniteFloat) (negative : Bool) :
    Erlang.math.«pow/2» (.float base) (.float ⟨negative, 0, 0⟩) = .ok (.float ⟨false, 1023, 0⟩) := by
  simp [Erlang.math.«pow/2», Term.mathFloat, Term.mathPow]

/-- A base of `+1` gives `1.0` for any exponent (C17 F.10.4.4). -/
theorem pow_one_base (exponent : Term.FiniteFloat) :
    Erlang.math.«pow/2» (.float ⟨false, 1023, 0⟩) (.float exponent) = .ok (.float ⟨false, 1023, 0⟩) := by
  simp only [Erlang.math.«pow/2», Term.mathFloat, Term.mathPow]
  split <;> simp

/-- A zero base gives a zero keeping its sign for a positive odd integer
exponent, `+0.0` for another positive one, and `badarith` for a negative one,
where C's result is infinite. A negative base and a fractional exponent raise
`badarith`, where C's result is NaN (C17 F.10.4.4). -/
theorem pow_zero_and_negative_bases :
    -- -0.0 ^ 3.0 and -0.0 ^ 2.0
    Erlang.math.«pow/2» (.float ⟨true, 0, 0⟩) (.float ⟨false, 1024, 2 ^ 51⟩) =
      .ok (.float ⟨true, 0, 0⟩) ∧
    Erlang.math.«pow/2» (.float ⟨true, 0, 0⟩) (.float ⟨false, 1024, 0⟩) =
      .ok (.float ⟨false, 0, 0⟩) ∧
    -- -0.0 ^ (2 ^ 53 - 1), an odd integer, and -0.0 ^ 0.5
    Erlang.math.«pow/2» (.float ⟨true, 0, 0⟩) (.float ⟨false, 1075, 2 ^ 52 - 1⟩) =
      .ok (.float ⟨true, 0, 0⟩) ∧
    Erlang.math.«pow/2» (.float ⟨true, 0, 0⟩) (.float ⟨false, 1022, 0⟩) =
      .ok (.float ⟨false, 0, 0⟩) ∧
    -- 0 ^ -1 and -2.5 ^ 0.5
    Erlang.math.«pow/2» (.integer 0) (.integer (-1)) = .error (.error (.atom "badarith")) ∧
    Erlang.math.«pow/2» (.float ⟨true, 1024, 2 ^ 50⟩) (.float ⟨false, 1022, 0⟩) =
      .error (.error (.atom "badarith")) ∧
    -- -0.0 ^ (2 ^ 53 + 2) and -0.0 ^ 5.0e-324, positive but not odd integers
    Erlang.math.«pow/2» (.float ⟨true, 0, 0⟩) (.float ⟨false, 1076, 1⟩) =
      .ok (.float ⟨false, 0, 0⟩) ∧
    Erlang.math.«pow/2» (.float ⟨true, 0, 0⟩) (.float ⟨false, 0, 1⟩) =
      .ok (.float ⟨false, 0, 0⟩) ∧
    -- +0.0 ^ 3.0 and -0.0 ^ -3.0, an odd negative exponent
    Erlang.math.«pow/2» (.float ⟨false, 0, 0⟩) (.float ⟨false, 1024, 2 ^ 51⟩) =
      .ok (.float ⟨false, 0, 0⟩) ∧
    Erlang.math.«pow/2» (.float ⟨true, 0, 0⟩) (.float ⟨true, 1024, 2 ^ 51⟩) =
      .error (.error (.atom "badarith")) ∧
    -- -2.5 ^ 2.0 is left to the C library
    Erlang.math.«pow/2» (.float ⟨true, 1024, 2 ^ 50⟩) (.float ⟨false, 1024, 0⟩) =
      .error .exhausted := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cbv

/-- `2 ^ 1024 - 2 ^ 970`, the smallest integer that rounds beyond the largest
finite binary64. -/
private def rounding : Int :=
  179769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497792

/-- Integers that round beyond binary64 raise `badarith`, the first argument
before the second, and one below them converts. `cbv` recurses too deeply
converting them, which the kernel does not. -/
theorem pow_overflow :
    (Erlang.math.«pow/2» (.integer beyond) (.atom "a") matches .error (.error (.atom "badarith"))) ∧
    (Erlang.math.«pow/2» (.integer 2) (.integer (-beyond)) matches
      .error (.error (.atom "badarith"))) ∧
    (Erlang.math.«pow/2» (.integer rounding) (.integer 0) matches
      .error (.error (.atom "badarith"))) ∧
    (Erlang.math.«pow/2» (.integer (rounding - 1)) (.integer 0) matches
      .ok (.float ⟨false, 1023, 0⟩)) := by
  decide +kernel

/-- `sqrt/1` keeps the sign of either zero, and raises `badarith` below zero,
for the smallest subnormal as for integers, and `badarg` for other terms. -/
theorem sqrt_signs :
    (Erlang.math.«sqrt/1» (.float ⟨false, 0, 0⟩) matches .ok (.float ⟨false, 0, 0⟩)) ∧
    (Erlang.math.«sqrt/1» (.float ⟨true, 0, 0⟩) matches .ok (.float ⟨true, 0, 0⟩)) ∧
    (Erlang.math.«sqrt/1» (.integer 0) matches .ok (.float ⟨false, 0, 0⟩)) ∧
    (Erlang.math.«sqrt/1» (.float ⟨true, 0, 1⟩) matches .error (.error (.atom "badarith"))) ∧
    (Erlang.math.«sqrt/1» (.float ⟨true, 1023, 0⟩) matches .error (.error (.atom "badarith"))) ∧
    (Erlang.math.«sqrt/1» (.integer (-1)) matches .error (.error (.atom "badarith"))) ∧
    (Erlang.math.«sqrt/1» (.atom "a") matches .error (.error (.atom "badarg"))) := by
  decide +kernel

/-- Roots of exact squares are exact, for floats and for integers, and others
round to nearest, as OTP 29 computes them: `2.0`, and `2 ^ 53 + 1`, which rounds
to `2 ^ 53` before its root is taken. Next to `1.0` the roots lie within
`2 ^ -105` of the midpoint between two floats. -/
theorem sqrt_rounding :
    (Erlang.math.«sqrt/1» (.float ⟨false, 1023, 0⟩) matches .ok (.float ⟨false, 1023, 0⟩)) ∧
    (Erlang.math.«sqrt/1» (.float ⟨false, 1025, 0⟩) matches .ok (.float ⟨false, 1024, 0⟩)) ∧
    (Erlang.math.«sqrt/1» (.float ⟨false, 1021, 0⟩) matches .ok (.float ⟨false, 1022, 0⟩)) ∧
    (Erlang.math.«sqrt/1» (.integer 16) matches .ok (.float ⟨false, 1025, 0⟩)) ∧
    (Erlang.math.«sqrt/1» (.float ⟨false, 1024, 0⟩) matches
      .ok (.float ⟨false, 1023, 1865452045155277⟩)) ∧
    (Erlang.math.«sqrt/1» (.integer 2) matches .ok (.float ⟨false, 1023, 1865452045155277⟩)) ∧
    (Erlang.math.«sqrt/1» (.integer 9007199254740993) matches
      .ok (.float ⟨false, 1049, 1865452045155277⟩)) ∧
    (Erlang.math.«sqrt/1» (.float ⟨false, 1023, 1⟩) matches .ok (.float ⟨false, 1023, 0⟩)) ∧
    (Erlang.math.«sqrt/1» (.float ⟨false, 1023, 2⟩) matches .ok (.float ⟨false, 1023, 1⟩)) ∧
    (Erlang.math.«sqrt/1» (.float ⟨false, 1022, 2 ^ 52 - 1⟩) matches
      .ok (.float ⟨false, 1022, 4503599627370495⟩)) ∧
    (Erlang.math.«sqrt/1» (.float ⟨false, 1024, 2 ^ 52 - 1⟩) matches
      .ok (.float ⟨false, 1023, 4503599627370495⟩)) ∧
    (Erlang.math.«sqrt/1» (.float ⟨false, 1025, 1⟩) matches .ok (.float ⟨false, 1024, 0⟩)) := by
  decide +kernel

/-- The extremes: the smallest subnormal, the largest subnormal, the smallest
normal and the largest finite float, `1.0e300`, and integers that round to the
largest finite float or beyond it. -/
theorem sqrt_extremes :
    (Erlang.math.«sqrt/1» (.float ⟨false, 0, 1⟩) matches .ok (.float ⟨false, 486, 0⟩)) ∧
    (Erlang.math.«sqrt/1» (.float ⟨false, 0, 2 ^ 52 - 1⟩) matches
      .ok (.float ⟨false, 511, 4503599627370495⟩)) ∧
    (Erlang.math.«sqrt/1» (.float ⟨false, 1, 0⟩) matches .ok (.float ⟨false, 512, 0⟩)) ∧
    (Erlang.math.«sqrt/1» (.float ⟨false, 2046, 2 ^ 52 - 1⟩) matches
      .ok (.float ⟨false, 1534, 4503599627370495⟩)) ∧
    (Erlang.math.«sqrt/1» (.float ⟨false, 2019, 2221273467876764⟩) matches
      .ok (.float ⟨false, 1521, 999684479948463⟩)) ∧
    (Erlang.math.«sqrt/1» (.integer (rounding - 1)) matches
      .ok (.float ⟨false, 1534, 4503599627370495⟩)) ∧
    (Erlang.math.«sqrt/1» (.integer rounding) matches .error (.error (.atom "badarith"))) ∧
    (Erlang.math.«sqrt/1» (.integer beyond) matches .error (.error (.atom "badarith"))) := by
  decide +kernel

/-- The root of a square is exact, through the public lemmas rather than evaluation. -/
theorem sqrt_square (value root : Term.FiniteFloat) (h : value.sqrt = some root)
    (other : Term.FiniteFloat) (nonneg : 0 ≤ other.toRat)
    (square : value.toRat = other.toRat * other.toRat) :
    Erlang.math.«sqrt/1» (.float value) = .ok (.float root) ∧ root.toRat = other.toRat := by
  refine ⟨by simp [Erlang.math.sqrt_float, h], Term.FiniteFloat.sqrt_exact h other nonneg square⟩

/-- Roots through the public lemmas rather than evaluation: values below zero
raise `badarith`, but not negative zero, whose root is itself; other roots
keep the sign of the value and are zero only for zero; and a root lies within
a relative `2 ^ -53` of the square root, which rules out `1.0` for `2.0`. -/
theorem sqrt_lemmas (negative : Bool) (value root : Term.FiniteFloat) :
    (value.toRat < 0 → Erlang.math.«sqrt/1» (.float value) = .error (.error (.atom "badarith"))) ∧
    Erlang.math.«sqrt/1» (.float ⟨negative, 0, 0⟩) = .ok (.float ⟨negative, 0, 0⟩) ∧
    (value.sqrt = some root → value.toRat ≠ 0 → root.negative = value.negative ∧ root.toRat ≠ 0) ∧
    Erlang.math.«sqrt/1» (.float ⟨false, 1024, 0⟩) ≠ .ok (.float ⟨false, 1023, 0⟩) := by
  refine ⟨fun below => ?_, ?_, fun h nonzero => ?_, fun rooted => ?_⟩
  · rw [Erlang.math.sqrt_float, (Term.FiniteFloat.sqrt_eq_none value).mpr below]
  · rw [Erlang.math.sqrt_float, Term.FiniteFloat.sqrt_zero]
  · obtain ⟨sign, zero⟩ := Term.FiniteFloat.sqrt_sign h
    exact ⟨sign, fun rootZero => nonzero (zero.mp rootZero)⟩
  · rw [Erlang.math.sqrt_float] at rooted
    cases h : (⟨false, 1024, 0⟩ : Term.FiniteFloat).sqrt with
    | none => simp [h] at rooted
    | some r =>
      simp only [h, Except.ok.injEq, Term.float.injEq] at rooted
      subst rooted
      exact absurd (Term.FiniteFloat.sqrt_bounds h).1 (by decide +kernel)

end LynxTest.Modules.Math

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.Modules.Math
  LynxTest.ProofAudit.checkModule `Lynx.Modules.Erlang.math
