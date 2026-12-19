module

public import Lynx.Term
public import Lynx.Modules.Erlang.erlang.Guards

@[expose] public section

namespace Lynx.Term

/-- A float rounded down, or up when `up`, to an integral float, as
`math:floor/1` and `math:ceil/1` round it. The result keeps the input's sign when it is zero,
including ceil of a negative fraction and either rounding of negative zero. -/
public def integralFloat (up : Bool) (value : Term.FiniteFloat) : Except Exception Term :=
  -- At this exponent every binary64 value is already an integer. Returning
  -- its encoding avoids converting a potentially 1024-bit integer back again.
  if 1075 ≤ value.exponent.val then .ok (.float value)
  else
    let integer := if up then value.toRat.ceil else value.toRat.floor
    if integer = 0 then .ok (.float ⟨value.negative, 0, 0⟩)
    else
      match Term.FiniteFloat.ofInt integer with
      | some rounded => .ok (.float rounded)
      | none => .error (.error (.atom "badarith"))

/-- A number rounded down, or up when `up`, to an integral float. Integers are
converted to binary64 first, as `math:floor/1` and `math:ceil/1` convert them,
and other terms raise `badarg`. -/
public def integralNumber (up : Bool) : Term → Except Exception Term
  | .float value => integralFloat up value
  | .integer value =>
    match Term.FiniteFloat.ofInt value with
    | some converted => integralFloat up converted
    | none => .error (.error (.atom "badarith"))
  | _ => .error (.error (.atom "badarg"))

/-- An argument of a two-argument math function, converted to binary64 as
`math_call_2` in OTP's `erts/emulator/beam/erl_math.c` converts it: integers
that round beyond the largest finite binary64 raise `badarith`, and other terms
raise `badarg`. -/
public def mathFloat : Term → Except Exception Term
  | .float value => .ok (.float value)
  | .integer value =>
    match Term.FiniteFloat.ofInt value with
    | some converted => .ok (.float converted)
    | none => .error (.error (.atom "badarith"))
  | _ => .error (.error (.atom "badarg"))

/-- Whether a binary64 value is an integer, and then whether it is odd. -/
public def integerParity (value : Term.FiniteFloat) : Option Bool :=
  let mantissa := 2 ^ 52 + value.fraction.val
  if value.exponent.val = 0 then
    -- Zero, or a subnormal, which lies strictly between zero and one.
    if value.fraction.val = 0 then some Bool.false else none
  else if 1075 < value.exponent.val then some Bool.false
  else
    let shift := 1075 - value.exponent.val
    if mantissa % 2 ^ shift = 0 then some (mantissa / 2 ^ shift % 2 = 1) else none

/-- `pow(X, N)` of two binary64 values where the C standard fixes it, in Annex
F.10.4.4 of C17, which IEEE 754-2019 9.2.1 matches. For finite arguments it is
`1` for a zero exponent or a base of `+1`. For a zero base it is that zero for
a positive odd integer exponent, `+0` for another positive exponent, and
infinite for a negative one. It is NaN for a negative base and a fractional
exponent. OTP raises `badarith` for infinite and NaN results. The standard
leaves the accuracy of other results to the implementation, so this does not
return for them. -/
public def mathPow : Term → Term → Except Exception Term
  | .float base, .float exponent =>
    let one : Term.FiniteFloat := ⟨Bool.false, 1023, 0⟩
    if exponent.exponent.val = 0 ∧ exponent.fraction.val = 0 then .ok (.float one)
    else if base = one then .ok (.float one)
    else if base.exponent.val = 0 ∧ base.fraction.val = 0 then
      if exponent.negative then .error (.error (.atom "badarith"))
      else if integerParity exponent = some Bool.true then .ok (.float base)
      else .ok (.float ⟨Bool.false, 0, 0⟩)
    else if base.negative ∧ integerParity exponent = none then .error (.error (.atom "badarith"))
    else .error (Exception.exhaustedBy
      "math:pow/2 rounds as the platform's C library does, which Lean does not compute")
  | _, _ => .error (.error (.atom "badarg"))

/-- The square root of a binary64 value, as C's `sqrt()` computes it for
`math:sqrt/1`: correctly rounded (IEEE 754-2019 5.4.1), keeping the sign of
`-0.0`, and NaN below zero, which OTP raises as `badarith`. -/
public def sqrtFloat (value : Term.FiniteFloat) : Except Exception Term :=
  value.sqrt.elim (.error (.error (.atom "badarith"))) fun root => .ok (.float root)

/-- The square root of a number. Integers are converted to binary64 first, as
`math_call_1` in OTP's `erts/emulator/beam/erl_math.c` converts them: those that
round beyond the largest finite binary64 raise `badarith`, and other terms raise
`badarg`. -/
public def sqrtNumber : Term → Except Exception Term
  | .float value => sqrtFloat value
  | .integer value =>
    match Term.FiniteFloat.ofInt value with
    | some converted => sqrtFloat converted
    | none => .error (.error (.atom "badarith"))
  | _ => .error (.error (.atom "badarg"))

end Lynx.Term

namespace Erlang.math
open Lynx

/-- Round down to an integral float, preserving signed zero. Integer arguments
are converted to binary64 first, as in the Erlang math BIF. -/
public def «floor/1» (value : Term) : Except Exception Term :=
  Term.integralNumber false value

/-- Round up to an integral float, preserving signed zero. -/
public def «ceil/1» (value : Term) : Except Exception Term :=
  Term.integralNumber true value

/-- `X` raised to the power `N`, converting both to binary64, the first before
the second, as `math_call_2` does. OTP computes it with C's `pow()`, so this
returns where the C standard fixes the result (`Lynx.Term.mathPow`), and does
not return for the others, which the platform's C library rounds. -/
public def «pow/2» (base exponent : Term) : Except Exception Term :=
  match Term.mathFloat base with
  | .error exception => .error exception
  | .ok base =>
    match Term.mathFloat exponent with
    | .error exception => .error exception
    | .ok exponent => Term.mathPow base exponent

/-- The correctly rounded square root, converting integers to binary64 first.
Values below zero, but `-0.0`, raise `badarith`. -/
public def «sqrt/1» (value : Term) : Except Exception Term :=
  Term.sqrtNumber value

/-- How `floor/1` rounds a float: a float with no fractional bits is its own
`floor`, an integral value of zero keeps the float's sign, and others convert as
`float/1` converts them. -/
public theorem «floor/1_float» (value : Term.FiniteFloat) :
    «floor/1» (.float value) =
      if 1075 ≤ value.exponent.val then .ok (.float value)
      else if value.toRat.floor = 0 then .ok (.float ⟨value.negative, 0, 0⟩)
      else match Erlang.erlang.«float/1» (.integer value.toRat.floor) with
        | .ok rounded => .ok rounded
        | .error _ => .error (.error (.atom "badarith")) := by
  have unfolded : «floor/1» (.float value) =
      if 1075 ≤ value.exponent.val then .ok (.float value)
      else if value.toRat.floor = 0 then .ok (.float ⟨value.negative, 0, 0⟩)
      else match Term.FiniteFloat.ofInt value.toRat.floor with
        | some rounded => .ok (.float rounded)
        | none => .error (.error (.atom "badarith")) := rfl
  rw [unfolded]
  cases converted : Term.FiniteFloat.ofInt value.toRat.floor <;>
    simp only [Erlang.erlang.«float/1», converted] <;> rfl

public theorem «floor/1_large» (value : Term.FiniteFloat) (large : 1075 ≤ value.exponent.val) :
    «floor/1» (.float value) = .ok (.float value) := by simp [«floor/1_float», large]

/-- How `ceil/1` rounds a float: a float with no fractional bits is its own
`ceil`, an integral value of zero keeps the float's sign, and others convert as
`float/1` converts them. -/
public theorem «ceil/1_float» (value : Term.FiniteFloat) :
    «ceil/1» (.float value) =
      if 1075 ≤ value.exponent.val then .ok (.float value)
      else if value.toRat.ceil = 0 then .ok (.float ⟨value.negative, 0, 0⟩)
      else match Erlang.erlang.«float/1» (.integer value.toRat.ceil) with
        | .ok rounded => .ok rounded
        | .error _ => .error (.error (.atom "badarith")) := by
  have unfolded : «ceil/1» (.float value) =
      if 1075 ≤ value.exponent.val then .ok (.float value)
      else if value.toRat.ceil = 0 then .ok (.float ⟨value.negative, 0, 0⟩)
      else match Term.FiniteFloat.ofInt value.toRat.ceil with
        | some rounded => .ok (.float rounded)
        | none => .error (.error (.atom "badarith")) := rfl
  rw [unfolded]
  cases converted : Term.FiniteFloat.ofInt value.toRat.ceil <;>
    simp only [Erlang.erlang.«float/1», converted] <;> rfl

public theorem «ceil/1_large» (value : Term.FiniteFloat) (large : 1075 ≤ value.exponent.val) :
    «ceil/1» (.float value) = .ok (.float value) := by simp [«ceil/1_float», large]

/-- An integer converts as `float/1` converts it before its root is taken, but raises
`badarith` where `float/1` raises `badarg`. -/
public theorem «sqrt/1_integer» (value : Int) :
    «sqrt/1» (.integer value) =
      match Erlang.erlang.«float/1» (.integer value) with
      | .ok converted => «sqrt/1» converted
      | .error _ => .error (.error (.atom "badarith")) := by
  -- Splitting on the root, rather than reducing it, keeps the kernel and external
  -- checkers from evaluating it.
  cases converted : Term.FiniteFloat.ofInt value with
  | none =>
    simp only [«sqrt/1», Term.sqrtNumber, Erlang.erlang.«float/1», converted]
    rfl
  | some c =>
    cases root : c.sqrt <;>
      simp only [«sqrt/1», Term.sqrtNumber, Term.sqrtFloat, Erlang.erlang.«float/1», converted, root]

-- A float's root that returns, by what `FiniteFloat.sqrt` holds. Splitting on the
-- root, rather than reducing it, keeps the kernel and external checkers from
-- evaluating it.
private theorem sqrt_ok {value root : Term.FiniteFloat} :
    «sqrt/1» (.float value) = .ok (.float root) ↔ value.sqrt = some root := by
  rw [«sqrt/1», Term.sqrtNumber, Term.sqrtFloat]
  cases value.sqrt <;> simp [Option.elim]

/-- Both zeros are their own roots. -/
public theorem «sqrt/1_float_zero» (negative : Bool) :
    «sqrt/1» (.float ⟨negative, 0, 0⟩) = .ok (.float ⟨negative, 0, 0⟩) :=
  sqrt_ok.mpr (Term.FiniteFloat.sqrt_zero negative)

/-- A float has a root exactly when it is not below zero. -/
public theorem «sqrt/1_float_ok_iff» (value : Term.FiniteFloat) :
    (∃ root, «sqrt/1» (.float value) = .ok (.float root)) ↔ 0 ≤ value.toRat := by
  simp only [sqrt_ok]
  rw [← Option.isSome_iff_exists, ← Rat.not_lt, ← Term.FiniteFloat.sqrt_eq_none]
  cases value.sqrt <;> simp

/-- Floats below zero raise `badarith`. -/
public theorem «sqrt/1_float_error_iff» (value : Term.FiniteFloat) :
    «sqrt/1» (.float value) = .error (.error (.atom "badarith")) ↔ value.toRat < 0 := by
  rw [← Term.FiniteFloat.sqrt_eq_none, «sqrt/1», Term.sqrtNumber, Term.sqrtFloat]
  cases value.sqrt <;> simp [Option.elim]

/-- A root has the sign of its operand, and is zero only for a zero. -/
public theorem «sqrt/1_float_sign» {value root : Term.FiniteFloat}
    (h : «sqrt/1» (.float value) = .ok (.float root)) :
    root.negative = value.negative ∧ (root.toRat = 0 ↔ value.toRat = 0) :=
  Term.FiniteFloat.sqrt_sign (sqrt_ok.mp h)

/-- The root is the float nearest the square root of `value`, stated without the
square root: the midpoint of the root and any other nonnegative value is at most the
square root when that value is below the root, and at least the square root when it
is above. -/
public theorem «sqrt/1_float_nearest» {value root : Term.FiniteFloat}
    (h : «sqrt/1» (.float value) = .ok (.float root))
    (other : Term.FiniteFloat) (nonneg : 0 ≤ other.toRat) :
    (other.toRat < root.toRat →
      (other.toRat + root.toRat) * (other.toRat + root.toRat) ≤ 4 * value.toRat) ∧
    (root.toRat < other.toRat →
      4 * value.toRat ≤ (other.toRat + root.toRat) * (other.toRat + root.toRat)) :=
  Term.FiniteFloat.sqrt_nearest (sqrt_ok.mp h) other nonneg

/-- The root is within a relative `2 ^ -53` of the square root of `value`. -/
public theorem «sqrt/1_float_bounds» {value root : Term.FiniteFloat}
    (h : «sqrt/1» (.float value) = .ok (.float root)) :
    (2 ^ 53 - 1) * (2 ^ 53 - 1) * value.toRat ≤ 2 ^ 106 * (root.toRat * root.toRat) ∧
    2 ^ 106 * (root.toRat * root.toRat) ≤ (2 ^ 53 + 1) * (2 ^ 53 + 1) * value.toRat :=
  Term.FiniteFloat.sqrt_bounds (sqrt_ok.mp h)

/-- The root of the square of a float is that float. -/
public theorem «sqrt/1_float_exact» {value root : Term.FiniteFloat}
    (h : «sqrt/1» (.float value) = .ok (.float root))
    (other : Term.FiniteFloat) (nonneg : 0 ≤ other.toRat)
    (square : value.toRat = other.toRat * other.toRat) : root.toRat = other.toRat :=
  Term.FiniteFloat.sqrt_exact (sqrt_ok.mp h) other nonneg square

end Erlang.math

end
