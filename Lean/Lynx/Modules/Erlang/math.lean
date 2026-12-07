module

public import Lynx.Term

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

/-- How `floor/1` rounds a float. Proofs use this rather than unfold `floor/1`. -/
public theorem floor_float (value : Term.FiniteFloat) :
    «floor/1» (.float value) =
      if 1075 ≤ value.exponent.val then .ok (.float value)
      else if value.toRat.floor = 0 then .ok (.float ⟨value.negative, 0, 0⟩)
      else match Term.FiniteFloat.ofInt value.toRat.floor with
        | some rounded => .ok (.float rounded)
        | none => .error (.error (.atom "badarith")) := by rfl

/-- How `ceil/1` rounds a float. Proofs use this rather than unfold `ceil/1`. -/
public theorem ceil_float (value : Term.FiniteFloat) :
    «ceil/1» (.float value) =
      if 1075 ≤ value.exponent.val then .ok (.float value)
      else if value.toRat.ceil = 0 then .ok (.float ⟨value.negative, 0, 0⟩)
      else match Term.FiniteFloat.ofInt value.toRat.ceil with
        | some rounded => .ok (.float rounded)
        | none => .error (.error (.atom "badarith")) := by rfl

public theorem floor_large (value : Term.FiniteFloat) (large : 1075 ≤ value.exponent.val) :
    «floor/1» (.float value) = .ok (.float value) := by simp [floor_float, large]

public theorem ceil_large (value : Term.FiniteFloat) (large : 1075 ≤ value.exponent.val) :
    «ceil/1» (.float value) = .ok (.float value) := by simp [ceil_float, large]

end Erlang.math

end
