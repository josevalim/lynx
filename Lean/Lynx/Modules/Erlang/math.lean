module

public import Lynx.Term

namespace Lynx.Term

/-- A float rounded down, or up when `up`, to an integral float, as
`math:floor/1` and `math:ceil/1` round it. The result keeps the input's sign when it is zero,
including ceil of a negative fraction and either rounding of negative zero. -/
@[expose] public def integralFloat (up : Bool) (value : Term.FiniteFloat) : Except Exception Term :=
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
@[expose] public def integralNumber (up : Bool) : Term → Except Exception Term
  | .float value => integralFloat up value
  | .integer value =>
    match Term.FiniteFloat.ofInt value with
    | some converted => integralFloat up converted
    | none => .error (.error (.atom "badarith"))
  | _ => .error (.error (.atom "badarg"))

end Lynx.Term

namespace Erlang.math
open Lynx

/-- Round down to an integral float, preserving signed zero. Integer arguments
are converted to binary64 first, as in the Erlang math BIF. -/
@[expose] public def «floor/1» (value : Term) : Except Exception Term :=
  Term.integralNumber false value

/-- Round up to an integral float, preserving signed zero. -/
@[expose] public def «ceil/1» (value : Term) : Except Exception Term :=
  Term.integralNumber true value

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
