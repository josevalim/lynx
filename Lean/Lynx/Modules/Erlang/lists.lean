module

public import Lynx.Term

@[expose] public section

namespace Lynx.Term

/-- The key that `keyfind/3` compares a tuple's element against. For a
small-integer key against a float element, OTP compares the key rounded to
binary64, so an element can match an integer it differs from exactly. -/
public def keyComparison (key element : Term) : Term :=
  match key, element with
  | .integer n, .float _ =>
    if -(2 ^ 59) ≤ n ∧ n < 2 ^ 59 then
      match Term.FiniteFloat.ofInt n with
      | some value => .float value
      | none => .integer n
    else .integer n
  | _, _ => key

end Lynx.Term

namespace Erlang.lists
open Lynx

/-- Reverse a proper list onto an arbitrary tail, or raise `badarg`. -/
def «reverse/2» : Term → Term → Except Exception Term
  | .nil, tail => .ok tail
  | .cons head rest, tail => «reverse/2» rest (.cons head tail)
  | _, _ => .error (.error (.atom "badarg"))

/-- Test membership by exact equality, returning at the first match. Reaching an
improper tail or a non-list raises `badarg`. -/
def «member/2» : Term → Term → Except Exception Term
  | _, .nil => .ok Term.false
  | element, .cons head tail =>
    if Term.equalExact (Term.fuel element head) element head then .ok Term.true else «member/2» element tail
  | _, _ => .error (.error (.atom "badarg"))

/-- The first tuple whose element at a position compares equal to a key, or
`false`. Elements that are not tuples, or are shorter, are skipped. OTP's 64-bit
BEAM requires a positive small-integer position. -/
def «keyfind/3» (key position : Term) : Term → Except Exception Term
  | .nil => match position with
    | .integer index => if 1 ≤ index ∧ index < 2 ^ 59 then .ok Term.false else .error (.error (.atom "badarg"))
    | _ => .error (.error (.atom "badarg"))
  | .cons head tail =>
    match position with
    | .integer index =>
      if 1 ≤ index ∧ index < 2 ^ 59 then
      match head with
      | .tuple elements =>
        match elements[index.toNat - 1]? with
        | some element =>
          let against := Lynx.Term.keyComparison key element
          if Term.equal (Term.fuel element against) element against then .ok head
          else «keyfind/3» key position tail
        | none => «keyfind/3» key position tail
      | _ => «keyfind/3» key position tail
      else .error (.error (.atom "badarg"))
    | _ => .error (.error (.atom "badarg"))
  | _ => .error (.error (.atom "badarg"))

/-- Whether `keyfind/3` finds a tuple, raising as it does. -/
def «keymember/3» (key position list : Term) : Except Exception Term :=
  match «keyfind/3» key position list with
  | .ok (.tuple _) => .ok Term.true
  | result => result

end Erlang.lists

end
