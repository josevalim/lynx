module

public import Lynx.Term

@[expose] public section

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

/-- The first tuple whose element at a position compares equal (`==`) to a key,
or `false`. Elements that are not tuples, or are shorter, are skipped. Reaching
an improper tail or a non-list raises `badarg`. The position must be a positive
small integer, below `2 ^ 59` on 64-bit OTP.

OTP compares a small-integer key with a float element after converting the key
to a double, so a small-integer key beyond `±2 ^ 53` can find a float it is not
`==` to (erlang/otp#12070). This models the documented `==` instead. -/
def «keyfind/3» (key position : Term) : Term → Except Exception Term
  | .nil => match position with
    | .integer index =>
      if 1 ≤ index ∧ index < 2 ^ 59 then .ok Term.false else .error (.error (.atom "badarg"))
    | _ => .error (.error (.atom "badarg"))
  | .cons head tail =>
    match position with
    | .integer index =>
      if index < 1 ∨ 2 ^ 59 ≤ index then .error (.error (.atom "badarg")) else
      match head with
      | .tuple elements =>
        match elements[index.toNat - 1]? with
        | some element =>
          if Term.equal (Term.fuel element key) element key then .ok head else «keyfind/3» key position tail
        | none => «keyfind/3» key position tail
      | _ => «keyfind/3» key position tail
    | _ => .error (.error (.atom "badarg"))
  | _ => .error (.error (.atom "badarg"))

/-- Whether `keyfind/3` finds a tuple, raising as it does. -/
def «keymember/3» (key position list : Term) : Except Exception Term :=
  match «keyfind/3» key position list with
  | .ok (.tuple _) => .ok Term.true
  | result => result

end Erlang.lists

end
