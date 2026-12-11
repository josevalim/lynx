module

public import Lynx.Term
public import Lynx.Term.Marked

@[expose] public section

namespace Erlang.lists
open Lynx

/-- Reverse a proper list onto an arbitrary tail, or raise `badarg`. -/
def «reverse/2» : Term → Term → Except Exception Term
  | .nil, tail => .ok tail
  | .cons head rest, tail => «reverse/2» rest (.cons head tail)
  | _, _ => .error (.error (.atom "badarg"))

/-- Reversing a proper list puts its elements, last first, before the tail,
which may be any term. -/
theorem «reverse/2_list» (elements : List Term) (tail : Term) :
    «reverse/2» (Term.list elements) tail = .ok (elements.foldl (fun acc head => .cons head acc) tail) := by
  induction elements generalizing tail <;> simp_all [«reverse/2»]

@[simp] theorem «reverse/2_lists» (elements tail : List Term) :
    «reverse/2» (Term.list elements) (Term.list tail) = .ok (Term.list (elements.reverse ++ tail)) := by
  induction elements generalizing tail with
  | nil => rfl
  | cons head rest ih =>
    simpa [«reverse/2»] using ih (head :: tail)

/-- `Enum.reverse/1` reverses onto the empty list. -/
@[simp] theorem «reverse/2_list_nil» (elements : List Term) :
    «reverse/2» (Term.list elements) .nil = .ok (Term.list elements.reverse) := by
  simpa using «reverse/2_lists» elements []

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

/-- Sort a proper list by the term order. The sort is stable: terms that compare
equal (`==`), such as `1` and `1.0`, keep their order. Anything else raises
`function_clause`. OTP sorts by merging runs, which only differs in speed. -/
def «sort/1» (list : Term) : Except Exception Term :=
  match Term.properList? list with
  | some elements => .ok (Term.list (Term.sort elements))
  | none => .error (.error (.atom "function_clause"))

/-- `sort/1`, exhausting when what it observes holds a pid or reference (`Lynx.Term.Marked`). -/
def «sort/1_marked» (list : Term) : Except Exception Term :=
  Lynx.Term.Marked.unobserved [list] fun _ => «sort/1» list

/-- Sort a proper list by the term order, keeping the first of the terms that
compare equal (`==`). Anything else raises `function_clause`. -/
def «usort/1» (list : Term) : Except Exception Term :=
  match Term.properList? list with
  | some elements => .ok (Term.list (Term.usort elements))
  | none => .error (.error (.atom "function_clause"))

/-- `usort/1`, exhausting when what it observes holds a pid or reference (`Lynx.Term.Marked`). -/
def «usort/1_marked» (list : Term) : Except Exception Term :=
  Lynx.Term.Marked.unobserved [list] fun _ => «usort/1» list

/-- The first element of a nonempty proper list that compares less than or equal
(`=<`) to all others: OTP keeps the least so far unless a later element compares
less (`<`), so of `1` and `1.0` the first wins. Empty lists, improper lists and
other terms raise `function_clause`. -/
def «min/1» (list : Term) : Except Exception Term :=
  match Term.properList? list with
  | some (head :: tail) =>
    .ok (tail.foldl (fun least x => if (Term.compare (Term.fuel x least) x least).isLT then x else least) head)
  | _ => .error (.error (.atom "function_clause"))

/-- `min/1`, exhausting when what it observes holds a pid or reference (`Lynx.Term.Marked`). -/
def «min/1_marked» (list : Term) : Except Exception Term :=
  Lynx.Term.Marked.unobserved [list] fun _ => «min/1» list

/-- The first element of a nonempty proper list that compares greater than or
equal (`>=`) to all others: OTP keeps the greatest so far unless a later element
compares greater (`>`), so of `1` and `1.0` the first wins. Empty lists, improper
lists and other terms raise `function_clause`. -/
def «max/1» (list : Term) : Except Exception Term :=
  match Term.properList? list with
  | some (head :: tail) =>
    .ok (tail.foldl (fun greatest x => if (Term.compare (Term.fuel x greatest) x greatest).isGT then x else greatest) head)
  | _ => .error (.error (.atom "function_clause"))

/-- `max/1`, exhausting when what it observes holds a pid or reference (`Lynx.Term.Marked`). -/
def «max/1_marked» (list : Term) : Except Exception Term :=
  Lynx.Term.Marked.unobserved [list] fun _ => «max/1» list

private theorem foldl_min_integers (xs : List Int) (least : Int) :
    (xs.map Term.integer).foldl
        (fun least x => if (Term.compare (Term.fuel x least) x least).isLT then x else least) (.integer least) =
      .integer (xs.foldl min least) := by
  induction xs generalizing least with
  | nil => rfl
  | cons x xs ih =>
    have step : (if (Term.compare (Term.fuel (.integer x) (.integer least)) (.integer x) (.integer least)).isLT
        then Term.integer x else .integer least) = .integer (min least x) := by
      simp only [Term.compare_integers]
      split <;> rename_i ordered <;> simp [Ordering.isLT_iff_eq_lt, Int.compare_eq_lt] at ordered <;>
        congr 1 <;> omega
    rw [List.map_cons, List.foldl_cons, step, ih, List.foldl_cons]

private theorem foldl_max_integers (xs : List Int) (greatest : Int) :
    (xs.map Term.integer).foldl
        (fun greatest x => if (Term.compare (Term.fuel x greatest) x greatest).isGT then x else greatest)
        (.integer greatest) =
      .integer (xs.foldl max greatest) := by
  induction xs generalizing greatest with
  | nil => rfl
  | cons x xs ih =>
    have step : (if (Term.compare (Term.fuel (.integer x) (.integer greatest)) (.integer x) (.integer greatest)).isGT
        then Term.integer x else .integer greatest) = .integer (max greatest x) := by
      simp only [Term.compare_integers]
      split <;> rename_i ordered <;> simp [Ordering.isGT_iff_eq_gt, Int.compare_eq_gt] at ordered <;>
        congr 1 <;> omega
    rw [List.map_cons, List.foldl_cons, step, ih, List.foldl_cons]

/-- On a nonempty list of integers, `min/1` is Lean's `min` over its elements. -/
@[simp] theorem «min/1_integers» (x : Int) (xs : List Int) :
    «min/1» (.cons (.integer x) (Term.list (xs.map .integer))) = .ok (.integer (xs.foldl min x)) := by
  have decoded := Term.properList?_list ((x :: xs).map Term.integer)
  simp only [List.map_cons] at decoded
  simp only [«min/1», decoded, foldl_min_integers]

/-- On a nonempty list of integers, `max/1` is Lean's `max` over its elements. -/
@[simp] theorem «max/1_integers» (x : Int) (xs : List Int) :
    «max/1» (.cons (.integer x) (Term.list (xs.map .integer))) = .ok (.integer (xs.foldl max x)) := by
  have decoded := Term.properList?_list ((x :: xs).map Term.integer)
  simp only [List.map_cons] at decoded
  simp only [«max/1», decoded, foldl_max_integers]

end Erlang.lists

end
