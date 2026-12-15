module

public import Lynx.Term
public import Lynx.Term.Marked

@[expose] public section

namespace Lynx.Lists

/-- Pair each element of a list with its key, the element at `offset` (from 0)
of each tuple, in order, as `keysort/2` reads them. An element that is not a
tuple, or is shorter, raises `badarg`, and an improper tail `function_clause`,
whichever comes first. -/
def keyed (offset : Nat) : Term → Except Exception (List (Term × Term))
  | .nil => .ok []
  | .cons head tail =>
    match head with
    | .tuple elements =>
      match elements[offset]? with
      | some key =>
        match keyed offset tail with
        | .ok pairs => .ok ((key, head) :: pairs)
        | .error error => .error error
      | none => .error (.error (.atom "badarg"))
    | _ => .error (.error (.atom "badarg"))
  | _ => .error (.error (.atom "function_clause"))

/-- `keyed` gives the elements of a proper list of tuples, each with its key. -/
private theorem keyed_eq_ok {offset : Nat} {list : Term} {pairs : List (Term × Term)} :
    keyed offset list = .ok pairs ↔
      list = Term.list (pairs.map Prod.snd) ∧
        ∀ pair ∈ pairs, ∃ elements, pair.2 = .tuple elements ∧ elements[offset]? = some pair.1 := by
  fun_induction keyed offset list generalizing pairs with
  | case1 => cases pairs <;> simp [Term.list]
  | case2 tail elements key found rest restKeyed ih =>
    simp only [Except.ok.injEq]
    constructor
    · rintro rfl
      obtain ⟨listed, keys⟩ := ih.mp restKeyed
      refine ⟨by simp [Term.list, listed], ?_⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨elements, rfl, found⟩, keys⟩
    · intro ⟨listed, keys⟩
      cases pairs with
      | nil => simp [Term.list] at listed
      | cons pair others =>
        obtain ⟨key', element'⟩ := pair
        simp only [List.map_cons, Term.list, Term.cons.injEq] at listed
        obtain ⟨rfl, listedRest⟩ := listed
        obtain ⟨elements', same, found'⟩ := keys _ List.mem_cons_self
        simp only [Term.tuple.injEq] at same
        subst same
        simp only [found, Option.some.injEq] at found'
        subst found'
        have := ih.mpr ⟨listedRest, fun pair member => keys pair (List.mem_cons_of_mem _ member)⟩
        rw [restKeyed] at this
        cases this
        rfl
  | case3 tail elements key found error restKeyed ih =>
    simp only [reduceCtorEq, false_iff, not_and]
    intro listed keys
    cases pairs with
    | nil => simp [Term.list] at listed
    | cons pair others =>
      simp only [List.map_cons, Term.list, Term.cons.injEq] at listed
      have := ih.mpr ⟨listed.2, fun pair member => keys pair (List.mem_cons_of_mem _ member)⟩
      rw [restKeyed] at this
      cases this
  | case4 tail elements missing =>
    simp only [reduceCtorEq, false_iff, not_and]
    intro listed keys
    cases pairs with
    | nil => simp [Term.list] at listed
    | cons pair others =>
      simp only [List.map_cons, Term.list, Term.cons.injEq] at listed
      obtain ⟨elements', same, found⟩ := keys pair List.mem_cons_self
      rw [← listed.1, Term.tuple.injEq] at same
      simp_all
  | case5 head tail notTuple =>
    simp only [reduceCtorEq, false_iff, not_and]
    intro listed keys
    cases pairs with
    | nil => simp [Term.list] at listed
    | cons pair others =>
      simp only [List.map_cons, Term.list, Term.cons.injEq] at listed
      obtain ⟨elements', same, -⟩ := keys pair List.mem_cons_self
      exact notTuple elements' (listed.1 ▸ same)
  | case6 term nil cons =>
    simp only [reduceCtorEq, false_iff, not_and]
    intro listed
    cases pairs <;> simp_all [Term.list]

/-- The keys `keysort/2` orders: those of a list of two or more tuples it sorts. -/
def keys (position list : Term) : List Term :=
  match position, list with
  | .integer index, .cons _ (.cons _ _) =>
    if index < 1 then [] else
    match keyed (index.toNat - 1) list with
    | .ok pairs => pairs.map Prod.fst
    | .error _ => []
  | _, _ => []

end Lynx.Lists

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

/-- `lists:reverse/1` reverses onto the empty list. -/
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

/-- An element is a member of a proper list when one of its elements is exactly
equal to it, which `simp` states as equality for integers, atoms and the other
terms whose exact equality is structural. -/
@[simp] theorem «member/2_list» (element : Term) (elements : List Term) :
    «member/2» element (Term.list elements) =
      .ok (if ∃ x ∈ elements, Term.compareExact (Term.fuel x element) x element = .eq
        then Term.true else Term.false) := by
  induction elements with
  | nil => simp [«member/2»]
  | cons head rest ih =>
    by_cases same : Term.compareExact (Term.fuel head element) head element = .eq
    · simp [«member/2», Term.compareExact_eq_symm same, same]
    · have different : ¬Term.compareExact (Term.fuel element head) element head = .eq :=
        fun equal => same (Term.compareExact_eq_symm equal)
      simp [«member/2», same, different, ih]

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

/-- Sort a proper list of tuples by the element at a position, a positive
integer, stably: tuples whose keys compare equal (`==`) keep their order. A
position that is not a positive integer raises `function_clause`. Lists of
fewer than two elements are returned as they are, and other terms that are not
lists of two or more elements raise `case_clause`. Otherwise the elements are read in
order: one that is not a tuple of at least that size raises `badarg`, and an
improper tail `function_clause`. -/
def «keysort/2» (position list : Term) : Except Exception Term :=
  match position with
  | .integer index =>
    if index < 1 then .error (.error (.atom "function_clause")) else
    match list with
    | .nil => .ok .nil
    | .cons head .nil => .ok (.cons head .nil)
    | .cons _ (.cons _ _) =>
      match Lynx.Lists.keyed (index.toNat - 1) list with
      | .ok pairs =>
        .ok (Term.list ((Term.sortBy (fun first second => Term.sortLE first.1 second.1) pairs).map Prod.snd))
      | .error error => .error error
    | other => .error (.error (.tuple #[.atom "case_clause", other]))
  | _ => .error (.error (.atom "function_clause"))

/-- `keysort/2` merge sorts a proper list of tuples by their keys, so core's lemmas on
`List.mergeSort` apply: it permutes them (`List.mergeSort_perm`), in ascending
order of their keys (`List.pairwise_mergeSort`, with `Term.sortLE_trans` and
`Term.sortLE_total`), stably (`List.sublist_mergeSort`). -/
theorem «keysort/2_list» {index : Int} {pairs : List (Term × Term)} (positive : 1 ≤ index)
    (keys : ∀ pair ∈ pairs, ∃ elements, pair.2 = .tuple elements ∧ elements[index.toNat - 1]? = some pair.1) :
    «keysort/2» (.integer index) (Term.list (pairs.map Prod.snd)) =
      .ok (Term.list ((pairs.mergeSort fun first second => Term.sortLE first.1 second.1).map Prod.snd)) := by
  have keyed := Lynx.Lists.keyed_eq_ok.mpr ⟨rfl, keys⟩
  have : ¬index < 1 := by omega
  match pairs, keyed with
  | [], _ => simp [«keysort/2», this, Term.list]
  | [_], _ => simp [«keysort/2», this, Term.list]
  | _ :: _ :: _, keyed =>
    simp only [List.map_cons, Term.list] at keyed ⊢
    simp [«keysort/2», this, keyed, Term.sortBy_eq]

/-- When `keysort/2` returns, it was given a proper list, and returns a
permutation of its elements. -/
theorem «keysort/2_eq_ok» {position list result : Term} (sorted : «keysort/2» position list = .ok result) :
    ∃ elements kept, list = Term.list elements ∧ result = Term.list kept ∧ kept.Perm elements := by
  unfold «keysort/2» at sorted
  split at sorted
  · split at sorted
    · cases sorted
    · split at sorted
      · cases sorted; exact ⟨[], [], rfl, rfl, .refl _⟩
      · cases sorted; rename_i head; exact ⟨[head], [head], rfl, rfl, .refl _⟩
      · split at sorted
        · rename_i pairs keyed
          cases sorted
          obtain ⟨listed, -⟩ := Lynx.Lists.keyed_eq_ok.mp keyed
          refine ⟨_, _, listed, rfl, ?_⟩
          rw [Term.sortBy_eq]
          exact (List.mergeSort_perm _ _).map _
        · cases sorted
      · cases sorted
  · cases sorted

/-- `keysort/2`, exhausting when the keys it orders hold a pid or reference
(`Lynx.Term.Marked`). The other elements of the tuples it only moves. -/
def «keysort/2_marked» (position list : Term) : Except Exception Term :=
  Lynx.Term.Marked.unobserved (Lynx.Lists.keys position list) fun _ => «keysort/2» position list

end Erlang.lists

end
