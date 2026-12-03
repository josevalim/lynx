module

public import Lynx.Term.Compare

public section

namespace Lynx.Term

/-- The pairs of a proper list of 2-tuples, as accepted by `maps:from_list/1`. -/
@[expose] def pairList? : Term → Option (List (Term × Term))
  | .nil => some []
  | .cons (.tuple ⟨[key, value]⟩) tail => (pairList? tail).map ((key, value) :: ·)
  | _ => none

/-- The elements of a proper list. -/
@[expose] def properList? : Term → Option (List Term)
  | .nil => some []
  | .cons head tail => (properList? tail).map (head :: ·)
  | _ => none

/-- Collect map values in key order, including repeated keys. Return an empty
Lean list if the input is not a map or any key is missing. The clause decoder
uses this for nonempty key lists; empty map patterns match the map constructor. -/
@[expose] def getMapKeys (keys : List Term) (input : Term) : List Term :=
  match input with
  | .map entries =>
    (keys.mapM fun key =>
      (entries.find? fun entry => equalExact (fuel key entry.1) key entry.1).map Prod.snd).getD []
  | _ => []

@[simp] theorem getMapKeys_nil (input : Term) : getMapKeys [] input = [] := by
  cases input <;> rfl

private theorem mapM_length (lookup : α → Option β) (keys : List α)
    (values : List β) (returned : keys.mapM lookup = some values) :
    values.length = keys.length := by
  induction keys generalizing values with
  | nil =>
    simp [Pure.pure] at returned
    subst values
    rfl
  | cons key rest ih =>
    cases head : lookup key with
    | none => simp [head, Bind.bind, Option.bind] at returned
    | some value =>
      cases tail : rest.mapM lookup with
      | none => simp [head, tail, Bind.bind, Option.bind] at returned
      | some remaining =>
        simp [head, tail, Bind.bind, Pure.pure, Option.bind] at returned
        subst values
        simpa using ih remaining tail

/-- A nonempty result contains exactly one value per requested key. -/
theorem getMapKeys_arity (keys : List Term) (input : Term)
    (nonempty : getMapKeys keys input ≠ []) :
    (getMapKeys keys input).length = keys.length := by
  cases input <;> simp only [getMapKeys] at nonempty ⊢
  all_goals try contradiction
  rename_i entries
  let lookup := fun key =>
    (entries.find? fun entry => equalExact (fuel key entry.1) key entry.1).map Prod.snd
  change (keys.mapM lookup).getD [] ≠ [] at nonempty
  change ((keys.mapM lookup).getD []).length = keys.length
  cases found : keys.mapM lookup with
  | none => simp [found] at nonempty
  | some values =>
    simp only [Option.getD_some]
    exact mapM_length lookup keys values found

/-- Proper lists decode to their elements. -/
@[simp] theorem properList?_list (elements : List Term) : properList? (list elements) = some elements := by
  induction elements <;> simp_all [properList?]

/-- Lists of pairs decode to their pairs. -/
@[simp] theorem pairList?_list (pairs : List (Term × Term)) :
    pairList? (list (pairs.map fun pair => .tuple #[pair.1, pair.2])) = some pairs := by
  induction pairs <;> simp_all [pairList?]

/-- Matching a single key looks it up. -/
theorem getMapKeys_single (key : Term) (entries : List (Term × Term)) :
    getMapKeys [key] (.map entries) = (mapLookup entries key).toList := by
  simp only [getMapKeys, mapLookup]
  cases found : entries.find? (fun entry => decide (compareExact (fuel key entry.1) key entry.1 = .eq)) <;>
    simp [found]

/-- Matching a single key after binding a key, as `maps:put/3` and
`maps:update/3` do, finds the new value for that key and the old binding for
any other. -/
theorem getMapKeys_mapPut (query key value : Term) (entries : List (Term × Term)) :
    getMapKeys [query] (.map (mapPut key value entries)) =
      if compareExact (fuel query key) query key = .eq then [value] else getMapKeys [query] (.map entries) := by
  rw [getMapKeys_single, getMapKeys_single, mapLookup_mapPut]
  split <;> rfl

end Lynx.Term
