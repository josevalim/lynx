module

public import Lynx.Term.Compare

@[expose] public section

namespace Lynx.Term

/-- The pairs of a proper list of 2-tuples, as accepted by `maps:from_list/1`. -/
def pairList? : Term → Option (List (Term × Term))
  | .nil => some []
  | .cons (.tuple ⟨[key, value]⟩) tail => (pairList? tail).map ((key, value) :: ·)
  | _ => none

/-- The elements of a proper list. -/
def properList? : Term → Option (List Term)
  | .nil => some []
  | .cons head tail => (properList? tail).map (head :: ·)
  | _ => none

/-- Collect map values in key order, including repeated keys. Return an empty
Lean list if the input is not a map or any key is missing. The clause decoder
uses this for nonempty key lists; empty map patterns match the map constructor. -/
def getMapKeys (keys : List Term) (input : Term) : List Term :=
  match input with
  | .map entries =>
    (keys.mapM fun key =>
      (entries.find? fun entry => equalExact (fuel key entry.1) key entry.1).map Prod.snd).getD []
  | _ => []

@[simp] theorem getMapKeys_nil (input : Term) : getMapKeys [] input = [] := by
  cases input <;> rfl

private theorem mapM_some (lookup : α → Option β) (keys : List α)
    (values : List β) (returned : keys.mapM lookup = some values) :
    values.length = keys.length ∧ ∀ pair ∈ keys.zip values, lookup pair.1 = some pair.2 := by
  induction keys generalizing values with
  | nil =>
    simp [Pure.pure] at returned
    subst values
    simp
  | cons key rest ih =>
    cases head : lookup key with
    | none => simp [head, Bind.bind, Option.bind] at returned
    | some value =>
      cases tail : rest.mapM lookup with
      | none => simp [head, tail, Bind.bind, Option.bind] at returned
      | some remaining =>
        simp [head, tail, Bind.bind, Pure.pure, Option.bind] at returned
        subst values
        obtain ⟨length, found⟩ := ih remaining tail
        refine ⟨by simp [length], fun pair member => ?_⟩
        rcases List.mem_cons.mp member with rfl | member
        · exact head
        · exact found pair member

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
    exact (mapM_some lookup keys values found).1

/-- Proper lists decode to their elements. -/
@[simp] theorem properList?_list (elements : List Term) : properList? (list elements) = some elements := by
  induction elements <;> simp_all [properList?]

private theorem eq_list_of_properList? : (term : Term) → (elements : List Term) →
    properList? term = some elements → term = list elements
  | .nil, elements, decoded => by
    simp only [properList?, Option.some.injEq] at decoded
    simp [← decoded]
  | .cons head tail, elements, decoded => by
    cases rest : properList? tail with
    | none => simp [properList?, rest] at decoded
    | some others =>
      simp only [properList?, rest, Option.map_some, Option.some.injEq] at decoded
      subst decoded
      simp [eq_list_of_properList? tail others rest]
  | .integer _, _, decoded | .float _, _, decoded | .atom _, _, decoded
  | .reference _, _, decoded | .function .., _, decoded | .pid _, _, decoded
  | .tuple _, _, decoded | .map _, _, decoded | .bitstring .., _, decoded => by
    simp [properList?] at decoded

/-- A term decodes to elements exactly when it is the proper list of them. -/
theorem properList?_eq_some {term : Term} {elements : List Term} :
    properList? term = some elements ↔ term = list elements := by
  constructor
  · exact eq_list_of_properList? term elements
  · rintro rfl
    exact properList?_list elements

/-- Reversing entries whose keys are distinct finds the same bindings, as
building a map from a list it reversed does. -/
theorem mapLookup_reverse (entries : List (Term × Term))
    (distinct : entries.Pairwise fun a b => compareExact (fuel a.1 b.1) a.1 b.1 ≠ .eq) (key : Term) :
    mapLookup entries.reverse key = mapLookup entries key := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨apart, distinct⟩ := List.pairwise_cons.mp distinct
    rw [List.reverse_cons, mapLookup_append, ih distinct]
    by_cases same : compareExact (fuel key entry.1) key entry.1 = .eq
    · have absent : mapLookup rest key = none := by
        rw [mapLookup_congr same, ← Option.not_isSome_iff_eq_none, mapLookup_isSome]
        rintro ⟨other, member, found⟩
        exact apart other member found
      rw [absent]
      simp [mapLookup, same]
    · simp [mapLookup, same]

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

/-- Matching keys looks up each of them, and matches none if one is missing. -/
theorem getMapKeys_map (keys : List Term) (entries : List (Term × Term)) :
    getMapKeys keys (.map entries) = (keys.mapM (mapLookup entries)).getD [] := rfl

/-- A term that a map pattern matches is a map in which each key finds its value. -/
theorem getMapKeys_eq_cons {keys : List Term} {input value : Term} {values : List Term}
    (matched : getMapKeys keys input = value :: values) :
    ∃ entries, input = .map entries ∧ values.length + 1 = keys.length ∧
      ∀ pair ∈ keys.zip (value :: values), mapLookup entries pair.1 = some pair.2 := by
  cases input with
  | map entries =>
    refine ⟨entries, rfl, ?_⟩
    rw [getMapKeys_map] at matched
    cases found : keys.mapM (mapLookup entries) with
    | none => simp [found] at matched
    | some found' =>
      simp only [found, Option.getD_some] at matched
      subst matched
      exact mapM_some _ keys _ found
  | _ => simp [getMapKeys] at matched

end Lynx.Term
