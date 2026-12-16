module

import Lynx
meta import LynxTest.ProofAudit
import all Lynx.Term.Compare
import all Std
import all Init.Data.List.Basic
import all Init.Data.List.Control
import all Init.Data.Ord.String

namespace LynxTest.Term.Maps
open Lynx

private def a : Term := .atom "a"
private def b : Term := .atom "b"
private def one : Term := .integer 1
private def two : Term := .integer 2
private def floatOne : Term.FiniteFloat := ⟨false, 1023, 0⟩

theorem entries_in_requested_order :
    Term.getMapKeys [b, a, b] (.map [(a, one), (b, two)]) =
      [two, one, two] := rfl

theorem entries_shadowed_key :
    Term.getMapKeys [a] (.map [(a, two), (a, one)]) = [two] := rfl

theorem entries_missing_key :
    Term.getMapKeys [a, b] (.map []) =
      [] := rfl

theorem entries_missing_later :
    Term.getMapKeys [a, b] (.map [(a, one)]) =
      [] := rfl

theorem entries_empty (entries : List (Term × Term)) :
    Term.getMapKeys [] (.map entries) = [] := rfl

theorem entries_empty_nonmap :
    Term.getMapKeys [] one = [] := rfl

theorem entries_numeric_keys :
    Term.getMapKeys [.integer 1] (.map [(.float floatOne, one)]) =
      [] := rfl

theorem entries_arity (keys : List Term) (input : Term)
    (nonempty : Term.getMapKeys keys input ≠ []) :
    (Term.getMapKeys keys input).length = keys.length :=
  Term.getMapKeys_arity keys input nonempty

theorem entries_found (entries : List (Term × Term)) (first second third x y z : Term)
    (hx : Term.mapLookup entries first = some x) (hy : Term.mapLookup entries second = some y)
    (hz : Term.mapLookup entries third = some z) :
    Term.getMapKeys [first, second, third] (.map entries) = [x, y, z] := by
  simp [Term.getMapKeys_map, hx, hy, hz]

theorem entries_one_missing (entries : List (Term × Term)) (first second x : Term)
    (hx : Term.mapLookup entries first = some x) (missing : Term.mapLookup entries second = none) :
    Term.getMapKeys [first, second] (.map entries) = [] := by
  simp [Term.getMapKeys_map, hx, missing]

theorem entries_matched {input first second third x y z : Term}
    (matched : Term.getMapKeys [first, second, third] input = [x, y, z]) :
    ∃ entries, input = .map entries ∧ Term.mapLookup entries first = some x ∧
      Term.mapLookup entries second = some y ∧ Term.mapLookup entries third = some z := by
  obtain ⟨entries, rfl, _, found⟩ := Term.getMapKeys_eq_cons matched
  simp at found
  exact ⟨entries, rfl, found⟩

theorem entries_field {input key value : Term} (matched : Term.getMapKeys [key] input = [value]) :
    ∃ entries, input = .map entries ∧ Term.mapLookup entries key = some value := by
  obtain ⟨entries, rfl, _, found⟩ := Term.getMapKeys_eq_cons matched
  simp at found
  exact ⟨entries, rfl, found⟩

theorem proper_list_improper (elements : List Term) :
    Term.properList? (.cons one a) ≠ some elements := by
  rw [Ne, Term.properList?_eq_some]
  cases elements with
  | nil => simp
  | cons head rest => cases rest <;> simp [a]

/-- Keys are distinct by exact equality, so `1` and `1.0` stay apart in reverse. -/
theorem lookup_reversed_exact :
    Term.mapLookup [(one, a), (.float floatOne, b)].reverse one = some a ∧
    Term.mapLookup [(one, a), (.float floatOne, b)].reverse (.float floatOne) = some b := by
  have distinct : Term.keysDistinct [(one, a), (.float floatOne, b)] := rfl
  rw [Term.mapLookup_reverse _ distinct, Term.mapLookup_reverse _ distinct]
  exact ⟨rfl, rfl⟩

/-- Removing a key's bindings removes those of exactly equal keys only:
removing `1` leaves the lookup of `1.0`, whatever else the map binds. -/
theorem lookup_after_removal (entries : List (Term × Term)) :
    Term.mapLookup (entries.filter fun entry =>
        !decide (Term.compareExact (Term.fuel one entry.1) one entry.1 = .eq)) one = none ∧
    Term.mapLookup (entries.filter fun entry =>
        !decide (Term.compareExact (Term.fuel one entry.1) one entry.1 = .eq)) (.float floatOne) =
      Term.mapLookup entries (.float floatOne) := by
  rw [Term.mapLookup_filter, Term.mapLookup_filter]
  simp [one]

/-- Putting pairs in turn keeps keys distinct, even when the pairs repeat a
key, which a list of pairs does not. -/
theorem put_keeps_keys_distinct (pairs : List (Term × Term)) :
    Term.keysDistinct (Term.mapPutAll [] pairs) = true ∧
    Term.keysDistinct (Term.mapPutAll [] [(one, a), (one, b)]) = true ∧
    Term.keysDistinct [(one, a), (one, b)] = false :=
  ⟨Term.keysDistinct_mapPutAll [] pairs rfl, Term.keysDistinct_mapPutAll [] _ rfl, rfl⟩

end LynxTest.Term.Maps

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Term.Maps
  LynxTest.ProofAudit.checkModule `LynxTest.Term.Maps
