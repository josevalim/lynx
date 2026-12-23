module

public import Lynx.Term.Compare
import all Lynx.Term.Compare
import Lynx.Term.Induction

@[expose] public section

namespace Lynx.Term

/-- Terms in canonical form: every map, throughout tuples, lists, maps, and closure captures, holds
its bindings with distinct keys sorted by exact order. Each value has exactly one canonical form, so
exactly equal canonical terms are equal (`Term.eq_of_canonical`).

Laws assume their inputs are canonical, which covers every value. It is not an invariant of runs:
the runtime keeps bindings in the order their keys were first bound (`Term.mapPut`), as sorting them
would order pids and references, which laws over any number of turns may only compare for equality.
Renaming pids and references may likewise reorder maps keyed by them. -/
inductive Canonical : Term → Prop where
  | integer (n : Int) : Canonical (.integer n)
  | float (n : FiniteFloat) : Canonical (.float n)
  | atom (name : String) : Canonical (.atom name)
  | reference (id : List Nat) (resource : Option Resource) : Canonical (.reference id resource)
  | function (external : Bool) (module name : String) (arity : Nat) (captures : Array Term) :
      (∀ x ∈ captures, Canonical x) → Canonical (.function external module name arity captures)
  | pid (id : PID) : Canonical (.pid id)
  | tuple (elements : Array Term) : (∀ x ∈ elements, Canonical x) → Canonical (.tuple elements)
  | map (entries : List (Term × Term)) :
      entries.Pairwise (fun a b => compareExact (fuel a.1 b.1) a.1 b.1 = .lt) →
      (∀ k v, (k, v) ∈ entries → Canonical k) → (∀ k v, (k, v) ∈ entries → Canonical v) →
      Canonical (.map entries)
  | nil : Canonical .nil
  | cons (head tail : Term) : Canonical head → Canonical tail → Canonical (.cons head tail)
  | bitstring (bytes : ByteArray) (lastBits : Fin 8) (valid : Bitstring.Valid bytes lastBits) :
      Canonical (.bitstring bytes lastBits valid)

/-- Sorted bindings are their own view. -/
private theorem mapView_of_sorted {α : Type} (cmp : α → α → Ordering) : ∀ {xs : List (α × α)},
    xs.Pairwise (fun a b => cmp a.1 b.1 = .lt) → Compare.mapView cmp xs = xs
  | [], _ => rfl
  | e :: xs, h => by
    rw [List.pairwise_cons] at h
    simp only [Compare.mapView, mapView_of_sorted cmp h.2]
    cases xs with
    | nil => rfl
    | cons p xs => simp [Compare.mapViewInsert, h.1 p List.mem_cons_self]

/-- Lists of canonical terms that compare exactly equal element by element are equal. -/
private theorem eq_of_compareLex {xs ys : List Term}
    (ih : ∀ x ∈ xs, ∀ y, Canonical x → Canonical y → compareExact (fuel x y) x y = .eq → x = y)
    (hx : ∀ x ∈ xs, Canonical x) (hy : ∀ y ∈ ys, Canonical y)
    (equal : List.compareLex (fun x y => compareExact (fuel x y) x y) xs ys = .eq) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons => simp [List.compareLex_nil_cons] at equal
  | cons x xs ihx =>
    cases ys with
    | nil => simp [List.compareLex_cons_nil] at equal
    | cons y ys =>
      simp only [List.compareLex_cons_cons, Ordering.then_eq_eq] at equal
      rw [ih x List.mem_cons_self y (hx x List.mem_cons_self) (hy y List.mem_cons_self) equal.1,
        ihx (fun a m => ih a (List.mem_cons_of_mem _ m)) (fun a m => hx a (List.mem_cons_of_mem _ m))
          (fun a m => hy a (List.mem_cons_of_mem _ m)) equal.2]

/-- Exactly equal canonical terms are equal. -/
theorem eq_of_canonical {a b : Term} (ha : Canonical a) (hb : Canonical b)
    (equal : compareExact (fuel a b) a b = .eq) : a = b := by
  induction a using Lynx.Term.induct generalizing b with
  | integer n => cases hb <;> rw [compareExact_step] at equal <;> simp_all [Compare.compareStep]
  | float n =>
    cases hb <;> rw [compareExact_step] at equal <;> simp_all [Compare.compareStep, Compare.exactFloatCompare_eq_iff]
  | atom s => cases hb <;> rw [compareExact_step] at equal <;> simp_all [Compare.compareStep]
  | reference id resource => cases hb <;> rw [compareExact_step] at equal <;> simp_all [Compare.compareStep]
  | pid id => cases hb <;> rw [compareExact_step] at equal <;> simp_all [Compare.compareStep]
  | nil => cases hb <;> rw [compareExact_step] at equal <;> simp_all [Compare.compareStep]
  | bitstring bytes lastBits valid =>
    cases hb <;> rw [compareExact_step] at equal <;> simp only [Compare.compareStep] at equal <;>
      try contradiction
    rename_i other otherBits otherValid
    obtain ⟨rfl, rfl⟩ := Bitstring.eq_of_toBits_eq valid otherValid (Std.LawfulEqCmp.eq_of_compare equal)
    rfl
  | cons x xs ihx ihxs =>
    cases ha with
    | cons _ _ cx cxs =>
    cases hb <;> rw [compareExact_step] at equal <;> simp only [Compare.compareStep] at equal <;>
      try contradiction
    rename_i y ys cy cys
    simp only [Ordering.then_eq_eq] at equal
    rw [ihx cx cy equal.1, ihxs cxs cys equal.2]
  | function external module name arity captures ih =>
    cases ha with
    | function _ _ _ _ _ cx =>
    cases hb <;> rw [compareExact_step] at equal <;> simp only [Compare.compareStep] at equal <;>
      try contradiction
    rename_i external' module' name' arity' captures' cy
    simp only [Ordering.then_eq_eq, Compare.identityCompare_function_eq_iff, Prod.mk.injEq] at equal
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, equal⟩ := equal
    have := eq_of_compareLex (fun x m _ cx' cy' e => ih x (by simpa using m) cx' cy' e) (fun x m => cx x (by simpa using m))
      (fun y m => cy y (by simpa using m)) equal
    rw [show captures = ⟨captures.toList⟩ from rfl, this]
  | tuple elements ih =>
    cases ha with
    | tuple _ cx =>
    cases hb <;> rw [compareExact_step] at equal <;> simp only [Compare.compareStep] at equal <;>
      try contradiction
    rename_i elements' cy
    simp only [Ordering.then_eq_eq] at equal
    have := eq_of_compareLex (fun x m _ cx' cy' e => ih x (by simpa using m) cx' cy' e) (fun x m => cx x (by simpa using m))
      (fun y m => cy y (by simpa using m)) equal.2
    rw [show elements = ⟨elements.toList⟩ from rfl, this]
  | map entries ih =>
    cases ha with
    | map _ sx kx vx =>
    cases hb <;> rw [compareExact_step] at equal <;> simp only [Compare.compareStep] at equal <;>
      try contradiction
    rename_i entries' sy ky vy
    rw [mapView_of_sorted _ sx, mapView_of_sorted _ sy] at equal
    simp only [Compare.compareMapViews, compareLex, Compare.compareOn, Ordering.then_eq_eq] at equal
    have keys := eq_of_compareLex (xs := entries.map Prod.fst) (ys := entries'.map Prod.fst)
      (fun x m y => by
        obtain ⟨⟨k, v⟩, mem, rfl⟩ := List.mem_map.mp m
        exact (ih k v mem).1)
      (fun x m => by obtain ⟨⟨k, v⟩, mem, rfl⟩ := List.mem_map.mp m; exact kx k v mem)
      (fun x m => by obtain ⟨⟨k, v⟩, mem, rfl⟩ := List.mem_map.mp m; exact ky k v mem) equal.2.1
    have values := eq_of_compareLex (xs := entries.map Prod.snd) (ys := entries'.map Prod.snd)
      (fun x m y => by
        obtain ⟨⟨k, v⟩, mem, rfl⟩ := List.mem_map.mp m
        exact (ih k v mem).2)
      (fun x m => by obtain ⟨⟨k, v⟩, mem, rfl⟩ := List.mem_map.mp m; exact vx k v mem)
      (fun x m => by obtain ⟨⟨k, v⟩, mem, rfl⟩ := List.mem_map.mp m; exact vy k v mem) equal.2.2
    rw [← List.zip_unzip entries, ← List.zip_unzip entries']
    simp only [List.unzip_fst, List.unzip_snd, keys, values]

end Lynx.Term
