module

public import Lynx.Concurrent
public import Lynx.Modules.Erlang.erlang.Process
import all Lynx.Concurrent.Diamond
import all Lynx.Concurrent.Sleep

/-! Renaming the names processes allocate. Each process numbers its references
and its children from one, counting up, so a run's names never repeat. A
renaming maps, for each process, the numbers it allocated to others,
preserving their order, with one map for its children and one for its
references. Applied from the root down, it renames every PID and reference,
keeps the order of PIDs (`pidBefore`) and of references (`refBefore`), and
tells different names apart, so steps that only compare names for equality,
and order them so, commute with it.

Laws over any number of moves (`moves: :infinity`) merge configurations that
differ only by such a renaming, which is sound as long as programs observe
names only as the model does: their order and representation are exhausted
in those runs. -/

public section

namespace Lynx.Concurrent

open Lynx

/-- An order-preserving renaming of the numbers each process allocates: the
numbers of its children (`number`) and the counts of its references (`count`).
Zero, which no process allocates, is kept, so the clock (`clock`) keeps its PID. -/
structure Renaming where
  number : PID → Nat → Nat
  increasing : ∀ owner a b, a < b → number owner a < number owner b
  zero : ∀ owner, number owner 0 = 0
  count : PID → Nat → Nat
  countIncreasing : ∀ owner a b, a < b → count owner a < count owner b
  countZero : ∀ owner, count owner 0 = 0

namespace Renaming

variable (ρ : Renaming)

theorem number_lt_iff (owner : PID) {a b : Nat} : ρ.number owner a < ρ.number owner b ↔ a < b := by
  constructor
  · intro lt
    rcases Nat.lt_trichotomy a b with less | same | more
    · exact less
    · subst same; exact absurd lt (Nat.lt_irrefl _)
    · exact absurd (ρ.increasing owner b a more) (Nat.lt_asymm lt)
  · exact ρ.increasing owner a b

@[simp] theorem number_inj (owner : PID) {a b : Nat} : ρ.number owner a = ρ.number owner b ↔ a = b := by
  constructor
  · intro same
    rcases Nat.lt_trichotomy a b with less | equal | more
    · exact absurd same (Nat.ne_of_lt (ρ.increasing owner a b less))
    · exact equal
    · exact absurd same (Nat.ne_of_gt (ρ.increasing owner b a more))
  · intro same; rw [same]

theorem count_lt_iff (owner : PID) {a b : Nat} : ρ.count owner a < ρ.count owner b ↔ a < b := by
  constructor
  · intro lt
    rcases Nat.lt_trichotomy a b with less | same | more
    · exact less
    · subst same; exact absurd lt (Nat.lt_irrefl _)
    · exact absurd (ρ.countIncreasing owner b a more) (Nat.lt_asymm lt)
  · exact ρ.countIncreasing owner a b

@[simp] theorem count_inj (owner : PID) {a b : Nat} : ρ.count owner a = ρ.count owner b ↔ a = b := by
  constructor
  · intro same
    rcases Nat.lt_trichotomy a b with less | equal | more
    · exact absurd same (Nat.ne_of_lt (ρ.countIncreasing owner a b less))
    · exact equal
    · exact absurd same (Nat.ne_of_gt (ρ.countIncreasing owner b a more))
  · intro same; rw [same]

/-- The names below a process, renamed number by number from it. -/
@[expose] def namesFrom : PID → List Nat → List Nat
  | _, [] => []
  | parent, n :: rest => ρ.number parent n :: namesFrom (parent ++ [n]) rest

/-- A renamed PID: each number by the map of the process that spawned it. -/
@[expose] def name (names : List Nat) : List Nat := ρ.namesFrom [] names

/-- A renamed reference: its owner's PID renamed, and its count by the owner's
map of counts. -/
@[expose] def ref (reference : List Nat) : List Nat :=
  match reference.getLast? with
  | some last => ρ.name reference.dropLast ++ [ρ.count reference.dropLast last]
  | none => []

@[simp] theorem namesFrom_nil (parent : PID) : ρ.namesFrom parent [] = [] := rfl

@[simp] theorem namesFrom_cons (parent : PID) (n : Nat) (rest : List Nat) :
    ρ.namesFrom parent (n :: rest) = ρ.number parent n :: ρ.namesFrom (parent ++ [n]) rest := rfl

theorem namesFrom_append (parent : PID) (n : Nat) :
    ∀ names : List Nat, ρ.namesFrom parent (names ++ [n]) = ρ.namesFrom parent names ++ [ρ.number (parent ++ names) n]
  | [] => by simp
  | m :: rest => by
    simp only [List.cons_append, namesFrom_cons, namesFrom_append (parent ++ [m]) n rest, List.append_assoc,
      List.nil_append]

/-- A child renames as its parent does, extended with its renamed number. -/
@[simp] theorem name_append (names : List Nat) (n : Nat) :
    ρ.name (names ++ [n]) = ρ.name names ++ [ρ.number names n] := by
  simp [name, namesFrom_append]

@[simp] theorem name_nil : ρ.name [] = [] := rfl

@[simp] theorem length_namesFrom (parent : PID) : ∀ names : List Nat, (ρ.namesFrom parent names).length = names.length
  | [] => rfl
  | _ :: rest => by simp [length_namesFrom _ rest]

@[simp] theorem length_name (names : List Nat) : (ρ.name names).length = names.length := by
  simp [name]

theorem namesFrom_inj (parent : PID) :
    ∀ {a b : List Nat}, ρ.namesFrom parent a = ρ.namesFrom parent b ↔ a = b
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | x :: a, y :: b => by
    simp only [namesFrom_cons, List.cons.injEq, number_inj]
    constructor
    · rintro ⟨rfl, rest⟩; exact ⟨rfl, (namesFrom_inj _).1 rest⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

@[simp] theorem name_inj {a b : List Nat} : ρ.name a = ρ.name b ↔ a = b := ρ.namesFrom_inj []

theorem name_injective : Function.Injective ρ.name := fun _ _ same => (ρ.name_inj).1 same

@[simp] theorem name_beq (a b : List Nat) : (ρ.name a == ρ.name b) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, name_inj]

@[simp] theorem name_pidEq (a b : List Nat) :
    Kernel.pidEq (ρ.name a) (ρ.name b) = Kernel.pidEq a b := by
  rw [Bool.eq_iff_iff, Kernel.pidEq_iff, Kernel.pidEq_iff, name_inj]

theorem pidBefore_namesFrom (parent : PID) :
    ∀ a b : List Nat, pidBefore (ρ.namesFrom parent a) (ρ.namesFrom parent b) = pidBefore a b
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: a, y :: b => by
    simp only [namesFrom_cons, pidBefore]
    by_cases same : x = y
    · subst same; simp [pidBefore_namesFrom (parent ++ [x]) a b]
    · have differ : (ρ.number parent x == ρ.number parent y) = false := by simp [same]
      simp [same, differ, number_lt_iff]

/-- Renaming keeps the order of PIDs. -/
@[simp] theorem pidBefore_name (a b : List Nat) : pidBefore (ρ.name a) (ρ.name b) = pidBefore a b :=
  ρ.pidBefore_namesFrom [] a b

/-- The clock keeps its PID. -/
@[simp] theorem name_clock : ρ.name clock = clock := by
  simp [name, clock, ρ.zero]

/-- A reference renames as its owner does, extended with its renamed count. -/
@[simp] theorem ref_append (owner : List Nat) (n : Nat) :
    ρ.ref (owner ++ [n]) = ρ.name owner ++ [ρ.count owner n] := by
  unfold Renaming.ref; simp

@[simp] theorem ref_nil : ρ.ref [] = [] := by unfold Renaming.ref; simp

@[simp] theorem ref_inj {a b : List Nat} : ρ.ref a = ρ.ref b ↔ a = b := by
  constructor
  · intro same
    rcases List.eq_nil_or_concat a with rfl | ⟨init, last, rfl⟩ <;>
      rcases List.eq_nil_or_concat b with rfl | ⟨init', last', rfl⟩
    · rfl
    · simp at same
    · simp at same
    · simp only [List.concat_eq_append, ref_append] at same
      have lengths : (ρ.name init).length = (ρ.name init').length := by
        have := congrArg List.length same; simpa using this
      obtain ⟨names, counts⟩ := List.append_inj same lengths
      have owners := (ρ.name_inj).1 names
      subst owners
      simp at counts
      rw [counts]
  · intro same; rw [same]

theorem ref_injective : Function.Injective ρ.ref := fun _ _ same => (ρ.ref_inj).1 same

@[simp] theorem ref_beq (a b : List Nat) : (ρ.ref a == ρ.ref b) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ref_inj]

@[simp] theorem ref_dropLast (reference : List Nat) : (ρ.ref reference).dropLast = ρ.name reference.dropLast := by
  rcases List.eq_nil_or_concat reference with same | ⟨init, last, same⟩ <;> subst same <;> simp

@[simp] theorem ref_getLast? (reference : List Nat) :
    (ρ.ref reference).getLast? = reference.getLast?.map (ρ.count reference.dropLast) := by
  rcases List.eq_nil_or_concat reference with same | ⟨init, last, same⟩ <;> subst same <;> simp

theorem refBefore_nil_concat (owner : List Nat) (count : Nat) : refBefore [] (owner ++ [count]) = true := by
  cases owner <;> simp [refBefore]

theorem refBefore_concat_nil (owner : List Nat) (count : Nat) : refBefore (owner ++ [count]) [] = false := by
  cases owner <;> simp [refBefore]

theorem refBefore_append : ∀ (owner owner' : List Nat) (count count' : Nat),
    refBefore (owner ++ [count]) (owner' ++ [count']) =
      (pidBefore owner owner' || (owner == owner' && decide (count < count')))
  | [], [], _, _ => by simp [refBefore, pidBefore]
  | [], b :: rest', _, count' => by
    obtain ⟨y, ys, hy⟩ : ∃ y ys, rest' ++ [count'] = y :: ys := by cases rest' <;> simp
    simp only [List.nil_append, List.cons_append, hy]; simp [refBefore, pidBefore]
  | a :: rest, [], count, _ => by
    obtain ⟨x, xs, hx⟩ : ∃ x xs, rest ++ [count] = x :: xs := by cases rest <;> simp
    simp only [List.nil_append, List.cons_append, hx]; simp [refBefore, pidBefore]
  | a :: rest, b :: rest', count, count' => by
    have ih := refBefore_append rest rest' count count'
    obtain ⟨x, xs, hx⟩ : ∃ x xs, rest ++ [count] = x :: xs := by cases rest <;> simp
    obtain ⟨y, ys, hy⟩ : ∃ y ys, rest' ++ [count'] = y :: ys := by cases rest' <;> simp
    rw [hx, hy] at ih
    simp only [List.cons_append, hx, hy]
    simp only [refBefore, pidBefore, ih]
    by_cases same : a = b
    · subst same; simp
    · have : (a == b) = false := by simp [same]
      simp [this]

/-- Renaming keeps the order of references. -/
@[simp] theorem refBefore_ref (a b : List Nat) : refBefore (ρ.ref a) (ρ.ref b) = refBefore a b := by
  rcases List.eq_nil_or_concat a with rfl | ⟨init, last, rfl⟩ <;>
    rcases List.eq_nil_or_concat b with rfl | ⟨init', last', rfl⟩
  · simp [refBefore]
  · simp only [List.concat_eq_append, ref_nil, ref_append, refBefore_nil_concat]
  · simp only [List.concat_eq_append, ref_nil, ref_append, refBefore_concat_nil]
  · simp only [List.concat_eq_append, ref_append, refBefore_append, pidBefore_name, name_beq]
    by_cases same : init = init'
    · subst same; simp [count_lt_iff]
    · have : (init == init') = false := by simp [same]
      simp [this]

end Renaming

end Lynx.Concurrent

namespace Lynx.Term

open Lynx.Concurrent

mutual
/-- A term with each PID and reference replaced. -/
@[expose] def mapNames (pids refs : List Nat → List Nat) : Term → Term
  | .reference r => .reference (refs r)
  | .pid p => .pid (pids p)
  | .function external module name arity ⟨captures⟩ =>
      .function external module name arity ⟨mapNamesList pids refs captures⟩
  | .tuple ⟨elements⟩ => .tuple ⟨mapNamesList pids refs elements⟩
  | .map entries => .map (mapNamesEntries pids refs entries)
  | .cons head tail => .cons (mapNames pids refs head) (mapNames pids refs tail)
  | term => term

/-- Terms with each PID and reference replaced. -/
@[expose] def mapNamesList (pids refs : List Nat → List Nat) : List Term → List Term
  | [] => []
  | term :: rest => mapNames pids refs term :: mapNamesList pids refs rest

/-- Bindings with each PID and reference replaced. -/
@[expose] def mapNamesEntries (pids refs : List Nat → List Nat) : List (Term × Term) → List (Term × Term)
  | [] => []
  | (key, value) :: rest => (mapNames pids refs key, mapNames pids refs value) :: mapNamesEntries pids refs rest
end

mutual
theorem mapNames_mapNames {pids refs pids' refs' : List Nat → List Nat}
    (inverse : ∀ names, pids' (pids names) = names) (inverse' : ∀ names, refs' (refs names) = names) :
    ∀ term : Term, mapNames pids' refs' (mapNames pids refs term) = term
  | .reference _ | .pid _ => by simp [mapNames, inverse, inverse']
  | .function _ _ _ _ ⟨captures⟩ => by simp [mapNames, mapNamesList_mapNamesList inverse inverse' captures]
  | .tuple ⟨elements⟩ => by simp [mapNames, mapNamesList_mapNamesList inverse inverse' elements]
  | .map entries => by simp [mapNames, mapNamesEntries_mapNamesEntries inverse inverse' entries]
  | .cons head tail => by
    simp [mapNames, mapNames_mapNames inverse inverse' head, mapNames_mapNames inverse inverse' tail]
  | .integer _ | .float _ | .atom _ | .nil | .bitstring .. => rfl

theorem mapNamesList_mapNamesList {pids refs pids' refs' : List Nat → List Nat}
    (inverse : ∀ names, pids' (pids names) = names) (inverse' : ∀ names, refs' (refs names) = names) :
    ∀ terms : List Term, mapNamesList pids' refs' (mapNamesList pids refs terms) = terms
  | [] => rfl
  | term :: rest => by
    simp [mapNamesList, mapNames_mapNames inverse inverse' term, mapNamesList_mapNamesList inverse inverse' rest]

theorem mapNamesEntries_mapNamesEntries {pids refs pids' refs' : List Nat → List Nat}
    (inverse : ∀ names, pids' (pids names) = names) (inverse' : ∀ names, refs' (refs names) = names) :
    ∀ entries : List (Term × Term), mapNamesEntries pids' refs' (mapNamesEntries pids refs entries) = entries
  | [] => rfl
  | (key, value) :: rest => by
    simp [mapNamesEntries, mapNames_mapNames inverse inverse' key, mapNames_mapNames inverse inverse' value,
      mapNamesEntries_mapNamesEntries inverse inverse' rest]
end

/-- A renamed term. -/
@[expose] def rename (ρ : Renaming) : Term → Term := mapNames ρ.name ρ.ref

/-- Renamed terms. -/
@[expose] def renameList (ρ : Renaming) : List Term → List Term := mapNamesList ρ.name ρ.ref

/-- Renamed bindings. -/
@[expose] def renameEntries (ρ : Renaming) : List (Term × Term) → List (Term × Term) := mapNamesEntries ρ.name ρ.ref

@[simp] theorem renameList_nil (ρ : Renaming) : renameList ρ [] = [] := rfl
@[simp] theorem renameList_cons (ρ : Renaming) (term : Term) (rest : List Term) :
    renameList ρ (term :: rest) = term.rename ρ :: renameList ρ rest := rfl
@[simp] theorem renameEntries_nil (ρ : Renaming) : renameEntries ρ [] = [] := rfl
@[simp] theorem renameEntries_cons (ρ : Renaming) (key value : Term) (rest : List (Term × Term)) :
    renameEntries ρ ((key, value) :: rest) = (key.rename ρ, value.rename ρ) :: renameEntries ρ rest := rfl

theorem renameList_eq (ρ : Renaming) : ∀ terms : List Term, renameList ρ terms = terms.map (rename ρ)
  | [] => rfl
  | _ :: rest => by simp [renameList_eq ρ rest]

theorem renameEntries_eq (ρ : Renaming) : ∀ entries : List (Term × Term),
    renameEntries ρ entries = entries.map fun entry => (rename ρ entry.1, rename ρ entry.2)
  | [] => rfl
  | (_, _) :: rest => by simp [renameEntries_eq ρ rest]

@[simp] theorem rename_reference (ρ : Renaming) (r : List Nat) : (reference r).rename ρ = reference (ρ.ref r) := by
  simp only [rename, mapNames]
@[simp] theorem rename_pid (ρ : Renaming) (p : PID) : (pid p).rename ρ = pid (ρ.name p) := by simp only [rename, mapNames]
@[simp] theorem rename_function (ρ : Renaming) (external : Bool) (module name : String) (arity : Nat)
    (captures : Array Term) :
    (function external module name arity captures).rename ρ =
      function external module name arity ⟨renameList ρ captures.toList⟩ := by
  cases captures; simp only [rename, mapNames, renameList]
@[simp] theorem rename_tuple (ρ : Renaming) (elements : Array Term) :
    (tuple elements).rename ρ = tuple ⟨renameList ρ elements.toList⟩ := by
  cases elements; simp only [rename, mapNames, renameList]
@[simp] theorem rename_map (ρ : Renaming) (entries : List (Term × Term)) :
    (map entries).rename ρ = map (renameEntries ρ entries) := by simp only [rename, mapNames, renameEntries]
@[simp] theorem rename_cons (ρ : Renaming) (head tail : Term) :
    (cons head tail).rename ρ = cons (head.rename ρ) (tail.rename ρ) := by simp only [rename, mapNames]
@[simp] theorem rename_integer (ρ : Renaming) (n : Int) : (integer n).rename ρ = integer n := by simp only [rename, mapNames]
@[simp] theorem rename_float (ρ : Renaming) (f : FiniteFloat) : (float f).rename ρ = float f := by simp only [rename, mapNames]
@[simp] theorem rename_atom (ρ : Renaming) (a : String) : (atom a).rename ρ = atom a := by simp only [rename, mapNames]
@[simp] theorem rename_nil (ρ : Renaming) : nil.rename ρ = nil := by simp only [rename, mapNames]
@[simp] theorem rename_bitstring (ρ : Renaming) (bytes : ByteArray) (lastBits : Fin 8)
    (valid : Bitstring.Valid bytes lastBits) : (bitstring bytes lastBits valid).rename ρ = bitstring bytes lastBits valid := by
  simp only [rename, mapNames]

/-- A left inverse of a renaming's names, for proofs. -/
noncomputable def unname (ρ : Renaming) (names : List Nat) : List Nat :=
  open Classical in if found : ∃ original, ρ.name original = names then found.choose else names

theorem unname_name (ρ : Renaming) (names : List Nat) : unname ρ (ρ.name names) = names := by
  have found : ∃ original, ρ.name original = ρ.name names := ⟨names, rfl⟩
  simp only [unname, found, dite_true]
  exact ρ.name_injective found.choose_spec

/-- A left inverse of a renaming's references, for proofs. -/
noncomputable def unref (ρ : Renaming) (reference : List Nat) : List Nat :=
  open Classical in if found : ∃ original, ρ.ref original = reference then found.choose else reference

theorem unref_ref (ρ : Renaming) (reference : List Nat) : unref ρ (ρ.ref reference) = reference := by
  have found : ∃ original, ρ.ref original = ρ.ref reference := ⟨reference, rfl⟩
  simp only [unref, found, dite_true]
  exact ρ.ref_injective found.choose_spec

theorem rename_injective (ρ : Renaming) : Function.Injective (rename ρ) := fun a b same => by
  rw [← mapNames_mapNames (unname_name ρ) (unref_ref ρ) a, ← mapNames_mapNames (unname_name ρ) (unref_ref ρ) b]
  exact congrArg _ same

@[simp] theorem rename_inj (ρ : Renaming) {a b : Term} : a.rename ρ = b.rename ρ ↔ a = b :=
  (rename_injective ρ).eq_iff

mutual
@[simp] theorem nesting_rename (ρ : Renaming) : ∀ term : Term, nesting (term.rename ρ) = nesting term
  | .function _ _ _ _ ⟨captures⟩ => by simp [nesting, nestingList_rename ρ captures]
  | .tuple ⟨elements⟩ => by simp [nesting, nestingList_rename ρ elements]
  | .map entries => by simp [nesting, nestingEntries_rename ρ entries]
  | .cons head tail => by simp [nesting, nesting_rename ρ head, nesting_rename ρ tail]
  | .reference _ | .pid _ | .integer _ | .float _ | .atom _ | .nil | .bitstring .. => by simp [nesting]

theorem nestingList_rename (ρ : Renaming) : ∀ terms : List Term, nestingList (renameList ρ terms) = nestingList terms
  | [] => rfl
  | term :: rest => by simp [nestingList, nesting_rename ρ term, nestingList_rename ρ rest]

theorem nestingEntries_rename (ρ : Renaming) :
    ∀ entries : List (Term × Term), nestingEntries (renameEntries ρ entries) = nestingEntries entries
  | [] => rfl
  | (key, value) :: rest => by
    simp [nestingEntries, nesting_rename ρ key, nesting_rename ρ value, nestingEntries_rename ρ rest]
end

@[simp] theorem fuel_rename (ρ : Renaming) (a b : Term) : fuel (a.rename ρ) (b.rename ρ) = fuel a b := by
  simp [fuel]

/-! ### Equalities do not see names -/

private theorem equalLists_rename {ρ : Renaming} {eq : Term → Term → Bool}
    (same : ∀ a b, eq (a.rename ρ) (b.rename ρ) = eq a b) :
    ∀ first second : List Term,
      Compare.equalLists eq (renameList ρ first) (renameList ρ second) = Compare.equalLists eq first second
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | a :: rest, b :: rest' => by
    simp [Compare.equalLists, same, equalLists_rename same rest rest']

private theorem lookupBy_rename {ρ : Renaming} {keyEq : Term → Term → Bool}
    (same : ∀ a b, keyEq (a.rename ρ) (b.rename ρ) = keyEq a b) (key : Term) :
    ∀ entries : List (Term × Term),
      Compare.lookupBy keyEq (renameEntries ρ entries) (key.rename ρ) =
        (Compare.lookupBy keyEq entries key).map (rename ρ)
  | [] => rfl
  | (key', value) :: rest => by
    have ih := lookupBy_rename same key rest
    simp only [Compare.lookupBy, renameEntries_cons, List.find?_cons, same] at ih ⊢
    cases keyEq key key' <;> simp [ih]

private theorem optionRel_rename {ρ : Renaming} {rel : Term → Term → Bool}
    (same : ∀ a b, rel (a.rename ρ) (b.rename ρ) = rel a b) :
    ∀ first second : Option Term,
      Compare.optionRel rel (first.map (rename ρ)) (second.map (rename ρ)) = Compare.optionRel rel first second
  | some _, some _ => same _ _
  | none, none | some _, none | none, some _ => rfl

private theorem equalMaps_rename {ρ : Renaming} {keyEq valueEq : Term → Term → Bool}
    (sameKey : ∀ a b, keyEq (a.rename ρ) (b.rename ρ) = keyEq a b)
    (sameValue : ∀ a b, valueEq (a.rename ρ) (b.rename ρ) = valueEq a b) (first second : List (Term × Term)) :
    Compare.equalMaps keyEq valueEq (renameEntries ρ first) (renameEntries ρ second) =
      Compare.equalMaps keyEq valueEq first second := by
  have lookups := lookupBy_rename sameKey
  simp only [Compare.equalMaps, renameEntries_eq, List.all_map, Function.comp_def]
  rw [← renameEntries_eq, ← renameEntries_eq]
  simp only [lookups, optionRel_rename sameValue, Option.isSome_map]

private theorem equalStep_rename {ρ : Renaming} (exact : Bool) {eq exactEq : Term → Term → Bool}
    (same : ∀ a b, eq (a.rename ρ) (b.rename ρ) = eq a b)
    (sameExact : ∀ a b, exactEq (a.rename ρ) (b.rename ρ) = exactEq a b) (a b : Term) :
    Compare.equalStep exact eq exactEq (a.rename ρ) (b.rename ρ) = Compare.equalStep exact eq exactEq a b := by
  cases a <;> cases b <;>
    simp only [rename_reference, rename_pid, rename_function, rename_tuple, rename_map, rename_cons,
      rename_integer, rename_float, rename_atom, rename_nil, rename_bitstring, Compare.equalStep,
      Renaming.name_beq, Renaming.ref_beq, equalLists_rename same, equalMaps_rename sameExact same, same]

@[simp] theorem equalExact_rename (ρ : Renaming) : ∀ (fuel : Nat) (a b : Term),
    equalExact fuel (a.rename ρ) (b.rename ρ) = equalExact fuel a b
  | 0, _, _ => rfl
  | fuel + 1, a, b =>
    equalStep_rename Bool.true (equalExact_rename ρ fuel) (equalExact_rename ρ fuel) a b

@[simp] theorem equal_rename (ρ : Renaming) : ∀ (fuel : Nat) (a b : Term),
    equal fuel (a.rename ρ) (b.rename ρ) = equal fuel a b
  | 0, _, _ => rfl
  | fuel + 1, a, b =>
    equalStep_rename Bool.false (equal_rename ρ fuel) (equalExact_rename ρ fuel) a b

end Lynx.Term

/-! ## Renaming the model -/

namespace Lynx.Concurrent

open Lynx

attribute [local instance high] Kernel.pidBEq

namespace Renaming

variable (ρ : Renaming)

/-- A renamed signal. -/
@[expose] def signal : Signal → Signal
  | .message message => .message (message.rename ρ)
  | .aliasMessage alias message => .aliasMessage (ρ.ref alias) (message.rename ρ)
  | .exit reason linked normalKills => .exit (reason.rename ρ) linked normalKills
  | .monitor reference => .monitor (ρ.ref reference)
  | .down reference reason => .down (ρ.ref reference) (reason.rename ρ)
  | .reply value => .reply (value.rename ρ)
  | .link => .link
  | .unlink id => .unlink id
  | .unlinkAck id => .unlinkAck id
  | .isAlive => .isAlive
  | .flush => .flush

/-- A renamed queued signal. -/
@[expose] def entry (entry : Entry) : Entry := ⟨ρ.name entry.source, ρ.signal entry.signal⟩

/-- Renamed bindings. -/
@[expose] def pairs (entries : List (Term × Term)) : List (Term × Term) :=
  entries.map fun entry => (entry.1.rename ρ, entry.2.rename ρ)

/-- Renamed monitors: each reference and process. -/
@[expose] def monitors (monitors : List (List Nat × PID)) : List (List Nat × PID) :=
  monitors.map fun monitor => (ρ.ref monitor.1, ρ.name monitor.2)

/-- What a renamed process that ended has left to send. -/
@[expose] def exiting (exiting : Exiting) : Exiting :=
  ⟨exiting.reason.rename ρ, exiting.links.map ρ.name, ρ.monitors exiting.downs⟩

/-- The renamed record of a process: names, and the counters that allocate
them, renamed by the process's own map. -/
@[expose] def process (owner : PID) (process : ProcessState) : ProcessState :=
  { process with
    queue := process.queue.map ρ.entry
    mailbox := process.mailbox.map (Term.rename ρ)
    pdict := ρ.pairs process.pdict
    recorded := process.recorded.map (Term.rename ρ)
    refCounter := ρ.count owner process.refCounter
    children := ρ.number owner process.children
    links := process.links.map fun link => (ρ.name link.1, link.2)
    monitors := ρ.monitors process.monitors
    monitoring := ρ.monitors process.monitoring
    aliases := process.aliases.map ρ.ref
    parked := process.parked.map fun parked => (ρ.name parked.1, ρ.ref parked.2)
    eagerExits := process.eagerExits.map ρ.name
    exiting := process.exiting.map ρ.exiting }

/-- A renamed timer. -/
@[expose] def timer (timer : Timer) : Timer :=
  { timer with reference := ρ.ref timer.reference, destination := ρ.name timer.destination
               message := timer.message.rename ρ }

/-- A renamed persistent term update. -/
@[expose] def update (update : Update) : Update :=
  { update with owner := ρ.name update.owner, key := update.key.rename ρ, value := update.value.map (Term.rename ρ) }

/-- Renamed persistent terms. -/
@[expose] def persistent (terms : PersistentTerms) : PersistentTerms :=
  ⟨ρ.pairs terms.table, terms.staged.map ρ.update⟩

/-- A renamed state. Renaming keeps PID order, so records, timers and
published states stay sorted. The time elapsed is read through the inverse of
the renaming, which proofs alone use. -/
@[expose] noncomputable def state (state : State) : State where
  processes := state.processes.map fun entry => (ρ.name entry.1, ρ.process entry.1 entry.2)
  timers := state.timers.map ρ.timer
  persistent := ρ.persistent state.persistent
  elapsed := fun processId => state.elapsed (Term.unname ρ processId)
  timerCanceled := state.timerCanceled
  published := state.published.map fun entry => (ρ.name entry.1, entry.2.rename ρ)

/-- A renamed exception. -/
@[expose] def exception : Exception → Exception
  | .error reason => .error (reason.rename ρ)
  | .throw reason => .throw (reason.rename ρ)
  | .exit reason => .exit (reason.rename ρ)
  | .exhausted => .exhausted

/-- What a renamed process waits for. -/
@[expose] def wait : Wait → Wait
  | .flush reply => .flush (reply.rename ρ)
  | .reply source => .reply (ρ.name source)
  | .exit => .exit
  | .choose domain => .choose (domain.map (Term.rename ρ))

/-- A renaming fits a state when it renames the names processes allocate next
as they will be allocated: each live process's maps shift the numbers from its
counters up, and the children it has yet to spawn and their descendants keep
their numbers. Processes that ended allocate nothing, so their
names are free to be renamed. -/
def Fits (state : State) : Prop :=
  ∀ processId process, (processId, process) ∈ state.processes → process.exiting = none →
    (∀ n, process.refCounter ≤ n → ρ.count processId (n + 1) = ρ.count processId n + 1) ∧
    (∀ n, process.children ≤ n → ρ.number processId (n + 1) = ρ.number processId n + 1) ∧
    (∀ child, process.children < child → ∀ rest n,
      ρ.number (processId ++ child :: rest) n = n ∧ ρ.count (processId ++ child :: rest) n = n)

/-- A renaming fits an environment when its process's map shifts the next two
numbers from its reference counter, so that the renamed references allocated
next are the renamed ones: two, as `GenServer.start` predicts the reference its
spawn monitors with after the tag it allocates. Only those: an environment a
process read in the past fits a renaming whose numbers above them have gaps,
from references later turns allocated and forgot. -/
def EnvFits (owner : PID) (env : Environment) : Prop :=
  env.currentPid = owner ∧ ρ.count owner (env.refCounter + 1) = ρ.count owner env.refCounter + 1 ∧
    ρ.count owner (env.refCounter + 2) = ρ.count owner env.refCounter + 2

theorem EnvFits.owned {owner : PID} {env : Environment} (fits : ρ.EnvFits owner env) :
    env.currentPid = owner := fits.1

theorem EnvFits.one {owner : PID} {env : Environment} (fits : ρ.EnvFits owner env) :
    ρ.count owner (env.refCounter + 1) = ρ.count owner env.refCounter + 1 := fits.2.1

theorem EnvFits.two {owner : PID} {env : Environment} (fits : ρ.EnvFits owner env) :
    ρ.count owner (env.refCounter + 2) = ρ.count owner env.refCounter + 2 := fits.2.2

/-- The renamed environment of a process: its reference counter renamed by the
process's map. -/
@[expose] def envOf (owner : PID) (env : Environment) : Environment :=
  { env with currentPid := ρ.name env.currentPid, refCounter := ρ.count owner env.refCounter
             pdict := ρ.pairs env.pdict, recorded := env.recorded.map (Term.rename ρ) }

theorem number_shift {owner : PID} {start : Nat} (shift : ∀ n, start ≤ n → ρ.number owner (n + 1) = ρ.number owner n + 1) :
    ∀ k, ρ.number owner (start + k) = ρ.number owner start + k
  | 0 => rfl
  | k + 1 => by rw [← Nat.add_assoc, shift _ (Nat.le_add_right _ _), number_shift shift k, Nat.add_assoc]

/-! ### Records by PID -/

@[simp] theorem name_beq' (a b : List Nat) : (ρ.name a == ρ.name b) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, name_inj]

@[simp] theorem name_bne (a b : List Nat) : (ρ.name a != ρ.name b) = (a != b) := by
  simp only [bne, name_beq']

@[simp] theorem ref_beq' (a b : List Nat) : (ρ.ref a == ρ.ref b) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ref_inj]

@[simp] theorem ref_bne (a b : List Nat) : (ρ.ref a != ρ.ref b) = (a != b) := by
  simp only [bne, ref_beq']

@[simp] theorem ref_pidEq (a b : List Nat) :
    Kernel.pidEq (ρ.ref a) (ρ.ref b) = Kernel.pidEq a b := by
  rw [Bool.eq_iff_iff, Kernel.pidEq_iff, Kernel.pidEq_iff, ref_inj]

@[simp] theorem number_le_iff (owner : PID) {a b : Nat} : ρ.number owner a ≤ ρ.number owner b ↔ a ≤ b := by
  rw [← Nat.not_lt, ← Nat.not_lt, number_lt_iff]

@[simp] theorem number_eq_zero (owner : PID) {n : Nat} : ρ.number owner n = 0 ↔ n = 0 := by
  constructor
  · intro same; exact (ρ.number_inj owner).1 (same.trans (ρ.zero owner).symm)
  · intro same; rw [same, ρ.zero]

theorem number_max (owner : PID) (a b : Nat) : ρ.number owner (max a b) = max (ρ.number owner a) (ρ.number owner b) := by
  by_cases le : a ≤ b
  · rw [Nat.max_eq_right le, Nat.max_eq_right ((ρ.number_le_iff owner).2 le)]
  · have : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_le le)
    rw [Nat.max_eq_left this, Nat.max_eq_left ((ρ.number_le_iff owner).2 this)]

@[simp] theorem count_le_iff (owner : PID) {a b : Nat} : ρ.count owner a ≤ ρ.count owner b ↔ a ≤ b := by
  rw [← Nat.not_lt, ← Nat.not_lt, count_lt_iff]

@[simp] theorem count_eq_zero (owner : PID) {n : Nat} : ρ.count owner n = 0 ↔ n = 0 := by
  constructor
  · intro same; exact (ρ.count_inj owner).1 (same.trans (ρ.countZero owner).symm)
  · intro same; rw [same, ρ.countZero]

theorem count_max (owner : PID) (a b : Nat) : ρ.count owner (max a b) = max (ρ.count owner a) (ρ.count owner b) := by
  by_cases le : a ≤ b
  · rw [Nat.max_eq_right le, Nat.max_eq_right ((ρ.count_le_iff owner).2 le)]
  · have : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_le le)
    rw [Nat.max_eq_left this, Nat.max_eq_left ((ρ.count_le_iff owner).2 this)]

/-- Renamed entries by PID, each renamed by its own process. -/
@[expose] def records {β : Type} (change : PID → β → β) (entries : List (PID × β)) : List (PID × β) :=
  entries.map fun entry => (ρ.name entry.1, change entry.1 entry.2)

theorem records_insertSorted {β : Type} (change : PID → β → β) (processId : PID) (value : β) :
    ∀ entries : List (PID × β),
      ρ.records change (insertSorted processId value entries) =
        insertSorted (ρ.name processId) (change processId value) (ρ.records change entries)
  | [] => rfl
  | (other, record) :: rest => by
    simp only [records] at *
    simp only [insertSorted, List.map_cons, pidBefore_name]
    cases pidBefore processId other
    · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.cons.injEq, true_and]
      exact records_insertSorted change processId value rest
    · simp

theorem records_filter {β : Type} (change : PID → β → β) (processId : PID) (entries : List (PID × β)) :
    ρ.records change (Kernel.filter (·.1 != processId) entries) =
      Kernel.filter (·.1 != ρ.name processId) (ρ.records change entries) := by
  simp only [records, Kernel.filter_eq, List.filter_map, Function.comp_def, name_bne]

theorem records_insertRecord {β : Type} (change : PID → β → β) (processId : PID) (value : β)
    (entries : List (PID × β)) :
    ρ.records change (insertRecord processId value entries) =
      insertRecord (ρ.name processId) (change processId value) (ρ.records change entries) := by
  simp only [insertRecord, Kernel.insertSorted_eq, records_insertSorted, records_filter]

theorem lookup_records {β : Type} (change : PID → β → β) (key : PID) :
    ∀ entries : List (PID × β),
      Kernel.lookup (ρ.name key) (ρ.records change entries) = (Kernel.lookup key entries).map (change key)
  | [] => rfl
  | (other, value) :: rest => by
    have ih := lookup_records change key rest
    simp only [records, Kernel.lookup_eq] at ih ⊢
    simp only [List.map_cons, List.lookup_cons, ih]
    by_cases same : key = other
    · subst same; simp
    · have differ : (key == other) = false := by simp [same]
      have differ' : (ρ.name key == ρ.name other) = false := by simp [same]
      simp [differ, differ']

theorem state_processes (state : State) :
    (ρ.state state).processes = ρ.records ρ.process state.processes := rfl

@[simp] theorem record_state (state : State) (processId : PID) :
    (ρ.state state).record (ρ.name processId) = (state.record processId).map (ρ.process processId) := by
  simp only [State.record, state_processes, lookup_records]

@[simp] theorem process_empty (owner : PID) : ρ.process owner {} = {} := by
  simp [process, monitors, pairs, ρ.zero, ρ.countZero]

@[simp] theorem process_state (state : State) (processId : PID) :
    (ρ.state state).process (ρ.name processId) = ρ.process processId (state.process processId) := by
  simp only [State.process, record_state]
  cases state.record processId <;> simp

@[simp] theorem process_exiting (owner : PID) (p : ProcessState) :
    (ρ.process owner p).exiting = p.exiting.map ρ.exiting := rfl
@[simp] theorem process_queue (owner : PID) (p : ProcessState) : (ρ.process owner p).queue = p.queue.map ρ.entry := rfl
@[simp] theorem process_mailbox (owner : PID) (p : ProcessState) :
    (ρ.process owner p).mailbox = p.mailbox.map (Term.rename ρ) := rfl
@[simp] theorem process_pdict (owner : PID) (p : ProcessState) : (ρ.process owner p).pdict = ρ.pairs p.pdict := rfl
@[simp] theorem process_recorded (owner : PID) (p : ProcessState) :
    (ρ.process owner p).recorded = p.recorded.map (Term.rename ρ) := rfl
@[simp] theorem process_refCounter (owner : PID) (p : ProcessState) :
    (ρ.process owner p).refCounter = ρ.count owner p.refCounter := rfl
@[simp] theorem process_children (owner : PID) (p : ProcessState) :
    (ρ.process owner p).children = ρ.number owner p.children := rfl
@[simp] theorem process_links (owner : PID) (p : ProcessState) :
    (ρ.process owner p).links = p.links.map fun link => (ρ.name link.1, link.2) := rfl
@[simp] theorem process_monitors (owner : PID) (p : ProcessState) :
    (ρ.process owner p).monitors = ρ.monitors p.monitors := rfl
@[simp] theorem process_monitoring (owner : PID) (p : ProcessState) :
    (ρ.process owner p).monitoring = ρ.monitors p.monitoring := rfl
@[simp] theorem process_aliases (owner : PID) (p : ProcessState) : (ρ.process owner p).aliases = p.aliases.map ρ.ref := rfl
@[simp] theorem process_trapExit (owner : PID) (p : ProcessState) : (ρ.process owner p).trapExit = p.trapExit := rfl
@[simp] theorem process_cancels (owner : PID) (p : ProcessState) : (ρ.process owner p).cancels = p.cancels := rfl
@[simp] theorem process_unlinks (owner : PID) (p : ProcessState) : (ρ.process owner p).unlinks = p.unlinks := rfl
@[simp] theorem process_parked (owner : PID) (p : ProcessState) :
    (ρ.process owner p).parked = p.parked.map fun parked => (ρ.name parked.1, ρ.ref parked.2) := rfl
@[simp] theorem process_eagerExits (owner : PID) (p : ProcessState) :
    (ρ.process owner p).eagerExits = p.eagerExits.map ρ.name := rfl
@[simp] theorem entry_source (e : Entry) : (ρ.entry e).source = ρ.name e.source := rfl
@[simp] theorem entry_signal (e : Entry) : (ρ.entry e).signal = ρ.signal e.signal := rfl

@[simp] theorem alive_state (state : State) (processId : PID) :
    (ρ.state state).alive (ρ.name processId) = state.alive processId := by
  simp only [State.alive, record_state]
  cases state.record processId <;> simp [Option.isNone_map]

@[simp] theorem gone_state (state : State) (processId : PID) :
    (ρ.state state).gone (ρ.name processId) = state.gone processId := by
  simp [State.gone]

theorem state_set (state : State) (processId : PID) (process : ProcessState) :
    ρ.state (state.set processId process) = (ρ.state state).set (ρ.name processId) (ρ.process processId process) := by
  simp only [Renaming.state, State.set]
  congr 1
  exact ρ.records_insertRecord ρ.process processId process state.processes

theorem state_remove (state : State) (processId : PID) :
    ρ.state (state.remove processId) = (ρ.state state).remove (ρ.name processId) := by
  simp only [Renaming.state, State.remove]
  congr 1
  exact ρ.records_filter ρ.process processId state.processes

theorem state_modify (state : State) (processId : PID) (change change' : ProcessState → ProcessState)
    (renamed : ∀ process, state.record processId = some process →
      change' (ρ.process processId process) = ρ.process processId (change process)) :
    ρ.state (state.modify processId change) = (ρ.state state).modify (ρ.name processId) change' := by
  unfold State.modify
  rw [record_state]
  cases found : state.record processId with
  | none => rfl
  | some process => simp only [Option.map_some]; rw [state_set, renamed _ found]

theorem view_state (state : State) (processId : PID) :
    (ρ.state state).view (ρ.name processId) = ρ.envOf processId (state.view processId) := by
  simp only [State.view, process_state]; rfl

theorem state_store (state : State) (processId : PID) (env : Environment) :
    ρ.state (state.store processId env) = (ρ.state state).store (ρ.name processId) (ρ.envOf processId env) := by
  exact ρ.state_modify state _ _ _ fun _ _ => by simp [process, Renaming.envOf, count_max]

theorem state_append (state : State) (processId : PID) (message : Term) :
    ρ.state (state.append processId message) = (ρ.state state).append (ρ.name processId) (message.rename ρ) := by
  exact ρ.state_modify state processId _ _ fun _ _ => by simp [process, Kernel.append_eq]

theorem state_publish (state : State) (processId : PID) (published : Term) :
    ρ.state (state.publish processId published) = (ρ.state state).publish (ρ.name processId) (published.rename ρ) := by
  have := records_insertRecord ρ (fun _ (term : Term) => term.rename ρ) processId published state.published
  simp only [records] at this
  simp only [Renaming.state, State.publish, this]

/-! ### Allocation and signals -/

@[simp] theorem name_dropLast (names : List Nat) : (ρ.name names).dropLast = ρ.name names.dropLast := by
  rcases List.eq_nil_or_concat names with same | ⟨init, last, same⟩ <;> subst same <;> simp

@[simp] theorem name_getLast? (names : List Nat) :
    (ρ.name names).getLast? = names.getLast?.map (ρ.number names.dropLast) := by
  rcases List.eq_nil_or_concat names with same | ⟨init, last, same⟩ <;> subst same <;> simp

/-- A renaming fits a state's allocation by a process when the process's map
shifts the numbers from its reference counter up. -/
theorem state_allocate (state : State) (processId : PID)
    (shift : ρ.count processId ((state.process processId).refCounter + 1) =
      ρ.count processId (state.process processId).refCounter + 1) :
    (ρ.state state).allocate (ρ.name processId) =
      (ρ.ref (state.allocate processId).1, ρ.state (state.allocate processId).2) := by
  unfold State.allocate
  simp only [process_state, process_refCounter, Kernel.append_eq, ref_append, shift]
  rw [ρ.state_modify state processId (fun process => { process with refCounter := process.refCounter + 1 })
    (fun process => { process with refCounter := process.refCounter + 1 }) fun process found => by
      have : state.process processId = process := by simp [State.process, found]
      subst this
      simp [Renaming.process, shift]]

@[simp] theorem allocated_state (state : State) (owner : PID) (reference : List Nat) :
    (ρ.state state).allocated (ρ.name owner) (ρ.ref reference) = state.allocated owner reference := by
  unfold State.allocated
  simp only [ref_dropLast, name_beq', process_state, process_refCounter, ref_getLast?]
  by_cases same : reference.dropLast = owner
  · subst same
    cases reference.getLast? with
    | none => simp
    | some count =>
      simp only [Option.map_some, count_le_iff]
      have : (1 ≤ ρ.count reference.dropLast count) = (1 ≤ count) := by
        apply propext; constructor
        · intro le; exact Nat.pos_of_ne_zero fun zero => by simp [zero, ρ.countZero] at le
        · intro le; exact Nat.pos_of_ne_zero fun zero => by
            rw [count_eq_zero] at zero; omega
      simp [this]
  · have : (reference.dropLast == owner) = false := by simp [same]
    simp [this]

@[simp] theorem inertEntry_state (state : State) (processId : PID) (entry : Entry) :
    (ρ.state state).inertEntry (ρ.name processId) (ρ.entry entry) = state.inertEntry processId entry := by
  obtain ⟨source, signal⟩ := entry
  cases signal <;> simp [State.inertEntry, Renaming.entry, Renaming.signal, monitors, Function.comp_def,
    Kernel.contains_eq, Kernel.any_eq, List.any_map]

@[simp] theorem keepEntry_state (state : State) (processId : PID) (process : ProcessState) (entry : Entry) :
    (ρ.state state).keepEntry (ρ.name processId) (ρ.process processId process) (ρ.entry entry) =
      state.keepEntry processId process entry := by
  simp only [State.keepEntry, inertEntry_state, process_exiting, Option.isSome_map, entry_source, gone_state]

@[simp] theorem answersEntry_state (state : State) (entry : Entry) :
    (ρ.state state).answersEntry (ρ.entry entry) = state.answersEntry entry := by
  obtain ⟨source, signal⟩ := entry
  cases signal <;> simp [State.answersEntry, Renaming.entry, Renaming.signal]

theorem state_fallback (state : State) (source target : PID) (signal : Signal) :
    ρ.state (state.fallback source target signal) =
      (ρ.state state).fallback (ρ.name source) (ρ.name target) (ρ.signal signal) := by
  cases signal <;> simp only [State.fallback, Renaming.signal] <;>
    first
    | rfl
    | exact ρ.state_modify state source _ _ fun _ _ => by
        simp [process, Kernel.append_eq, Kernel.filter_eq, List.filter_map, Function.comp_def, Renaming.entry,
          Renaming.signal]

theorem state_enqueue (state : State) (source target : PID) (signal : Signal) :
    ρ.state (state.enqueue source target signal) =
      (ρ.state state).enqueue (ρ.name source) (ρ.name target) (ρ.signal signal) := by
  unfold State.enqueue
  rw [record_state]
  cases found : state.record target with
  | none => simp only [Option.map_none]; exact ρ.state_fallback _ _ _ _
  | some record =>
    simp only [Option.map_some, process_exiting, Option.isNone_map]
    cases live : record.exiting.isNone
    · simp only [Bool.false_eq_true, ite_false]; exact ρ.state_fallback _ _ _ _
    · simp only [ite_true]; rw [state_set]; simp [Renaming.process, Kernel.append_eq]; rfl

theorem state_unpark (state : State) (processId : PID) :
    ρ.state (state.unpark processId) = (ρ.state state).unpark (ρ.name processId) := by
  unfold State.unpark
  rw [process_state, process_parked]
  cases (state.process processId).parked with
  | none => rfl
  | some parked =>
    simp only [Option.map_some]
    rw [state_enqueue, ρ.state_modify state processId (fun process => { process with parked := none })
      (fun process => { process with parked := none }) fun _ _ => rfl]
    rfl

theorem state_send (state : State) (source target : PID) (signal : Signal) :
    ρ.state (state.send source target signal) = (ρ.state state).send (ρ.name source) (ρ.name target) (ρ.signal signal) := by
  unfold State.send
  rw [process_state, process_parked]
  cases (state.process source).parked with
  | none => exact ρ.state_enqueue _ _ _ _
  | some parked =>
    simp only [Option.map_some, name_beq']
    split <;> simp only [state_enqueue, state_unpark]

/-! ### Lists of renamed names -/

@[simp] theorem kfilter_map {β γ : Type} (keep : γ → Bool) (change : β → γ) (l : List β) :
    Kernel.filter keep (l.map change) = (Kernel.filter (fun x => keep (change x)) l).map change := by
  simp [Kernel.filter_eq, List.filter_map, Function.comp_def]

@[simp] theorem any_map {β γ : Type} (l : List β) (f : β → γ) (p : γ → Bool) :
    Kernel.any (l.map f) p = Kernel.any l (p ∘ f) := by
  simp [Kernel.any_eq, List.any_map]

@[simp] theorem contains_map_name (names : List (List Nat)) (name : List Nat) :
    Kernel.contains (names.map ρ.name) (ρ.name name) = Kernel.contains names name := by
  simp only [Kernel.contains_eq, List.contains_eq_any_beq, List.any_map, Function.comp_def, name_beq']

theorem filter_map_name (names : List (List Nat)) (name : List Nat) :
    Kernel.filter (· != ρ.name name) (names.map ρ.name) = (Kernel.filter (· != name) names).map ρ.name := by
  rw [kfilter_map]; simp only [name_bne]

@[simp] theorem list_filter_map_name (names : List (List Nat)) (name : List Nat) :
    List.filter (· != ρ.name name) (names.map ρ.name) = (List.filter (· != name) names).map ρ.name := by
  rw [List.filter_map]; simp only [Function.comp_def, name_bne]

@[simp] theorem list_filter_map_fst {β : Type} (entries : List (PID × β)) (processId : PID) (change : β → β) :
    List.filter (fun x => x.1 != ρ.name processId) (entries.map fun x => (ρ.name x.1, change x.2)) =
      (List.filter (fun x => x.1 != processId) entries).map fun x => (ρ.name x.1, change x.2) := by
  rw [List.filter_map]; simp only [Function.comp_def, name_bne]

@[simp] theorem list_filter_map_link (links : List (PID × Option Nat)) (processId : PID) :
    List.filter (fun x => x.1 != ρ.name processId) (links.map fun x => (ρ.name x.1, x.2)) =
      (List.filter (fun x => x.1 != processId) links).map fun x => (ρ.name x.1, x.2) := by
  rw [List.filter_map]; simp only [Function.comp_def, name_bne]

@[simp] theorem list_filter_map_monitor (entries : List (List Nat × PID)) (reference : List Nat) :
    List.filter (fun x => x.1 != ρ.ref reference) (entries.map fun x => (ρ.ref x.1, ρ.name x.2)) =
      (List.filter (fun x => x.1 != reference) entries).map fun x => (ρ.ref x.1, ρ.name x.2) := by
  rw [List.filter_map]; simp only [Function.comp_def, ref_bne]

theorem erase_map_ref (aliases : List (List Nat)) (reference : List Nat) :
    Kernel.erase (aliases.map ρ.ref) (ρ.ref reference) = (Kernel.erase aliases reference).map ρ.ref := by
  simp only [Kernel.erase_eq]
  induction aliases with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.map_cons, List.erase_cons, ref_beq']
    split <;> simp [ih]

@[simp] theorem contains_map_ref (names : List (List Nat)) (reference : List Nat) :
    Kernel.contains (names.map ρ.ref) (ρ.ref reference) = Kernel.contains names reference := by
  simp only [Kernel.contains_eq, List.contains_eq_any_beq, List.any_map, Function.comp_def, ref_beq']

@[simp] theorem list_filter_map_ref (names : List (List Nat)) (reference : List Nat) :
    List.filter (· != ρ.ref reference) (names.map ρ.ref) = (List.filter (· != reference) names).map ρ.ref := by
  rw [List.filter_map]; simp only [Function.comp_def, ref_bne]

theorem insertPid_map (processId : PID) :
    ∀ processIds : List PID, (insertPid processId processIds).map ρ.name =
      insertPid (ρ.name processId) (processIds.map ρ.name)
  | [] => rfl
  | other :: rest => by
    simp only [insertPid, List.map_cons, pidBefore_name]
    cases pidBefore processId other
    · simp [insertPid_map processId rest]
    · simp

/-! ### Monitors -/

@[simp] theorem isMonitorMessage_rename (reference : List Nat) (message : Term) :
    isMonitorMessage (ρ.ref reference) (message.rename ρ) = isMonitorMessage reference message := by
  cases message with
  | tuple elements =>
    rcases elements with ⟨elements⟩
    simp only [Term.rename_tuple]
    match elements with
    | [_, found, _, _, _] => cases found <;> simp [isMonitorMessage]
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      simp [isMonitorMessage]
  | _ => simp [isMonitorMessage]

theorem removeMonitorMessage_rename (reference : List Nat) :
    ∀ mailbox : List Term, removeMonitorMessage (ρ.ref reference) (mailbox.map (Term.rename ρ)) =
      (removeMonitorMessage reference mailbox).map (Term.rename ρ)
  | [] => rfl
  | message :: rest => by
    simp only [List.map_cons, removeMonitorMessage, isMonitorMessage_rename]
    split <;> simp [removeMonitorMessage_rename reference rest]

theorem endMonitor_rename (owner : PID) (reference : List Nat) (process : ProcessState) :
    (ρ.process owner process).endMonitor (ρ.ref reference) = ρ.process owner (process.endMonitor reference) := by
  simp only [ProcessState.endMonitor, Renaming.process, monitors, erase_map_ref, kfilter_map, ref_bne]
  congr 1
  cases process.parked with
  | none => rfl
  | some parked => simp only [Option.map_some, ref_beq']; split <;> rfl

@[simp] theorem isMonitorEntry_rename (reference : List Nat) (aliases : List (List Nat)) (entry : Entry) :
    isMonitorEntry (ρ.ref reference) (aliases.map ρ.ref) (ρ.entry entry) = isMonitorEntry reference aliases entry := by
  obtain ⟨source, signal⟩ := entry
  cases signal <;> simp [isMonitorEntry, Renaming.entry, Renaming.signal]

theorem removeMonitorEntry_rename (reference : List Nat) (aliases : List (List Nat)) :
    ∀ queue : List Entry, removeMonitorEntry (ρ.ref reference) (aliases.map ρ.ref) (queue.map ρ.entry) =
      (removeMonitorEntry reference aliases queue).map ρ.entry
  | [] => rfl
  | entry :: rest => by
    simp only [List.map_cons, removeMonitorEntry, isMonitorEntry_rename]
    split <;> simp [removeMonitorEntry_rename reference aliases rest]

theorem flushMonitor_rename (owner : PID) (reference : List Nat) (process : ProcessState) :
    (ρ.process owner process).flushMonitor (ρ.ref reference) = ρ.process owner (process.flushMonitor reference) := by
  unfold ProcessState.flushMonitor
  simp only [process_mailbox, any_map, Function.comp_def, isMonitorMessage_rename]
  split
  · simp only [removeMonitorMessage_rename]; rfl
  · simp only [process_queue, process_aliases, removeMonitorEntry_rename]; rfl

@[simp] theorem isNormal_rename (reason : Term) : isNormal (reason.rename ρ) = isNormal reason := by
  cases reason <;> simp [isNormal] <;> rfl

@[simp] theorem isKill_rename (reason : Term) : isKill (reason.rename ρ) = isKill reason := by
  cases reason <;> simp [isKill] <;> rfl

theorem down_rename (owner source : PID) (reference : List Nat) (reason : Term) (process : ProcessState) :
    (ρ.process owner process).down (ρ.name source) (ρ.ref reference) (reason.rename ρ) =
      ρ.process owner (process.down source reference reason) := by
  unfold ProcessState.down
  simp only [process_eagerExits, contains_map_name, isNormal_rename, process_monitoring, monitors, any_map,
    Function.comp_def, ref_beq']
  split <;> split <;>
    simp only [Renaming.process, monitors, kfilter_map, name_bne, ref_bne, erase_map_ref, Kernel.append_eq,
      List.map_append, List.map_cons, List.map_nil, Term.rename_tuple, Term.renameList_cons, Term.renameList_nil,
      Term.rename_atom, Term.rename_reference, Term.rename_pid] <;> rfl

theorem state_down (state : State) (processId source : PID) (reference : List Nat) (reason : Term) :
    ρ.state (state.down processId source reference reason) =
      (ρ.state state).down (ρ.name processId) (ρ.name source) (ρ.ref reference) (reason.rename ρ) :=
  ρ.state_modify state processId _ _ fun _ _ => ρ.down_rename _ _ _ _ _

theorem demonitor_rename (owner : PID) (reference : List Nat) (flush info : Bool) (process : ProcessState) :
    (ρ.process owner process).demonitor (ρ.ref reference) flush info =
      ρ.process owner (process.demonitor reference flush info) := by
  unfold ProcessState.demonitor
  simp only [process_monitoring, monitors, any_map, Function.comp_def, ref_beq']
  split <;> simp only [endMonitor_rename, flushMonitor_rename]

theorem downQueued_rename (owner : PID) (reference : List Nat) (process : ProcessState) :
    (ρ.process owner process).downQueued (ρ.ref reference) = process.downQueued reference := by
  simp only [ProcessState.downQueued, process_queue, any_map, Function.comp_def]
  congr 1; funext entry
  obtain ⟨source, signal⟩ := entry
  cases signal <;> simp [Renaming.entry, Renaming.signal]

/-! ### Links of a process that ends -/

@[simp] theorem eagerLink_state (state : State) (processId target : PID) (reason : Term) :
    (ρ.state state).eagerLink (ρ.name processId) (ρ.name target) (reason.rename ρ) =
      state.eagerLink processId target reason := by
  unfold State.eagerLink
  simp only [isNormal_rename, alive_state, process_state, process_trapExit, process_queue, any_map]
  congr 2
  congr 1; funext entry
  obtain ⟨source, signal⟩ := entry
  cases signal <;> simp [Renaming.entry, Renaming.signal]

theorem state_linkExit (state : State) (processId target : PID) (reason : Term) :
    ρ.state (state.linkExit processId target reason) =
      (ρ.state state).linkExit (ρ.name processId) (ρ.name target) (reason.rename ρ) := by
  unfold State.linkExit
  rw [eagerLink_state]
  split
  · exact ρ.state_modify state target _ _ fun _ _ => by
      simp [Renaming.process, insertPid_map]
  · rw [state_send]; rfl

theorem state_timers (state : State) (timers : List Timer) :
    ρ.state { state with timers } = { ρ.state state with timers := timers.map ρ.timer } := rfl

@[simp] theorem timer_destination (timer : Timer) : (ρ.timer timer).destination = ρ.name timer.destination := rfl
@[simp] theorem timer_reference (timer : Timer) : (ρ.timer timer).reference = ρ.ref timer.reference := rfl

theorem foldl_links (links : List (PID × Option Nat)) :
    ∀ acc : List PID,
      (Kernel.foldl (fun links (link : PID × Option Nat) =>
          if link.2.isNone then insertPid link.1 links else links) acc links).map ρ.name =
        Kernel.foldl (fun links (link : PID × Option Nat) =>
          if link.2.isNone then insertPid link.1 links else links) (acc.map ρ.name)
          (links.map fun link => (ρ.name link.1, link.2)) := by
  simp only [Kernel.foldl_eq]
  induction links with
  | nil => intro _; rfl
  | cons link rest ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons]
    rw [ih]
    cases link.2.isNone <;> simp [insertPid_map]

/-- The links a process that ends has left to signal (`State.terminate`). -/
private def terminateLinks (process : ProcessState) : List PID :=
  Kernel.foldl (fun links (peer, unlinking) => if unlinking.isNone then insertPid peer links else links) [] process.links

/-- The requests a process that ends keeps queued (`State.terminate`). -/
private def terminateQueue (process : ProcessState) : List Entry :=
  Kernel.filter (fun entry => match entry.signal with
    | .link | .monitor _ | .isAlive => true
    | _ => false) process.queue

/-- The state as a process ends, before its eager link exits (`State.terminate`). -/
private def terminateStart (state : State) (processId : PID) (reason : Term) : State :=
  ({ state with timers := Kernel.filter (·.destination != processId) state.timers }).set processId
    { state.process processId with
      mailbox := [], queue := terminateQueue (state.process processId), parked := none,
      exiting := some { reason, links := terminateLinks (state.process processId),
                        downs := (state.process processId).monitors } }

/-- An eager link exit of a process that ends (`State.terminate`). -/
private def terminateStep (processId : PID) (reason : Term) (state : State) (target : PID) : State :=
  if state.eagerLink processId target reason then
    (state.modify processId fun process => { process with exiting := process.exiting.map fun exiting =>
      { exiting with links := Kernel.filter (· != target) exiting.links } }).linkExit processId target reason
  else state

private theorem terminate_eq (state : State) (processId : PID) (reason : Term) :
    state.terminate processId reason =
      Kernel.foldl (terminateStep processId reason) (terminateStart state processId reason)
        (terminateLinks (state.process processId)) := rfl

private theorem terminateLinks_rename (owner : PID) (process : ProcessState) :
    (terminateLinks process).map ρ.name = terminateLinks (ρ.process owner process) := by
  have := foldl_links ρ process.links []
  simp only [List.map_nil] at this
  unfold terminateLinks
  simp only [process_links]
  exact this

private theorem terminateQueue_rename (owner : PID) (process : ProcessState) :
    (terminateQueue process).map ρ.entry = terminateQueue (ρ.process owner process) := by
  unfold terminateQueue
  simp only [process_queue, kfilter_map]
  congr 2; funext entry
  obtain ⟨source, signal⟩ := entry
  cases signal <;> rfl

private theorem state_terminateStart (state : State) (processId : PID) (reason : Term) :
    ρ.state (terminateStart state processId reason) =
      terminateStart (ρ.state state) (ρ.name processId) (reason.rename ρ) := by
  unfold terminateStart
  rw [state_set, state_timers, process_state, ← terminateQueue_rename ρ processId,
    ← terminateLinks_rename ρ processId]
  congr 1
  · simp only [Renaming.state, kfilter_map, timer_destination, name_bne]

private theorem state_terminateStep (processId : PID) (reason : Term) (state : State) (target : PID) :
    ρ.state (terminateStep processId reason state target) =
      terminateStep (ρ.name processId) (reason.rename ρ) (ρ.state state) (ρ.name target) := by
  unfold terminateStep
  rw [eagerLink_state]
  split
  · rw [state_linkExit, ρ.state_modify state processId _
      (fun process => { process with exiting := process.exiting.map fun exiting =>
        { exiting with links := Kernel.filter (· != ρ.name target) exiting.links } }) fun _ _ => by
      simp [Renaming.process, Renaming.exiting, Option.map_map, Function.comp_def]]
  · rfl

theorem state_terminate (state : State) (processId : PID) (reason : Term) :
    ρ.state (state.terminate processId reason) = (ρ.state state).terminate (ρ.name processId) (reason.rename ρ) := by
  rw [terminate_eq, terminate_eq, process_state, ← terminateLinks_rename ρ processId, ← state_terminateStart]
  generalize terminateStart state processId reason = current
  simp only [Kernel.foldl_eq]
  induction terminateLinks (state.process processId) generalizing current with
  | nil => rfl
  | cons target rest ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih, state_terminateStep]


theorem state_answer (state : State) (processId : PID) (entry : Entry) :
    ρ.state (state.answer processId entry) = (ρ.state state).answer (ρ.name processId) (ρ.entry entry) := by
  obtain ⟨source, signal⟩ := entry
  cases signal <;> simp only [State.answer, Renaming.entry, Renaming.signal, state_send] <;> rfl

@[simp] theorem exiting_links (exiting : Exiting) : (ρ.exiting exiting).links = exiting.links.map ρ.name := rfl
@[simp] theorem exiting_downs (exiting : Exiting) : (ρ.exiting exiting).downs = ρ.monitors exiting.downs := rfl
@[simp] theorem exiting_reason (exiting : Exiting) : (ρ.exiting exiting).reason = exiting.reason.rename ρ := rfl

theorem state_linkPhase (state : State) (processId target : PID) :
    (state.linkPhase processId target).map ρ.state = (ρ.state state).linkPhase (ρ.name processId) (ρ.name target) := by
  unfold State.linkPhase
  rw [record_state]
  cases state.record processId with
  | none => rfl
  | some process =>
    simp only [Option.map_some, process_exiting]
    cases process.exiting with
    | none => rfl
    | some exiting =>
      simp only [Option.map_some, exiting_links, contains_map_name]
      split
      · simp only [Option.map_some, Option.some.injEq]
        rw [state_linkExit, state_set]
        simp [Renaming.process, Renaming.exiting]
      · rfl

theorem state_phase (state : State) (processId : PID) :
    (state.phase processId).map ρ.state = (ρ.state state).phase (ρ.name processId) := by
  unfold State.phase
  rw [record_state]
  cases state.record processId with
  | none => rfl
  | some process =>
    simp only [Option.map_some, process_exiting]
    cases process.exiting with
    | none => rfl
    | some exiting =>
      obtain ⟨reason, links, downs⟩ := exiting
      simp only [Option.map_some, exiting_links, exiting_downs, exiting_reason, monitors]
      cases links with
      | cons _ _ => rfl
      | nil =>
        cases downs with
        | cons down rest =>
          simp only [List.map_nil, List.map_cons, Option.map_some]
          rw [state_send, state_set]
          simp [Renaming.process, Renaming.exiting, monitors, Renaming.signal]
        | nil =>
          simp only [List.map_nil, process_queue]
          cases process.queue with
          | nil => rfl
          | cons entry rest =>
            simp only [List.map_cons, Option.map_some]
            rw [state_answer, state_set]
            simp [Renaming.process]

theorem state_exitLinks (state : State) (processId : PID) :
    (state.exitLinks processId).map ρ.name = (ρ.state state).exitLinks (ρ.name processId) := by
  unfold State.exitLinks
  rw [process_state, process_exiting]
  cases (state.process processId).exiting <;> rfl

theorem state_phases (state : State) (processId : PID) :
    (state.phases processId).map ρ.state = (ρ.state state).phases (ρ.name processId) := by
  unfold State.phases
  rw [← state_exitLinks, ← state_phase]
  simp only [Kernel.append_eq, Kernel.filterMap_eq, List.map_append, List.filterMap_map]
  congr 1
  · rw [List.map_filterMap]
    congr 1; funext target
    rw [Function.comp_apply, ← state_linkPhase]
  · cases state.phase processId <;> rfl

/-! ### Normalization -/

theorem normalizeRecord_state (state : State) (processId : PID) (process : ProcessState) :
    (ρ.state state).normalizeRecord (ρ.name processId) (ρ.process processId process) =
      ρ.process processId (state.normalizeRecord processId process) := by
  unfold State.normalizeRecord
  rw [process_exiting]
  cases hexit : process.exiting with
  | some exiting =>
    simp only [Option.map_some, Renaming.process, Renaming.exiting, kfilter_map, answersEntry_state, gone_state,
      monitors, ρ.countZero, List.map_nil, Option.map_none]
    rfl
  | none =>
    simp only [Option.map_none, process_queue, process_links, process_monitors, monitors, kfilter_map,
      keepEntry_state, gone_state]
    simp only [Renaming.process, monitors, hexit, Option.map_none]

@[simp] theorem finished_rename (owner : PID) (process : ProcessState) :
    (ρ.process owner process).finished = process.finished := by
  unfold ProcessState.finished
  rw [process_exiting, process_queue]
  cases process.exiting with
  | none => rfl
  | some exiting =>
    obtain ⟨reason, links, downs⟩ := exiting
    cases links <;> cases downs <;> simp [Renaming.exiting, monitors]

theorem keepsRecord_state (state : State) (processId : PID) (process : ProcessState) :
    (ρ.state state).keepsRecord (ρ.name processId) (ρ.process processId process) =
      state.keepsRecord processId process := by
  unfold State.keepsRecord
  simp only [process_exiting, Option.isNone_map, process_queue, process_links, process_monitors, monitors,
    Kernel.all_eq, List.all_map, Function.comp_def, keepEntry_state, gone_state]

theorem state_normalize (state : State) : ρ.state state.normalize = (ρ.state state).normalize := by
  rw [State.normalize_eq, State.normalize_eq]
  simp only [Renaming.state, Kernel.filter_eq, Kernel.map_eq, List.map_map, List.filter_map, Function.comp_def]
  congr 1
  have : ∀ record : PID × ProcessState,
      (ρ.state state).normalizeRecord (ρ.name record.1) (ρ.process record.1 record.2) =
        ρ.process record.1 (state.normalizeRecord record.1 record.2) :=
    fun record => ρ.normalizeRecord_state state record.1 record.2
  simp only [Renaming.state] at this
  simp only [this, finished_rename]

/-! ### Timers, persistent terms and forgotten monitors -/

theorem insertTimer_map (timer : Timer) :
    ∀ timers : List Timer, (insertTimer timer timers).map ρ.timer = insertTimer (ρ.timer timer) (timers.map ρ.timer)
  | [] => rfl
  | head :: rest => by
    simp only [insertTimer, List.map_cons, timer_reference, refBefore_ref]
    cases refBefore timer.reference head.reference
    · simp [insertTimer_map timer rest]
    · simp

theorem state_insertTimer (state : State) (timer : Timer) :
    ρ.state { state with timers := insertTimer timer state.timers } =
      { ρ.state state with timers := insertTimer (ρ.timer timer) (ρ.state state).timers } := by
  simp only [Renaming.state, insertTimer_map]

theorem find?_timers (reference : List Nat) (timers : List Timer) :
    List.find? (·.reference == ρ.ref reference) (timers.map ρ.timer) =
      (List.find? (·.reference == reference) timers).map ρ.timer := by
  simp only [List.find?_map, Function.comp_def, timer_reference, ref_beq']

theorem lookup_persistent (terms : PersistentTerms) (key : Term) :
    (ρ.persistent terms).lookup (key.rename ρ) = (terms.lookup key).map (Term.rename ρ) := by
  simp only [PersistentTerms.lookup, Renaming.persistent, pairs, Kernel.find?_eq, List.find?_map,
    Function.comp_def, Term.fuel_rename, Term.equalExact_rename, Option.map_map]

theorem state_commit (state : State) : ρ.state state.commit = (ρ.state state).commit := by
  unfold State.commit
  rcases hstaged : state.persistent.staged with _ | ⟨owner, key, value⟩
  · simp [Renaming.state, Renaming.persistent, hstaged]
  · cases value <;>
      simp only [Renaming.state, Renaming.persistent, hstaged, Option.map_some, Renaming.update, pairs,
        Kernel.filter_eq, List.filter_map, Function.comp_def, Term.fuel_rename, Term.equalExact_rename, List.map_cons,
        Option.map_none]

theorem monitorTarget_rename (owner : PID) (process : ProcessState) (reference : List Nat) :
    (ρ.process owner process).monitorTarget (ρ.ref reference) = (process.monitorTarget reference).map ρ.name := by
  simp only [ProcessState.monitorTarget, process_monitoring, monitors, Kernel.find?_eq, List.find?_map,
    Function.comp_def, ref_beq', Option.map_map]

@[simp] theorem starts_rename (reference : List Nat) (signal : Signal) :
    (ρ.signal signal).starts (ρ.ref reference) = signal.starts reference := by
  cases signal <;> simp [Signal.starts, Renaming.signal]

theorem forget_rename (owner : PID) (reference : List Nat) (process : ProcessState) :
    (ρ.process owner process).forget (ρ.ref reference) = ρ.process owner (process.forget reference) := by
  rw [ProcessState.forget_eq, ProcessState.forget_eq]
  simp only [process_exiting, Option.isNone_map]
  split <;> simp [Renaming.process, monitors, List.filter_map, Function.comp_def]

theorem forgetFrom_rename (owner watcher : PID) (reference : List Nat) (process : ProcessState) :
    (ρ.process owner process).forgetFrom (ρ.name watcher) (ρ.ref reference) =
      ρ.process owner (process.forgetFrom watcher reference) := by
  unfold ProcessState.forgetFrom
  rw [process_exiting]
  cases hexit : process.exiting with
  | none => simp only [Option.map_none]; exact ρ.forget_rename _ _ _
  | some exiting =>
    simp only [Option.map_some]
    simp [Renaming.process, Renaming.exiting, monitors, List.filter_map, Function.comp_def, hexit]

theorem state_forgetMonitor (state : State) (watcher : PID) (target : Option PID) (reference : List Nat) :
    ρ.state (state.forgetMonitor watcher target reference) =
      (ρ.state state).forgetMonitor (ρ.name watcher) (target.map ρ.name) (ρ.ref reference) := by
  unfold State.forgetMonitor
  cases target with
  | none => rfl
  | some target =>
    simp only [Option.map_some, name_beq']
    split
    · rfl
    · exact ρ.state_modify state target _ _ fun _ _ => ρ.forgetFrom_rename _ _ _ _

/-! ### Requests and computations -/

/-- A renamed request. A check of published states is kept as it is (`RequestRenamed`). -/
@[expose] def request : Request → Request
  | .monitor target alias => .monitor (ρ.name target) alias
  | .demonitor reference flush info => .demonitor (ρ.ref reference) flush info
  | .link target => .link (ρ.name target)
  | .unlink target => .unlink (ρ.name target)
  | .exit target reason quirk => .exit (ρ.name target) (reason.rename ρ) quirk
  | .trapExit enabled => .trapExit enabled
  | .alive target => .alive (ρ.name target)
  | .processInfo target => .processInfo (ρ.name target)
  | .sendAlias alias message => .sendAlias (ρ.ref alias) (message.rename ρ)
  | .startTimer destination message duration => .startTimer (ρ.name destination) (message.rename ρ) duration
  | .cancelTimer reference => .cancelTimer (ρ.ref reference)
  | .dropTimer reference => .dropTimer (ρ.ref reference)
  | .persistentGet key => .persistentGet (key.rename ρ)
  | .persistentPut key value new => .persistentPut (key.rename ρ) (value.rename ρ) new
  | .persistentErase key => .persistentErase (key.rename ρ)
  | .persistentAwait => .persistentAwait
  | .publish published check => .publish (published.rename ρ) check
  | .record recorded => .record (recorded.rename ρ)
  | .choose domain => .choose (domain.map (Term.rename ρ))
  | .iterate fuel argument => .iterate fuel (argument.rename ρ)

/-- A check of published states that gives the renamed result for the renamed
states, as a law's check does when it observes names only as the model does. -/
def CheckRenamed (check check' : Check) : Prop :=
  ∀ published : List (PID × Term),
    check'.run (published.map fun entry => (ρ.name entry.1, entry.2.rename ρ)) = (check.run published).rename ρ

theorem CheckRenamed.of {check check' : Check} (checks : ∀ published : List (PID × Term),
      check'.run (published.map fun entry => (ρ.name entry.1, entry.2.rename ρ)) = (check.run published).rename ρ) :
    ρ.CheckRenamed check check' := checks

/-- A request renamed, with a check of published states that gives the renamed
result for the renamed states. -/
def RequestRenamed : Request → Request → Prop
  | .publish published check, .publish published' check' =>
      published' = published.rename ρ ∧ Option.Rel ρ.CheckRenamed check check'
  | query, query' => query' = ρ.request query

/-- Publishing a renamed state without a check is related to publishing it. -/
theorem requestRenamed_publish (published : Term) :
    ρ.RequestRenamed (.publish published none) (.publish (published.rename ρ) none) :=
  ⟨rfl, .none⟩

/-- Publishing a renamed state with a check that gives the renamed verdict. -/
theorem requestRenamed_publish_check (published : Term) {check check' : Option Check}
    (checks : Option.Rel ρ.CheckRenamed check check') :
    ρ.RequestRenamed (.publish published check) (.publish (published.rename ρ) check') :=
  ⟨rfl, checks⟩

/-- A request other than publishing is related to its renaming. -/
theorem requestRenamed_of_eq {query query' : Request} (unpublished : ∀ published check, query ≠ .publish published check)
    (same : query' = ρ.request query) : ρ.RequestRenamed query query' := by
  subst same
  cases query with
  | publish published check => exact absurd rfl (unpublished published check)
  | _ => rfl

/-- Recording a renamed state. -/
theorem requestRenamed_record (recorded : Term) :
    ρ.RequestRenamed (.record recorded) (.record (recorded.rename ρ)) :=
  ρ.requestRenamed_of_eq (fun _ _ same => by cases same) rfl

end Renaming

/-- Computations of a process that take the same steps up to renaming: from
renamed inputs, they make renamed requests and sends, and return related
values. Environments are renamed with the process's map, and only those the
renaming fits are read alike. A spawned child's computation is related for
whichever PID it gets. -/
inductive ResultRenamed (ρ : Renaming) : PID → {β β' : Type} → (β → β' → Prop) → Result β → Result β' → Prop
  | ok {owner : PID} {β β' : Type} {related : β → β' → Prop} {value value'} : related value value' →
      ResultRenamed ρ owner related (.ok value) (.ok value')
  | error {owner : PID} {β β' : Type} {related : β → β' → Prop} (exception : Exception) :
      ResultRenamed ρ owner related (.error exception) (.error (ρ.exception exception))
  | get {owner : PID} {β β' : Type} {related : β → β' → Prop} {next next'} :
      (∀ env, ρ.EnvFits owner env → ResultRenamed ρ owner related (next env) (next' (ρ.envOf owner env))) →
      ResultRenamed ρ owner related (.get next) (.get next')
  | set {owner : PID} {β β' : Type} {related : β → β' → Prop} (env : Environment) {next next'} :
      ResultRenamed ρ owner related next next' →
      ResultRenamed ρ owner related (.set env next) (.set (ρ.envOf owner env) next')
  | schedule {owner : PID} {β β' : Type} {related : β → β' → Prop} (options : SpawnOptions) {child child' next next'} :
      (∀ childPid, ResultRenamed ρ childPid (fun value value' => value' = value.rename ρ) child child') →
      (∀ processId, ResultRenamed ρ owner related (next processId) (next' (ρ.name processId))) →
      ResultRenamed ρ owner related (.schedule options child next) (.schedule options child' next')
  | send {owner : PID} {β β' : Type} {related : β → β' → Prop} (target : PID) (message : Term) {next next'} :
      ResultRenamed ρ owner related next next' →
      ResultRenamed ρ owner related (.send target message next) (.send (ρ.name target) (message.rename ρ) next')
  | receive {owner : PID} {β β' : Type} {related : β → β' → Prop} {γ γ' : Type} (timeout : ReceiveTimeout)
      {select : Environment → Term → Option γ} {select' : Environment → Term → Option γ'}
      {next : Option γ → Result β} {next' : Option γ' → Result β'} (matched : γ → γ' → Prop)
      (selects : ∀ env message, ρ.EnvFits owner env →
        Option.Rel matched (select env message) (select' (ρ.envOf owner env) (message.rename ρ)))
      (continues : ∀ found found', Option.Rel matched found found' →
        ResultRenamed ρ owner related (next found) (next' found')) :
      ResultRenamed ρ owner related (.receive timeout select next) (.receive timeout select' next')
  | request {owner : PID} {β β' : Type} {related : β → β' → Prop} {query query' next next'} : ρ.RequestRenamed query query' →
      (∀ value, ResultRenamed ρ owner related (next value) (next' (value.rename ρ))) →
      ResultRenamed ρ owner related (.request query next) (.request query' next')

/-- Answers to renamed requests of a process. -/
inductive AnswerRenamed (ρ : Renaming) (owner : PID) {β β' : Type} (related : β → β' → Prop) :
    Answer β → Answer β' → Prop
  | reply (value : Term) (state : State) :
      AnswerRenamed ρ owner related (.reply value state) (.reply (value.rename ρ) (ρ.state state))
  | wait (wait : Wait) (state : State) :
      AnswerRenamed ρ owner related (.wait wait state) (.wait (ρ.wait wait) (ρ.state state))
  | continue {computation computation'} (state : State) : ResultRenamed ρ owner related computation computation' →
      AnswerRenamed ρ owner related (.continue computation state) (.continue computation' (ρ.state state))
  | suspended : AnswerRenamed ρ owner related .suspended .suspended

namespace Renaming

variable (ρ : Renaming)

/-! ### Answering requests -/

@[simp] theorem name_eq_iff {a b : List Nat} : (ρ.name a = ρ.name b) = (a = b) := propext ρ.name_inj

theorem mem_of_record {state : State} {processId : PID} {process : ProcessState}
    (found : state.record processId = some process) : (processId, process) ∈ state.processes := by
  unfold State.record at found
  rw [Kernel.lookup_eq] at found
  revert found
  generalize state.processes = entries
  intro found
  induction entries with
  | nil => cases found
  | cons entry rest ih =>
    obtain ⟨other, record⟩ := entry
    rw [List.lookup_cons] at found
    split at found
    · rename_i same
      have := beq_iff_eq.1 same
      subst this; cases found; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih found)

/-- A live process of a state the renaming fits allocates the renamed reference. -/
theorem allocate_shift {state : State} (fits : ρ.Fits state) {processId : PID} (alive : state.alive processId) :
    ρ.count processId ((state.process processId).refCounter + 1) =
      ρ.count processId (state.process processId).refCounter + 1 := by
  unfold State.alive at alive
  split at alive
  · rename_i process found
    have : state.process processId = process := by simp [State.process, found]
    rw [this]
    exact (fits processId process (mem_of_record found) (by simpa using alive)).1 _ (Nat.le_refl _)
  · cases alive

/-- A live process of a state the renaming fits spawns the renamed child. -/
theorem spawn_shift {state : State} (fits : ρ.Fits state) {processId : PID} (alive : state.alive processId) :
    ρ.number processId ((state.process processId).children + 1) =
      ρ.number processId (state.process processId).children + 1 := by
  unfold State.alive at alive
  split at alive
  · rename_i process found
    have : state.process processId = process := by simp [State.process, found]
    rw [this]
    exact (fits processId process (mem_of_record found) (by simpa using alive)).2.1 _ (Nat.le_refl _)
  · cases alive

theorem state_stage {β β' : Type} {related : β → β' → Prop} (state : State) (processId : PID) (key : Term)
    (value : Option Term) {next : Term → Result β} {next' : Term → Result β'}
    (nexts : ∀ value, ResultRenamed ρ processId related (next value) (next' (value.rename ρ))) (reply : Term) :
    AnswerRenamed ρ processId related (state.stage processId key value next reply)
      ((ρ.state state).stage (ρ.name processId) (key.rename ρ) (value.map (Term.rename ρ)) next' (reply.rename ρ)) := by
  unfold State.stage
  have : (({ ρ.state state |>.unpark (ρ.name processId) with
      persistent.staged := some { owner := ρ.name processId, key := key.rename ρ, value := value.map (Term.rename ρ) } }
      : State)) = ρ.state { state.unpark processId with persistent.staged := some { owner := processId, key, value } } := by
    rw [← state_unpark]; rfl
  rw [this]
  exact .continue _ (.request (query := .persistentAwait) (query' := .persistentAwait) rfl fun _ => nexts reply)

theorem lookup_links (links : List (PID × Option Nat)) (target : PID) :
    Kernel.lookup (ρ.name target) (links.map fun link => (ρ.name link.1, link.2)) = Kernel.lookup target links := by
  have := ρ.lookup_records (fun _ (value : Option Nat) => value) target links
  simpa [records] using this

theorem state_elapsed (state : State) (processId : PID) :
    (ρ.state state).elapsed (ρ.name processId) = state.elapsed processId := by
  simp [Renaming.state, Term.unname_name]

theorem request_state {β β' : Type} {related : β → β' → Prop} (state : State) (fits : ρ.Fits state)
    (processId : PID) (alive : state.alive processId) {next : Term → Result β} {next' : Term → Result β'}
    (nexts : ∀ value, ResultRenamed ρ processId related (next value) (next' (value.rename ρ)))
    {query query' : Request} (renamed : ρ.RequestRenamed query query') :
    AnswerRenamed ρ processId related (state.request processId next query)
      ((ρ.state state).request (ρ.name processId) next' query') := by
  cases query with
  | publish published check =>
    cases query' with
    | publish published' check' =>
      obtain ⟨rfl, checks⟩ := renamed
      simp only [State.request]
      rw [← state_publish]
      cases checks with
      | none => exact .reply (Term.atom "ok") _
      | some checked =>
        have reply := checked (state.publish processId published).published
        have published : (ρ.state (state.publish processId published)).published =
            (state.publish processId published).published.map fun entry => (ρ.name entry.1, entry.2.rename ρ) := rfl
        simp only [published, reply]
        exact .reply _ _
    | _ => cases renamed
  | monitor target alias =>
    subst renamed
    simp only [State.request, Renaming.request]
    rw [ρ.state_allocate state processId (ρ.allocate_shift fits alive)]
    generalize state.allocate processId = allocated
    obtain ⟨reference, allocated⟩ := allocated
    simp only [name_eq_iff]
    split
    · exact .reply (Term.reference reference) _
    · rw [← state_unpark, ← ρ.state_modify (allocated.unpark processId) processId
        (fun process => { process with
          monitoring := Kernel.append process.monitoring [(reference, target)]
          aliases := if alias then Kernel.append process.aliases [reference] else process.aliases
          parked := some (target, reference) }) _ fun process _ => by
            simp only [Renaming.process, monitors, Kernel.append_eq, List.map_append, List.map_cons, List.map_nil]
            split <;> simp]
      exact .reply (Term.reference reference) _
  | demonitor reference flush info =>
    subst renamed
    simp only [State.request, Renaming.request, process_state, process_monitoring, monitors, any_map,
      Function.comp_def, ref_beq', downQueued_rename, monitorTarget_rename]
    rw [← ρ.state_modify state processId (·.demonitor reference flush info) _ fun process _ =>
      ρ.demonitor_rename _ _ _ _ _, ← state_forgetMonitor]
    split
    · exact .continue _ (.error _)
    · exact .reply (Term.atom _) _
  | link target =>
    subst renamed
    simp only [State.request, Renaming.request, name_eq_iff, alive_state, process_state, process_trapExit,
      process_links, lookup_links]
    split
    · exact .reply (Term.atom "true") _
    · split
      · exact .reply (Term.atom "noproc") _
      · split
        · exact .reply (Term.atom "true") _
        · rw [← ρ.state_modify state processId (fun process => { process with
            links := Kernel.append (Kernel.filter (·.1 != target) process.links) [(target, none)] }) _ fun process _ => by
              simp only [Renaming.process, Kernel.append_eq, Kernel.filter_eq, list_filter_map_link, List.map_append,
                List.map_cons, List.map_nil],
            show Signal.link = ρ.signal .link from rfl, ← state_send]
          exact .reply (Term.atom "true") _
  | unlink target =>
    subst renamed
    simp only [State.request, Renaming.request, name_eq_iff, process_state, process_links, process_unlinks,
      lookup_links]
    split
    · exact .reply (Term.atom "true") _
    · split
      · rw [← ρ.state_modify state processId (fun process => { process with
            unlinks := (state.process processId).unlinks + 1
            links := Kernel.map (fun link => if link.1 == target then (link.1, some ((state.process processId).unlinks + 1))
              else link) process.links }) _ fun process _ => by
              simp only [Renaming.process, Kernel.map_eq, List.map_map, Function.comp_def]
              congr 1; congr 1; funext link
              simp only [name_beq']; split <;> rfl,
          show Signal.unlink ((state.process processId).unlinks + 1) =
            ρ.signal (.unlink ((state.process processId).unlinks + 1)) from rfl, ← state_send]
        exact .reply (Term.atom "true") _
      · exact .reply (Term.atom "true") _
  | exit target reason quirk =>
    subst renamed
    simp only [State.request, Renaming.request, name_bne, process_state, process_trapExit, isKill_rename]
    split
    · rw [show Signal.exit (reason.rename ρ) false false = ρ.signal (.exit reason false false) from rfl, ← state_send]
      exact .reply (Term.atom "true") _
    · split
      · rw [show Signal.exit (reason.rename ρ) false true = ρ.signal (.exit reason false true) from rfl, ← state_send]
        exact .wait .exit _
      · rw [show Signal.exit (reason.rename ρ) false false = ρ.signal (.exit reason false false) from rfl, ← state_send]
        exact .reply (Term.atom "true") _
  | trapExit enabled =>
    subst renamed
    simp only [State.request, Renaming.request, process_state, process_eagerExits, process_trapExit,
      List.isEmpty_map]
    split
    · exact .continue _ (.error .exhausted)
    · rw [← ρ.state_modify state processId (fun process => { process with trapExit := enabled }) _ fun _ _ => rfl]
      exact .reply (Term.atom _) _
  | alive target =>
    subst renamed
    simp only [State.request, Renaming.request, name_eq_iff, alive_state]
    split
    · exact .reply (Term.atom "true") _
    · split
      · rw [show Signal.isAlive = ρ.signal .isAlive from rfl, ← state_enqueue]
        exact .wait (.reply target) _
      · rw [show Signal.flush = ρ.signal .flush from rfl, ← state_enqueue]
        exact .wait (.flush (Term.atom "false")) _
  | processInfo target =>
    subst renamed
    simp only [State.request, Renaming.request, name_eq_iff, alive_state]
    split
    · exact .reply (Term.atom "true") _
    · split
      · rw [show Signal.isAlive = ρ.signal .isAlive from rfl, ← state_enqueue]
        exact .wait (.reply target) _
      · exact .reply (Term.atom "false") _
  | sendAlias alias message =>
    subst renamed
    simp only [State.request, Renaming.request, ref_dropLast]
    rw [show Signal.aliasMessage (ρ.ref alias) (message.rename ρ) = ρ.signal (.aliasMessage alias message) from rfl,
      ← state_send]
    exact .reply _ _
  | startTimer destination message duration =>
    subst renamed
    simp only [State.request, Renaming.request]
    rw [ρ.state_allocate state processId (ρ.allocate_shift fits alive)]
    generalize state.allocate processId = allocated
    obtain ⟨reference, allocated⟩ := allocated
    simp only [alive_state]
    split
    · rw [show Timer.mk (ρ.ref reference) (ρ.name destination) (message.rename ρ) duration =
          ρ.timer (Timer.mk reference destination message duration) from rfl,
        ← ρ.state_insertTimer]
      exact .reply (Term.reference reference) _
    · exact .reply (Term.reference reference) _
  | cancelTimer reference =>
    subst renamed
    simp only [State.request, Renaming.request]
    have timers : (ρ.state state).timers = state.timers.map ρ.timer := rfl
    rw [timers]
    simp only [Kernel.find?_eq]
    rw [find?_timers]
    cases found : List.find? (·.reference == reference) state.timers with
    | none =>
      simp only [Option.map_none]
      exact .reply (Term.atom "false") _
    | some timer =>
      simp only [Option.map_some, process_state, process_cancels, state_elapsed]
      have canceled : ({ ρ.state state with
            timers := Kernel.filter (·.reference != ρ.ref reference) (state.timers.map ρ.timer)
            timerCanceled := true } : State) =
          ρ.state { state with
            timers := Kernel.filter (·.reference != reference) state.timers
            timerCanceled := true } := by
        simp only [Renaming.state, kfilter_map, timer_reference, ref_bne]
      rw [canceled, ← ρ.state_modify _ processId (fun process => { process with cancels := process.cancels + 1 }) _
        fun _ _ => rfl]
      exact .reply (Term.integer _) _
  | dropTimer reference =>
    subst renamed
    simp only [State.request, Renaming.request]
    have timers : (ρ.state state).timers = state.timers.map ρ.timer := rfl
    have dropped : ({ ρ.state state with
          timers := Kernel.filter (·.reference != ρ.ref reference) (ρ.state state).timers } : State) =
        ρ.state { state with timers := Kernel.filter (·.reference != reference) state.timers } := by
      rw [timers]
      simp only [Renaming.state, kfilter_map, timer_reference, ref_bne]
    rw [dropped]
    exact .reply (Term.atom "ok") _
  | persistentGet key =>
    subst renamed
    simp only [State.request, Renaming.request]
    rw [show (ρ.state state).persistent = ρ.persistent state.persistent from rfl, lookup_persistent]
    cases state.persistent.lookup key with
    | none => exact .reply Term.nil _
    | some value => exact .reply (Term.cons value .nil) _
  | persistentPut key value new =>
    subst renamed
    simp only [State.request, Renaming.request]
    rw [show (ρ.state state).persistent = ρ.persistent state.persistent from rfl, lookup_persistent]
    simp only [Renaming.persistent, Option.isSome_map]
    split
    · exact .suspended
    · cases state.persistent.lookup key with
      | none =>
        have := ρ.state_stage state processId key (some value) nexts (.atom "ok")
        simpa using this
      | some stored =>
        simp only [Option.map_some, Term.fuel_rename, Term.equalExact_rename]
        split
        · exact .reply (Term.atom "ok") _
        · split
          · exact .reply (Term.atom "badarg") _
          · have := ρ.state_stage state processId key (some value) nexts (.atom "ok")
            simpa using this
  | persistentErase key =>
    subst renamed
    simp only [State.request, Renaming.request]
    rw [show (ρ.state state).persistent = ρ.persistent state.persistent from rfl, lookup_persistent]
    simp only [Renaming.persistent, Option.isSome_map]
    split
    · exact .suspended
    · cases state.persistent.lookup key with
      | none => exact .reply (Term.atom "false") _
      | some _ =>
        have := ρ.state_stage state processId key none nexts (.atom "true")
        simpa using this
  | persistentAwait =>
    subst renamed
    simp only [State.request, Renaming.request]
    rw [show (ρ.state state).persistent = ρ.persistent state.persistent from rfl]
    simp only [Renaming.persistent]
    cases state.persistent.staged with
    | none => exact .reply (Term.atom "ok") _
    | some update =>
      simp only [Option.map_some, Renaming.update, name_beq']
      split
      · exact .suspended
      · exact .reply (Term.atom "ok") _
  | record recorded =>
    subst renamed
    simp only [State.request, Renaming.request]
    rw [← ρ.state_modify state processId (fun process => { process with recorded := some recorded }) _ fun _ _ => rfl]
    exact .reply (Term.atom "ok") _
  | choose domain =>
    subst renamed
    exact .wait (.choose domain) _
  | iterate fuel argument =>
    subst renamed
    exact .reply argument _

/-! ### Spawning and handling signals -/

theorem state_publishRecorded (state : State) (processId : PID) (recorded : Option Term) :
    ρ.state (state.publishRecorded processId recorded) =
      (ρ.state state).publishRecorded (ρ.name processId) (recorded.map (Term.rename ρ)) := by
  cases recorded with
  | none => rfl
  | some recorded => exact ρ.state_publish _ _ _

theorem process_set_refCounter (state : State) (processId other : PID) (process : ProcessState) :
    ((state.set processId process).process other).refCounter =
      if other = processId then process.refCounter else (state.process other).refCounter := by
  simp only [State.process, State.record_set]
  split <;> rfl

theorem process_modify_refCounter (state : State) (processId other : PID) (change : ProcessState → ProcessState)
    (keeps : ∀ process, (change process).refCounter = process.refCounter) :
    ((state.modify processId change).process other).refCounter = (state.process other).refCounter := by
  unfold State.modify
  split
  · rename_i process found
    rw [process_set_refCounter]
    split
    · rename_i same; subst same; simp [State.process, found, keeps]
    · rfl
  · rfl

theorem name_child (processId : PID) (count : Nat) :
    ρ.name (Kernel.append processId [count]) = ρ.name processId ++ [ρ.number processId count] := by
  simp [Kernel.append_eq]

theorem state_spawnWith (state : State) (fits : ρ.Fits state) (processId : PID) (alive : state.alive processId)
    (options : SpawnOptions) :
    (ρ.state state).spawnWith (ρ.name processId) options =
      (ρ.name (state.spawnWith processId options).1, ρ.state (state.spawnWith processId options).2) := by
  have shiftChild := ρ.spawn_shift fits alive
  have shiftRef := ρ.allocate_shift fits alive
  unfold State.spawnWith
  simp only [process_state, process_children]
  rw [← shiftChild, show Kernel.append (ρ.name processId) [ρ.number processId ((state.process processId).children + 1)] =
    ρ.name (Kernel.append processId [(state.process processId).children + 1]) by rw [name_child, Kernel.append_eq]]
  generalize childIs : Kernel.append processId [(state.process processId).children + 1] = child
  have notSelf : child ≠ processId := by
    intro same; subst childIs
    have := congrArg List.length same
    simp [Kernel.append_eq] at this
  have first : ((ρ.state state).set (ρ.name processId)
      { ρ.process processId (state.process processId) with
        children := ρ.number processId ((state.process processId).children + 1) }).set (ρ.name child) {} =
      ρ.state ((state.set processId { state.process processId with
        children := (state.process processId).children + 1 }).set child {}) := by
    rw [state_set, state_set, process_empty]; rfl
  rw [first]
  have startRef : (((state.set processId { state.process processId with
      children := (state.process processId).children + 1 }).set child {}).process processId).refCounter =
      (state.process processId).refCounter := by
    rw [process_set_refCounter, process_set_refCounter]; simp [Ne.symm notSelf]
  generalize ((state.set processId { state.process processId with
    children := (state.process processId).children + 1 }).set child {}) = start at startRef
  have linked : (if options.link then
      ((ρ.state start).modify (ρ.name processId) fun process =>
        { process with links := Kernel.append (Kernel.filter (·.1 != ρ.name child) process.links) [(ρ.name child, none)] }).modify
          (ρ.name child) fun other => { other with links := [(ρ.name processId, none)] }
      else ρ.state start) =
      ρ.state (if options.link then
        (start.modify processId fun process =>
          { process with links := Kernel.append (Kernel.filter (·.1 != child) process.links) [(child, none)] }).modify
            child fun other => { other with links := [(processId, none)] }
      else start) := by
    split
    · rw [ρ.state_modify _ child (fun other => { other with links := [(processId, none)] })
          (fun other => { other with links := [(ρ.name processId, none)] }) fun _ _ => rfl,
        ρ.state_modify start processId (fun process =>
          { process with links := Kernel.append (Kernel.filter (·.1 != child) process.links) [(child, none)] })
          (fun process => { process with
            links := Kernel.append (Kernel.filter (·.1 != ρ.name child) process.links) [(ρ.name child, none)] })
          fun _ _ => by simp [Renaming.process, Kernel.append_eq]]
    · rfl
  rw [linked]
  have linkRef : ((if options.link then
        (start.modify processId fun process =>
          { process with links := Kernel.append (Kernel.filter (·.1 != child) process.links) [(child, none)] }).modify
            child fun other => { other with links := [(processId, none)] }
      else start).process processId).refCounter = (state.process processId).refCounter := by
    split
    · rw [process_modify_refCounter, process_modify_refCounter, startRef] <;> intro <;> rfl
    · exact startRef
  generalize (if options.link then _ else start) = afterLink at linkRef
  split
  · rw [ρ.state_allocate afterLink processId (by rw [linkRef]; exact shiftRef)]
    generalize afterLink.allocate processId = allocated
    obtain ⟨reference, allocated⟩ := allocated
    simp only
    rw [ρ.state_modify _ child (fun other => { other with monitors := [(reference, processId)] })
        (fun other => { other with monitors := [(ρ.ref reference, ρ.name processId)] }) fun _ _ => rfl,
      ρ.state_modify allocated processId (fun process =>
        { process with monitoring := Kernel.append process.monitoring [(reference, child)] })
        (fun process => { process with
          monitoring := Kernel.append process.monitoring [(ρ.ref reference, ρ.name child)] })
        fun _ _ => by simp [Renaming.process, monitors, Kernel.append_eq]]
  · rfl

theorem exitSignal_state (state : State) (target source : PID) (reason : Term) (linked normalKills : Bool) :
    (ρ.state state).exitSignal (ρ.name target) (ρ.name source) (reason.rename ρ) linked normalKills =
      (ρ.state (state.exitSignal target source reason linked normalKills).1,
        (state.exitSignal target source reason linked normalKills).2.map (Term.rename ρ)) := by
  unfold State.exitSignal
  simp only [process_state, process_links, process_trapExit, lookup_links, isKill_rename, isNormal_rename]
  have modified : (if linked then (ρ.state state).modify (ρ.name target) fun process =>
      { process with links := Kernel.filter (·.1 != ρ.name source) process.links } else ρ.state state) =
      ρ.state (if linked then state.modify target fun process =>
        { process with links := Kernel.filter (·.1 != source) process.links } else state) := by
    split
    · rw [ρ.state_modify state target (fun process => { process with
          links := Kernel.filter (·.1 != source) process.links })
        (fun process => { process with links := Kernel.filter (·.1 != ρ.name source) process.links })
        fun _ _ => by simp [Renaming.process]]
    · rfl
  rw [modified]
  split
  · rfl
  · split
    · rfl
    · split
      · rw [show Term.tuple #[.atom "EXIT", .pid (ρ.name source), reason.rename ρ] =
          (Term.tuple #[.atom "EXIT", .pid source, reason]).rename ρ by simp, ← state_append]
        rfl
      · split
        · rfl
        · split <;> simp_all <;> split <;> rfl

theorem handle_state (state : State) (processId : PID) (waiting : Option Wait) (entry : Entry) :
    (ρ.state state).handle (ρ.name processId) (waiting.map ρ.wait) (ρ.entry entry) =
      (ρ.state (state.handle processId waiting entry).1, (state.handle processId waiting entry).2.1.map (Term.rename ρ),
        (state.handle processId waiting entry).2.2.map (Term.rename ρ)) := by
  obtain ⟨source, signal⟩ := entry
  cases signal with
  | message message =>
    simp only [State.handle, entry_signal, Renaming.signal]
    rw [state_append]; rfl
  | aliasMessage alias message =>
    simp only [State.handle, entry_signal, Renaming.signal, process_state, process_aliases,
      contains_map_ref]
    split
    · rw [state_append]; rfl
    · rfl
  | exit reason linked normalKills =>
    simp only [State.handle, entry_signal, entry_source, Renaming.signal, exitSignal_state]
    rfl
  | link =>
    simp only [State.handle, entry_signal, entry_source, Renaming.signal, process_state, process_links, lookup_links]
    split
    · rfl
    · rw [ρ.state_modify state processId (fun process => { process with
          links := Kernel.append process.links [(source, none)] })
        (fun process => { process with links := Kernel.append process.links [(ρ.name source, none)] })
        fun _ _ => by simp [Renaming.process, Kernel.append_eq]]
      rfl
  | unlink id =>
    simp only [State.handle, entry_signal, entry_source, Renaming.signal, process_state, process_links, lookup_links]
    have modified : (if Kernel.lookup source (state.process processId).links == some none then
        (ρ.state state).modify (ρ.name processId) fun process =>
          { process with links := Kernel.filter (·.1 != ρ.name source) process.links }
        else ρ.state state) =
        ρ.state (if Kernel.lookup source (state.process processId).links == some none then
          state.modify processId fun process => { process with links := Kernel.filter (·.1 != source) process.links }
          else state) := by
      split
      · rw [ρ.state_modify state processId (fun process => { process with
            links := Kernel.filter (·.1 != source) process.links })
          (fun process => { process with links := Kernel.filter (·.1 != ρ.name source) process.links })
          fun _ _ => by simp [Renaming.process]]
      · rfl
    rw [modified, show Signal.unlinkAck id = ρ.signal (.unlinkAck id) from rfl, ← state_send]
    rfl
  | unlinkAck id =>
    simp only [State.handle, entry_signal, entry_source, Renaming.signal, process_state, process_links, lookup_links]
    split
    · rw [ρ.state_modify state processId (fun process => { process with
          links := Kernel.filter (fun link => !(link.1 == source && link.2 == some id)) process.links })
        (fun process => { process with
          links := Kernel.filter (fun link => !(link.1 == ρ.name source && link.2 == some id)) process.links })
        fun _ _ => by simp [Renaming.process, List.filter_map, Function.comp_def]]
      rfl
    · rfl
  | monitor reference =>
    simp only [State.handle, entry_signal, entry_source, Renaming.signal]
    rw [ρ.state_modify state processId (fun process => { process with
        monitors := Kernel.append process.monitors [(reference, source)] })
      (fun process => { process with monitors := Kernel.append process.monitors [(ρ.ref reference, ρ.name source)] })
      fun _ _ => by simp [Renaming.process, monitors, Kernel.append_eq]]
    rfl
  | down reference reason =>
    simp only [State.handle, entry_signal, entry_source, Renaming.signal]
    rw [state_down]
    rfl
  | isAlive =>
    simp only [State.handle, entry_signal, entry_source, Renaming.signal]
    rw [show Signal.reply (.atom "true") = ρ.signal (.reply (.atom "true")) from rfl, ← state_send]
    rfl
  | reply value =>
    simp only [State.handle, entry_signal, entry_source, Renaming.signal]
    cases waiting with
    | none => rfl
    | some wait =>
      cases wait with
      | reply expected =>
        simp only [Option.map_some, Renaming.wait, name_beq']
        split <;> rfl
      | _ => rfl
  | flush =>
    simp only [State.handle, entry_signal, Renaming.signal]
    cases waiting with
    | none => rfl
    | some wait => cases wait <;> rfl

end Renaming

/-! ### Processes -/

/-- Results related by a relation on values, with renamed exceptions. -/
inductive ExceptRenamed (ρ : Renaming) {γ γ' : Type} (related : γ → γ' → Prop) :
    Except Exception γ → Except Exception γ' → Prop
  | ok {value value'} : related value value' → ExceptRenamed ρ related (.ok value) (.ok value')
  | error (exception : Exception) : ExceptRenamed ρ related (.error exception) (.error (ρ.exception exception))

/-- Loops of a process that continue with related computations. -/
inductive LoopRenamed (ρ : Renaming) (owner : PID) {β β' : Type} (related : β → β' → Prop) : Loop β → Loop β' → Prop
  | top (chosen : Option Nat) : LoopRenamed ρ owner related (.top chosen) (.top chosen)
  | turns (remaining : Nat) {body body'} :
      (∀ value, ResultRenamed ρ owner related (body value) (body' (value.rename ρ))) →
      LoopRenamed ρ owner related (.turns remaining body) (.turns remaining body')
  | within (remaining : Option Nat) : LoopRenamed ρ owner related (.within remaining) (.within remaining)

/-- Processes that take the same steps up to renaming, whose results reach the
run's outcome alike. -/
def TaskRenamed (ρ : Renaming) (owner : PID) {α : Type} (outcome : α → α → Prop) (task task' : Task α) : Prop :=
  ∃ related : task.β → task'.β → Prop,
    ResultRenamed ρ owner related task.computation task'.computation ∧
    (∀ result result', ExceptRenamed ρ related result result' →
      Option.Rel (ExceptRenamed ρ outcome) (task.finish result) (task'.finish result')) ∧
    Option.Rel (fun waiting waiting' => waiting'.1 = ρ.wait waiting.1 ∧
      ∀ value, ResultRenamed ρ owner related (waiting.2 value) (waiting'.2 (value.rename ρ))) task.wait task'.wait ∧
    LoopRenamed ρ owner related task.loop task'.loop

universe u v w x

/-- Lists of related elements, in order. -/
inductive ListRel {γ : Type u} {δ : Type v} (related : γ → δ → Prop) : List γ → List δ → Prop
  | nil : ListRel related [] []
  | cons {head head' tail tail'} : related head head' → ListRel related tail tail' →
      ListRel related (head :: tail) (head' :: tail')

/-- Processes renamed, each related to its renamed self. -/
def TasksRenamed (ρ : Renaming) {α : Type} (outcome : α → α → Prop) (tasks tasks' : List (PID × Task α)) : Prop :=
  ListRel (fun task task' => task'.1 = ρ.name task.1 ∧ TaskRenamed ρ task.1 outcome task.2 task'.2) tasks tasks'

/-- Whether a process's own step with this event is one every run can take
first, when it allocates no reference (`Task.ownTagged`): reading or replacing
its environment, receiving, resuming once its persistent term update is
visible, recording its state, starting to choose a value, or taking a turn. -/
@[expose] def _root_.Lynx.Concurrent.Event.ownForced : Event → Bool
  | .internal _ | .receive .. | .request _ .persistentAwait (some _) | .request _ (.record _) (some _)
  | .request _ (.choose _) none | .request _ (.iterate ..) (some _) => true
  | _ => false

/-- Transitions to renamed states, with processes that take the same steps up
to renaming. Their events are compared only by whether a process's own step
with them is one every run can take first (`Event.ownForced`): renamed
requests may carry different checks of published states. -/
structure TransitionRenamed (ρ : Renaming) {α : Type} (outcome : α → α → Prop) (transition transition' : Transition α) :
    Prop where
  state : transition'.state = ρ.state transition.state
  tasks : TasksRenamed ρ outcome transition.tasks transition'.tasks
  finished : Option.Rel (ExceptRenamed ρ outcome) transition.finished transition'.finished
  exhausted : transition'.exhausted = transition.exhausted
  kind : transition'.event.ownForced = transition.event.ownForced

namespace Renaming

variable (ρ : Renaming)

theorem selectMessage_rename {γ γ' : Type} {matched : γ → γ' → Prop} {select : Term → Option γ}
    {select' : Term → Option γ'} (selects : ∀ message, Option.Rel matched (select message) (select' (message.rename ρ))) :
    ∀ mailbox : List Term, Option.Rel (fun found found' => found'.1 = found.1.rename ρ ∧ matched found.2.1 found'.2.1 ∧
        found'.2.2 = found.2.2.map (Term.rename ρ))
      (selectMessage select mailbox) (selectMessage select' (mailbox.map (Term.rename ρ)))
  | [] => .none
  | message :: rest => by
    simp only [selectMessage, List.map_cons]
    have one := selects message
    cases h : select message <;> cases h' : select' (message.rename ρ) <;> rw [h, h'] at one
    · have rest' := selectMessage_rename selects rest
      revert rest'
      cases selectMessage select rest <;> cases selectMessage select' (rest.map (Term.rename ρ)) <;> simp
    · cases one
    · cases one
    · exact .some ⟨rfl, by simpa using one, rfl⟩

@[simp] theorem awaitedEntry_state (state : State) (processId : PID) (entry : Entry) :
    (ρ.state state).awaitedEntry (ρ.name processId) (ρ.entry entry) = state.awaitedEntry processId entry := by
  simp only [State.awaitedEntry, inertEntry_state, entry_source]
  rw [show (ρ.name entry.source == clock) = (ρ.name entry.source == ρ.name clock) by rw [name_clock], name_beq']

theorem exitReason_rename (exception : Exception) :
    exitReason (ρ.exception exception) = (exitReason exception).rename ρ := by
  cases exception <;> simp [exitReason, Renaming.exception]

theorem returned_rename {α γ γ' : Type} {outcome : α → α → Prop} {related : γ → γ' → Prop}
    {finish : Except Exception γ → Option (Except Exception α)} {finish' : Except Exception γ' → Option (Except Exception α)}
    (finishes : ∀ result result', ExceptRenamed ρ related result result' →
      Option.Rel (ExceptRenamed ρ outcome) (finish result) (finish' result'))
    (event event' : Event) (kind : event'.ownForced = event.ownForced) (state : State) (processId : PID)
    (reason : Term) {result result'} (results : ExceptRenamed ρ related result result') :
    TransitionRenamed ρ outcome (Task.returned finish event state processId reason result)
      (Task.returned finish' event' (ρ.state state) (ρ.name processId) (reason.rename ρ) result') where
  state := by
    simp only [Task.returned, Task.ended]
    rw [← state_terminate, process_state, process_recorded, ← state_publishRecorded]
  tasks := .nil
  finished := finishes _ _ results
  exhausted := rfl
  kind := kind

theorem continue_rename {β β' : Type} {related : β → β' → Prop} {owner : PID} {loop : Loop β} {loop' : Loop β'}
    (loops : LoopRenamed ρ owner related loop loop') {query query' : Request} (queries : ρ.RequestRenamed query query')
    {next : Term → Result β} {next' : Term → Result β'}
    (nexts : ∀ value, ResultRenamed ρ owner related (next value) (next' (value.rename ρ))) (value : Term) :
    ResultRenamed ρ owner related (loop.continue query next value).1 (loop'.continue query' next' (value.rename ρ)).1 ∧
      LoopRenamed ρ owner related (loop.continue query next value).2
        (loop'.continue query' next' (value.rename ρ)).2 := by
  cases query with
  | iterate fuel argument =>
    have same : query' = .iterate fuel (argument.rename ρ) := queries
    subst same
    cases loops with
    | top => exact ⟨by simpa [Loop.continue] using nexts argument, .turns _ nexts⟩
    | turns remaining bodies =>
      cases remaining with
      | zero => exact ⟨.request rfl fun _ => .error .exhausted, .turns _ bodies⟩
      | succ remaining =>
        exact ⟨by simpa [Loop.continue] using bodies argument, .turns _ bodies⟩
    | within remaining =>
      rcases remaining with _ | _ | remaining
      · exact ⟨by simpa [Loop.continue] using nexts argument, .within _⟩
      · exact ⟨.request rfl fun _ => .error .exhausted, .within _⟩
      · exact ⟨by simpa [Loop.continue] using nexts argument, .within _⟩
  | publish published check =>
    cases query' with
    | publish => exact ⟨nexts value, loops⟩
    | _ => cases queries
  | _ =>
    have same := queries
    simp only [RequestRenamed] at same
    subst same
    exact ⟨nexts value, loops⟩

/-- The view of a live process of a state the renaming fits fits it too. -/
theorem view_fits {state : State} (fits : ρ.Fits state) {processId : PID} (alive : state.alive processId) :
    ρ.EnvFits processId (state.view processId) := by
  refine ⟨rfl, ?_⟩
  unfold State.alive at alive
  split at alive
  · rename_i process found
    have : state.process processId = process := by simp [State.process, found]
    simp only [State.view, this]
    have shift := (fits processId process (mem_of_record found) (by simpa using alive)).1
    exact ⟨shift _ (Nat.le_refl _), by rw [shift _ (Nat.le_succ _), shift _ (Nat.le_refl _)]⟩
  · cases alive

theorem ownForced_requestRenamed {query query' : Request} (queries : RequestRenamed ρ query query')
    {processId processId' : PID} {reply reply' : Option Term} (same : reply'.isSome = reply.isSome) :
    (Event.request processId' query' reply').ownForced = (Event.request processId query reply).ownForced := by
  cases query <;> cases query' <;> simp only [RequestRenamed, request, reduceCtorEq] at queries <;>
    cases reply <;> cases reply' <;> simp_all [Event.ownForced]

theorem own_rename {α : Type} {outcome : α → α → Prop} (state : State) (fits : ρ.Fits state)
    (processId : PID) (alive : state.alive processId) {task task' : Task α}
    (renamed : TaskRenamed ρ processId outcome task task') :
    ListRel (TransitionRenamed ρ outcome) (task.own state processId) (task'.own (ρ.state state) (ρ.name processId)) := by
  rcases task with @⟨β, computation, finish, wait, loop⟩
  rcases task' with @⟨β', computation', finish', wait', loop'⟩
  obtain ⟨related, computes, finishes, waits, loops⟩ := renamed
  simp only at computes finishes waits loops
  cases waits with
  | some => exact .nil
  | none =>
  -- A process continuing with related computations.
  have proceed : ∀ (event event' : Event) (state : State) {next : Result β} {next' : Result β'},
      event'.ownForced = event.ownForced → ResultRenamed ρ processId related next next' →
      TransitionRenamed ρ outcome { event, state, tasks := [(processId, ⟨next, finish, none, loop⟩)] }
        { event := event', state := ρ.state state, tasks := [(ρ.name processId, ⟨next', finish', none, loop'⟩)] } :=
    fun _ _ _ _ _ kind next => ⟨rfl, .cons ⟨rfl, related, next, finishes, .none, loops⟩ .nil, .none, rfl, kind⟩
  cases computes with
  | ok values => exact .cons (ρ.returned_rename finishes _ _ (by rfl) state processId _ (.ok values)) .nil
  | error exception =>
    cases exception with
    | exhausted =>
      exact .cons ⟨(ρ.state_remove _ _).symm, .nil, .none, rfl, rfl⟩ .nil
    | error reason =>
      have raised := ρ.returned_rename finishes (.exit processId (exitReason (.error reason)))
        (.exit (ρ.name processId) (exitReason (ρ.exception (.error reason)))) rfl state processId
        (exitReason (.error reason)) (ExceptRenamed.error (related := related) (.error reason))
      rw [← exitReason_rename] at raised
      exact .cons raised .nil
    | throw reason =>
      have raised := ρ.returned_rename finishes (.exit processId (exitReason (.throw reason)))
        (.exit (ρ.name processId) (exitReason (ρ.exception (.throw reason)))) rfl state processId
        (exitReason (.throw reason)) (ExceptRenamed.error (related := related) (.throw reason))
      rw [← exitReason_rename] at raised
      exact .cons raised .nil
    | exit reason =>
      have raised := ρ.returned_rename finishes (.exit processId (exitReason (.exit reason)))
        (.exit (ρ.name processId) (exitReason (ρ.exception (.exit reason)))) rfl state processId
        (exitReason (.exit reason)) (ExceptRenamed.error (related := related) (.exit reason))
      rw [← exitReason_rename] at raised
      exact .cons raised .nil
  | get nexts =>
    simp only [Task.own]
    rw [view_state]
    exact .cons (proceed _ _ _ (by rfl) (nexts _ (ρ.view_fits fits alive))) .nil
  | set env next =>
    simp only [Task.own]
    rw [← state_store]
    exact .cons (proceed _ _ _ (by rfl) next) .nil
  | schedule options child nexts =>
    simp only [Task.own]
    rw [ρ.state_spawnWith state fits processId alive options]
    refine .cons ⟨rfl, .cons ⟨rfl, related, nexts _, finishes, .none, loops⟩
      (.cons ⟨rfl, fun value value' => value' = value.rename ρ, child _, fun _ _ _ => .none, .none, ?_⟩ .nil),
      .none, rfl, rfl⟩ .nil
    cases loops <;> first | exact .top _ | exact .within _
  | send target message next =>
    simp only [Task.own]
    rw [show Signal.message (message.rename ρ) = ρ.signal (.message message) from rfl, ← state_send]
    exact .cons (proceed _ _ _ (by rfl) next) .nil
  | receive timeout matched selects continues =>
    rename_i select select' next next'
    simp only [Task.own, view_state, process_state, process_mailbox, process_queue]
    have found := ρ.selectMessage_rename (select := select (state.view processId))
      (select' := select' (ρ.envOf processId (state.view processId)))
      (fun message => selects _ message (ρ.view_fits fits alive)) (state.process processId).mailbox
    have awaited : Kernel.any ((state.process processId).queue.map ρ.entry)
        ((ρ.state state).awaitedEntry (ρ.name processId)) =
        Kernel.any (state.process processId).queue (state.awaitedEntry processId) := by
      simp only [any_map, Function.comp_def, awaitedEntry_state]
    rw [awaited]
    generalize selectMessage (select (state.view processId)) (state.process processId).mailbox = selected at found ⊢
    generalize selectMessage (select' (ρ.envOf processId (state.view processId)))
      ((state.process processId).mailbox.map (Term.rename ρ)) = selected' at found ⊢
    cases found with
    | none =>
      cases timeout with
      | infinity | loop => exact .nil
      | immediate | finite =>
        simp only
        split
        · exact .nil
        · exact .cons (proceed _ _ _ (by rfl) (continues _ _ .none)) .nil
    | some found =>
      rename_i selected selected'
      obtain ⟨-, values, remaining⟩ := found
      simp only
      rw [remaining, ← ρ.state_modify state processId (fun process => { process with mailbox := selected.2.2 }) _
        fun _ _ => rfl]
      exact .cons (proceed _ _ _ (by rfl) (continues _ _ (.some values))) .nil
  | request queries nexts =>
    rename_i query query' next next'
    simp only [Task.own]
    have answered := ρ.request_state state fits processId alive nexts queries
    revert answered
    generalize state.request processId next query = answer
    generalize (ρ.state state).request (ρ.name processId) next' query' = answer'
    intro answered
    cases answered with
    | reply value state =>
      have continued := ρ.continue_rename loops queries nexts value
      exact .cons ⟨rfl, .cons ⟨rfl, related, continued.1, finishes, .none, continued.2⟩ .nil, .none, rfl,
        ownForced_requestRenamed ρ queries rfl⟩ .nil
    | «continue» state computes =>
      exact .cons (proceed _ _ _ (ownForced_requestRenamed ρ queries rfl) computes) .nil
    | wait wait state =>
      exact .cons ⟨rfl, .cons ⟨rfl, related, .request queries nexts, finishes, .some ⟨rfl, nexts⟩, loops⟩ .nil,
        .none, rfl, ownForced_requestRenamed ρ queries rfl⟩ .nil
    | suspended => exact .nil

theorem handle_rename {α : Type} {outcome : α → α → Prop} (state : State) (processId : PID)
    {task task' : Task α} (renamed : TaskRenamed ρ processId outcome task task') :
    ListRel (TransitionRenamed ρ outcome) (task.handle state processId)
      (task'.handle (ρ.state state) (ρ.name processId)) := by
  have renamed₀ := renamed
  rcases task with @⟨β, computation, finish, wait, loop⟩
  rcases task' with @⟨β', computation', finish', wait', loop'⟩
  obtain ⟨related, computes, finishes, waits, loops⟩ := renamed
  simp only at computes finishes waits loops
  unfold Task.handle
  simp only [process_state, process_queue]
  cases (state.process processId).queue with
  | nil => exact .nil
  | cons entry rest =>
  simp only [List.map_cons]
  have waiting : wait'.map (·.1) = (wait.map (·.1)).map ρ.wait := by
    cases waits with
    | none => rfl
    | some related => rename_i w w'; simp [related.1]
  have start : ((ρ.state state).set (ρ.name processId)
      { ρ.process processId (state.process processId) with queue := rest.map ρ.entry }) =
      ρ.state (state.set processId { state.process processId with queue := rest }) := by
    rw [state_set]; rfl
  simp only [waiting, start, handle_state]
  generalize (state.set processId { state.process processId with queue := rest }).handle processId
    (wait.map (·.1)) entry = handled
  obtain ⟨handled, resumed, exits⟩ := handled
  simp only
  cases exits with
  | some reason =>
    simp only [Option.map_some]
    exact .cons ⟨by simp [Task.ended, state_terminate], .nil, finishes _ _ (.error (.exit reason)), rfl, rfl⟩ .nil
  | none =>
    simp only [Option.map_none]
    cases resumed with
    | none => exact .cons ⟨rfl, .cons ⟨rfl, renamed₀⟩ .nil, .none, rfl, rfl⟩ .nil
    | some value =>
      cases waits with
      | none => exact .cons ⟨rfl, .cons ⟨rfl, renamed₀⟩ .nil, .none, rfl, rfl⟩ .nil
      | some related' =>
        rename_i w w'
        obtain ⟨w, next⟩ := w
        obtain ⟨w', next'⟩ := w'
        exact .cons ⟨rfl, .cons ⟨rfl, related, related'.2 value, finishes, .none, loops⟩ .nil, .none, rfl, rfl⟩ .nil

theorem choices_rename {α : Type} {outcome : α → α → Prop} (state : State) (processId : PID)
    {task task' : Task α} (renamed : TaskRenamed ρ processId outcome task task') :
    ListRel (TransitionRenamed ρ outcome) (task.choices state processId)
      (task'.choices (ρ.state state) (ρ.name processId)) := by
  rcases task with @⟨β, computation, finish, wait, loop⟩
  rcases task' with @⟨β', computation', finish', wait', loop'⟩
  obtain ⟨related, computes, finishes, waits, loops⟩ := renamed
  simp only at computes finishes waits loops
  cases waits with
  | none => exact .nil
  | some waiting =>
    rename_i w w'
    obtain ⟨w, next⟩ := w
    obtain ⟨w', next'⟩ := w'
    obtain ⟨same, nexts⟩ := waiting
    simp only at same nexts
    subst same
    cases w with
    | choose domain =>
      simp only [Task.choices, Renaming.wait, Kernel.map_eq, List.map_map]
      have general : ∀ (values : List Term) (event event' : Term → Event),
          (∀ value, (event' (value.rename ρ)).ownForced = (event value).ownForced) →
          ListRel (TransitionRenamed ρ outcome)
            (values.map fun value => (Transition.mk (event value) state
              [(processId, ⟨next value, finish, none, loop⟩)] none false : Transition α))
            (values.map ((fun value => (Transition.mk (event' value) (ρ.state state)
              [(ρ.name processId, ⟨next' value, finish', none, loop'⟩)] none false : Transition α)) ∘ Term.rename ρ)) := by
        intro values event event' kind
        induction values with
        | nil => exact .nil
        | cons value rest ih =>
          exact .cons ⟨rfl, .cons ⟨rfl, related, nexts value, finishes, .none, loops⟩ .nil, .none, rfl, kind value⟩ ih
      exact general domain _ _ fun _ => rfl
    | _ => exact .nil

theorem observesParked_rename {query query' : Request} (queries : ρ.RequestRenamed query query') (processId : PID) :
    Request.observesParked (ρ.name processId) query' = Request.observesParked processId query := by
  cases query with
  | publish => cases query' <;> first | rfl | cases queries
  | _ =>
    have same := queries
    simp only [RequestRenamed] at same
    subst same
    simp [Request.observesParked, Renaming.request, name_beq']

theorem unparks_rename {α : Type} {outcome : α → α → Prop} (state : State) (fits : ρ.Fits state) (processId : PID)
    (alive : state.alive processId) {task task' : Task α} (renamed : TaskRenamed ρ processId outcome task task') :
    task'.unparks (ρ.state state) (ρ.name processId) = task.unparks state processId := by
  rcases task with @⟨β, computation, finish, wait, loop⟩
  rcases task' with @⟨β', computation', finish', wait', loop'⟩
  obtain ⟨related, computes, finishes, waits, loops⟩ := renamed
  simp only at computes finishes waits loops
  simp only [Task.unparks, process_state, process_queue, List.isEmpty_map]
  congr 1
  cases waits with
  | some waiting =>
    rename_i w w'
    obtain ⟨w, next⟩ := w
    obtain ⟨w', next'⟩ := w'
    obtain ⟨same, -⟩ := waiting
    simp only at same
    subst same
    cases w <;> rfl
  | none =>
    cases computes with
    | receive timeout matched selects continues =>
      rename_i select select' next next'
      simp only [view_state, process_mailbox]
      have found := ρ.selectMessage_rename (select := select (state.view processId))
        (select' := select' (ρ.envOf processId (state.view processId)))
        (fun message => selects _ message (ρ.view_fits fits alive)) (state.process processId).mailbox
      generalize selectMessage (select (state.view processId)) (state.process processId).mailbox = selected at found ⊢
      generalize selectMessage (select' (ρ.envOf processId (state.view processId)))
        ((state.process processId).mailbox.map (Term.rename ρ)) = selected' at found ⊢
      cases found <;> rfl
    | send target message next => simp [name_beq']
    | request queries nexts => exact ρ.observesParked_rename queries processId
    | _ => rfl

theorem waits_rename {α : Type} {outcome : α → α → Prop} {owner : PID} {task task' : Task α}
    (renamed : TaskRenamed ρ owner outcome task task') : task'.waits = task.waits := by
  rcases task with @⟨β, computation, finish, wait, loop⟩
  rcases task' with @⟨β', computation', finish', wait', loop'⟩
  obtain ⟨related, -, -, waits, -⟩ := renamed
  simp only at waits
  simp only [Task.waits]
  cases waits with
  | none => rfl
  | some waiting =>
    rename_i w w'
    obtain ⟨w, next⟩ := w
    obtain ⟨w', next'⟩ := w'
    obtain ⟨same, -⟩ := waiting
    simp only at same
    subst same
    cases w <;> rfl

end Renaming

/-! ### Configurations -/

namespace ListRel

variable {γ : Type u} {δ : Type v} {ε : Type w} {ζ : Type x} {related : γ → δ → Prop}

theorem append {first first' second second'} (firsts : ListRel related first first')
    (seconds : ListRel related second second') : ListRel related (first ++ second) (first' ++ second') := by
  induction firsts with
  | nil => exact seconds
  | cons head _ ih => exact .cons head ih

theorem map {related' : ε → ζ → Prop} {f : γ → ε} {g : δ → ζ} {l l'} (rel : ListRel related l l')
    (maps : ∀ x x', related x x' → related' (f x) (g x')) : ListRel related' (l.map f) (l'.map g) := by
  induction rel with
  | nil => exact .nil
  | cons head _ ih => exact .cons (maps _ _ head) ih

theorem flatMap {related' : ε → ζ → Prop} {f : γ → List ε} {g : δ → List ζ} {l l'} (rel : ListRel related l l')
    (maps : ∀ x x', x ∈ l → related x x' → ListRel related' (f x) (g x')) :
    ListRel related' (l.flatMap f) (l'.flatMap g) := by
  induction rel with
  | nil => exact .nil
  | @cons x x' tail tail' head _ ih =>
    simp only [List.flatMap_cons]
    exact (maps _ _ List.mem_cons_self head).append (ih fun y y' mem => maps y y' (List.mem_cons_of_mem _ mem))

theorem filterMap {related' : ε → ζ → Prop} {f : γ → Option ε} {g : δ → Option ζ} {l l'} (rel : ListRel related l l')
    (maps : ∀ x x', x ∈ l → related x x' → Option.Rel related' (f x) (g x')) :
    ListRel related' (l.filterMap f) (l'.filterMap g) := by
  induction rel with
  | nil => exact .nil
  | @cons x x' tail tail' head _ ih =>
    have rest := ih fun y y' mem => maps y y' (List.mem_cons_of_mem _ mem)
    simp only [List.filterMap_cons]
    have one := maps x x' List.mem_cons_self head
    cases hf : f x <;> cases hg : g x' <;> rw [hf, hg] at one
    · exact rest
    · cases one
    · cases one
    · cases one with
      | some related => exact .cons related rest

theorem of_map {f : γ → δ} : ∀ {l : List γ}, (∀ x ∈ l, related x (f x)) → ListRel related l (l.map f)
  | [], _ => .nil
  | _ :: _, all => .cons (all _ (by simp)) (of_map fun x mem => all x (by simp [mem]))

theorem flatMap_self {f : γ → List ε} {g : γ → List ζ} {related' : ε → ζ → Prop} :
    ∀ {l : List γ}, (∀ x ∈ l, ListRel related' (f x) (g x)) → ListRel related' (l.flatMap f) (l.flatMap g)
  | [], _ => .nil
  | _ :: _, all => by
    simp only [List.flatMap_cons]
    exact (all _ List.mem_cons_self).append (flatMap_self fun y mem => all y (List.mem_cons_of_mem _ mem))

theorem map_self {f : γ → ε} {g : γ → ζ} {related' : ε → ζ → Prop} :
    ∀ {l : List γ}, (∀ x ∈ l, related' (f x) (g x)) → ListRel related' (l.map f) (l.map g)
  | [], _ => .nil
  | _ :: _, all => .cons (all _ List.mem_cons_self) (map_self fun y mem => all y (List.mem_cons_of_mem _ mem))

theorem splits {l l'} (rel : ListRel related l l') :
    ListRel (fun (split : List γ × γ × List γ) (split' : List δ × δ × List δ) =>
      ListRel related split.1 split'.1 ∧ related split.2.1 split'.2.1 ∧ ListRel related split.2.2 split'.2.2)
      (Lynx.Concurrent.splits l) (Lynx.Concurrent.splits l') := by
  induction rel with
  | nil => exact .nil
  | cons head tail ih =>
    simp only [Lynx.Concurrent.splits, Kernel.map_eq]
    exact .cons ⟨.nil, head, tail⟩ (ih.map fun _ _ ⟨before, item, after⟩ => ⟨.cons head before, item, after⟩)

theorem mem {l l'} (rel : ListRel related l l') : ∀ x ∈ l, ∃ x' ∈ l', related x x' := by
  induction rel with
  | nil => simp
  | cons head _ ih =>
    intro x mem
    simp only [List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact ⟨_, List.mem_cons_self, head⟩
    · obtain ⟨x', mem', rel⟩ := ih x mem; exact ⟨x', List.mem_cons_of_mem _ mem', rel⟩

theorem mem' {l l'} (rel : ListRel related l l') : ∀ x' ∈ l', ∃ x ∈ l, related x x' := by
  induction rel with
  | nil => simp
  | cons head _ ih =>
    intro x' mem
    simp only [List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact ⟨_, List.mem_cons_self, head⟩
    · obtain ⟨x, mem, rel⟩ := ih x' mem; exact ⟨x, List.mem_cons_of_mem _ mem, rel⟩

end ListRel

/-- Running configurations that differ by a renaming: renamed states, processes
that take the same steps up to renaming, and related results. -/
def ConfigRenamed (ρ : Renaming) {α : Type} (outcome : α → α → Prop) : Config α → Config α → Prop
  | .running state tasks finished exhausted, .running state' tasks' finished' exhausted' =>
      state' = ρ.state state ∧ TasksRenamed ρ outcome tasks tasks' ∧
        Option.Rel (ExceptRenamed ρ outcome) finished finished' ∧ exhausted' = exhausted
  | _, _ => False

namespace Renaming

variable (ρ : Renaming)

theorem firstOfEach_map : ∀ (seen : List (List Nat)) (timers : List Timer),
    firstOfEach (seen.map ρ.ref) (timers.map ρ.timer) = (firstOfEach seen timers).map ρ.timer
  | _, [] => rfl
  | seen, timer :: rest => by
    simp only [List.map_cons, firstOfEach, timer_reference, contains_map_ref]
    split
    · exact firstOfEach_map seen rest
    · have := firstOfEach_map (timer.reference :: seen) rest
      simp only [List.map_cons] at this
      simp [this]

theorem firing_state (state : State) : (ρ.state state).firing = state.firing.map ρ.timer := by
  have := ρ.firstOfEach_map [] state.timers
  simp only [List.map_nil] at this
  exact this

theorem state_fire (state : State) (timer : Timer) : ρ.state (state.fire timer) = (ρ.state state).fire (ρ.timer timer) := by
  unfold State.fire
  rw [state_enqueue, name_clock, state_timers]
  simp only [Renaming.state, kfilter_map, timer_reference, ref_bne]
  rfl

/-- Steps of configurations that differ by a renaming lead to configurations
that differ by it, one for one, given that the renaming fits the state and that
every process with a task is alive. -/
theorem successors_rename {α : Type} {outcome : α → α → Prop} (state : State) (fits : ρ.Fits state)
    {tasks tasks' : List (PID × Task α)} (alive : ∀ entry ∈ tasks, state.alive entry.1)
    (renamed : TasksRenamed ρ outcome tasks tasks') {finished finished' : Option (Except Exception α)}
    (finishes : Option.Rel (ExceptRenamed ρ outcome) finished finished') :
    ListRel (fun (step : Event × Config α) (step' : Event × Config α) => ConfigRenamed ρ outcome step.2 step'.2)
      (Config.running state tasks finished false).successors
      (Config.running (ρ.state state) tasks' finished' false).successors := by
  simp only [Config.successors, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq]
  refine ((((ListRel.flatMap (ListRel.splits renamed) ?_).append ?_).append ?_).append ?_).append ?_
  · rintro ⟨before, ⟨processId, task⟩, after⟩ ⟨before', ⟨processId', task'⟩, after'⟩ inside
      ⟨befores, ⟨same, tasked⟩, afters⟩
    simp only at same tasked befores afters ⊢
    subst same
    have mine : state.alive processId := by
      have := eq_of_mem_splits inside
      exact alive (processId, task) (by rw [this]; simp)
    unfold Task.transitions
    simp only [Kernel.append_eq]
    refine ListRel.map (((ρ.own_rename state fits processId mine tasked).append
      (ρ.handle_rename state processId tasked)).append (ρ.choices_rename state processId tasked)) ?_
    intro transition transition' rel
    simp only [Transition.apply, rel.exhausted]
    split
    · refine ⟨?_, .nil, .none, rfl⟩
      rw [rel.state]; rfl
    · refine ⟨by rw [rel.state, state_normalize], ?_, ?_, rfl⟩
      · simp only [Kernel.append_eq]; exact (befores.append rel.tasks).append afters
      · have finished := rel.finished
        revert finished
        cases transition.finished <;> cases transition'.finished <;> intro finished
        · exact finishes
        · cases finished
        · cases finished
        · exact finished
  · simp only [state_processes, records, List.flatMap_map]
    refine ListRel.flatMap_self fun entry _ => ?_
    simp only [← state_phases, List.map_map]
    exact ListRel.map_self fun next _ => (⟨(state_normalize ρ next).symm, renamed, finishes, rfl⟩ :
      ConfigRenamed ρ outcome (.running next.normalize tasks finished false)
        (.running (ρ.state next).normalize tasks' finished' false))
  · refine ListRel.filterMap renamed ?_
    rintro ⟨processId, task⟩ ⟨processId', task'⟩ inside ⟨same, tasked⟩
    simp only at same tasked ⊢
    subst same
    have mine : state.alive processId := alive _ inside
    rw [ρ.unparks_rename state fits processId mine tasked, process_state, process_parked]
    split
    · cases (state.process processId).parked with
      | none => exact .none
      | some _ => exact .some ⟨by rw [← state_unpark, ← state_normalize], renamed, finishes, rfl⟩
    · exact .none
  · rw [firing_state]
    simp only [List.map_map]
    exact ListRel.map_self fun timer _ => (⟨by rw [← state_fire, ← state_normalize], renamed, finishes, rfl⟩ :
      ConfigRenamed ρ outcome (.running (state.fire timer).normalize tasks finished false)
        (.running ((ρ.state state).fire (ρ.timer timer)).normalize tasks' finished' false))
  · have staged : (ρ.state state).persistent.staged = state.persistent.staged.map ρ.update := rfl
    rw [staged]
    cases state.persistent.staged with
    | none => exact .nil
    | some update => exact .cons ⟨by rw [← state_commit, ← state_normalize], renamed, finishes, rfl⟩ .nil

end Renaming

/-! ### Counters only grow

A renaming fits a state while the counters of its live processes are at least
those it was built for. Every step keeps the counters of live processes or
increases them, and a process only becomes live as a child its parent spawns. -/

/-- Every live record of `next` was live in `state` with counters at most its
own, or is of a process that `spawned` covers. -/
private def Grows (state next : State) (spawned : PID → Prop) : Prop :=
  ∀ processId process', (processId, process') ∈ next.processes → process'.exiting = none →
    (∃ process, (processId, process) ∈ state.processes ∧ process.exiting = none ∧
      process.refCounter ≤ process'.refCounter ∧ process.children ≤ process'.children) ∨ spawned processId

/-- A record change that keeps a record's counters or increases them, and never
makes a record that ended live again. -/
private def GrowsRecord (change : ProcessState → ProcessState) : Prop :=
  ∀ process, (change process).exiting = none →
    process.exiting = none ∧ process.refCounter ≤ (change process).refCounter ∧
      process.children ≤ (change process).children

private theorem mem_insertRecord {β : Type} {processId other : PID} {value value' : β} {records : List (PID × β)}
    (mem : (other, value') ∈ insertRecord processId value records) :
    (other = processId ∧ value' = value) ∨ (other, value') ∈ records := by
  simp only [insertRecord, Kernel.insertSorted_eq, Kernel.filter_eq] at mem
  rcases mem_insertSorted mem with same | inside
  · simp only [Prod.mk.injEq] at same; exact .inl same
  · exact .inr (List.mem_filter.1 inside).1

namespace Grows

variable {state next : State} {spawned : PID → Prop}

private theorem refl (state : State) (spawned : PID → Prop) : Grows state state spawned :=
  fun _ process' found live => .inl ⟨process', found, live, Nat.le_refl _, Nat.le_refl _⟩

private theorem trans {third : State} {spawned' : PID → Prop} (one : Grows state next spawned)
    (two : Grows next third spawned') : Grows state third fun processId => spawned processId ∨ spawned' processId := by
  intro processId process'' found live
  rcases two processId process'' found live with ⟨process', found', live', ref', children'⟩ | spawned''
  · rcases one processId process' found' live' with ⟨process, found, live, ref, children⟩ | spawned'
    · exact .inl ⟨process, found, live, Nat.le_trans ref ref', Nat.le_trans children children'⟩
    · exact .inr (.inl spawned')
  · exact .inr (.inr spawned'')

private theorem mono {spawned' : PID → Prop} (grows : Grows state next spawned) (covers : ∀ p, spawned p → spawned' p) :
    Grows state next spawned' := by
  intro processId process' found live
  rcases grows processId process' found live with old | new
  · exact .inl old
  · exact .inr (covers _ new)

private theorem trans' {third : State} (one : Grows state next spawned) (two : Grows next third spawned) :
    Grows state third spawned :=
  mono (one.trans two) fun _ either => either.elim id id

private theorem of_processes (same : next.processes = state.processes) : Grows state next spawned := by
  intro processId process' found live
  rw [same] at found
  exact .inl ⟨process', found, live, Nat.le_refl _, Nat.le_refl _⟩

private theorem set_record {processId : PID} {process : ProcessState}
    (found : process.exiting = none → ∃ old, (processId, old) ∈ state.processes ∧ old.exiting = none ∧
      old.refCounter ≤ process.refCounter ∧ old.children ≤ process.children) :
    Grows state (state.set processId process) spawned := by
  intro other process' mem live
  rcases mem_insertRecord mem with ⟨rfl, rfl⟩ | inside
  · exact .inl (found live)
  · exact .inl ⟨process', inside, live, Nat.le_refl _, Nat.le_refl _⟩

private theorem modify {processId : PID} {change : ProcessState → ProcessState} (grows : GrowsRecord change) :
    Grows state (state.modify processId change) spawned := by
  unfold State.modify
  split
  · rename_i process found
    refine set_record fun live => ?_
    obtain ⟨wasLive, ref, children⟩ := grows process live
    exact ⟨process, Renaming.mem_of_record found, wasLive, ref, children⟩
  · exact refl _ _

private theorem remove (processId : PID) : Grows state (state.remove processId) spawned := by
  intro other process' mem live
  simp only [State.remove, Kernel.filter_eq, List.mem_filter] at mem
  exact .inl ⟨process', mem.1, live, Nat.le_refl _, Nat.le_refl _⟩

private theorem normalize (state : State) : Grows state state.normalize spawned := by
  intro processId process' mem live
  rw [State.normalize_eq] at mem
  simp only [Kernel.filter_eq, Kernel.map_eq, List.mem_filter, List.mem_map] at mem
  obtain ⟨⟨⟨other, process⟩, inside, same⟩, -⟩ := mem
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  unfold State.normalizeRecord at live ⊢
  split at live
  · simp at live
  · rename_i ended
    exact .inl ⟨process, inside, ended, Nat.le_refl _, Nat.le_refl _⟩

/-- Record changes that keep a record's exiting and counters grow. -/
private theorem growsRecord_keeps {change : ProcessState → ProcessState}
    (exiting : ∀ process, (change process).exiting = process.exiting)
    (refCounter : ∀ process, process.refCounter ≤ (change process).refCounter)
    (children : ∀ process, process.children ≤ (change process).children) : GrowsRecord change :=
  fun process live => ⟨(exiting process) ▸ live, refCounter process, children process⟩

local macro "keeps_record" : tactic =>
  `(tactic| exact growsRecord_keeps (fun _ => rfl) (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _))

private theorem fallback (source target : PID) (signal : Signal) : Grows state (state.fallback source target signal) spawned := by
  cases signal <;> simp only [State.fallback] <;> first | exact refl _ _ | exact modify (by keeps_record)

private theorem enqueue (source target : PID) (signal : Signal) : Grows state (state.enqueue source target signal) spawned := by
  unfold State.enqueue
  split
  · rename_i process found
    split
    · exact set_record fun live => ⟨process, Renaming.mem_of_record found, live, Nat.le_refl _, Nat.le_refl _⟩
    · exact fallback _ _ _
  · exact fallback _ _ _

private theorem unpark (processId : PID) : Grows state (state.unpark processId) spawned := by
  unfold State.unpark
  split
  · exact (modify (by keeps_record)).trans' (enqueue _ _ _)
  · exact refl _ _

private theorem send (source target : PID) (signal : Signal) : Grows state (state.send source target signal) spawned := by
  unfold State.send
  split
  · split
    · exact (unpark _).trans' (enqueue _ _ _)
    · exact enqueue _ _ _
  · exact enqueue _ _ _

private theorem linkExit (processId target : PID) (reason : Term) :
    Grows state (state.linkExit processId target reason) spawned := by
  unfold State.linkExit
  split
  · exact modify (by keeps_record)
  · exact send _ _ _

private theorem terminate (processId : PID) (reason : Term) : Grows state (state.terminate processId reason) spawned := by
  rw [Renaming.terminate_eq]
  have start : Grows state (Renaming.terminateStart state processId reason) spawned := by
    unfold Renaming.terminateStart
    exact (of_processes (next := { state with timers := _ }) rfl).trans'
      (set_record fun live => by simp at live)
  generalize Renaming.terminateStart state processId reason = current at start
  simp only [Kernel.foldl_eq]
  induction Renaming.terminateLinks (state.process processId) generalizing current with
  | nil => exact start
  | cons target rest ih =>
    simp only [List.foldl_cons]
    refine ih _ (start.trans' ?_)
    unfold Renaming.terminateStep
    split
    · refine (modify ?_).trans' (linkExit _ _ _)
      exact fun process live => ⟨by simpa using live, Nat.le_refl _, Nat.le_refl _⟩
    · exact refl _ _

private theorem answer (processId : PID) (entry : Entry) : Grows state (state.answer processId entry) spawned := by
  unfold State.answer
  split <;> first | exact send _ _ _ | exact refl _ _

private theorem linkPhase {processId target : PID} {next : State} (phase : state.linkPhase processId target = some next) :
    Grows state next spawned := by
  unfold State.linkPhase at phase
  split at phase
  · split at phase
    · split at phase
      · cases phase
        exact (set_record fun live => by simp at live).trans' (linkExit _ _ _)
      · cases phase
    · cases phase
  · cases phase

private theorem phase {processId : PID} {next : State} (phase : state.phase processId = some next) :
    Grows state next spawned := by
  unfold State.phase at phase
  split at phase
  · split at phase
    · split at phase
      · cases phase
      · cases phase
        exact (set_record fun live => by simp at live).trans' (send _ _ _)
      · split at phase
        · cases phase
          exact (set_record fun live => by simp_all).trans' (answer _ _)
        · cases phase
    · cases phase
  · cases phase

private theorem phases {processId : PID} {next : State} (mem : next ∈ state.phases processId) : Grows state next spawned := by
  unfold State.phases at mem
  simp only [Kernel.append_eq, Kernel.filterMap_eq, List.mem_append, List.mem_filterMap] at mem
  rcases mem with ⟨target, -, found⟩ | mem
  · exact linkPhase found
  · split at mem
    · rename_i found; simp at mem; subst mem; exact phase found
    · simp at mem

private theorem store (processId : PID) (env : Environment) : Grows state (state.store processId env) spawned :=
  modify (growsRecord_keeps (fun _ => rfl) (fun _ => Nat.le_max_left _ _) (fun _ => Nat.le_refl _))

private theorem append (processId : PID) (message : Term) : Grows state (state.append processId message) spawned :=
  modify (by keeps_record)

private theorem allocate (processId : PID) : Grows state (state.allocate processId).2 spawned :=
  modify (growsRecord_keeps (fun _ => rfl) (fun _ => Nat.le_succ _) (fun _ => Nat.le_refl _))

private theorem down (processId source : PID) (reference : List Nat) (reason : Term) :
    Grows state (state.down processId source reference reason) spawned :=
  modify (growsRecord_keeps (fun process => (ProcessState.down_keeps source reference reason process).2.2.2.2.2.1)
    (fun process => (ProcessState.down_keeps source reference reason process).2.2.2.2.1 ▸ Nat.le_refl _)
    (fun process => (ProcessState.down_keeps source reference reason process).2.2.2.1 ▸ Nat.le_refl _))

private theorem forgetMonitor (watcher : PID) (target : Option PID) (reference : List Nat) :
    Grows state (state.forgetMonitor watcher target reference) spawned := by
  unfold State.forgetMonitor
  split
  · split
    · exact refl _ _
    · refine modify fun process live => ?_
      obtain ⟨-, -, -, children, -, refCounter, -⟩ := ProcessState.forgetFrom_keeps watcher reference process
      exact ⟨(ProcessState.forgetFrom_exiting_none watcher reference process).1 live, refCounter ▸ Nat.le_refl _,
        children ▸ Nat.le_refl _⟩
  · exact refl _ _

private theorem publish (processId : PID) (published : Term) : Grows state (state.publish processId published) spawned :=
  of_processes rfl

private theorem publishRecorded (processId : PID) (recorded : Option Term) :
    Grows state (state.publishRecorded processId recorded) spawned := by
  cases recorded <;> first | exact refl _ _ | exact publish _ _

private theorem commit (state : State) : Grows state state.commit spawned := by
  unfold State.commit
  split <;> exact of_processes rfl

private theorem fire (timer : Timer) : Grows state (state.fire timer) spawned := by
  unfold State.fire
  exact (of_processes (next := { state with timers := _ }) rfl).trans' (enqueue _ _ _)

/-- The state an answer leaves. -/
private def answerState {β : Type} : Answer β → Option State
  | .reply _ state | .wait _ state | .continue _ state => some state
  | .suspended => none

private theorem stage {β : Type} (processId : PID) (key : Term) (value : Option Term) (next : Term → Result β) (reply : Term) :
    ∀ next', answerState (state.stage processId key value next reply) = some next' → Grows state next' spawned := by
  intro next' found
  simp only [State.stage, answerState, Option.some.injEq] at found
  subst found
  exact (unpark processId).trans' (of_processes rfl)

private theorem request {β : Type} (processId : PID) (next : Term → Result β) (query : Request) :
    ∀ next', answerState (state.request processId next query) = some next' → Grows state next' spawned := by
  intro next' found
  cases query with
  | monitor target alias =>
    simp only [State.request] at found
    split at found
    · simp only [answerState, Option.some.injEq] at found; subst found; exact allocate _
    · simp only [answerState, Option.some.injEq] at found; subst found
      exact (allocate _).trans' ((unpark _).trans' (modify (by keeps_record)))
  | demonitor reference flush info =>
    simp only [State.request] at found
    have : Grows state ((state.modify processId (·.demonitor reference flush info)).forgetMonitor processId
        ((state.process processId).monitorTarget reference) reference) spawned := by
      refine (modify fun process live => ?_).trans' (forgetMonitor _ _ _)
      obtain ⟨-, -, -, children, refCounter, exiting, -⟩ := ProcessState.demonitor_keeps reference flush info process
      exact ⟨exiting ▸ live, refCounter ▸ Nat.le_refl _, children ▸ Nat.le_refl _⟩
    split at found <;> (simp only [answerState, Option.some.injEq] at found; subst found; exact this)
  | link target =>
    simp only [State.request] at found
    repeat' split at found
    all_goals (simp only [answerState, Option.some.injEq] at found; subst found)
    all_goals first | exact refl _ _ | exact (modify (by keeps_record)).trans' (send _ _ _)
  | unlink target =>
    simp only [State.request] at found
    repeat' split at found
    all_goals (simp only [answerState, Option.some.injEq] at found; subst found)
    all_goals first | exact refl _ _ | exact (modify (by keeps_record)).trans' (send _ _ _)
  | exit target reason quirk =>
    simp only [State.request] at found
    repeat' split at found
    all_goals (simp only [answerState, Option.some.injEq] at found; subst found; exact send _ _ _)
  | trapExit enabled =>
    simp only [State.request] at found
    split at found
    · simp only [answerState, Option.some.injEq] at found; subst found; exact refl _ _
    · simp only [answerState, Option.some.injEq] at found; subst found; exact modify (by keeps_record)
  | alive target | processInfo target =>
    simp only [State.request] at found
    repeat' split at found
    all_goals (simp only [answerState, Option.some.injEq] at found; subst found)
    all_goals first | exact refl _ _ | exact enqueue _ _ _
  | sendAlias alias message =>
    simp only [State.request, answerState, Option.some.injEq] at found; subst found; exact send _ _ _
  | startTimer destination message duration =>
    simp only [State.request, answerState, Option.some.injEq] at found; subst found
    split
    · exact (allocate _).trans' (of_processes rfl)
    · exact allocate _
  | cancelTimer reference =>
    simp only [State.request] at found
    split at found
    · simp only [answerState, Option.some.injEq] at found; subst found
      exact (of_processes (next := { state with timers := _, timerCanceled := _ }) rfl).trans'
        (modify (by keeps_record))
    · simp only [answerState, Option.some.injEq] at found; subst found; exact refl _ _
  | dropTimer reference =>
    simp only [State.request, answerState, Option.some.injEq] at found; subst found
    exact of_processes (next := { state with timers := _ }) rfl
  | persistentGet key =>
    simp only [State.request, answerState, Option.some.injEq] at found; subst found; exact refl _ _
  | persistentPut key value new =>
    simp only [State.request] at found
    repeat' split at found
    all_goals first
      | exact stage _ _ _ _ _ _ found
      | (simp only [answerState, Option.some.injEq] at found; subst found; exact refl _ _)
      | (simp only [answerState] at found; cases found; done)
  | persistentErase key =>
    simp only [State.request] at found
    repeat' split at found
    all_goals first
      | exact stage _ _ _ _ _ _ found
      | (simp only [answerState, Option.some.injEq] at found; subst found; exact refl _ _)
      | (simp only [answerState] at found; cases found; done)
  | persistentAwait =>
    simp only [State.request] at found
    repeat' split at found
    all_goals first
      | (simp only [answerState, Option.some.injEq] at found; subst found; exact refl _ _)
      | (simp only [answerState] at found; cases found; done)
  | publish published check =>
    simp only [State.request, answerState, Option.some.injEq] at found; subst found; exact publish _ _
  | record recorded =>
    simp only [State.request, answerState, Option.some.injEq] at found; subst found; exact modify (by keeps_record)
  | choose domain =>
    simp only [State.request, answerState, Option.some.injEq] at found; subst found; exact refl _ _
  | iterate fuel argument =>
    simp only [State.request, answerState, Option.some.injEq] at found; subst found; exact refl _ _

private theorem spawnWith (processId : PID) (alive : state.alive processId) (options : SpawnOptions) :
    Grows state (state.spawnWith processId options).2
      fun other => other = Kernel.append processId [(state.process processId).children + 1] := by
  unfold State.alive at alive
  split at alive
  · rename_i process found
    have same : state.process processId = process := by simp [State.process, found]
    unfold State.spawnWith
    simp only
    have start : Grows state ((state.set processId { state.process processId with
        children := (state.process processId).children + 1 }).set
        (Kernel.append processId [(state.process processId).children + 1]) {})
        fun other => other = Kernel.append processId [(state.process processId).children + 1] := by
      have parent : Grows state (state.set processId { state.process processId with
          children := (state.process processId).children + 1 })
          fun other => other = Kernel.append processId [(state.process processId).children + 1] :=
        set_record fun _ => ⟨process, Renaming.mem_of_record found, by simpa using alive,
          by rw [same]; exact Nat.le_refl _, by rw [same]; exact Nat.le_succ _⟩
      refine parent.trans' ?_
      · intro other process' mem live
        rcases mem_insertRecord mem with ⟨rfl, -⟩ | inside
        · exact .inr rfl
        · exact .inl ⟨process', inside, live, Nat.le_refl _, Nat.le_refl _⟩
    generalize ((state.set processId _).set (Kernel.append processId [(state.process processId).children + 1]) {})
      = st at start ⊢
    have linked : Grows st (if options.link then
        (st.modify processId fun process => { process with
          links := Kernel.append (Kernel.filter (·.1 != Kernel.append processId [(state.process processId).children + 1])
            process.links) [(Kernel.append processId [(state.process processId).children + 1], none)] }).modify
          (Kernel.append processId [(state.process processId).children + 1]) fun other =>
            { other with links := [(processId, none)] }
        else st) fun other => other = Kernel.append processId [(state.process processId).children + 1] := by
      split
      · exact (modify (by keeps_record)).trans' (modify (by keeps_record))
      · exact refl _ _
    generalize (if options.link then _ else st) = afterLink at linked ⊢
    refine start.trans' (linked.trans' ?_)
    split
    · exact (allocate _).trans' ((modify (by keeps_record)).trans' (modify (by keeps_record)))
    · exact refl _ _
  · cases alive

private theorem exitSignal (target source : PID) (reason : Term) (linked normalKills : Bool) :
    Grows state (state.exitSignal target source reason linked normalKills).1 spawned := by
  unfold State.exitSignal
  simp only
  have links : Grows state (if linked then state.modify target fun process =>
      { process with links := Kernel.filter (·.1 != source) process.links } else state) spawned := by
    split
    · exact modify (by keeps_record)
    · exact refl _ _
  generalize (if linked then _ else state) = mid at links ⊢
  repeat' split
  all_goals first | exact refl _ _ | exact links | exact links.trans' (append _ _)

private theorem handle (processId : PID) (waiting : Option Wait) (entry : Entry) :
    Grows state (state.handle processId waiting entry).1 spawned := by
  obtain ⟨source, signal⟩ := entry
  cases signal with
  | message message => exact append _ _
  | aliasMessage alias message =>
    simp only [State.handle]; split
    · exact append _ _
    · exact refl _ _
  | exit reason linked normalKills => exact exitSignal _ _ _ _ _
  | link =>
    simp only [State.handle]; split
    · exact refl _ _
    · exact modify (by keeps_record)
  | unlink id =>
    simp only [State.handle]
    refine Grows.trans' ?_ (send _ _ _)
    split
    · exact modify (by keeps_record)
    · exact refl _ _
  | unlinkAck id =>
    simp only [State.handle]; split
    · exact modify (by keeps_record)
    · exact refl _ _
  | monitor reference => exact modify (by keeps_record)
  | down reference reason => exact down _ _ _ _
  | isAlive => exact send _ _ _
  | reply value =>
    simp only [State.handle]; split <;> exact refl _ _
  | flush =>
    simp only [State.handle]; split <;> exact refl _ _

/-- The processes a step may make live: children of live processes beyond
those they spawned. -/
private def Spawnable (state : State) (processId : PID) : Prop :=
  ∃ parent process, (parent, process) ∈ state.processes ∧ process.exiting = none ∧
    ∃ child, process.children < child ∧ processId = Kernel.append parent [child]

private theorem own {α : Type} (processId : PID) (alive : state.alive processId) (task : Task α) :
    ∀ transition ∈ task.own state processId, Grows state transition.state (Spawnable state) := by
  have spawnable : ∀ p, p = Kernel.append processId [(state.process processId).children + 1] → Spawnable state p := by
    intro p same
    unfold State.alive at alive
    split at alive
    · rename_i process found
      have : state.process processId = process := by simp [State.process, found]
      rw [this] at same
      exact ⟨processId, process, Renaming.mem_of_record found, by simpa using alive, _, Nat.lt_succ_self _, same⟩
    · cases alive
  intro transition mem
  rcases task with ⟨computation, finish, wait, loop⟩
  cases wait with
  | some => simp [Task.own] at mem
  | none =>
  cases computation with
  | ok value =>
    unfold Task.own at mem; dsimp only at mem
    simp only [List.mem_singleton] at mem; subst mem
    exact (terminate _ _).trans' (publishRecorded _ _)
  | error exception =>
    cases exception with
    | exhausted =>
      unfold Task.own at mem; dsimp only at mem
      simp only [List.mem_singleton] at mem; subst mem; exact remove _
    | _ =>
      unfold Task.own at mem; dsimp only at mem
      simp only [List.mem_singleton] at mem; subst mem
      exact (terminate _ _).trans' (publishRecorded _ _)
  | get next =>
    unfold Task.own at mem; dsimp only at mem
    simp only [List.mem_singleton] at mem; subst mem; exact refl _ _
  | set env next =>
    unfold Task.own at mem; dsimp only at mem
    simp only [List.mem_singleton] at mem; subst mem; exact store _ _
  | schedule options child next =>
    unfold Task.own at mem; dsimp only at mem
    simp only [List.mem_singleton] at mem; subst mem
    exact (spawnWith processId alive options).mono spawnable
  | send target message next =>
    unfold Task.own at mem; dsimp only at mem
    simp only [List.mem_singleton] at mem; subst mem; exact send _ _ _
  | receive timeout select next =>
    unfold Task.own at mem; dsimp only at mem
    split at mem
    · simp only [List.mem_singleton] at mem; subst mem; exact modify (by keeps_record)
    · repeat' split at mem
      all_goals first
        | simp at mem; done
        | (simp only [List.mem_singleton] at mem; subst mem; exact refl _ _)
  | request query next =>
    unfold Task.own at mem; dsimp only at mem
    have grows := request (state := state) (spawned := Spawnable state) processId next query
    split at mem
    · rename_i value state' found
      simp only [List.mem_singleton] at mem; subst mem; exact grows _ (by rw [found]; rfl)
    · rename_i computation state' found
      simp only [List.mem_singleton] at mem; subst mem; exact grows _ (by rw [found]; rfl)
    · rename_i wait state' found
      simp only [List.mem_singleton] at mem; subst mem; exact grows _ (by rw [found]; rfl)
    · simp at mem

private theorem handleTask {α : Type} (processId : PID) (task : Task α) :
    ∀ transition ∈ task.handle state processId, Grows state transition.state (Spawnable state) := by
  intro transition mem
  unfold Task.handle at mem
  dsimp only at mem
  split at mem
  · simp at mem
  · rename_i entry rest queue
    have start : Grows state (state.set processId { state.process processId with queue := rest })
        (Spawnable state) := by
      refine set_record fun live => ?_
      cases found : state.record processId with
      | none => simp [State.process, found] at queue
      | some process =>
        have same : state.process processId = process := by simp [State.process, found]
        rw [same] at live ⊢
        exact ⟨process, Renaming.mem_of_record found, live, Nat.le_refl _, Nat.le_refl _⟩
    have handled := start.trans' (handle (state := state.set processId { state.process processId with queue := rest })
      (spawned := Spawnable state) processId (task.wait.map (·.1)) entry)
    generalize (state.set processId { state.process processId with queue := rest }).handle processId
      (task.wait.map (·.1)) entry = result at handled mem
    obtain ⟨next, resumed, exits⟩ := result
    simp only at handled mem
    split at mem
    · simp only [List.mem_singleton] at mem; subst mem
      exact handled.trans' (terminate _ _)
    · split at mem <;> (simp only [List.mem_singleton] at mem; subst mem; exact handled)

private theorem choicesTask {α : Type} (processId : PID) (task : Task α) :
    ∀ transition ∈ task.choices state processId, Grows state transition.state (Spawnable state) := by
  intro transition mem
  unfold Task.choices at mem
  split at mem
  · simp only [Kernel.map_eq, List.mem_map] at mem
    obtain ⟨_, _, rfl⟩ := mem
    exact refl _ _
  · simp at mem

/-- Every step of a running configuration whose tasks are of live processes
grows its counters. -/
private theorem successors {α : Type} (state : State) {tasks : List (PID × Task α)} {finished : Option (Except Exception α)}
    (alive : ∀ entry ∈ tasks, state.alive entry.1) :
    ∀ step ∈ (Config.running state tasks finished false).successors, ∀ next tasks' finished' exhausted',
      step.2 = .running next tasks' finished' exhausted' → Grows state next (Spawnable state) := by
  intro step mem next tasks' finished' exhausted' same
  simp only [Config.successors, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
    List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap] at mem
  rcases mem with (((⟨⟨before, ⟨processId, task⟩, after⟩, inside, transition, mine, rfl⟩ |
    ⟨⟨processId, record⟩, -, next', phased, rfl⟩) | ⟨⟨processId, task⟩, -, unparked⟩) |
    ⟨timer, -, rfl⟩) | ⟨update, -, rfl⟩
  · have living : state.alive processId := alive (processId, task) (by rw [eq_of_mem_splits inside]; simp)
    have grows : Grows state transition.state (Spawnable state) := by
      simp only [Task.transitions, Kernel.append_eq, List.mem_append] at mine
      rcases mine with (mine | mine) | mine
      · exact own processId living task transition mine
      · exact handleTask processId task transition mine
      · exact choicesTask processId task transition mine
    simp only [Transition.apply] at same
    split at same
    · cases same
      intro _ _ mem _; simp at mem
    · cases same; exact grows.trans' (normalize _)
  · cases same; exact (phases phased).trans' (normalize _)
  · split at unparked
    · cases hparked : (state.process processId).parked with
      | none => simp [hparked] at unparked
      | some _ =>
        simp only [hparked, Option.map_some, Option.some.injEq] at unparked
        subst unparked; cases same
        exact (unpark _).trans' (normalize _)
    · cases unparked
  · cases same; exact (fire _).trans' (normalize _)
  · cases same; exact (commit _).trans' (normalize _)

end Grows

namespace Renaming

variable (ρ : Renaming)

/-! ### Fitting stays -/

/-- A renaming that fits a state fits every state its counters grow into, when
the processes that become live are children their parents have yet to spawn. -/
private theorem fits_grows {state next : State} (fits : ρ.Fits state) (grows : Grows state next (Grows.Spawnable state)) :
    ρ.Fits next := by
  intro processId process' mem live
  rcases grows processId process' mem live with ⟨process, inside, wasLive, ref, children⟩ | spawned
  · obtain ⟨shiftRef, shiftChild, fresh⟩ := fits processId process inside wasLive
    exact ⟨fun n le => shiftRef n (Nat.le_trans ref le), fun n le => shiftChild n (Nat.le_trans children le),
      fun child more => fresh child (Nat.lt_of_le_of_lt children more)⟩
  · obtain ⟨parent, record, inside, wasLive, child, more, same⟩ := spawned
    obtain ⟨-, -, fresh⟩ := fits parent record inside wasLive
    subst same
    have identity : ∀ rest n, ρ.number (Kernel.append parent [child] ++ rest) n = n ∧
        ρ.count (Kernel.append parent [child] ++ rest) n = n := by
      intro rest n
      have := fresh child more rest n
      simpa [Kernel.append_eq] using this
    refine ⟨fun n _ => ?_, fun n _ => ?_, fun grandchild _ rest n => ?_⟩
    · have one := (identity [] (n + 1)).2
      have two := (identity [] n).2
      simp only [List.append_nil] at one two
      rw [one, two]
    · have one := (identity [] (n + 1)).1
      have two := (identity [] n).1
      simp only [List.append_nil] at one two
      rw [one, two]
    · have := identity (grandchild :: rest) n
      simpa using this

/-! ### Runs -/

end Renaming

/-- A configuration some run reaches from a start, whatever turns it sets. -/
def Config.Reached {α : Type} (config : Config α) : Prop :=
  ∃ env computation elapsed turns events, Run (.start env computation elapsed turns) events config

theorem Run.snoc {α : Type} {first last next : Config α} {events : List Event} {event : Event}
    (run : Run first events last) (step : Step last event next) : Run first (events ++ [event]) next := by
  induction run with
  | refl => exact .step step .refl
  | step first _ ih => exact .step first (ih step)

theorem Config.Reached.step {α : Type} {config next : Config α} {event : Event} (reached : config.Reached)
    (step : Step config event next) : next.Reached := by
  obtain ⟨env, computation, elapsed, turns, events, run⟩ := reached
  exact ⟨env, computation, elapsed, turns, _, run.snoc step⟩

theorem Config.successors_running {α : Type} {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} :
    ∀ step ∈ (Config.running state tasks finished false).successors,
      ∃ state' tasks' finished' exhausted', step.2 = .running state' tasks' finished' exhausted' := by
  intro step mem
  simp only [Config.successors, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
    List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap] at mem
  rcases mem with (((⟨_, _, transition, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) | ⟨⟨processId, task⟩, -, unparked⟩) |
    ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩
  · simp only [Transition.apply]
    split <;> exact ⟨_, _, _, _, rfl⟩
  · exact ⟨_, _, _, _, rfl⟩
  · split at unparked
    · cases hparked : (state.process processId).parked with
      | none => simp [hparked] at unparked
      | some _ =>
        simp only [hparked, Option.map_some, Option.some.injEq] at unparked
        subst unparked; exact ⟨_, _, _, _, rfl⟩
    · cases unparked
  · exact ⟨_, _, _, _, rfl⟩
  · exact ⟨_, _, _, _, rfl⟩

private theorem Config.Reachable.run' {α : Type} {elapsed : PID → Nat → Nat} {first last : Config α}
    {events : List Event} (reachable : first.Reachable elapsed) (run : Run first events last) :
    last.Reachable elapsed := by
  induction run with
  | refl => exact reachable
  | step step _ ih => exact ih (reachable.step step)

private theorem Config.Reached.reachable {α : Type} {config : Config α} (reached : config.Reached) :
    ∃ elapsed, config.Reachable elapsed := by
  obtain ⟨env, computation, elapsed, turns, events, run⟩ := reached
  refine ⟨elapsed, ?_⟩
  exact Config.Reachable.run' (⟨⟨rfl, trivial, trivial⟩, trivial⟩ :
    (Config.start env computation elapsed turns : Config α).Reachable elapsed) run

namespace Renaming

variable (ρ : Renaming)


/-- A renaming fits a running configuration's state. -/
def ConfigFits {α : Type} : Config α → Prop
  | .running state .. => ρ.Fits state
  | .start .. => False

/-- The processes with tasks of a configuration are alive when those of the
configuration it is renamed to are. -/
theorem alive_of_renamed {α : Type} {outcome : α → α → Prop} {state : State} {tasks tasks' : List (PID × Task α)}
    (renamed : TasksRenamed ρ outcome tasks tasks') (alive : ∀ entry ∈ tasks', (ρ.state state).alive entry.1) :
    ∀ entry ∈ tasks, state.alive entry.1 := by
  intro entry mem
  obtain ⟨entry', mem', same, -⟩ := ListRel.mem renamed entry mem
  have := alive entry' mem'
  rwa [same, alive_state] at this

private theorem tasksAlive {α : Type} {outcome : α → α → Prop} {state : State} {tasks tasks' : List (PID × Task α)}
    {finished' : Option (Except Exception α)} {exhausted : Bool} (renamed : TasksRenamed ρ outcome tasks tasks')
    (reached : (Config.running (ρ.state state) tasks' finished' exhausted).Reached) :
    ∀ entry ∈ tasks, state.alive entry.1 := by
  obtain ⟨elapsed, reachable⟩ := reached.reachable
  exact ρ.alive_of_renamed renamed reachable.2.2.1

theorem step_fits {α : Type} {outcome : α → α → Prop} {config config' next : Config α} {event : Event}
    (renamed : ConfigRenamed ρ outcome config config') (fits : ρ.ConfigFits config) (reached : config'.Reached)
    (step : Step config event next) : ρ.ConfigFits next := by
  match config, config', renamed, fits with
  | .running state tasks finished exhausted, .running state' tasks' finished' exhausted',
      ⟨sameState, tasked, _, sameExhausted⟩, fits =>
    subst sameState
    obtain rfl := sameExhausted
    cases exhausted' with
    | true => simp [Step, Config.successors] at step
    | false =>
      have alive := ρ.tasksAlive tasked reached
      have grows := Grows.successors state (finished := finished) alive (event, next) step
      obtain ⟨next', tasks', finished', exhausted', same⟩ := Config.successors_running _ step
      simp only at same
      subst same
      exact ρ.fits_grows fits (grows _ _ _ _ rfl)

/-- One step of either of two configurations that differ by a renaming is
matched by a step of the other, to configurations that differ by it. The
renamed configuration is the one some run reaches. -/
theorem step_rename {α : Type} {outcome : α → α → Prop} {config config' : Config α}
    (renamed : ConfigRenamed ρ outcome config config') (fits : ρ.ConfigFits config) (reached : config'.Reached) :
    (∀ event next, Step config event next → ∃ event' next', Step config' event' next' ∧
      ConfigRenamed ρ outcome next next') ∧
    (∀ event' next', Step config' event' next' → ∃ event next, Step config event next ∧
      ConfigRenamed ρ outcome next next') := by
  match config, config', renamed, fits with
  | .running state tasks finished exhausted, .running state' tasks' finished' exhausted',
      ⟨sameState, tasked, finishes, sameExhausted⟩, fits =>
    subst sameState
    obtain rfl := sameExhausted
    cases exhausted' with
    | true => exact ⟨fun _ _ step => by simp [Step, Config.successors] at step,
        fun _ _ step => by simp [Step, Config.successors] at step⟩
    | false =>
      have alive := ρ.tasksAlive tasked reached
      have rel := ρ.successors_rename state fits alive tasked finishes
      exact ⟨fun event next step => by
          obtain ⟨⟨event', next'⟩, mem, related⟩ := rel.mem _ step
          exact ⟨event', next', mem, related⟩,
        fun event' next' step => by
          obtain ⟨⟨event, next⟩, mem, related⟩ := rel.mem' _ step
          exact ⟨event, next, mem, related⟩⟩

/-- Every run of a configuration is matched by a run of the configuration a
fitting renaming renames it to, which some run reaches, to configurations that
differ by it. The configuration itself need not be reached: it may be the
canonical form of the reached one, whose names a ranking renaming compressed. -/
theorem run_rename {α : Type} {outcome : α → α → Prop} {config last : Config α}
    {events : List Event} (run : Run config events last) :
    ∀ {config' : Config α}, ConfigRenamed ρ outcome config config' → ρ.ConfigFits config →
      config'.Reached → ∃ events' last', Run config' events' last' ∧ ConfigRenamed ρ outcome last last' := by
  induction run with
  | refl => intro config' renamed _ _; exact ⟨[], config', .refl, renamed⟩
  | step step _ ih =>
    intro config' renamed fits reached
    obtain ⟨event', next', step', related⟩ := (ρ.step_rename renamed fits reached).1 _ _ step
    obtain ⟨events', last', run', relatedLast⟩ :=
      ih related (ρ.step_fits renamed fits reached step) (reached.step step')
    exact ⟨event' :: events', last', .step step' run', relatedLast⟩

/-- Conversely, every run of the renamed configuration is matched by a run of
the configuration. -/
theorem run_unrename {α : Type} {outcome : α → α → Prop} {config' last' : Config α}
    {events' : List Event} (run : Run config' events' last') :
    ∀ {config : Config α}, ConfigRenamed ρ outcome config config' → ρ.ConfigFits config →
      config'.Reached → ∃ events last, Run config events last ∧ ConfigRenamed ρ outcome last last' := by
  induction run with
  | refl => intro config renamed _ _; exact ⟨[], config, .refl, renamed⟩
  | step step _ ih =>
    intro config renamed fits reached
    obtain ⟨event, next, step', related⟩ := (ρ.step_rename renamed fits reached).2 _ _ step
    obtain ⟨events, last, run', relatedLast⟩ :=
      ih related (ρ.step_fits renamed fits reached step') (reached.step step)
    exact ⟨event :: events, last, .step step' run', relatedLast⟩

end Renaming

/-! ## Composing related computations -/

namespace ResultRenamed

variable {ρ : Renaming}

theorem bind {owner : PID} {β β' γ γ' : Type} {related : β → β' → Prop} {related' : γ → γ' → Prop}
    {computation : Result β} {computation' : Result β'} (computes : ResultRenamed ρ owner related computation computation')
    {next : β → Result γ} {next' : β' → Result γ'}
    (nexts : ∀ value value', related value value' → ResultRenamed ρ owner related' (next value) (next' value')) :
    ResultRenamed ρ owner related' (computation.bind next) (computation'.bind next') := by
  induction computes with
  | ok values => exact nexts _ _ values
  | error exception => exact .error exception
  | get _ ih => exact .get fun env fits => ih env fits nexts
  | set env _ ih => exact .set env (ih nexts)
  | schedule options child _ _ ih => exact .schedule options child fun processId => ih processId nexts
  | send target message _ ih => exact .send target message (ih nexts)
  | receive timeout matched selects _ ih =>
    exact .receive timeout matched selects fun found found' rel => ih found found' rel nexts
  | request queries _ ih => exact .request queries fun value => ih value nexts

/-- Terms related by renaming. -/
abbrev Same (ρ : Renaming) (value value' : Term) : Prop := value' = value.rename ρ

/-- A pure result, renamed. -/
@[expose] def renameExcept (ρ : Renaming) : Except Exception Term → Except Exception Term
  | .ok value => .ok (value.rename ρ)
  | .error exception => .error (ρ.exception exception)

theorem ofExcept {owner : PID} (result : Except Exception Term) :
    ResultRenamed ρ owner (Same ρ) (Result.ofExcept result) (Result.ofExcept (renameExcept ρ result)) := by
  cases result with
  | ok value => exact .ok rfl
  | error exception => exact .error exception

/-- `make_ref/0` allocates the renamed reference in a renamed process. -/
theorem make_ref (owner : PID) (dispatcher dispatcher' : Dispatcher) :
    ResultRenamed ρ owner (Same ρ) (Erlang.erlang.«make_ref/0» dispatcher) (Erlang.erlang.«make_ref/0» dispatcher') := by
  unfold Erlang.erlang.«make_ref/0»
  refine .get fun env ⟨same, shift, _⟩ => ?_
  subst same
  have renamedEnv : ({ ρ.envOf env.currentPid env with
      refCounter := (ρ.envOf env.currentPid env).refCounter + 1 } : Environment) =
      ρ.envOf env.currentPid { env with refCounter := env.refCounter + 1 } := by
    simp [Renaming.envOf, shift]
  show ResultRenamed ρ env.currentPid (Same ρ) (Result.set _ _) (Result.set _ _)
  rw [renamedEnv]
  refine .set _ (.ok ?_)
  simp [Same, Renaming.envOf, shift]

end ResultRenamed

namespace Renaming

variable (ρ : Renaming)

end Renaming

end Lynx.Concurrent
