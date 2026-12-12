module

public import Lynx.Concurrent
public import Lynx.Concurrent.SortBy

/-! The orders the model keeps its lists in: records and published states by
PID (`insertSorted`), timers by reference (`insertTimer`), and some PIDs
(`insertPid`), each a strict total order inserting as `SortBy.insert` does. A
renaming that permutes PIDs sorts them again (`sortRecords`, `sortTimers`,
`sortPids`). -/

public section

namespace Lynx.Concurrent

open Lynx

attribute [local instance high] Kernel.pidBEq

private theorem pidBefore_irrefl' : ∀ processId : PID, pidBefore processId processId = false
  | [] => rfl
  | head :: rest => by simp [pidBefore, pidBefore_irrefl' rest]

private theorem pidBefore_trans' : ∀ {first second third : PID}, pidBefore first second = true →
    pidBefore second third = true → pidBefore first third = true
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, _ :: _, _ :: _, one, two => by
      simp only [pidBefore, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at one two ⊢
      rcases one with lt | ⟨rfl, one⟩ <;> rcases two with lt' | ⟨rfl, two⟩
      · exact .inl (Nat.lt_trans lt lt')
      · exact .inl lt
      · exact .inl lt'
      · exact .inr ⟨rfl, pidBefore_trans' one two⟩
  | [], [], _, one, _ => by simp [pidBefore] at one
  | _ :: _, [], _, one, _ => by simp [pidBefore] at one
  | _, _ :: _, [], _, two => by simp [pidBefore] at two

private theorem pidBefore_total' : ∀ {first second : PID}, first ≠ second →
    pidBefore first second = true ∨ pidBefore second first = true
  | [], [], differ => absurd rfl differ
  | [], _ :: _, _ => .inl rfl
  | _ :: _, [], _ => .inr rfl
  | head :: rest, head' :: rest', differ => by
      simp only [pidBefore, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
      rcases Nat.lt_trichotomy head head' with lt | rfl | gt
      · exact .inl (.inl lt)
      · have : rest ≠ rest' := fun same => differ (by rw [same])
        rcases pidBefore_total' this with before | before
        · exact .inl (.inr ⟨rfl, before⟩)
        · exact .inr (.inr ⟨rfl, before⟩)
      · exact .inr (.inl gt)

theorem pidBefore_order : SortBy.Order pidBefore := ⟨pidBefore_irrefl', pidBefore_trans', pidBefore_total'⟩

private theorem refBefore_irrefl : ∀ reference : List Nat, refBefore reference reference = false
  | [] => by simp 
  | [_] => by simp 
  | _ :: next :: rest => by simp [refBefore_irrefl (next :: rest)]

private theorem refBefore_trans : ∀ {first second third : List Nat}, refBefore first second = true →
    refBefore second third = true → refBefore first third = true
  | [], _ :: _, _ :: _, _, _ => by simp 
  | [], [], _, one, _ => by simp at one
  | _ :: _, [], _, one, _ => by simp at one
  | _, _ :: _, [], _, two => by simp at two
  | [_], [_], [_], one, two => by simp only [refBefore_single, decide_eq_true_eq] at one two ⊢; omega
  | [_], [_], _ :: _ :: _, _, _ => by simp 
  | [_], _ :: _ :: _, [_], _, two => by simp at two
  | [_], _ :: _ :: _, _ :: _ :: _, _, _ => by simp 
  | _ :: _ :: _, [_], _, one, _ => by simp at one
  | _ :: _ :: _, _ :: _ :: _, [_], _, two => by simp at two
  | a :: next :: rest, b :: next' :: rest', c :: next'' :: rest'', one, two => by
    simp only [refBefore_long, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at one two ⊢
    rcases one with lt | ⟨rfl, one⟩ <;> rcases two with lt' | ⟨rfl, two⟩
    · exact .inl (Nat.lt_trans lt lt')
    · exact .inl lt
    · exact .inl lt'
    · exact .inr ⟨rfl, refBefore_trans one two⟩

private theorem refBefore_total : ∀ {first second : List Nat}, first ≠ second →
    refBefore first second = true ∨ refBefore second first = true
  | [], [], differ => absurd rfl differ
  | [], _ :: _, _ => .inl (by simp )
  | _ :: _, [], _ => .inr (by simp )
  | [a], [b], differ => by
    simp only [refBefore_single, decide_eq_true_eq]
    have : a ≠ b := fun same => differ (by rw [same])
    omega
  | [_], _ :: _ :: _, _ => .inl (by simp )
  | _ :: _ :: _, [_], _ => .inr (by simp )
  | a :: next :: rest, b :: next' :: rest', differ => by
    simp only [refBefore_long, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
    rcases Nat.lt_trichotomy a b with lt | rfl | gt
    · exact .inl (.inl lt)
    · have : next :: rest ≠ next' :: rest' := fun same => differ (by rw [same])
      rcases refBefore_total this with before | before
      · exact .inl (.inr ⟨rfl, before⟩)
      · exact .inr (.inr ⟨rfl, before⟩)
    · exact .inr (.inl gt)

theorem refBefore_order : SortBy.Order refBefore := ⟨refBefore_irrefl, refBefore_trans, refBefore_total⟩

theorem insertSorted_eq {β : Type} (processId : PID) (value : β) :
    ∀ entries : List (PID × β), insertSorted processId value entries =
      SortBy.insert (·.1) pidBefore (processId, value) entries
  | [] => rfl
  | (other, record) :: rest => by
    simp only [insertSorted, SortBy.insert_cons, insertSorted_eq processId value rest]

theorem insertPid_eq (processId : PID) :
    ∀ processIds : List PID, insertPid processId processIds = SortBy.insert id pidBefore processId processIds
  | [] => rfl
  | other :: rest => by simp only [insertPid, SortBy.insert_cons, id, insertPid_eq processId rest]

theorem insertTimer_eq (timer : Timer) :
    ∀ timers : List Timer, insertTimer timer timers = SortBy.insert (·.reference) refBefore timer timers
  | [] => rfl
  | head :: rest => by simp only [insertTimer, SortBy.insert_cons, insertTimer_eq timer rest]

/-- Entries sorted by PID, as the model inserts them. -/
@[expose] def sortRecords {β : Type} (entries : List (PID × β)) : List (PID × β) :=
  SortBy.sort (·.1) pidBefore entries

/-- PIDs sorted, as the model inserts them. -/
@[expose] def sortPids (processIds : List PID) : List PID := SortBy.sort id pidBefore processIds

/-- Timers sorted by their references, as the model inserts them. -/
@[expose] def sortTimers (timers : List Timer) : List Timer := SortBy.sort (·.reference) refBefore timers

@[simp] theorem sortPids_nil : sortPids [] = [] := rfl

@[simp] theorem contains_sortPids (processIds : List PID) (processId : PID) :
    Kernel.contains (sortPids processIds) processId = Kernel.contains processIds processId := by
  try simp only [Kernel.contains_eq]
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
  exact SortBy.mem_sort

/-- Sorting timers commutes with filtering them. -/
theorem sortTimers_filter (keep : Timer → Bool) (timers : List Timer) :
    sortTimers (timers.filter keep) = (sortTimers timers).filter keep :=
  SortBy.sort_filter refBefore_order keep timers

/-- Sorting PIDs commutes with filtering them. -/
theorem sortPids_filter (keep : PID → Bool) (processIds : List PID) :
    sortPids (processIds.filter keep) = (sortPids processIds).filter keep :=
  SortBy.sort_filter pidBefore_order keep processIds


/-- Timers sorted by reference, as the model keeps them. -/
@[expose] def TimersSorted (timers : List Timer) : Prop := SortBy.Sorted (·.reference) refBefore timers

theorem TimersSorted.nil : TimersSorted [] := List.Pairwise.nil

theorem TimersSorted.insertTimer {timers : List Timer} (sorted : TimersSorted timers) (timer : Timer) :
    TimersSorted (Lynx.Concurrent.insertTimer timer timers) := by
  rw [insertTimer_eq]; exact SortBy.Sorted.insert refBefore_order timer sorted

theorem TimersSorted.filter {timers : List Timer} (sorted : TimersSorted timers) (keep : Timer → Bool) :
    TimersSorted (Kernel.filter keep timers) := by
  rw [Kernel.filter_eq]; exact List.Pairwise.filter _ sorted

theorem timersSorted_sortTimers (timers : List Timer) : TimersSorted (sortTimers timers) :=
  SortBy.sorted_sort refBefore_order timers

/-- The lists of a state that the model keeps sorted by reference, so that
they do not depend on the order in which processes allocated their references. -/
@[expose] def State.RefsSorted (state : State) : Prop :=
  TimersSorted state.timers ∧ SortBy.Sorted (·.reference) refBefore state.atomics ∧
    SortBy.Sorted (·.reference) refBefore state.tables

theorem State.RefsSorted.timers {state : State} (sorted : state.RefsSorted) : TimersSorted state.timers := sorted.1

theorem State.RefsSorted.atomics {state : State} (sorted : state.RefsSorted) :
    SortBy.Sorted (·.reference) refBefore state.atomics := sorted.2.1

theorem State.RefsSorted.tables {state : State} (sorted : state.RefsSorted) :
    SortBy.Sorted (·.reference) refBefore state.tables := sorted.2.2

/-- Replacing the timers by sorted ones keeps the lists sorted. -/
theorem State.RefsSorted.withTimers {state : State} (sorted : state.RefsSorted) {timers : List Timer}
    (timersSorted : TimersSorted timers) : ({ state with timers } : State).RefsSorted := ⟨timersSorted, sorted.2⟩

/-- Replacing the arrays of atomics by sorted ones keeps the lists sorted. -/
theorem State.RefsSorted.withAtomics {state : State} (sorted : state.RefsSorted) {atomics : List Atomics}
    (atomicsSorted : SortBy.Sorted (·.reference) refBefore atomics) : ({ state with atomics } : State).RefsSorted :=
  ⟨sorted.1, atomicsSorted, sorted.2.2⟩

/-- Replacing the ETS tables by sorted ones keeps the lists sorted. -/
theorem State.RefsSorted.withTables {state : State} (sorted : state.RefsSorted) {tables : List Table}
    (tablesSorted : SortBy.Sorted (·.reference) refBefore tables) : ({ state with tables } : State).RefsSorted :=
  ⟨sorted.1, sorted.2.1, tablesSorted⟩

/-- Inserting an ETS table in the order of the references keeps them sorted. -/
theorem State.RefsSorted.insertTable {state : State} (sorted : state.RefsSorted) (table : Table) :
    ({ state with tables := SortBy.insert (·.reference) refBefore table state.tables } : State).RefsSorted :=
  sorted.withTables (SortBy.Sorted.insert refBefore_order table sorted.2.2)

/-- Changing the objects of ETS tables keeps them sorted. -/
theorem State.RefsSorted.mapTables {state : State} (sorted : state.RefsSorted) (change : Table → Table)
    (keeps : ∀ table, (change table).reference = table.reference) :
    ({ state with tables := Kernel.map change state.tables } : State).RefsSorted := by
  refine sorted.withTables ?_
  rw [Kernel.map_eq]
  exact List.Pairwise.map _ (fun first second before => by simp only [keeps]; exact before) sorted.2.2

/-- Deleting ETS tables keeps them sorted. -/
theorem State.RefsSorted.filterTables {state : State} (sorted : state.RefsSorted) (keep : Table → Bool) :
    ({ state with tables := Kernel.filter keep state.tables } : State).RefsSorted := by
  refine sorted.withTables ?_
  rw [Kernel.filter_eq]
  exact List.Pairwise.filter _ sorted.2.2

/-- Inserting an array of atomics in the order of the references keeps them sorted. -/
theorem State.RefsSorted.insertAtomics {state : State} (sorted : state.RefsSorted) (array : Atomics) :
    ({ state with atomics := SortBy.insert (·.reference) refBefore array state.atomics } : State).RefsSorted :=
  sorted.withAtomics (SortBy.Sorted.insert refBefore_order array sorted.2.1)

/-- Changing the cells of arrays of atomics keeps them sorted. -/
theorem State.RefsSorted.mapAtomics {state : State} (sorted : state.RefsSorted) (change : Atomics → Atomics)
    (keeps : ∀ array, (change array).reference = array.reference) :
    ({ state with atomics := Kernel.map change state.atomics } : State).RefsSorted := by
  refine sorted.withAtomics ?_
  rw [Kernel.map_eq]
  exact List.Pairwise.map _ (fun first second before => by simp only [keeps]; exact before) sorted.2.1

theorem State.RefsSorted.initial (env : Environment) (elapsed : PID → Nat → Nat) :
    (State.initial env elapsed).RefsSorted :=
  ⟨TimersSorted.nil, List.Pairwise.nil, List.Pairwise.nil⟩

theorem sortPids_eq_nil (processIds : List PID) : sortPids processIds = [] ↔ processIds = [] := by
  constructor
  · intro empty
    have := (SortBy.perm_sort (key := id) (before := pidBefore) processIds).symm
    simp only [sortPids] at empty
    rw [empty] at this
    exact List.Perm.eq_nil this
  · intro empty; subst empty; rfl

theorem isEmpty_sortPids (processIds : List PID) : (sortPids processIds).isEmpty = processIds.isEmpty := by
  cases empty : processIds.isEmpty
  · rw [List.isEmpty_eq_false_iff] at empty ⊢
    exact fun same => empty ((sortPids_eq_nil _).mp same)
  · rw [List.isEmpty_iff] at empty ⊢
    rw [empty]; rfl

/-- Sorting timers by reference keeps which is first with each reference. -/
theorem find?_sortTimers (reference : List Nat) (timers : List Timer) :
    (sortTimers timers).find? (·.reference == reference) = timers.find? (·.reference == reference) :=
  SortBy.find?_sort refBefore_order reference timers

/-- The timers that can fire: each the first with its reference. -/
theorem firstOfEach_mem_iff {timer : Timer} :
    ∀ {seen : List (List Nat)} {timers : List Timer},
      timer ∈ firstOfEach seen timers ↔
        ¬ timer.reference ∈ seen ∧ timers.find? (·.reference == timer.reference) = some timer
  | seen, [] => by simp [firstOfEach]
  | seen, head :: rest => by
    simp only [firstOfEach]
    split
    · rename_i inside
      rw [firstOfEach_mem_iff]
      simp only [List.find?_cons]
      constructor
      · rintro ⟨fresh, found⟩
        have differ : (head.reference == timer.reference) = false := by
          simp only [Kernel.contains_eq, List.contains_iff_mem] at inside
          cases same : head.reference == timer.reference
          · rfl
          · simp only [beq_iff_eq] at same; rw [same] at inside; exact absurd inside fresh
        simp [differ, fresh, found]
      · rintro ⟨fresh, found⟩
        have differ : (head.reference == timer.reference) = false := by
          simp only [Kernel.contains_eq, List.contains_iff_mem] at inside
          cases same : head.reference == timer.reference
          · rfl
          · simp only [beq_iff_eq] at same; rw [same] at inside; exact absurd inside fresh
        simp only [differ] at found
        exact ⟨fresh, found⟩
    · rename_i fresh
      simp only [List.mem_cons, firstOfEach_mem_iff, List.find?_cons, List.mem_cons, not_or]
      by_cases same : head.reference = timer.reference
      · have : (head.reference == timer.reference) = true := by simp [same]
        simp only [this, Option.some.injEq]
        constructor
        · rintro (rfl | ⟨⟨differ, -⟩, -⟩)
          · simp only [Kernel.contains_eq, List.contains_iff_mem] at fresh; exact ⟨fresh, rfl⟩
          · exact absurd same.symm differ
        · rintro ⟨-, rfl⟩; exact .inl rfl
      · have : (head.reference == timer.reference) = false := by simp [same]
        simp only [this]
        constructor
        · rintro (rfl | ⟨⟨-, notSeen⟩, found⟩)
          · exact absurd rfl same
          · exact ⟨notSeen, found⟩
        · rintro ⟨notSeen, found⟩
          exact .inr ⟨⟨Ne.symm same, notSeen⟩, found⟩

theorem firstOfEach_nodup : ∀ {seen : List (List Nat)} {timers : List Timer},
    ((firstOfEach seen timers).map (·.reference)).Nodup ∧ ∀ timer ∈ firstOfEach seen timers, ¬ timer.reference ∈ seen
  | seen, [] => by simp [firstOfEach]
  | seen, head :: rest => by
    simp only [firstOfEach]
    split
    · exact firstOfEach_nodup
    · rename_i fresh
      obtain ⟨nodup, unseen⟩ := firstOfEach_nodup (seen := head.reference :: seen) (timers := rest)
      refine ⟨List.nodup_cons.mpr ⟨fun inside => ?_, nodup⟩, fun timer inside => ?_⟩
      · obtain ⟨timer, inside, same⟩ := List.mem_map.mp inside
        exact unseen timer inside (by rw [same]; exact List.mem_cons_self)
      · rcases List.mem_cons.mp inside with rfl | inside
        · simpa [Kernel.contains_eq] using fresh
        · exact fun found => unseen timer inside (List.mem_cons_of_mem _ found)

/-- Sorting timers keeps the timers that can fire, in some order. -/
theorem firstOfEach_sortTimers (timers : List Timer) :
    (firstOfEach [] (sortTimers timers)).Perm (firstOfEach [] timers) := by
  have nodup : ∀ timers : List Timer, (firstOfEach [] timers).Nodup := fun timers =>
    List.Pairwise.of_map (·.reference) (fun _ _ differ same => differ (by rw [same])) firstOfEach_nodup.1
  rw [List.perm_ext_iff_of_nodup (nodup _) (nodup _)]
  intro timer
  rw [firstOfEach_mem_iff, firstOfEach_mem_iff, find?_sortTimers]

/-- Sorting entries by PID keeps the first entry of each PID. -/
theorem find?_sortRecords {β : Type} (processId : PID) (entries : List (PID × β)) :
    (sortRecords entries).find? (fun entry => Kernel.pidEq entry.1 processId) =
      entries.find? (fun entry => Kernel.pidEq entry.1 processId) :=
  SortBy.find?_sort pidBefore_order processId entries

end Lynx.Concurrent
