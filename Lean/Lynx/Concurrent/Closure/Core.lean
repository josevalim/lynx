module

public import Lynx.Concurrent
public import Lynx.Concurrent.Memo
public import Lynx.Concurrent.Canonical
import Lynx.Concurrent.Turns
import Std.Data.HashSet
import all Lynx.Concurrent.Memo
import all Lynx.Concurrent.Canonical
import all Lynx.Concurrent.Rename
import all Lynx.Concurrent.Turns
import all Lynx.Concurrent.Sleep
import all Lynx.Concurrent.Diamond
import all Lynx.Concurrent.TaskPerm
import Lynx.Concurrent.Equivariant

/-! The closure search for laws over any number of turns: explore the
configurations of a program up to renaming their pids and references and up to
the turns their loops have left, until every successor's canonical key is one
already explored.

Each key stands for one configuration, rebuilt from it (`configOf`): its state,
and each task replayed from the root over its history. The search explores
these rebuilt configurations, not the ones it reached, so that every
configuration a run reaches is, but for the order of its tasks, a renaming of
one it explored. Keys list tasks by pid (`sortTasks`), and those of
configurations that differ by a permutation of each group of the root's
children, as the instances of a role, are made one (`symmetric`), the children
of a group starting fresh from the root's history as it spawns them
(`ghostsFor`). For each successor, it ranks each name of the key only when the
expansion the canonical key comes with gives the name back, so that the
expansion renames the canonical key into the successor's
(`Canonical.rename_checked`): the keys are only trusted where they are checked.
Exploring takes every step, but for a configuration with a process's own forced
step or forced handling of a signal (`forcedPick`), which takes that step alone
when the key its forced steps stop at is new, was found later, or stands for a
configuration that takes no forced step alone: every other step commutes with
it or absorbs it, and following such steps alone never comes back to a key. From each successor, the search follows forced steps
(`chain`) on the configurations it reaches, without keying them, and keeps only
the key where they stop: a configuration a run reaches tracks the one the chain
passes (`Tracks`), so it reaches one that key covers by forced steps alone
(`Chain.pending`, in `Lynx.Concurrent.Closure`).
The search checks each key as it explores it (`visit`), so the keys it ends
with are closed (`explore_spec`).

Loops' turns left are erased in keys to `turnsLeft`, so rebuilt configurations
never run out of turns, nor do the configurations their chains reach, as each
takes far fewer steps (`rebuiltSlack`). -/

namespace Lynx.Concurrent.Kernel.Closure

universe u v

-- Keys compare and hash terms as written.
attribute [local instance] Lynx.Term.decEqWritten Lynx.Term.hashableWritten

open Lynx

/-- A process a key stands for: its task replayed from the root task it
started from over its history, and the history. -/
def entryOf (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) :
    PID × Option (PID × List Input) → Option ((PID × Task Term) × (PID × PID × List Input × UInt64))
  | (_, none) => none
  | (processId, some (origin, inputs)) => (roots.lookup origin).map fun root =>
    -- Histories carry their hash for memo keys, which the search does not use.
    ((processId, replayAll elapsed root inputs), (processId, origin, inputs, 0))

/-- The configuration a key stands for: its state, and each task replayed from
the root task it started from over its history. -/
def configOf (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (key : Canonical.Key) :
    Option (Config Term × Hist) :=
  (key.tasks.mapM (entryOf elapsed roots)).map fun entries =>
    (.running (key.state.state elapsed) (entries.map (·.1)) key.finished key.exhausted, entries.map (·.2))

/-- The successors of an explored configuration, with their histories. -/
def successors (config : Config Term) (hist : Hist) (fresh : PID → List Input → PID → Bool) :
    List (Config Term × Hist) :=
  match config with
  | .running state tasks _ _ =>
    config.taggedSteps.map fun (key, event, child, _) => (child, hist.step state tasks key event fresh)
  | .start .. => []

/-- An input with the turns a loop has left erased, as keys erase them. -/
def _root_.Lynx.Concurrent.Kernel.Input.eraseTurns : Input → Input
  | .start _ argument => .start Canonical.turnsLeft argument
  | .turn _ argument | .idle argument => .turn Canonical.turnsLeft argument
  | input => input

/-- A history as keys hold it, input by input. -/
def eraseStep (input : Input) : Option Input :=
  if input = .wait (.choose []) then none else some input.eraseTurns

/-- What the closure search keeps of a run: the counts each root holds before
the run starts, which renamings keep (`counts`), and the groups of the root's
children it may permute, each among itself, as the clients of a role
(`groups`), the ghosts each child of the groups the root spawns starts
fresh from (`ghosts`), and whether it takes forced steps alone and follows
them from each successor (`reduce`), or explores every step of every key. -/
structure Fixed where
  counts : List (PID × Nat)
  groups : List (List Nat) := []
  ghosts : List (PID × List Input) := []
  reduce : Bool := true

/-- Whether a child starts fresh (`Hist.step`): the root spawns it, the child
of a ghost, with the inputs, as keys erase them, that the ghost gives. -/
def Fixed.fresh (fixed : Fixed) (origin : PID) (inputs : List Input) (child : PID) : Bool :=
  origin.isEmpty && fixed.ghosts.any fun ghost => ghost.1 == child && inputs.filterMap eraseStep == ghost.2

/-- A renaming keeps the root's children, but those of the groups, which it
may permute, each group among itself. -/
def RootSwaps (groups : List (List Nat)) (ρ : Renaming) : Prop :=
  (∀ group ∈ groups, ∀ n, ρ.number [] n ∈ group ↔ n ∈ group) ∧
    ∀ n, (∀ group ∈ groups, n ∉ group) → ρ.number [] n = n

theorem RootSwaps.of_fixed {groups : List (List Nat)} {ρ : Renaming} (fixed : ∀ n, ρ.number [] n = n) :
    RootSwaps groups ρ := ⟨fun _ _ n => by rw [fixed], fun n _ => fixed n⟩

theorem RootSwaps.nil {ρ : Renaming} (swaps : RootSwaps [] ρ) : ∀ n, ρ.number [] n = n :=
  fun n => swaps.2 n fun _ inside => by cases inside

theorem comp_number_root (first second : Renaming) (n : Nat) :
    (first.comp second).number [] n = second.number [] (first.number [] n) := by
  show second.number (first.name []) (first.number [] n) = _
  rw [Renaming.name_nil]

/-- Renamings that permute the groups compose. -/
theorem RootSwaps.comp {groups : List (List Nat)} {first second : Renaming} (one : RootSwaps groups first)
    (two : RootSwaps groups second) : RootSwaps groups (first.comp second) := by
  refine ⟨fun group inside n => ?_, fun n outside => ?_⟩
  · rw [comp_number_root, two.1 group inside, one.1 group inside]
  · rw [comp_number_root, one.2 n outside, two.2 n outside]

/-- Whether an environment is its process's and a renaming fits it. -/
def envFits (ρ : Renaming) (owner : PID) (env : Environment) : Bool :=
  env.currentPid == owner && ρ.count owner (env.refCounter + 1) == ρ.count owner env.refCounter + 1 &&
    ρ.count owner (env.refCounter + 2) == ρ.count owner env.refCounter + 2

/-- Whether a renaming fits every environment a history read, for the process
that read it (`InputsFit`). -/
def inputsFit (ρ : Renaming) (origin : PID) : PID → List Input → Bool
  | owner, [] => owner == origin
  | owner, .child :: rest => inputsFit ρ origin owner.dropLast rest
  | owner, .env view :: rest | owner, .receive view _ _ :: rest => envFits ρ owner view && inputsFit ρ origin owner rest
  | owner, _ :: rest => inputsFit ρ origin owner rest

/-- Whether points are consecutive from an index on, past which `expandAt` shifts. -/
def shiftsFrom (points : Array Nat) (start : Nat) : Bool :=
  (List.range points.size).all fun index =>
    decide (index < start) || decide (points.size ≤ index + 1) || points.getD (index + 1) 0 == points.getD index 0 + 1

/-- Whether a PID descends from a child a process has yet to spawn. -/
def unborn (processId : PID) (children : Nat) (owner : PID) : Bool :=
  match owner.drop processId.length with
  | child :: _ => processId.isPrefixOf owner && decide (children < child)
  | [] => false

/-- Whether the expansion of `counts` and `numbers` fits a state: each live
process's counters are where its points become consecutive, and no process yet
to be spawned has points. -/
def stateFits (counts numbers : Canonical.Points) (state : StateKey) : Bool :=
  state.processes.all fun (processId, process) => process.exiting.isSome ||
    (shiftsFrom (counts.getD processId #[]) process.refCounter &&
      shiftsFrom (numbers.getD processId #[]) (Renaming.nextFree process.children) &&
      (counts.keys ++ numbers.keys).all fun owner => !unborn processId process.children owner)

/-- Whether the root's points are consecutive from zero, so that the expansion
leaves the root's children as they are (`expandAt_rootFixed`). -/
def rootFixed (points : Array Nat) : Bool :=
  (List.range points.size).all fun index => points.getD index 0 == index

theorem expandAt_rootFixed {points : Array Nat} (fixed : rootFixed points = true) :
    ∀ index, Canonical.expandAt points index = index := by
  simp only [rootFixed, List.all_eq_true, List.mem_range, beq_iff_eq] at fixed
  have at_ : ∀ index, points.getD index 0 = if index < points.size then index else 0 := by
    intro index
    by_cases inside : index < points.size
    · simp only [inside, ↓reduceIte]; exact fixed index inside
    · simp [Array.getD, inside]
  intro index
  induction index with
  | zero => rfl
  | succ index ih =>
    simp only [Canonical.expandAt, ih, at_]
    split <;> split <;> omega

/-- Whether entries are in the order of their references, as the model keeps
its lists keyed by reference. -/
def sortedByRef {α : Type} (reference : α → List Nat) : List α → Bool
  | [] => true
  | entry :: rest =>
    rest.all (fun other => !refBefore (reference other) (reference entry)) && sortedByRef reference rest

theorem sortedByRef_spec {α : Type} {reference : α → List Nat} :
    ∀ {entries : List α}, sortedByRef reference entries = true → SortBy.Sorted reference refBefore entries
  | [], _ => List.Pairwise.nil
  | entry :: rest, sorted => by
    simp only [sortedByRef, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at sorted
    exact List.Pairwise.cons sorted.1 (sortedByRef_spec sorted.2)

/-- Whether a state's lists keyed by reference are sorted (`State.RefsSorted`). -/
def refsSorted (key : StateKey) : Bool :=
  sortedByRef (·.reference) key.timers && sortedByRef (·.reference) key.atomics &&
    sortedByRef (·.reference) key.tables

theorem refsSorted_spec {key : StateKey} (sorted : refsSorted key = true) (elapsed : PID → Nat → Nat) :
    (key.state elapsed).RefsSorted := by
  simp only [refsSorted, Bool.and_eq_true] at sorted
  exact ⟨sortedByRef_spec sorted.1.1, sortedByRef_spec sorted.1.2, sortedByRef_spec sorted.2⟩

theorem refsSorted_state {state : State} (sorted : refsSorted state.key = true) : state.RefsSorted := by
  simp only [refsSorted, Bool.and_eq_true] at sorted
  exact ⟨sortedByRef_spec sorted.1.1, sortedByRef_spec sorted.1.2, sortedByRef_spec sorted.2⟩

/-- Whether a renaming fits every environment a key's histories read, and
its histories are as keys hold them. -/
def tasksFit (ρ : Renaming) (key : Canonical.Key) : Bool :=
  key.tasks.all fun (processId, history?) => match history? with
    | some (origin, inputs) => inputsFit ρ origin processId inputs &&
        inputs.all fun input => input.eraseTurns == input && input != .wait (.choose [])
    | none => false

/-- Whether a renaming leaves the counts of `fixed` as they are. -/
def fixesFit (ρ : Renaming) (fixed : List (PID × Nat)) : Bool :=
  fixed.all fun (owner, upTo) => (List.range (upTo + 1)).all fun n => ρ.count owner n == n

/-- A key fits the renaming of its expansion: every environment its histories
read (`inputsFit`), its live state (`stateFits`), the order of its lists keyed by reference
(`refsSorted`), and the counts of `fixed`,
which it leaves as they are, as it does the root's children. Its histories are
as keys hold them. -/
def keyGuards (counts numbers : Canonical.Points) (fixed : List (PID × Nat)) (key : Canonical.Key) : Bool :=
  let expansion := Canonical.expansion counts numbers
  refsSorted key.state && stateFits counts numbers key.state && tasksFit expansion key &&
    fixesFit expansion fixed && rootFixed (numbers.getD [] #[])

/-! ### Swapping clients

Keys of configurations that differ by which client of a role is which are
made one: a key is renamed by every permutation of each group of the root's
children, each a sequence of swaps, and the one with the least hash is kept. -/

/-- Swap two of the root's children, keeping every other name. -/
def rootSwap (a b : Nat) (nonzero : a ≠ 0 ∧ b ≠ 0) : Renaming where
  number parent n := if parent = [] then (if n = a then b else if n = b then a else n) else n
  injective parent x y same := by
    by_cases root : parent = []
    · simp only [root, ↓reduceIte] at same
      split at same <;> split at same <;> (try split at same) <;> (try split at same) <;> omega
    · simpa [root] using same
  zero parent := by
    by_cases root : parent = []
    · simp only [root, ↓reduceIte]; split <;> (try split) <;> omega
    · simp [root]
  count _ n := n
  countIncreasing _ _ _ lt := lt
  countZero _ := rfl

/-- The renaming that keeps every name. -/
def keepAll : Renaming where
  number _ n := n
  injective _ _ _ same := same
  zero _ := rfl
  count _ n := n
  countIncreasing _ _ _ lt := lt
  countZero _ := rfl

/-- Whether two of the root's children are in the same groups. -/
def sameGroups (groups : List (List Nat)) (a b : Nat) : Bool :=
  a != 0 && b != 0 && groups.any (·.contains a) && groups.all fun group => group.contains a == group.contains b

/-- Swap two of the root's children when they are in the same groups, or keep
every name. -/
def swapIn (groups : List (List Nat)) (a b : Nat) : Renaming :=
  if same : sameGroups groups a b then
    rootSwap a b (by simp only [sameGroups, Bool.and_eq_true, bne_iff_ne, ne_eq] at same; exact ⟨same.1.1.1, same.1.1.2⟩)
  else keepAll

/-- Swaps of the root's children, one after another. -/
def swapsRenaming (groups : List (List Nat)) : List (Nat × Nat) → Renaming
  | [] => keepAll
  | (a, b) :: rest => (swapIn groups a b).comp (swapsRenaming groups rest)

/-- Every order of a list. -/
def orders : List Nat → List (List Nat)
  | [] => [[]]
  | head :: rest => (orders rest).flatMap fun order =>
      (List.range (order.length + 1)).map fun index => order.take index ++ head :: order.drop index

/-- Swaps that turn a list into another order of it. -/
def swapsTo : List Nat → List Nat → List (Nat × Nat)
  | current :: rest, wanted :: wanted' =>
      if current = wanted then swapsTo rest wanted'
      else (current, wanted) :: swapsTo (rest.map fun other => if other = wanted then current else other) wanted'
  | _, _ => []

/-- A key with its tasks in pid order: configurations alike but for the order
of their tasks share it. -/
def sortTasks (key : Canonical.Key) : Canonical.Key := { key with tasks := sortRecords key.tasks }

/-- Of keys renamed by swaps, the one with the least hash, the first when
hashes tie, if any. -/
def leastSwap : List (List (Nat × Nat) × Canonical.Key) → Option (List (Nat × Nat) × Canonical.Key)
  | [single] => some single
  | candidates => (candidates.foldl leastStep none).map (·.2)
where
  leastStep (best : Option (UInt64 × (List (Nat × Nat) × Canonical.Key)))
      (candidate : List (Nat × Nat) × Canonical.Key) : Option (UInt64 × (List (Nat × Nat) × Canonical.Key)) :=
    let candidateHash := hash (sortTasks candidate.2)
    match best with
    | some (bestHash, _) => if candidateHash < bestHash then some (candidateHash, candidate) else best
    | none => some (candidateHash, candidate)

/-- Names with the root's children in the groups, and the names they own, made
one, so that what a child of a group holds is alike whichever of the group it
is. -/
def groupBlind (groups : List (List Nat)) : Canonical.Names Id where
  pid
    | n :: rest => if groups.any (·.contains n) then 0 :: rest else n :: rest
    | [] => []
  ref
    | n :: rest => if groups.any (·.contains n) then 0 :: rest else n :: rest
    | [] => []
  count _ n := n
  number _ n := n

/-- What a child of the root holds in a key, blind to which child of the groups
it and the others are: its history, its record and the state it published.
Permuting the groups keeps it. -/
def signature (groups : List (List Nat)) (key : Canonical.Key) (n : Nat) : UInt64 :=
  let names := groupBlind groups
  hash ((key.tasks.find? (·.1 == [n])).map fun entry => entry.2.map fun (origin, inputs) =>
      (Id.run (names.pid origin), inputs.map fun input => Id.run (Canonical.input names input)),
    (key.state.processes.find? (·.1 == [n])).map fun entry => Id.run (Canonical.process names [n] entry.2),
    (key.state.published.find? (·.1 == [n])).map fun entry => Id.run (Canonical.term names entry.2))

/-- A child with its signature, inserted among others sorted by theirs. -/
def insertSignature (entry : UInt64 × Nat) : List (UInt64 × Nat) → List (UInt64 × Nat)
  | [] => [entry]
  | head :: rest => if entry.1 ≤ head.1 then entry :: head :: rest else head :: insertSignature entry rest

/-- Children sorted by their signatures, joined in runs of equal ones. -/
def signatureRuns (entries : List (UInt64 × Nat)) : List (List Nat) :=
  ((entries.foldr insertSignature []).foldr (fun (signature, n) runs => match runs with
    | (signature', run) :: rest => if signature == signature' then (signature, n :: run) :: rest
      else (signature, [n]) :: runs
    | [] => [(signature, [n])]) []).map (·.2)

/-- The swaps that order each group by its children's signatures, in every
order of the children whose signatures tie. Renamings that permute the groups
keep the signatures, so the keys these swaps give are the same for keys that
differ by such a permutation. -/
def signatureSwaps (groups : List (List Nat)) (key : Canonical.Key) : List (List Nat) → List (List (Nat × Nat))
  | [] => [[]]
  | group :: rest =>
    let runs := signatureRuns (group.map fun n => (signature groups key n, n))
    let ordered := runs.foldr (fun run tails => (orders run).flatMap fun order => tails.map (order ++ ·)) [[]]
    ordered.flatMap fun order => (signatureSwaps groups key rest).map fun swaps => swapsTo order group ++ swaps

/-- Whether the root, while it runs, spawned every child of the groups, so that
renamings that permute them fit its state. -/
def rootSpawned (groups : List (List Nat)) (state : StateKey) : Bool :=
  state.processes.all fun (processId, process) => processId != [] ||
    groups.all (·.all (· ≤ process.children))

/-- The swaps renaming a key to the one standing for it and every key it is
renamed to by permuting the groups, once the root spawned them: of those that
order each group by its children's signatures, the one with the least hash.
None when each group is already in the one order its signatures give, as the
key then stands for itself. -/
def symmetric (groups : List (List Nat)) (key : Canonical.Key) : Option (List (Nat × Nat) × Canonical.Key) :=
  if groups.isEmpty || !rootSpawned groups key.state then none
  else match signatureSwaps groups key groups with
    | [[]] => none
    | candidates => leastSwap (candidates.map fun swaps => (swaps, Canonical.rename (swapsRenaming groups swaps) key))

/-- Whether the renaming that undoes swaps, then renames by a key's
expansion, fits the swapped key's histories and leaves the counts of `fixed`
as they are. -/
def swapGuards (fixed : Fixed) (swaps : List (Nat × Nat)) (expansion : Renaming) (swapped : Canonical.Key) : Bool :=
  let undone := (swapsRenaming fixed.groups swaps.reverse).comp expansion
  tasksFit undone swapped && fixesFit undone fixed.counts

/-! #### Renamings alike, and swaps undone -/

/-- Renamings that name every PID and count every reference alike are one. -/
theorem renaming_eq {ρ ρ' : Renaming} (names : ∀ pid, ρ.name pid = ρ'.name pid)
    (counts : ∀ owner n, ρ.count owner n = ρ'.count owner n) : ρ = ρ' := by
  have numbers : ∀ owner n, ρ.number owner n = ρ'.number owner n := by
    intro owner n
    have := names (owner ++ [n])
    rw [Renaming.name_append, Renaming.name_append, names owner] at this
    simpa using this
  obtain ⟨number, _, _, count, _, _⟩ := ρ
  obtain ⟨number', _, _, count', _, _⟩ := ρ'
  have same : number = number' := funext fun owner => funext fun n => numbers owner n
  have sameCount : count = count' := funext fun owner => funext fun n => counts owner n
  subst same sameCount
  rfl

theorem comp_count (first second : Renaming) (owner : PID) (n : Nat) :
    (first.comp second).count owner n = second.count (first.name owner) (first.count owner n) := rfl

private theorem namesFrom_kept {ρ : Renaming} (kept : ∀ parent n, parent ≠ [] → ρ.number parent n = n) :
    ∀ (parent : PID) (names : List Nat), parent ≠ [] → ρ.namesFrom parent names = names
  | _, [], _ => rfl
  | parent, n :: rest, nonempty => by
    rw [Renaming.namesFrom_cons, kept parent n nonempty, namesFrom_kept kept (parent ++ [n]) rest (by simp)]

theorem keepAll_name (pid : PID) : keepAll.name pid = pid := by
  have := namesFrom_kept (ρ := keepAll) (fun _ _ _ => rfl)
  cases pid with
  | nil => rfl
  | cons n rest =>
    simp only [Renaming.name, Renaming.namesFrom_cons, List.nil_append]
    rw [this [n] rest (by simp)]
    rfl

theorem rootSwap_name (a b : Nat) (nonzero : a ≠ 0 ∧ b ≠ 0) :
    ∀ pid, (rootSwap a b nonzero).name pid =
      match pid with
      | [] => []
      | n :: rest => (if n = a then b else if n = b then a else n) :: rest
  | [] => rfl
  | n :: rest => by
    simp only [Renaming.name, Renaming.namesFrom_cons]
    rw [List.nil_append, namesFrom_kept (fun parent n nonempty => by simp [rootSwap, nonempty]) [n] rest (by simp)]
    simp [rootSwap]

/-- Swapping twice keeps every name. -/
theorem rootSwap_twice (a b : Nat) (nonzero : a ≠ 0 ∧ b ≠ 0) (pid : PID) :
    (rootSwap a b nonzero).name ((rootSwap a b nonzero).name pid) = pid := by
  rw [rootSwap_name, rootSwap_name]
  cases pid with
  | nil => rfl
  | cons n rest =>
    simp only [List.cons.injEq, and_true]
    split <;> split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem swapIn_twice (groups : List (List Nat)) (a b : Nat) (pid : PID) :
    (swapIn groups a b).name ((swapIn groups a b).name pid) = pid := by
  unfold swapIn
  split
  · exact rootSwap_twice a b _ pid
  · rw [keepAll_name, keepAll_name]

theorem swapIn_count (groups : List (List Nat)) (a b : Nat) (owner : PID) (n : Nat) :
    (swapIn groups a b).count owner n = n := by
  unfold swapIn
  split <;> rfl

theorem swapsRenaming_count (groups : List (List Nat)) :
    ∀ (swaps : List (Nat × Nat)) (owner : PID) (n : Nat), (swapsRenaming groups swaps).count owner n = n
  | [], _, _ => rfl
  | (a, b) :: rest, owner, n => by
    simp only [swapsRenaming, comp_count, swapIn_count, swapsRenaming_count groups rest]

theorem swapsRenaming_name (groups : List (List Nat)) :
    ∀ (swaps : List (Nat × Nat)) (pid : PID),
      (swapsRenaming groups swaps).name pid = swaps.foldl (fun pid (a, b) => (swapIn groups a b).name pid) pid
  | [], pid => keepAll_name pid
  | (a, b) :: rest, pid => by
    simp only [swapsRenaming, Renaming.comp_name, List.foldl_cons]
    exact swapsRenaming_name groups rest _

/-- The swaps in the other order undo them. -/
theorem swapsRenaming_reverse (groups : List (List Nat)) (swaps : List (Nat × Nat)) (pid : PID) :
    (swapsRenaming groups swaps.reverse).name ((swapsRenaming groups swaps).name pid) = pid := by
  rw [swapsRenaming_name, swapsRenaming_name, List.foldl_reverse]
  induction swaps generalizing pid with
  | nil => rfl
  | cons swap rest ih =>
    obtain ⟨a, b⟩ := swap
    simp only [List.foldl_cons, List.foldr_cons]
    rw [ih, swapIn_twice]

/-- Renaming by swaps, then by them in the other order, then by another, is
renaming by the other. -/
theorem swapsRenaming_undone (groups : List (List Nat)) (swaps : List (Nat × Nat)) (ρ : Renaming) :
    (swapsRenaming groups swaps).comp ((swapsRenaming groups swaps.reverse).comp ρ) = ρ := by
  refine renaming_eq (fun pid => ?_) fun owner n => ?_
  · rw [Renaming.comp_name, Renaming.comp_name, swapsRenaming_reverse]
  · rw [comp_count, comp_count, swapsRenaming_count, swapsRenaming_count, swapsRenaming_reverse]

theorem swapIn_inner (groups : List (List Nat)) (a b : Nat) (parent : PID) (n : Nat) (nonempty : parent ≠ []) :
    (swapIn groups a b).number parent n = n := by
  unfold swapIn
  split
  · simp [rootSwap, nonempty]
  · rfl

/-- Swaps rename only the root's children. -/
theorem swapsRenaming_inner (groups : List (List Nat)) :
    ∀ (swaps : List (Nat × Nat)) (parent : PID) (n : Nat), parent ≠ [] →
      (swapsRenaming groups swaps).number parent n = n
  | [], _, _, _ => rfl
  | (a, b) :: rest, parent, n, nonempty => by
    show (swapsRenaming groups rest).number ((swapIn groups a b).name parent) ((swapIn groups a b).number parent n) = n
    rw [swapIn_inner groups a b parent n nonempty]
    refine swapsRenaming_inner groups rest _ n ?_
    intro empty
    have := congrArg List.length empty
    simp only [Renaming.length_name, List.length_nil, List.length_eq_zero_iff] at this
    exact nonempty this

theorem swapIn_swaps (groups : List (List Nat)) (a b : Nat) : RootSwaps groups (swapIn groups a b) := by
  unfold swapIn
  split
  · rename_i same
    simp only [sameGroups, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, List.contains_iff_mem,
      List.all_eq_true, beq_iff_eq] at same
    obtain ⟨⟨⟨-, -⟩, ⟨groupA, insideA, memA⟩⟩, alike'⟩ := same
    have alike : ∀ group ∈ groups, a ∈ group ↔ b ∈ group := fun group inside => by
      rw [← List.contains_iff_mem, ← List.contains_iff_mem, alike' group inside]
    have memB : b ∈ groupA := (alike groupA insideA).mp memA
    refine ⟨fun group inside n => ?_, fun n outside => ?_⟩
    · show (if [] = ([] : PID) then (if n = a then b else if n = b then a else n) else n) ∈ group ↔ n ∈ group
      have same := alike group inside
      simp only [↓reduceIte]
      split
      · subst_vars; exact same.symm
      · split
        · subst_vars; exact same
        · exact Iff.rfl
    · show (if [] = ([] : PID) then (if n = a then b else if n = b then a else n) else n) = n
      have notA : n ≠ a := fun equal => outside groupA insideA (equal ▸ memA)
      have notB : n ≠ b := fun equal => outside groupA insideA (equal ▸ memB)
      simp [notA, notB]
  · exact RootSwaps.of_fixed fun _ => rfl

theorem swapsRenaming_swaps (groups : List (List Nat)) :
    ∀ swaps : List (Nat × Nat), RootSwaps groups (swapsRenaming groups swaps)
  | [] => RootSwaps.of_fixed fun _ => rfl
  | (a, b) :: rest => RootSwaps.comp (swapIn_swaps groups a b) (swapsRenaming_swaps groups rest)

/-- The renaming of a PID by one that renames only the root's children. -/
theorem name_kept {κ : Renaming} (inner : ∀ parent n, parent ≠ [] → κ.number parent n = n) (parent : PID)
    (child : Nat) (rest : List Nat) : κ.name (parent ++ child :: rest) = κ.name parent ++ κ.number parent child :: rest := by
  have split : parent ++ child :: rest = (parent ++ [child]) ++ rest := by simp
  have namesFrom_append' : ∀ (from_ : PID) (names : List Nat),
      κ.namesFrom from_ (names ++ rest) = κ.namesFrom from_ names ++ κ.namesFrom (from_ ++ names) rest := by
    intro from_ names
    induction names generalizing from_ with
    | nil => simp
    | cons n names ih => simp only [List.cons_append, Renaming.namesFrom_cons, ih, List.append_assoc]; rfl
  rw [split]
  show κ.namesFrom [] ((parent ++ [child]) ++ rest) = _
  rw [namesFrom_append', namesFrom_kept inner _ rest (by simp)]
  have := Renaming.name_append κ parent child
  simp only [Renaming.name] at this
  rw [this]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rfl

/-- A renaming that fits a state, after one that undoes a permutation of the
root's children the root spawned, fits the permuted state. -/
theorem Fits.swapped {groups : List (List Nat)} {κ σ τ : Renaming} {state : State}
    (counts : ∀ owner n, κ.count owner n = n) (inner : ∀ parent n, parent ≠ [] → κ.number parent n = n)
    (swaps : RootSwaps groups κ) (countsσ : ∀ owner n, σ.count owner n = n)
    (innerσ : ∀ parent n, parent ≠ [] → σ.number parent n = n) (swapsσ : RootSwaps groups σ) (undo : ∀ processId, κ.name (σ.name processId) = processId)
    (spawned : ∀ process, ([], process) ∈ state.processes → ∀ group ∈ groups, ∀ n ∈ group, n ≤ process.children)
    (fits : τ.Fits state) : (κ.comp τ).Fits (σ.state state) := by
  intro processId' process' mem live
  obtain ⟨⟨processId, process⟩, memS, same⟩ := List.mem_map.mp (Renaming.mem_sortRecords.mp mem)
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  simp only [Renaming.process] at live ⊢
  have live' : process.exiting = none := by
    revert live; cases process.exiting <;> simp
  obtain ⟨countsτ, numbersτ, unbornτ⟩ := fits processId process memS live'
  have keeps : ∀ m, Renaming.nextFree process.children ≤ m → κ.number (σ.name processId) m = m := by
    intro m le
    by_cases root : processId = []
    · subst root
      by_cases zero : m = 0
      · subst zero; exact κ.zero _
      refine swaps.2 m fun group inside member => ?_
      have := spawned process memS group inside m member
      unfold Renaming.nextFree at le
      split at le <;> omega
    · refine inner _ m ?_
      intro empty
      have := congrArg List.length empty
      simp only [Renaming.length_name, List.length_nil, List.length_eq_zero_iff] at this
      exact root this
  have children : Renaming.renameChildren σ processId process.children = process.children := by
    unfold Renaming.renameChildren
    split
    · rename_i zero; exact zero.symm
    · have next : σ.number processId (process.children + 1) = process.children + 1 := by
        by_cases root : processId = []
        · subst root
          refine swapsσ.2 _ fun group inside member => ?_
          have := spawned process memS group inside _ member
          omega
        · exact innerσ _ _ root
      omega
  rw [countsσ, children]
  refine ⟨fun n le => ?_, fun n le => ?_, fun child later rest n => ?_⟩
  · show τ.count (κ.name (σ.name processId)) (κ.count (σ.name processId) (n + 1)) =
      τ.count (κ.name (σ.name processId)) (κ.count (σ.name processId) n) + 1
    rw [undo, counts, counts]
    exact countsτ n le
  · show τ.number (κ.name (σ.name processId)) (κ.number (σ.name processId) (n + 1)) =
      τ.number (κ.name (σ.name processId)) (κ.number (σ.name processId) n) + 1
    rw [undo, keeps (n + 1) (by omega), keeps n le]
    exact numbersτ n le
  · have nonempty : σ.name processId ++ child :: rest ≠ [] := by simp
    show τ.number (κ.name (σ.name processId ++ child :: rest)) (κ.number (σ.name processId ++ child :: rest) n) = n ∧
      τ.count (κ.name (σ.name processId ++ child :: rest)) (κ.count (σ.name processId ++ child :: rest) n) = n
    rw [inner _ n nonempty, counts, name_kept inner, undo,
      keeps child (by unfold Renaming.nextFree; split <;> omega)]
    exact unbornτ child later rest n

/-- The key of a configuration and its history, with its tasks in the
configuration's order. -/
def keyOfAny (fixed : Fixed) (config : Config Term) (hist : Hist) : Option Canonical.Key :=
  match config with
  | .running state tasks finished exhausted =>
    let memo := Canonical.Key.ofMemo (MemoKey.of state tasks hist finished exhausted)
    match Canonical.canonicalPoints memo fixed.counts with
    | some (canonicalKey, counts, numbers) =>
      if keyGuards counts numbers fixed.counts canonicalKey then
        match symmetric fixed.groups canonicalKey with
        | none => some canonicalKey
        | some (swaps, swapped) =>
          if swapGuards fixed swaps (Canonical.expansion counts numbers) swapped then some swapped else none
      else none
    | none => none
  | .start .. => none

/-- The key of a configuration, as `keyOfAny` gives it, with the renaming of
its names into the configuration's: the expansion of its canonical key, after
the swaps that made it one with the keys it was renamed to undone. -/
def namedKey (fixed : Fixed) (config : Config Term) (hist : Hist) : Option (Canonical.Key × Renaming) :=
  match config with
  | .running state tasks finished exhausted =>
    let memo := Canonical.Key.ofMemo (MemoKey.of state tasks hist finished exhausted)
    match Canonical.canonicalPoints memo fixed.counts with
    | some (canonicalKey, counts, numbers) =>
      if keyGuards counts numbers fixed.counts canonicalKey then
        let expansion := Canonical.expansion counts numbers
        match symmetric fixed.groups canonicalKey with
        | none => some (canonicalKey, expansion)
        | some (swaps, swapped) =>
          if swapGuards fixed swaps expansion swapped then
            some (swapped, (swapsRenaming fixed.groups swaps.reverse).comp expansion)
          else none
      else none
    | none => none
  | .start .. => none

/-- The canonical key of a configuration reached with histories `hist`, if the
expansion renames it back and fits it (`keyGuards`): the keys the search trusts
are those it checks. Keys of configurations that differ by a permutation of the
groups are made one (`symmetric`), as are those of configurations alike but
for the order of their tasks (`sortTasks`). -/
def keyOf (fixed : Fixed) (config : Config Term) (hist : Hist) : Option Canonical.Key :=
  (keyOfAny fixed config hist).map sortTasks

/-- The first running configuration of a program, and its tasks, the roots
every history starts from, whose loops take `turnsLeft` turns, as many as keys
leave them. -/
@[expose] public def started (computation : Result Term) (elapsed : PID → Nat → Nat) : Option (Config Term) :=
  let rec go (config : Config Term) : Nat → Option (Config Term)
    | 0 => none
    | fuel + 1 => match config with
      | .running .. => some config
      | .start .. => match config.successors with
        | [(_, next)] => go next fuel
        | _ => none
  go (.start {} computation elapsed (some Canonical.turnsLeft)) 1000

/-- Whether the start phase `started` follows reads only environments of the
root, at counters two below `bound` or more: renamings that fix the root's
counts up to `bound` fit each of them. -/
def startsAt (bound : Nat) : Config Term → Nat → Bool
  | _, 0 => false
  | .running .., _ + 1 => true
  | config@(.start env _ _ _), fuel + 1 =>
    env.currentPid == [] && env.refCounter + 2 ≤ bound && match config.successors with
      | [(_, next)] => startsAt bound next fuel
      | _ => false

/-- The counts each process allocated before the run started, up to its
counter and the two it allocates next from an environment it read then: its
first task may hold references to them without any key showing them, so
canonical keys leave them as they are. -/
def fixedOf (state : State) : List (PID × Nat) :=
  state.processes.map fun (processId, process) => (processId, process.refCounter + 2)

/-- Whether a process's latest input is a turn of its loop, or its loop running
out of them. A process waiting forever after its loop ran out of turns has such
an input once erased, so a configuration a key stands for may run a step of it
that the configuration reached, below it, cannot. -/
def atTurn (hist : Hist) : Option PID → Bool
  | some processId => match hist.lookup processId with
    | some (_, .turn .. :: _, _) | some (_, .idle .. :: _, _) => true
    | _ => false
  | none => false

/-- Whether a key is a process's own step or its handling of a signal, the
steps the search may take alone. -/
def _root_.Lynx.Concurrent.Kernel.Key.takenAlone : Key → Bool
  | .own _ | .handle _ => true
  | _ => false

/-- Whether a process's computation asks to choose from no values. -/
def _root_.Lynx.Concurrent.Kernel.Task.choosesNone {α : Type} (task : Task α) : Bool :=
  match task.computation with
  | .request (.choose []) _ => true
  | _ => false

/-- Whether a process of a configuration asks to choose from no values, which a
process waiting forever may already do in a configuration a key stands for. -/
def choosesNoneAt : Config Term → Option PID → Bool
  | .running _ tasks _ _, some processId => tasks.any fun entry => entry.1 == processId && entry.2.choosesNone
  | _, _ => false

/-- The first step of chunks of steps that holds, computing the chunks only
up to the one that has it. -/
def findInChunks (holds : Key × Event × Config Term × Bool → Bool) :
    List (Unit → List (Key × Event × Config Term × Bool)) → Option (Key × Event × Config Term × Bool)
  | [] => none
  | chunk :: rest =>
    match (chunk ()).find? holds with
    | some step => some step
    | none => findInChunks holds rest

/-- The forced step a configuration may take alone: the first
forced step a process takes of its own or handling a signal, whose latest input
is not a turn (`atTurn`), and whose process does not ask to choose from no
values. It computes the configuration's steps only up to the process that
takes it (`Config.taggedChunks`), and is the first of all of them that does
(`forcedPick_eq`). -/
def forcedPick (config : Config Term) (hist : Hist) : Option (Key × Event × Config Term × Bool) :=
  findInChunks (pickable config hist) config.taggedChunks
where
  pickable (config : Config Term) (hist : Hist) (step : Key × Event × Config Term × Bool) : Bool :=
    step.2.2.2 && step.1.takenAlone && !atTurn hist step.1.owner && !choosesNoneAt config step.1.owner

theorem findInChunks_eq (holds : Key × Event × Config Term × Bool → Bool) :
    ∀ chunks : List (Unit → List (Key × Event × Config Term × Bool)),
      findInChunks holds chunks = (chunks.flatMap (· ())).find? holds
  | [] => rfl
  | chunk :: rest => by
    simp only [findInChunks, List.flatMap_cons, List.find?_append]
    cases (chunk ()).find? holds with
    | some step => rfl
    | none => exact findInChunks_eq holds rest

theorem forcedPick_eq (config : Config Term) (hist : Hist) :
    forcedPick config hist = config.taggedSteps.find? (forcedPick.pickable config hist) := by
  rw [forcedPick, findInChunks_eq, Config.taggedChunks_flatten]

/-- A step of a configuration, with the history after it. -/
def stepped (config : Config Term) (hist : Hist) (step : Key × Event × Config Term × Bool)
    (fresh : PID → List Input → PID → Bool) : Config Term × Hist :=
  match config with
  | .running state tasks _ _ => (step.2.2.1, hist.step state tasks step.1 step.2.1 fresh)
  | .start .. => (step.2.2.1, hist)

theorem successors_eq (config : Config Term) (hist : Hist) (fresh : PID → List Input → PID → Bool) :
    successors config hist fresh = config.taggedSteps.map fun step => stepped config hist step fresh := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩
  · rfl
  · rfl

/-- What the closure search found: the keys found in the current round, and
every key found, each numbered in the order it was found. -/
abbrev Found := List Canonical.Key × Std.HashMap Canonical.Key Nat

/-- How many forced steps the search follows from a successor before keying
where it stopped. -/
def chainSteps : Nat := 64

/-- How many forced steps the search follows from a successor: none, when it
explores every step of every key. -/
def Fixed.chainFuel (fixed : Fixed) : Nat := if fixed.reduce then chainSteps else 0

theorem Fixed.chainFuel_le (fixed : Fixed) : fixed.chainFuel ≤ chainSteps := by
  unfold Fixed.chainFuel; split <;> decide

/-- Follows a successor's forced steps (`forcedPick`), up to `fuel` of them,
without keying the configurations it passes, and gives the key where it
stopped. It fails unless every configuration it passes runs and does not
exhaust, and where it stopped has a key. It stops where timers are not sorted,
which steps keep sorted, as following a step renamed needs them sorted. -/
def chain (fixed : Fixed) : Nat → Config Term × Hist → Option Canonical.Key
  | fuel, pair =>
    match pair.1 with
    | .running state _ _ false =>
      match fuel with
      | 0 => keyOf fixed pair.1 pair.2
      | fuel + 1 =>
        match if refsSorted state.key then forcedPick pair.1 pair.2 else none with
        | some step => chain fixed fuel (stepped pair.1 pair.2 step fixed.fresh)
        | none => keyOf fixed pair.1 pair.2
    | _ => none

/-- Adds the key where a successor's chain stopped to the keys found, numbered
next if it is new. Its configuration is checked when it is visited. -/
def addEnd (found : Found) (endKey : Canonical.Key) : Found :=
  if found.2.contains endKey then found else (endKey :: found.1, found.2.insert endKey found.2.size)

/-- Adds a successor of a configuration a key stands for to the keys found,
following its forced steps (`chain`) and adding where it stopped (`addEnd`). -/
def addChild (fixed : Fixed) (found : Option Found) (child : Config Term × Hist) : Option Found :=
  found.bind fun found => (chain fixed fixed.chainFuel child).map (addEnd found)

/-- Whether the configuration a key stands for takes no forced step alone. -/
def unforced (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (key : Canonical.Key) : Bool :=
  match configOf elapsed roots key with
  | some (config, hist) => (forcedPick config hist).isNone
  | none => false

/-- Checks a key found and adds the successors it explores: the configuration
it stands for rebuilds, does not exhaust, is accepted, meets `stuck` if it has
no successors, and its successors are added (`addChild`), or only that of its
forced step (`forcedPick`), when its chain stops at a key that is new, found
after the key's, or whose configuration takes no forced step alone (`unforced`),
so that following forced steps alone never comes back to a key. Without
`Fixed.reduce`, it adds every successor. The search fails when a check
fails. -/
def visit (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (fixed : Fixed)
    (accept stuck : Config Term → Bool) (found : Option Found) (key : Canonical.Key) : Option Found :=
  found.bind fun (next, seen) =>
    match configOf elapsed roots key with
    | none => none
    | some (config, hist) =>
      -- The configuration's steps, computed once.
      let tagged := config.taggedSteps
      if key.exhausted || !accept config || (tagged.isEmpty && !stuck config) then none else
      let all := fun (_ : Unit) =>
        (tagged.map fun step => stepped config hist step fixed.fresh).foldl (addChild fixed) (some (next, seen))
      match if fixed.reduce then tagged.find? (forcedPick.pickable config hist) else none with
      | some step =>
        match chain fixed chainSteps (stepped config hist step fixed.fresh) with
        | some endKey =>
          if (seen.get? endKey).all ((seen.get? key).getD 0 < ·) || unforced elapsed roots endKey then
            some (addEnd (next, seen) endKey)
          else all ()
        | none => none
      | none => all ()

/-- The keys of a program's closure, found breadth first and each checked as
it is explored (`visit`), giving up once it found more than `budget` keys, or
after as many rounds as its fuel, or when a check fails. -/
def explore (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (fixed : Fixed)
    (accept stuck : Config Term → Bool) (budget : Nat) :
    Nat → List Canonical.Key → Std.HashMap Canonical.Key Nat → Option (Std.HashMap Canonical.Key Nat)
  | _, [], seen => some seen
  | 0, _, _ => none
  | fuel + 1, frontier, seen =>
    if budget < seen.size then none else
    match frontier.foldl (visit elapsed roots fixed accept stuck) (some ([], seen)) with
    | some (next, seen) => explore elapsed roots fixed accept stuck budget fuel next seen
    | none => none

/-- The counts the run's first processes hold before it starts, with the root's
kept up to `bound` too. -/
def keepRoot (counts : List (PID × Nat)) (bound : Nat) : List (PID × Nat) :=
  if bound = 0 then counts else
  match counts.lookup [] with
  | some upTo => counts.map fun entry => if entry.1 = [] then ([], max upTo bound) else entry
  | none => ([], bound) :: counts

/-- The first task of each ghost's child: the root's task replayed over the
ghost's inputs, then starting the child. -/
def ghostRoots (elapsed : PID → Nat → Nat) (tasks : List (PID × Task Term)) (ghosts : List (PID × List Input)) :
    List (PID × Task Term) :=
  match tasks.lookup [] with
  | some root => ghosts.map fun ghost => (ghost.1, replayAll elapsed root (.child :: ghost.2))
  | none => []

/-! #### Ghosts

A child of a group the root spawns starts fresh, from a ghost: the root's
history at that point, which a dry run finds (`ghostsFor`). Its first task is the
root's replayed over that history, then starting the child (`ghostRoots`), so
its history starts empty, and the root records spawning it as spawning `[0]`.
Renamings that permute a group then keep the histories of the root and of the
group's children. -/

/-- Whether a pid is a child of the root in one of the groups. -/
@[expose] public def inGroups (groups : List (List Nat)) : PID → Bool
  | [n] => groups.any (·.contains n)
  | _ => false

/-- The ghosts a run of the root and of the processes outside the groups finds,
taking each time the first step one of them takes: the root's history each time
it spawns a child of the groups, which starts fresh. -/
@[expose] public def ghostsOf (groups : List (List Nat)) :
    Nat → List (PID × List Input) → Config Term → Hist → List (PID × List Input)
  | 0, ghosts, _, _ => ghosts
  | fuel + 1, ghosts, config, hist =>
    match config with
    | .running state tasks _ _ =>
      match config.taggedSteps.find? (fun step => !(step.1.owner.any (inGroups groups))) with
      | none => ghosts
      | some (key, event, next, _) =>
        let ghosts := match key, tasks.lookup [], hist.lookup [] with
          | .own [], some task, some (_, inputs, _) => match task.ownInput state [] with
            | .spawn child => if inGroups groups child then ghosts ++ [(child, inputs)] else ghosts
            | _ => ghosts
          | _, _, _ => ghosts
        ghostsOf groups fuel ghosts next (hist.step state tasks key event fun origin _ child =>
          origin.isEmpty && inGroups groups child)
    | .start .. => ghosts

/-- The ghosts of a program whose root's children in `groups` the closure search
may permute. -/
@[expose] public def ghostsFor (computation : Result Term) (elapsed : PID → Nat → Nat) (groups : List (List Nat)) :
    List (PID × List Input) :=
  if groups.isEmpty then [] else
  match started computation elapsed with
  | some config@(.running _ tasks _ _) => ghostsOf groups 1000 [] config (Hist.initial tasks)
  | _ => []

/-- The root's first task, once the run's start phase ended, when the root is
the only process. -/
@[expose] public def ghostRoot (computation : Result Term) (elapsed : PID → Nat → Nat) : Option (Task Term) :=
  match started computation elapsed with
  | some (.running _ [([], root)] _ _) => some root
  | _ => none

/-- Whether a ghost's child is in a group. -/
@[expose] public def inGroup (group : List Nat) (ghost : PID × List Input) : Bool :=
  match ghost.1 with
  | [m] => group.contains m
  | _ => false

/-- The first ghost whose child is in the first group a ghost's child is in. -/
@[expose] public def representative (groups : List (List Nat)) (ghosts : List (PID × List Input))
    (ghost : PID × List Input) : PID × List Input :=
  match ghost.1 with
  | [n] => match groups.find? (·.contains n) with
    | some group => (ghosts.find? (inGroup group)).getD ghost
    | none => ghost
  | _ => ghost

/-- What the closure search assumes of a program's ghosts, as kernel evaluation
proves it (`lynx_injected_ghosts_alike`): at each ghost, the root goes on alike whatever
pid it spawned, and the child it spawns starts as the one of its group's first
ghost does. -/
@[expose] public def GhostsAlike (computation : Result Term) (time : Nat → Nat) (groups : List (List Nat)) : Prop :=
  let elapsed : PID → Nat → Nat := fun _ count => time count
  let ghosts := ghostsFor computation elapsed groups
  (ghostRoot computation elapsed).map (fun root => ghosts.map fun ghost =>
      ((fun pid : PID => (replayAll elapsed root ghost.2).replay elapsed (.spawn pid)),
        replayAll elapsed root (.child :: ghost.2))) =
    (ghostRoot computation elapsed).map fun root => ghosts.map fun ghost =>
      ((fun _ : PID => (replayAll elapsed root ghost.2).replay elapsed (.spawn [0])),
        replayAll elapsed root (.child :: (representative groups ghosts ghost).2))

/-- Names every renaming the closure search uses keeps: the root, its children
outside the groups, and its references and counts up to `bound`. -/
def keptNames (groups : List (List Nat)) (bound : Nat) : Canonical.Names Option where
  pid
    | [] => some []
    | [n] => if groups.all fun group => !group.contains n then some [n] else none
    | _ => none
  ref
    | [count] => if count ≤ bound then some [count] else none
    | _ => none
  count owner n := if owner.isEmpty && decide (n ≤ bound) then some n else none
  number _ _ := none

/-- The largest count of the root an input names, as reference or counter. -/
def boundNames : Canonical.Names (StateM Nat) where
  pid p := pure p
  ref r := do
    match r with
    | [count] => modify (max count)
    | _ => pure ()
    pure r
  count owner n := do
    if owner.isEmpty then modify (max n)
    pure n
  number _ n := pure n

/-- The root's counts the inputs of ghosts name, which renamings keep. -/
def ghostBound (ghosts : List (PID × List Input)) : Nat :=
  ((ghosts.mapM fun (ghost : PID × List Input) => ghost.2.mapM (Canonical.input boundNames)).run 0).2

/-- Inputs keys keep as they are: no turns of a loop to erase. -/
def _root_.Lynx.Concurrent.Kernel.Input.turnless : Input → Bool
  | .start .. | .turn .. | .idle .. => false
  | _ => true

/-- Whether a task is about to spawn a process. -/
def _root_.Lynx.Concurrent.Kernel.Task.spawning {α : Type} : Task α → Bool
  | ⟨.schedule .., _, none, _⟩ => true
  | _ => false

/-- Whether the search can start children fresh from the ghosts: the root is
the only process, the ghosts' children are distinct children of the root, every
child of their groups has one, and their inputs are as keys hold them,
spawn no child, wait for no choice from no values, name nothing renamings may
change, and lead the root to spawn. -/
def ghostsChecked (groups : List (List Nat)) (bound : Nat) (elapsed : PID → Nat → Nat)
    (tasks : List (PID × Task Term)) (ghosts : List (PID × List Input)) : Bool :=
  ghosts.isEmpty || match tasks with
  | [([], root)] => decide (ghosts.map (·.1)).Nodup && ghosts.all fun ghost =>
      (match ghost.1 with
        | [n] => groups.all fun group => !group.contains n || group.all fun m => ghosts.any (·.1 == [m])
        | _ => false) &&
      ghost.2.all (fun input => input.turnless && input != .child && input != .wait (.choose []) &&
        (Canonical.input (keptNames groups bound) input).isSome) &&
      (replayAll elapsed root ghost.2).spawning
  | _ => false

/-- What the closure search of a program starts from, given to `explore`: the
time elapsed when timers are canceled, `time count` milliseconds by how many a
process canceled before, whichever process it is, as renaming changes which
pid the time is asked for, the roots every history starts from, what the
search keeps of a run, and the first key. The children of the groups the root
spawns start fresh from ghosts (`ghostsFor`), whose inputs the renamings keep
(`ghostsChecked`). It is `fail` unless renamings keep the root's pid, which the
run starts at, and the ghosts are checked, as `guard` combines these checks
with what `explore` gives. -/
def withStart {β : Type} (computation : Result Term) (time : Nat → Nat) (groups : List (List Nat)) (reduce : Bool)
    (fail : β) (guard : Bool → β → β)
    (explored : (PID → Nat → Nat) → List (PID × Task Term) → Fixed → Canonical.Key → β) : β :=
  let elapsed : PID → Nat → Nat := fun _ count => time count
  match started computation elapsed with
  | some (.running state tasks finished exhausted) =>
    let ghosts := ghostsFor computation elapsed groups
    let fixed : Fixed := ⟨keepRoot (fixedOf state) (ghostBound ghosts), groups, ghosts, reduce⟩
    -- Renamings keep the root's pid, so the run must start at it.
    guard (fixed.counts.all (·.1 == []) &&
      startsAt ((fixed.counts.lookup []).getD 0) (.start {} computation elapsed (some Canonical.turnsLeft)) 1000 &&
      ghostsChecked groups ((fixed.counts.lookup []).getD 0) elapsed tasks ghosts) <|
    match keyOf fixed (.running state tasks finished exhausted) (Hist.initial tasks) with
    | some start => explored elapsed (tasks ++ ghostRoots elapsed tasks ghosts) fixed start
    | none => fail
  | _ => fail

/-- Whether the closure search of a program, finding at most `budget` keys,
finds a closed set of keys whose configurations `accept` holds of, from where
`withStart` starts it. Configurations without successors also meet `stuck`.
Keys of configurations that differ by a permutation of each group of `groups`
of the root's children among itself are made one (`symmetric`). Without
`reduce`, it explores every step of every key (`Fixed.reduce`). -/
public def closed (computation : Result Term) (accept : Config Term → Bool) (budget : Nat)
    (time : Nat → Nat := fun _ => 0) (stuck : Config Term → Bool := fun _ => true)
    (groups : List (List Nat) := []) (reduce : Bool := true) : Bool :=
  withStart computation time groups reduce false (· && ·) fun elapsed roots fixed start =>
    (explore elapsed roots fixed accept stuck budget (budget + 1) [start]
      (({} : Std.HashMap Canonical.Key Nat).insert start 0)).isSome

/-- How many keys the closure search of a program finds, accepting every
configuration, for diagnostics. It finds none when it exceeds its budget, or a
configuration it reaches exhausts, does not rebuild from its key, or has no key
where a chain stops. -/
def closureSize (computation : Result Term) (budget : Nat) (elapsed : PID → Nat → Nat := fun _ _ => 0)
    (groups : List (List Nat) := []) (reduce : Bool := true) : Option Nat :=
  match started computation elapsed with
  | some (.running state tasks finished exhausted) =>
    let ghosts := ghostsFor computation elapsed groups
    let fixed : Fixed := ⟨keepRoot (fixedOf state) (ghostBound ghosts), groups, ghosts, reduce⟩
    match keyOf fixed (.running state tasks finished exhausted) (Hist.initial tasks) with
    | some start =>
      (explore elapsed (tasks ++ ghostRoots elapsed tasks ghosts) fixed (fun _ => true) (fun _ => true) budget
        (budget + 1) [start]
        (({} : Std.HashMap Canonical.Key Nat).insert start 0)).map (·.size)
    | none => none
  | _ => none

/-! ### What the soundness argument relates

The relations between the configurations a run reaches and the configurations
keys stand for, and the definitions they need, declared ahead of their proofs:
Lean waits for every earlier proof before it adds a structure or an inductive. -/

/-- An input renamed, as keys rename them. -/
def renameInput (ρ : Renaming) (input : Input) : Input := Id.run (Canonical.input (Canonical.ofRenaming ρ) input)

/-- What replaying an input needs of a renaming: the environment it reads is
the process's, and the renaming fits it. -/
def InputFits (ρ : Renaming) (owner : PID) : Input → Prop
  | .env view | .receive view _ _ => view.currentPid = owner ∧ ρ.EnvFits owner view
  | _ => True

/-- What replaying a history needs of a renaming, newest input first: each
input fits it, for the process that took it in, which spawning (`Input.child`)
makes the child of the one before, up to the process the history started
from. -/
def InputsFit (ρ : Renaming) (origin : PID) : PID → List Input → Prop
  | owner, [] => owner = origin
  | owner, .child :: rest => InputsFit ρ origin owner.dropLast rest
  | owner, input :: rest => InputFits ρ owner input ∧ InputsFit ρ origin owner rest

/-- A history renamed as keys rename it, input by input. -/
def renameStep (ρ : Renaming) (input : Input) : Option Input :=
  if input = .wait (.choose []) then none else some (renameInput ρ input)

/-- A history renamed as keys rename it. -/
def renameHistory (ρ : Renaming) (history : PID × List Input × UInt64) : PID × List Input :=
  (ρ.name history.1, history.2.1.filterMap (renameStep ρ))

/-- A history erased as keys hold it. -/
def eraseHistory (history : PID × List Input × UInt64) : PID × List Input :=
  (history.1, history.2.1.filterMap eraseStep)

/-- Histories of the processes `alive` names, renamed, are the histories of
the renamed processes, erased. -/
def HistRel (ρ : Renaming) (alive : PID → Prop) (hist hist' : Hist) : Prop :=
  ∀ processId, alive processId →
    (hist.lookup processId).map (renameHistory ρ) = (hist'.lookup (ρ.name processId)).map eraseHistory

/-- Histories of the processes `alive` names, each fitting a renaming. -/
def HistFits (ρ : Renaming) (alive : PID → Prop) (hist : Hist) : Prop :=
  ∀ processId, alive processId → ∃ origin inputs digest, hist.lookup processId = some (origin, inputs, digest) ∧
    InputsFit ρ origin processId inputs

/-- A traversal that checks names, and one that renames them, agree: every
name the check finds the renaming keeps. -/
structure NamesKept (check : Canonical.Names Option) (names : Canonical.Names Id) : Prop where
  pid : ∀ p q, check.pid p = some q → q = p ∧ Id.run (names.pid p) = p
  ref : ∀ r q, check.ref r = some q → q = r ∧ Id.run (names.ref r) = r
  count : ∀ o k q, check.count o k = some q → q = k ∧ Id.run (names.count o k) = k

/-- The ghosts of a closure search, as the run's roots and the renamings it
relates take them: a child of the root that starts fresh starts as the run's
root replays its ghost's inputs and the child's start, and the root goes on
alike whatever pid the child gets (`Templates`), every renaming that keeps the
counts and permutes the groups keeps their inputs, which are erased, and
neither start a child nor wait forever. -/
structure GhostsFit (elapsed : PID → Nat → Nat) (rootsR : List (PID × Task Term)) (fixed : Fixed) : Prop where
  templates : Templates elapsed rootsR fixed.fresh
  kept : ∀ ρ : Renaming, (∀ entry ∈ fixed.counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → RootSwaps fixed.groups ρ →
    ∀ ghost ∈ fixed.ghosts, ghost.2.map (renameInput ρ) = ghost.2
  erased : ∀ ghost ∈ fixed.ghosts, ∀ input ∈ ghost.2, input.eraseTurns = input ∧ input ≠ .child

/-- What a renaming of a key needs to rebuild it renamed. -/
structure KeyFits (elapsed : PID → Nat → Nat) (fixed : Fixed) (ρ : Renaming)
    (key : Canonical.Key) : Prop where
  state : ρ.Fits (key.state.state elapsed)
  histories : ∀ entry ∈ key.tasks, ∃ origin inputs, entry.2 = some (origin, inputs) ∧
    InputsFit ρ origin entry.1 inputs ∧ ∀ input ∈ inputs, input.eraseTurns = input ∧ input ≠ .wait (.choose [])
  fixes : ∀ entry ∈ fixed.counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n
  rootSwaps : RootSwaps fixed.groups ρ
  refs : (key.state.state elapsed).RefsSorted

/-- What every configuration a run of the program reaches satisfies, for a
closed set of keys: a key in it, renamed, is its key erased. -/
structure Covered (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (fixed : Fixed)
    (keys : Std.HashMap Canonical.Key Nat) (config : Config Term) (hist : Hist) : Prop where
  reachable : config.Reachable elapsed
  explained : Explained elapsed roots config.tasks hist
  keyed : ∃ key ∈ keys, ∃ ρ, KeyFits elapsed fixed ρ key ∧ ∃ state tasks finished,
    config = .running state tasks finished false ∧ ∃ tasks', tasks.Perm tasks' ∧
    Canonical.rename ρ key = Canonical.erase (Canonical.Key.ofMemo (MemoKey.of state tasks' hist finished false))

/-- A configuration a run reaches whose key erased is a given key, renamed. -/
structure CoveredAt (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (fixed : Fixed)
    (key : Canonical.Key) (ρ : Renaming) (config : Config Term) (hist : Hist) : Prop where
  reachable : config.Reachable elapsed
  explained : Explained elapsed roots config.tasks hist
  fits : KeyFits elapsed fixed ρ key
  keyed : ∃ state tasks finished, config = .running state tasks finished false ∧ ∃ tasks', tasks.Perm tasks' ∧
    Canonical.rename ρ key = Canonical.erase (Canonical.Key.ofMemo (MemoKey.of state tasks' hist finished false))

/-- A configuration a run reaches, its tasks in order below those of a
configuration renamed, which a key's configuration reaches by steps (`tasksD`,
`tasksX` renamed): their loops have as many turns left, or more than `slack`,
their histories relate as keys erase them, and each process waiting forever in
the run's asks above to choose from no values, or took a turn there as its
latest input. -/
structure Tracks (elapsed : PID → Nat → Nat) (rootsR : List (PID × Task Term)) (fixed : Fixed) (ρ : Renaming)
    (slack : Nat) (state : State) (tasks : List (PID × Task Term)) (finished : Option (Except Exception Term))
    (hist : Hist) (tasksX : List (PID × Task Term)) (stateD : State) (tasksD : List (PID × Task Term))
    (finishedD : Option (Except Exception Term)) (histD : Hist) : Prop where
  reachable : (Config.running state tasks finished false).Reachable elapsed
  explained : Explained elapsed rootsR tasks hist
  fixes : ∀ entry ∈ fixed.counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n
  rootSwaps : RootSwaps fixed.groups ρ
  fitsD : ρ.Fits stateD
  aliveD : ∀ entry ∈ tasksD, stateD.alive entry.1
  stateRenamed : state = ρ.state stateD
  finishes : Option.Rel (ExceptRenamed ρ (ResultRenamed.Same ρ)) finishedD finished
  renamed : TasksRenamed ρ (ResultRenamed.Same ρ) tasksD tasksX
  below : ListRel (fun entry entry' => entry.1 = entry'.1 ∧ TaskBelow (.slack slack) entry.2 entry'.2) tasks tasksX
  related : HistRel ρ (fun processId => processId ∈ tasksD.map (·.1)) histD hist
  histFits : HistFits ρ (fun processId => processId ∈ tasksD.map (·.1)) histD
  idle : ∀ processId task taskX, (processId, task) ∈ tasks → (processId, taskX) ∈ tasksX → task.WaitsForever →
    taskX.choosesNone = true ∨ ∃ processD, ρ.name processD = processId ∧ atTurn histD (some processD) = true

/-- A configuration a run reaches, from which processes' own forced steps and
forced handling of signals lead to a covered one. -/
inductive Pending (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (fixed : Fixed)
    (keys : Std.HashMap Canonical.Key Nat) : Config Term → Prop
  | covered {config : Config Term} {hist : Hist} : Covered elapsed roots fixed keys config hist →
      Pending elapsed roots fixed keys config
  | forced {config next : Config Term} {key : Key} {event : Event} : key.takenAlone = true →
      (key, event, next, true) ∈ config.taggedSteps → Pending elapsed roots fixed keys next →
      Pending elapsed roots fixed keys config

/-- A configuration a run reaches, from which processes' own forced steps and
forced handling of signals lead to one covered at a given key of the set. -/
inductive PendingAt (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (fixed : Fixed)
    (keys : Std.HashMap Canonical.Key Nat) (endKey : Canonical.Key) : Config Term → Prop
  | covered {config : Config Term} {hist : Hist} {ρ : Renaming} : endKey ∈ keys →
      CoveredAt elapsed roots fixed endKey ρ config hist → PendingAt elapsed roots fixed keys endKey config
  | forced {config next : Config Term} {key : Key} {event : Event} : key.takenAlone = true →
      (key, event, next, true) ∈ config.taggedSteps → PendingAt elapsed roots fixed keys endKey next →
      PendingAt elapsed roots fixed keys endKey config

/-! ### What a closed set gives

The soundness argument relates every configuration a run reaches to one a key
of the closed set covers, through processes' own forced steps and forced
handling of signals (`Pending`).
These lemmas read the checker's answer, and carry such a relation along runs. -/

/-- A successor's forced steps (`forcedPick`), `n` of them, from the successor
to where they stop, which has the key given: every configuration they pass runs,
does not exhaust, and has its timers sorted. -/
inductive Chain (fixed : Fixed) : Nat → Config Term × Hist → Canonical.Key → Prop
  | stop {pair : Config Term × Hist} {key : Canonical.Key} :
      (∃ state tasks finished, pair.1 = .running state tasks finished false) →
      keyOf fixed pair.1 pair.2 = some key → Chain fixed 0 pair key
  | step {n : Nat} {pair : Config Term × Hist} {endKey : Canonical.Key} {state : State}
      {tasks : List (PID × Task Term)} {finished : Option (Except Exception Term)}
      {picked : Key × Event × Config Term × Bool} :
      pair.1 = .running state tasks finished false → state.RefsSorted →
      forcedPick pair.1 pair.2 = some picked → Chain fixed n (stepped pair.1 pair.2 picked fixed.fresh) endKey →
      Chain fixed (n + 1) pair endKey

/-- A successor whose forced steps stop, after at most `chainSteps` of them, at
a configuration with a key in the set. -/
def ChildOk (fixed : Fixed) (keys : Std.HashMap Canonical.Key Nat) (child : Config Term × Hist) : Prop :=
  ∃ endKey n, n ≤ chainSteps ∧ Chain fixed n child endKey ∧ endKey ∈ keys

/-- What `visit` checks of each key: the configuration it stands for
rebuilds, does not exhaust, is accepted, meets `stuck` if it has no
successors, and either each of its successors is checked (`ChildOk`), or the
forced steps from the successor of its forced step stop at a configuration
whose key is in the set, found after its own, or standing for a
configuration that takes no forced step alone (`forcedPick`). -/
structure KeyChecked (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (fixed : Fixed)
    (accept stuck : Config Term → Bool)
    (keys : Std.HashMap Canonical.Key Nat) (key : Canonical.Key) : Prop where
  rebuilds : ∃ config hist index, keys.get? key = some index ∧ configOf elapsed roots key = some (config, hist) ∧
    key.exhausted = false ∧ accept config = true ∧ (successors config hist fixed.fresh = [] → stuck config = true) ∧
    ((∀ child ∈ successors config hist fixed.fresh, ChildOk fixed keys child) ∨
      ∃ step, forcedPick config hist = some step ∧ ∃ endKey n, n ≤ chainSteps ∧
        Chain fixed n (stepped config hist step fixed.fresh) endKey ∧ endKey ∈ keys ∧
          ((∃ index', keys.get? endKey = some index' ∧ index < index') ∨
          ∃ config' hist', configOf elapsed roots endKey = some (config', hist') ∧ forcedPick config' hist' = none))

/-! #### The search's invariants

Keys keep their numbers once found, so what the search checked of a key, and
of a successor, holds of every set of keys it goes on to find. -/

/-- A set of keys found later keeps each key found before, with its number. -/
def Keeps (seen seen' : Std.HashMap Canonical.Key Nat) : Prop :=
  ∀ key index, seen.get? key = some index → seen'.get? key = some index

/-- Each key's number is below how many keys were found. -/
def Numbered (seen : Std.HashMap Canonical.Key Nat) : Prop :=
  ∀ key index, seen.get? key = some index → index < seen.size

theorem Keeps.refl (seen : Std.HashMap Canonical.Key Nat) : Keeps seen seen := fun _ _ found => found

theorem Keeps.trans {seen seen' seen'' : Std.HashMap Canonical.Key Nat} (first : Keeps seen seen')
    (second : Keeps seen' seen'') : Keeps seen seen'' := fun key index found => second key index (first key index found)

theorem mem_of_get? {keys : Std.HashMap Canonical.Key Nat} {key : Canonical.Key} {index : Nat}
    (found : keys.get? key = some index) : key ∈ keys := by
  rw [Std.HashMap.mem_iff_isSome_getElem?, ← Std.HashMap.get?_eq_getElem?, found]
  rfl

theorem get?_of_mem {seen : Std.HashMap Canonical.Key Nat} {key : Canonical.Key} (mem : key ∈ seen) :
    ∃ index, seen.get? key = some index := by
  rw [Std.HashMap.get?_eq_getElem?]
  exact Option.isSome_iff_exists.mp (Std.HashMap.isSome_getElem?_iff_mem.mpr mem)

theorem Keeps.mem {seen seen' : Std.HashMap Canonical.Key Nat} (keeps : Keeps seen seen') {key : Canonical.Key}
    (mem : key ∈ seen) : key ∈ seen' := by
  obtain ⟨index, found⟩ := get?_of_mem mem
  exact mem_of_get? (keeps key index found)

theorem ChildOk.keeps {fixed : Fixed} {keys keys' : Std.HashMap Canonical.Key Nat} {child : Config Term × Hist}
    (keeps : Keeps keys keys') (ok : ChildOk fixed keys child) : ChildOk fixed keys' child := by
  obtain ⟨endKey, n, bound, chained, member⟩ := ok
  exact ⟨endKey, n, bound, chained, keeps.mem member⟩

theorem KeyChecked.keeps {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : Fixed}
    {accept stuck : Config Term → Bool} {keys keys' : Std.HashMap Canonical.Key Nat} {key : Canonical.Key}
    (keeps : Keeps keys keys') (checked : KeyChecked elapsed roots fixed accept stuck keys key) :
    KeyChecked elapsed roots fixed accept stuck keys' key := by
  obtain ⟨⟨config, hist, index, found, rebuilt, exhausted, accepted, stops, explored⟩⟩ := checked
  refine ⟨⟨config, hist, index, keeps key index found, rebuilt, exhausted, accepted, stops, ?_⟩⟩
  rcases explored with full | ⟨step, picked, endKey, n, bound, chained, member, later⟩
  · exact .inl fun child mem => (full child mem).keeps keeps
  · refine .inr ⟨step, picked, endKey, n, bound, chained, keeps.mem member, ?_⟩
    rcases later with ⟨index', found', less⟩ | still
    · exact .inl ⟨index', keeps endKey index' found', less⟩
    · exact .inr still

/-- How what the search found grows: every key found keeps its number, the keys
found in the round stay in it, every new key joins the round, the round's keys
stay among those found, and numbers stay below how many keys were found. -/
structure Grows (found found' : Found) : Prop where
  keeps : Keeps found.2 found'.2
  next : ∀ key ∈ found.1, key ∈ found'.1
  new : ∀ key ∈ found'.2, key ∈ found.2 ∨ key ∈ found'.1
  inside : (∀ key ∈ found.1, key ∈ found.2) → ∀ key ∈ found'.1, key ∈ found'.2
  numbered : Numbered found.2 → Numbered found'.2

theorem Grows.refl (found : Found) : Grows found found :=
  ⟨Keeps.refl _, fun _ mem => mem, fun _ mem => .inl mem, fun inside => inside, fun numbered => numbered⟩

theorem Grows.trans {found found' found'' : Found} (first : Grows found found') (second : Grows found' found'') :
    Grows found found'' where
  keeps := first.keeps.trans second.keeps
  next key mem := second.next key (first.next key mem)
  new key mem := by
    rcases second.new key mem with old | fresh
    · rcases first.new key old with older | fresher
      · exact .inl older
      · exact .inr (second.next key fresher)
    · exact .inr fresh
  inside before := second.inside (first.inside before)
  numbered before := second.numbered (first.numbered before)

theorem addChild_none (fixed : Fixed) :
    ∀ children : List (Config Term × Hist), children.foldl (addChild fixed) none = none
  | [] => rfl
  | _ :: rest => addChild_none fixed rest

/-- Following a successor's forced steps stops where `Chain` says, after at
most as many steps as its fuel. -/
theorem chain_spec {fixed : Fixed} :
    ∀ {fuel : Nat} {pair : Config Term × Hist} {endKey : Canonical.Key},
      chain fixed fuel pair = some endKey → ∃ n ≤ fuel, Chain fixed n pair endKey
  | fuel, (config₀, hist₀), endKey, chained => by
    rcases config₀ with _ | ⟨state, tasks, finished, exhausted⟩
    · simp [chain] at chained
    cases exhausted
    case true => simp [chain] at chained
    have running : ∃ state' tasks' finished',
        ((Config.running state tasks finished false, hist₀) : Config Term × Hist).1 =
          .running state' tasks' finished' false := ⟨_, _, _, rfl⟩
    unfold chain at chained
    simp only at chained
    cases fuel with
    | zero => exact ⟨0, Nat.le_refl _, .stop running chained⟩
    | succ fuel =>
      simp only at chained
      cases sorted : refsSorted state.key
      · simp only [sorted, Bool.false_eq_true, ↓reduceIte] at chained
        exact ⟨0, Nat.zero_le _, .stop running chained⟩
      · simp only [sorted, ↓reduceIte] at chained
        cases picked : forcedPick (.running state tasks finished false) hist₀ with
        | none =>
          rw [picked] at chained
          exact ⟨0, Nat.zero_le _, .stop running chained⟩
        | some step =>
          rw [picked] at chained
          obtain ⟨n, bound, rest⟩ := chain_spec chained
          exact ⟨n + 1, Nat.succ_le_succ bound, .step rfl (refsSorted_state sorted) picked rest⟩

/-- Adding where a chain stopped grows the keys found, with its key numbered as
before, or next if it is new. -/
theorem addEnd_spec {found found' : Found} {endKey : Canonical.Key}
    (added : addEnd found endKey = found') :
    Grows found found' ∧ endKey ∈ found'.2 ∧
      found'.2.get? endKey = some ((found.2.get? endKey).getD found.2.size) := by
  obtain ⟨next, seen⟩ := found
  simp only [addEnd] at added
  · by_cases known : seen.contains endKey = true
    · simp only [known, ite_true] at added
      subst added
      obtain ⟨index, found⟩ := get?_of_mem (Std.HashMap.contains_iff_mem.mp known)
      exact ⟨Grows.refl _, Std.HashMap.contains_iff_mem.mp known, by simp only; rw [found]; rfl⟩
    · simp only [Bool.not_eq_true] at known
      simp only [known, Bool.false_eq_true, ite_false] at added
      subst added
      have absent : seen.get? endKey = none := by
        rw [Std.HashMap.get?_eq_getElem?]
        exact Std.HashMap.getElem?_eq_none_of_contains_eq_false known
      have inserted : ∀ key, (seen.insert endKey seen.size).get? key =
          if endKey == key then some seen.size else seen.get? key := by
        intro key
        simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
      have size : (seen.insert endKey seen.size).size = seen.size + 1 := by
        rw [Std.HashMap.size_insert]
        split
        · rename_i mem
          rw [← Std.HashMap.contains_iff_mem, known] at mem
          cases mem
        · rfl
      refine ⟨⟨fun key index found => ?_, fun key mem => List.mem_cons_of_mem _ mem, fun key mem => ?_,
        fun inside key mem => ?_, fun numbered key index found => ?_⟩, Std.HashMap.mem_insert_self, ?_⟩
      · simp only at found ⊢
        rw [inserted]
        by_cases same : endKey = key
        · subst same; rw [absent] at found; cases found
        · simp only [same, beq_iff_eq, ite_false]; exact found
      · rcases Std.HashMap.mem_insert.mp mem with same | old
        · exact .inr (by rw [← beq_iff_eq.mp same]; exact List.mem_cons_self)
        · exact .inl old
      · rcases List.mem_cons.mp mem with rfl | old
        · exact Std.HashMap.mem_insert_self
        · exact Std.HashMap.mem_insert.mpr (.inr (inside key old))
      · simp only at found ⊢
        rw [size]
        rw [inserted] at found
        by_cases same : endKey = key
        · subst same; simp at found; omega
        · simp only [same, beq_iff_eq, ite_false] at found
          have := numbered key index found
          simp only at this
          omega
      · simp only
        rw [inserted, absent]
        simp

/-- Adding a successor grows the keys found, with the successor checked. -/
theorem addChild_spec {fixed : Fixed} {found found' : Found} {child : Config Term × Hist}
    (added : addChild fixed (some found) child = some found') :
    Grows found found' ∧ ChildOk fixed found'.2 child := by
  simp only [addChild, Option.bind_some] at added
  cases chained : chain fixed fixed.chainFuel child with
  | none => rw [chained] at added; cases added
  | some endKey =>
    rw [chained] at added
    simp only [Option.map_some, Option.some.injEq] at added
    obtain ⟨grows, member, -⟩ := addEnd_spec added
    obtain ⟨n, bound, chain'⟩ := chain_spec chained
    exact ⟨grows, endKey, n, Nat.le_trans bound fixed.chainFuel_le, chain', member⟩

/-- Adding successors grows the keys found, with every successor checked. -/
theorem addChildren_spec {fixed : Fixed} :
    ∀ {children : List (Config Term × Hist)} {found found' : Found},
      children.foldl (addChild fixed) (some found) = some found' →
      Grows found found' ∧ ∀ child ∈ children, ChildOk fixed found'.2 child
  | [], found, found', added => by
    simp only [List.foldl_nil, Option.some.injEq] at added
    subst added
    exact ⟨Grows.refl _, fun _ mem => by cases mem⟩
  | child :: rest, found, found', added => by
    simp only [List.foldl_cons] at added
    cases first : addChild fixed (some found) child with
    | none => rw [first, addChild_none] at added; cases added
    | some found₁ =>
      rw [first] at added
      obtain ⟨grows₁, ok₁⟩ := addChild_spec first
      obtain ⟨grows, oks⟩ := addChildren_spec added
      refine ⟨grows₁.trans grows, fun other mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | inside
      · exact ok₁.keeps grows.keeps
      · exact oks other inside

theorem visit_none (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (fixed : Fixed)
    (accept stuck : Config Term → Bool) :
    ∀ frontier : List Canonical.Key, frontier.foldl (visit elapsed roots fixed accept stuck) none = none
  | [] => rfl
  | _ :: rest => visit_none elapsed roots fixed accept stuck rest

/-- Visiting a key found grows the keys found, with the key checked. -/
theorem visit_spec {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : Fixed}
    {accept stuck : Config Term → Bool} {found found' : Found} {key : Canonical.Key}
    (visited : visit elapsed roots fixed accept stuck (some found) key = some found') (member : key ∈ found.2)
    (numbered : Numbered found.2) :
    Grows found found' ∧ KeyChecked elapsed roots fixed accept stuck found'.2 key := by
  obtain ⟨next, seen⟩ := found
  obtain ⟨index, indexed⟩ := get?_of_mem member
  simp only [visit, Option.bind_some] at visited
  cases rebuilt : configOf elapsed roots key with
  | none => rw [rebuilt] at visited; cases visited
  | some pair =>
  obtain ⟨config, hist⟩ := pair
  rw [rebuilt] at visited
  simp only at visited
  have picks : config.taggedSteps.find? (forcedPick.pickable config hist) = forcedPick config hist :=
    (forcedPick_eq config hist).symm
  have empty : config.taggedSteps.isEmpty = (successors config hist fixed.fresh).isEmpty := by
    rw [successors_eq, List.isEmpty_map]
  rw [picks, empty, ← successors_eq] at visited
  split at visited
  · cases visited
  rename_i good
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, not_or, not_and, Bool.not_eq_false,
    Bool.not_eq_true] at good
  obtain ⟨⟨exhausted, accepted⟩, stops⟩ := good
  have stops' : successors config hist fixed.fresh = [] → stuck config = true := fun none => stops (by simp [none])
  have full : (successors config hist fixed.fresh).foldl (addChild fixed) (some (next, seen)) = some found' →
      Grows (next, seen) found' ∧ KeyChecked elapsed roots fixed accept stuck found'.2 key := fun added => by
    obtain ⟨grows, oks⟩ := addChildren_spec added
    exact ⟨grows, ⟨config, hist, index, grows.keeps key index indexed, rebuilt, exhausted, accepted, stops',
      .inl fun child mem => oks child mem⟩⟩
  cases picked : (if fixed.reduce then forcedPick config hist else none) with
  | none => rw [picked] at visited; exact full visited
  | some step =>
    rw [picked] at visited
    simp only at visited
    replace picked : forcedPick config hist = some step := by
      split at picked
      · exact picked
      · cases picked
    cases chained : chain fixed chainSteps (stepped config hist step fixed.fresh) with
    | none => rw [chained] at visited; cases visited
    | some endKey =>
      rw [chained] at visited
      simp only at visited
      obtain ⟨n, bound, chain'⟩ := chain_spec chained
      split at visited
      · rename_i later
        simp only [Option.some.injEq] at visited
        obtain ⟨grows, member', numberedEnd⟩ := addEnd_spec visited
        refine ⟨grows, ⟨config, hist, index, grows.keeps key index indexed, rebuilt, exhausted, accepted, stops',
          .inr ⟨step, picked, endKey, n, bound, chain', member', ?_⟩⟩⟩
        simp only [Bool.or_eq_true] at later
        rcases later with later | natural
        · refine .inl ⟨_, numberedEnd, ?_⟩
          simp only at numberedEnd ⊢
          have below := numbered key index indexed
          rw [Std.HashMap.get?_eq_getElem?] at indexed
          simp only [Std.HashMap.get?_eq_getElem?, indexed, Option.getD_some] at later ⊢
          cases foundEnd : seen[endKey]? with
          | none => simpa using below
          | some index' => rw [foundEnd] at later; simpa using later
        · refine .inr ?_
          simp only [unforced] at natural
          split at natural
          · rename_i config' hist' rebuiltEnd
            exact ⟨config', hist', rebuiltEnd, Option.isNone_iff_eq_none.mp natural⟩
          · cases natural
      · exact full visited

/-- Visiting a round's keys grows the keys found, with each of them checked:
every key found is in the next round, or checked. -/
theorem visits_spec {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : Fixed}
    {accept stuck : Config Term → Bool} :
    ∀ {frontier : List Canonical.Key} {found found' : Found},
      frontier.foldl (visit elapsed roots fixed accept stuck) (some found) = some found' →
      (∀ key ∈ frontier, key ∈ found.2) → (∀ key ∈ found.1, key ∈ found.2) → Numbered found.2 →
      (∀ key ∈ found.2, key ∈ frontier ∨ key ∈ found.1 ∨ KeyChecked elapsed roots fixed accept stuck found.2 key) →
      Keeps found.2 found'.2 ∧ (∀ key ∈ found'.1, key ∈ found'.2) ∧ Numbered found'.2 ∧
        ∀ key ∈ found'.2, key ∈ found'.1 ∨ KeyChecked elapsed roots fixed accept stuck found'.2 key
  | [], found, found', visited, _, inside, numbered, covered => by
    simp only [List.foldl_nil, Option.some.injEq] at visited
    subst visited
    refine ⟨Keeps.refl _, inside, numbered, fun key mem => ?_⟩
    rcases covered key mem with never | pending | checked
    · cases never
    · exact .inl pending
    · exact .inr checked
  | key :: rest, found, found', visited, members, inside, numbered, covered => by
    simp only [List.foldl_cons] at visited
    cases first : visit elapsed roots fixed accept stuck (some found) key with
    | none => rw [first, visit_none] at visited; cases visited
    | some found₁ =>
      rw [first] at visited
      obtain ⟨grows, checked⟩ := visit_spec first (members key List.mem_cons_self) numbered
      obtain ⟨keeps, inside', numbered', covered'⟩ := visits_spec visited
        (fun other mem => grows.keeps.mem (members other (List.mem_cons_of_mem _ mem)))
        (grows.inside inside) (grows.numbered numbered) (fun other mem => by
          rcases grows.new other mem with old | pending
          · rcases covered other old with now | waiting | done
            · rcases List.mem_cons.mp now with rfl | later
              · exact .inr (.inr checked)
              · exact .inl later
            · exact .inr (.inl (grows.next other waiting))
            · exact .inr (.inr (done.keeps grows.keeps))
          · exact .inr (.inl pending))
      exact ⟨grows.keeps.trans keeps, inside', numbered', covered'⟩

/-- The keys the search finds keep those found before, and are each checked. -/
theorem explore_spec {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : Fixed}
    {accept stuck : Config Term → Bool} {budget : Nat} :
    ∀ {fuel : Nat} {frontier : List Canonical.Key} {seen keys : Std.HashMap Canonical.Key Nat},
      explore elapsed roots fixed accept stuck budget fuel frontier seen = some keys →
      (∀ key ∈ frontier, key ∈ seen) → Numbered seen →
      (∀ key ∈ seen, key ∈ frontier ∨ KeyChecked elapsed roots fixed accept stuck seen key) →
      Keeps seen keys ∧ ∀ key ∈ keys, KeyChecked elapsed roots fixed accept stuck keys key
  | _, [], seen, keys, explored, _, _, covered => by
    simp only [explore, Option.some.injEq] at explored
    subst explored
    refine ⟨Keeps.refl _, fun key mem => ?_⟩
    rcases covered key mem with never | checked
    · cases never
    · exact checked
  | 0, _ :: _, _, _, explored, _, _, _ => by simp [explore] at explored
  | fuel + 1, key :: rest, seen, keys, explored, members, numbered, covered => by
    simp only [explore] at explored
    split at explored
    · cases explored
    split at explored
    · rename_i next seen' visited
      obtain ⟨keeps, inside, numbered', covered'⟩ := visits_spec (found := ([], seen)) visited members
        (fun _ mem => by cases mem) numbered (fun other mem => by
          rcases covered other mem with pending | checked
          · exact .inl pending
          · exact .inr (.inr checked))
      obtain ⟨keeps', checked⟩ := explore_spec explored inside numbered' covered'
      exact ⟨keeps.trans keeps', checked⟩
    · cases explored

/-- The search's start: one key, numbered zero. -/
theorem explore_start {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : Fixed}
    {accept stuck : Config Term → Bool} {budget fuel : Nat} {start : Canonical.Key}
    {keys : Std.HashMap Canonical.Key Nat}
    (explored : explore elapsed roots fixed accept stuck budget fuel [start]
      (({} : Std.HashMap Canonical.Key Nat).insert start 0) = some keys) :
    start ∈ keys ∧ ∀ key ∈ keys, KeyChecked elapsed roots fixed accept stuck keys key := by
  have single : ∀ key, (({} : Std.HashMap Canonical.Key Nat).insert start 0).get? key =
      if start == key then some 0 else none := by
    intro key
    simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]
  have mem : ∀ key, key ∈ ({} : Std.HashMap Canonical.Key Nat).insert start 0 → key = start := by
    intro key inside
    rcases Std.HashMap.mem_insert.mp inside with same | none
    · exact (beq_iff_eq.mp same).symm
    · simp at none
  obtain ⟨keeps, checked⟩ := explore_spec explored
    (fun key inside => by rw [List.mem_singleton.mp inside]; exact Std.HashMap.mem_insert_self)
    (fun key index found => by
      rw [single] at found
      split at found
      · cases found; rw [Std.HashMap.size_insert]; simp
      · cases found)
    (fun key inside => .inl (by rw [mem key inside]; exact List.mem_singleton_self _))
  exact ⟨keeps.mem Std.HashMap.mem_insert_self, checked⟩

/-! ### Replaying with more turns

A configuration rebuilt from a key replays each process's history with the turns
its loops have left erased (`Canonical.turnsLeft`), a turn with none left read
as a turn, and without waiting for a choice from no values. The process it
rebuilds is above the one that took the history in (`TaskBelow`). -/

/-- A history as keys hold it (`Canonical.key`): turns erased, and without
waiting for a choice from no values. -/
def eraseInputs (inputs : List Input) : List Input :=
  (inputs.filter (· != .wait (.choose []))).map Input.eraseTurns

/-- Keys leave loops some turns. -/
theorem turnsLeft_pos : 0 < Canonical.turnsLeft := Nat.two_pow_pos 30

/-- How many turns a configuration rebuilt from a key can take alike with one
below it before its loops may run out: they have `turnsLeft` left. -/
abbrev rebuiltSlack : Nat := Canonical.turnsLeft - 1

theorem slack_turnsLeft (remaining : Nat) : Counts.slack rebuiltSlack remaining Canonical.turnsLeft :=
  fun _ => Nat.sub_lt turnsLeft_pos Nat.one_pos

/-- When a process waits forever, the process above it, rebuilt from its
history, waits for nothing or for a choice from no values, so that handling a
signal resumes neither. -/
def Fresh {α : Type} (task task' : Task α) : Prop :=
  task.WaitsForever → task'.wait = none ∨ ∃ next, task'.wait = some (.choose [], next)

/-- A process waiting forever below another: the other waits for nothing or
for a choice from no values. -/
theorem _root_.Lynx.Concurrent.Kernel.TaskBelow.fresh {counts : Counts} {α : Type} {task task' : Task α}
    (below : TaskBelow counts task task') :
    Fresh task task' := by
  intro forever
  cases below with
  | same => obtain ⟨waits⟩ := forever; rcases waits with rfl | rfl <;> simp
  | idle _ _ fresh => exact fresh

/-- A process below another rebuilt from its history. -/
abbrev Rebuilt {α : Type} (task task' : Task α) : Prop := TaskBelow (.slack rebuiltSlack) task task'

theorem choosesNone_loop {α β : Type} (computation : Result β) (finish : Except Exception β → Option (Except Exception α))
    (wait : Option (Wait × (Term → Result β))) (loop loop' : Loop β) :
    (⟨computation, finish, wait, loop⟩ : Task α).choosesNone = (⟨computation, finish, wait, loop'⟩ : Task α).choosesNone := by
  cases computation
  case request query next =>
    cases query
    case choose domain => cases domain <;> rfl
    all_goals rfl
  all_goals rfl

theorem choosesNone_of_forever {α : Type} {task : Task α} (forever : task.WaitsForever) : task.choosesNone = true := by
  cases forever
  rfl

/-- Replaying an input but a loop's end into processes alike but for their
loops' turns, when the process takes it in as it is, asks to choose from no
values in the one above when it does in the one below. -/
theorem replay_choosesNone {α β : Type} (elapsed : PID → Nat → Nat) {computation : Result β}
    {finish : Except Exception β → Option (Except Exception α)} {wait : Option (Wait × (Term → Result β))}
    {loop loop' : Loop β} (loops : LoopBelow .positive loop loop') (input : Input) (notIdle : ∀ argument, input ≠ .idle argument)
    (continues : Task.Continues ⟨computation, finish, wait, loop⟩ input)
    (chooses : (Task.replay elapsed ⟨computation, finish, wait, loop⟩ input).choosesNone = true) :
    (Task.replay elapsed ⟨computation, finish, wait, loop'⟩ input.eraseTurns).choosesNone = true := by
  cases input
  case idle argument => exact absurd rfl (notIdle argument)
  case start remaining argument =>
    cases loops <;> cases computation <;> cases wait <;> simp only [Task.replay, Input.eraseTurns] at chooses ⊢ <;>
      first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split <;> first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (revert chooses; split <;> split <;> simp_all) | (simp_all [Task.choosesNone]; done)) | (simp only [Task.replay] at chooses ⊢; first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split at chooses <;> simp_all [Task.choosesNone])) | (rename_i query next; cases query <;> simp only at chooses ⊢ <;> first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses))
  case turn remaining argument =>
    cases loops <;> cases computation <;> cases wait <;> simp only [Task.replay, Input.eraseTurns] at chooses ⊢ <;>
      first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split <;> first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (revert chooses; split <;> split <;> simp_all) | (simp_all [Task.choosesNone]; done)) | (simp only [Task.replay] at chooses ⊢; first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split at chooses <;> simp_all [Task.choosesNone]))
  case reply value =>
    cases wait with
    | some waiting =>
      obtain ⟨w, next⟩ := waiting
      simp only [Task.replay] at chooses ⊢
      first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split <;> first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (revert chooses; split <;> split <;> simp_all) | (simp_all [Task.choosesNone]; done)) | (simp only [Task.replay] at chooses ⊢; first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split at chooses <;> simp_all [Task.choosesNone]))
    | none =>
      cases computation <;> try (first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split <;> first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (revert chooses; split <;> split <;> simp_all) | (simp_all [Task.choosesNone]; done)) | (simp only [Task.replay] at chooses ⊢; first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split at chooses <;> simp_all [Task.choosesNone])))
      rename_i query next
      cases query
      case iterate fuel argument =>
        have notIterating : ¬ loop.Iterating := fun iterating => (continues iterating).1 value rfl
        cases loops <;> simp_all [Loop.Iterating, Task.replay, Input.eraseTurns, Loop.continue]
      all_goals first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split <;> first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (revert chooses; split <;> split <;> simp_all) | (simp_all [Task.choosesNone]; done)) | (simp only [Task.replay] at chooses ⊢; first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split at chooses <;> simp_all [Task.choosesNone]))
  case fused value =>
    cases wait <;> cases computation <;> simp only [Task.replay, Input.eraseTurns] at chooses ⊢ <;>
      first
        | exact chooses
        | (rw [choosesNone_loop _ _ _ loop loop'] at chooses; exact chooses)
        | (rename_i query next
           cases query <;> simp only at chooses ⊢ <;>
             first | exact chooses | (rw [choosesNone_loop _ _ _ loop loop'] at chooses; exact chooses))
  case canceled processId count duration =>
    cases wait with
    | some waiting =>
      obtain ⟨w, next⟩ := waiting
      simp only [Task.replay] at chooses ⊢
      first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split <;> first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (revert chooses; split <;> split <;> simp_all) | (simp_all [Task.choosesNone]; done)) | (simp only [Task.replay] at chooses ⊢; first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split at chooses <;> simp_all [Task.choosesNone]))
    | none =>
      cases computation <;> try (first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split <;> first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (revert chooses; split <;> split <;> simp_all) | (simp_all [Task.choosesNone]; done)) | (simp only [Task.replay] at chooses ⊢; first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split at chooses <;> simp_all [Task.choosesNone])))
      rename_i query next
      cases query
      case iterate fuel argument =>
        have notIterating : ¬ loop.Iterating := fun iterating => (continues iterating).2 processId count duration rfl
        cases loops <;> simp_all [Loop.Iterating, Task.replay, Input.eraseTurns, Loop.continue]
      all_goals first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split <;> first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (revert chooses; split <;> split <;> simp_all) | (simp_all [Task.choosesNone]; done)) | (simp only [Task.replay] at chooses ⊢; first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split at chooses <;> simp_all [Task.choosesNone]))
  all_goals
    cases computation <;> cases wait <;> first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split <;> first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (revert chooses; split <;> split <;> simp_all) | (simp_all [Task.choosesNone]; done)) | (simp only [Task.replay] at chooses ⊢; first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split at chooses <;> simp_all [Task.choosesNone]))

/-- Replying to a request of a process with loops alike continues it alike, or
idles a loop out of turns, provided its loop takes no other turn, which a
process takes in as a turn instead (`Task.Continues`). -/
theorem continue_below {α β : Type} {query : Request} {next : Term → Result β}
    {finish : Except Exception β → Option (Except Exception α)} {loop loop' : Loop β}
    (loops : LoopBelow (.slack rebuiltSlack) loop loop') (value : Term)
    (turning : ∀ fuel argument, query = .iterate fuel argument → ¬ loop.Turning) :
    Rebuilt
      ⟨(loop.continue query next value).1, finish, none, (loop.continue query next value).2⟩
      ⟨(loop'.continue query next value).1, finish, none, (loop'.continue query next value).2⟩ := by
  cases query
  case iterate fuel argument =>
    have notTurning := turning fuel argument rfl
    have arguments := loops.continue_argument (.iterate fuel argument) next value
    cases loops with
    | top => exact absurd trivial notTurning
    | turns body le =>
      rename_i remaining remaining' _
      cases remaining with
      | zero => exact .idle (.inl rfl) (by simp [Loop.continue, Loop.spent]) (.inl rfl) arguments
      | succ => exact absurd trivial notTurning
    | withinNone => exact .same (.withinSome _)
    | withinSome remaining =>
      cases remaining with
      | zero => exact .same (.withinSome _)
      | succ => exact .same (.withinSome _)
  all_goals exact .same loops

/-- `replay_below` for a loop's first turn. -/
private theorem replay_below_start {α : Type} (elapsed : PID → Nat → Nat) {task task' : Task α}
    (below : TaskBelow (.slack rebuiltSlack) task task') (remaining : Nat) (argument : Term)
    (settles : task.WaitsForever → (.start remaining argument : Input) = .wait (.choose [])) :
    Rebuilt (task.replay elapsed (.start remaining argument : Input))
      (task'.replay elapsed (Input.start remaining argument).eraseTurns) := by
  cases below with
  | idle waits => cases settles (.mk waits)
  | @same β computation finish wait loop loop' loops =>
    cases loops <;> cases computation <;> cases wait <;> (try (rename_i query _; cases query)) <;>
        simp only [Task.replay, Input.eraseTurns] <;>
        first
          | exact .same (.top _ _ ‹_›)
          | exact .same (.turns _ (slack_turnsLeft _))
          | exact .same (.turns _ ‹_›)
          | exact .same .withinNone
          | exact .same (.withinSome _)

/-- `replay_below` for a later turn of a loop. -/
private theorem replay_below_turn {α : Type} (elapsed : PID → Nat → Nat) {task task' : Task α}
    (below : TaskBelow (.slack rebuiltSlack) task task') (remaining : Nat) (argument : Term)
    (settles : task.WaitsForever → (.turn remaining argument : Input) = .wait (.choose [])) :
    Rebuilt (task.replay elapsed (.turn remaining argument : Input))
      (task'.replay elapsed (Input.turn remaining argument).eraseTurns) := by
  cases below with
  | idle waits => cases settles (.mk waits)
  | @same β computation finish wait loop loop' loops =>
    cases loops <;> cases computation <;> cases wait <;> simp only [Task.replay, Input.eraseTurns] <;>
        first
          | exact .same (.top _ _ ‹_›)
          | exact .same (.turns _ (slack_turnsLeft _))
          | exact .same (.turns _ ‹_›)
          | exact .same .withinNone
          | exact .same (.withinSome _)

/-- `replay_below` for a request answered by continuing. -/
private theorem replay_below_continued {α : Type} (elapsed : PID → Nat → Nat) {task task' : Task α}
    (below : TaskBelow (.slack rebuiltSlack) task task') (staged : Bool)
    (settles : task.WaitsForever → (.continued staged : Input) = .wait (.choose [])) :
    Rebuilt (task.replay elapsed (.continued staged : Input))
      (task'.replay elapsed (Input.continued staged).eraseTurns) := by
  cases below with
  | idle waits => cases settles (.mk waits)
  | @same β computation finish wait loop loop' loops =>
    cases staged <;> cases computation <;> cases wait <;> simp only [Task.replay, Input.eraseTurns] <;>
      exact .same loops

/-- `replay_below` for a turn with none left. -/
private theorem replay_below_idle {α : Type} (elapsed : PID → Nat → Nat) {task task' : Task α}
    (below : TaskBelow (.slack rebuiltSlack) task task') (argument : Term)
    (settles : task.WaitsForever → (.idle argument : Input) = .wait (.choose [])) :
    Rebuilt (task.replay elapsed (.idle argument : Input))
      (task'.replay elapsed (Input.idle argument).eraseTurns) := by
  cases below with
  | idle waits => cases settles (.mk waits)
  | @same β computation finish wait loop loop' loops =>
    cases loops <;> cases computation <;> cases wait <;> simp only [Task.replay, Input.eraseTurns] <;>
      first
        | exact .idle (.inl rfl) (by simp [Loop.spent]) (.inl rfl) rfl
        | exact .same (.top _ _ ‹_›)
        | exact .same .withinNone
        | exact .same (.withinSome _)

/-- A process above another, replaying an input it takes in as it is, other
than waiting for a choice from no values, with the turns it has left erased,
stays above the other replaying it. -/
theorem replay_below {α : Type} (elapsed : PID → Nat → Nat) {task task' : Task α}
    (below : TaskBelow (.slack rebuiltSlack) task task') (input : Input) (notWait : input ≠ .wait (.choose []))
    (settles : task.WaitsForever → input = .wait (.choose [])) (continues : task.Continues input) :
    Rebuilt (task.replay elapsed input) (task'.replay elapsed input.eraseTurns) := by
  cases input
  case start remaining argument => exact replay_below_start elapsed below remaining argument settles
  case turn remaining argument => exact replay_below_turn elapsed below remaining argument settles
  case continued staged => exact replay_below_continued elapsed below staged settles
  case idle argument => exact replay_below_idle elapsed below argument settles
  case fused value =>
    cases below with
    | idle waits => exact absurd (settles (.mk waits)) notWait
    | @same β computation finish wait loop loop' loops =>
      cases computation <;> cases wait <;> simp only [Task.replay, Input.eraseTurns]
      all_goals first
        | exact .same loops
        | (rename_i query next; cases query <;> exact .same loops)
  all_goals cases below with
    | idle waits => exact absurd (settles (.mk waits)) notWait
    | @same β computation finish wait loop loop' loops =>
      cases computation <;> cases wait <;> simp only [Task.replay, Input.eraseTurns]
      all_goals first
        | exact .same loops
        | exact .same (loops.child id)
        | (split <;> exact .same loops)
        | (refine continue_below loops _ fun fuel argument same notTurning => ?_
           subst same
           first | exact (continues notTurning.iterating).1 _ rfl | exact (continues notTurning.iterating).2 _ _ _ rfl)

/-- A process waiting forever, starting to wait, stays below what another above
it was. -/
theorem replay_wait_below {α : Type} (elapsed : PID → Nat → Nat) {task task' : Task α}
    (rebuilt : Rebuilt task task') (forever : task.WaitsForever) :
    Rebuilt (task.replay elapsed (.wait (.choose []))) task' := by
  have below := rebuilt
  have waiting := rebuilt.fresh forever
  obtain @⟨β, finish, loop, next, wait, waits⟩ := forever
  have result : task'.finish ≍ finish ∧ ∃ c w l, task' = ⟨c, finish, w, l⟩ := by
    cases below <;> exact ⟨.rfl, _, _, _, rfl⟩
  obtain ⟨-, c, w, l, rfl⟩ := result
  rcases waits with rfl | rfl
  · exact .idle (.inr rfl) below.spent waiting below.argument
  · exact .idle (.inr rfl) below.spent waiting below.argument

/-- A process replaying its history as keys hold it, from a root above its
own, is above the process replaying it as it took it in. -/
theorem replayAll_below {α : Type} (elapsed : PID → Nat → Nat) {root root' : Task α} (rootBelow : Rebuilt root root') :
    ∀ {inputs : List Input}, Settles elapsed root inputs →
      Rebuilt (replayAll elapsed root inputs) (replayAll elapsed root' (eraseInputs inputs))
  | [], _ => rootBelow
  | input :: rest, ⟨settles, waits, continues, forever, _⟩ => by
    have rebuilt := replayAll_below elapsed rootBelow settles
    by_cases same : input = .wait (.choose [])
    · have dropped : eraseInputs (input :: rest) = eraseInputs rest := by
        simp [eraseInputs, same]
      rw [dropped, replayAll_cons, same]
      exact replay_wait_below elapsed rebuilt (forever same)
    · have kept : eraseInputs (input :: rest) = input.eraseTurns :: eraseInputs rest := by
        simp [eraseInputs, same]
      rw [kept, replayAll_cons, replayAll_cons]
      exact replay_below elapsed rebuilt input same waits continues

/-! ### Rebuilding renamed

A key renamed by a renaming that fits it rebuilds to the configuration rebuilt
from the key, renamed: each history replays alike (`replayAll_rename`). -/

/-- Renaming an environment read renames it by its process's map. -/
theorem renameInput_env (ρ : Renaming) (view : Environment) :
    renameInput ρ (.env view) = .env (ρ.envOf view.currentPid view) :=
  congrArg Input.env (Canonical.environment_ofRenaming ρ view)

/-- Renaming a received message renames the environment, the sender and the message. -/
theorem renameInput_receive (ρ : Renaming) (view : Environment) (sender : Sender) (message : Term) :
    renameInput ρ (.receive view sender message) =
      .receive (ρ.envOf view.currentPid view) (ρ.sender sender) (message.rename ρ) := by
  show Input.receive (Id.run (Canonical.environment _ view)) (Id.run (Canonical.sender (Canonical.ofRenaming ρ) sender))
    (Id.run (Canonical.term _ message)) = _
  rw [Canonical.environment_ofRenaming, Canonical.term_ofRenaming, Canonical.sender_ofRenaming]

/-- Renaming a reply renames its value. -/
theorem renameInput_reply (ρ : Renaming) (value : Term) : renameInput ρ (.reply value) = .reply (value.rename ρ) :=
  congrArg Input.reply (Canonical.term_ofRenaming ρ value)

/-- Renaming a monitor's reply taken with the send after it renames its value. -/
private theorem renameInput_fused (ρ : Renaming) (value : Term) : renameInput ρ (.fused value) = .fused (value.rename ρ) :=
  congrArg Input.fused (Canonical.term_ofRenaming ρ value)

/-- Renaming what a process waits for. -/
theorem renameInput_wait (ρ : Renaming) (w : Wait) : renameInput ρ (.wait w) = .wait (ρ.wait w) :=
  congrArg Input.wait (Canonical.wait_ofRenaming ρ w)

/-- Renaming a spawn renames the child. -/
theorem renameInput_spawn (ρ : Renaming) (child : PID) : renameInput ρ (.spawn child) = .spawn (ρ.name child) := rfl

/-- Renaming a loop's first turn erases its turns left. -/
theorem renameInput_start (ρ : Renaming) (remaining : Nat) (argument : Term) :
    renameInput ρ (.start remaining argument) = .start Canonical.turnsLeft (argument.rename ρ) :=
  congrArg (Input.start _) (Canonical.term_ofRenaming ρ argument)

/-- Renaming a later turn erases its turns left. -/
theorem renameInput_turn (ρ : Renaming) (remaining : Nat) (argument : Term) :
    renameInput ρ (.turn remaining argument) = .turn Canonical.turnsLeft (argument.rename ρ) :=
  congrArg (Input.turn _) (Canonical.term_ofRenaming ρ argument)

/-- Renaming a turn with none left reads it as a turn. -/
theorem renameInput_idle (ρ : Renaming) (argument : Term) :
    renameInput ρ (.idle argument) = .turn Canonical.turnsLeft (argument.rename ρ) :=
  congrArg (Input.turn _) (Canonical.term_ofRenaming ρ argument)

/-- Renaming a canceled timer's reply renames its process. -/
theorem renameInput_canceled (ρ : Renaming) (processId : PID) (count duration : Nat) :
    renameInput ρ (.canceled processId count duration) = .canceled (ρ.name processId) count duration := rfl

/-! #### Renaming erased inputs is one to one -/

theorem map_injective_of {α β : Type _} {f : α → β} (injective : Function.Injective f) :
    ∀ {a b : List α}, a.map f = b.map f → a = b
  | [], [], _ => rfl
  | [], _ :: _, same => by cases same
  | _ :: _, [], same => by cases same
  | x :: xs, y :: ys, same => by
    simp only [List.map_cons, List.cons.injEq] at same
    rw [injective same.1, map_injective_of injective same.2]

theorem envOf_injective (ρ : Renaming) {a b : Environment}
    (same : ρ.envOf a.currentPid a = ρ.envOf b.currentPid b) : a = b := by
  obtain ⟨pid, counter, pdict, recorded⟩ := a
  obtain ⟨pid', counter', pdict', recorded'⟩ := b
  simp only [Renaming.envOf, Environment.mk.injEq] at same
  obtain ⟨named, counted, paired, kept⟩ := same
  have samePid : pid = pid' := ρ.name_injective named
  subst samePid
  have sameCounter : counter = counter' := (ρ.count_inj pid).mp counted
  have samePdict : pdict = pdict' := by
    simp only [Renaming.pairs] at paired
    exact map_injective_of (fun x y same => by
      simp only [Prod.mk.injEq, Term.rename_inj] at same
      exact Prod.ext same.1 same.2) paired
  have sameRecorded : recorded = recorded' :=
    Option.map_injective (Term.rename_injective ρ) kept
  subst sameCounter samePdict sameRecorded
  rfl

theorem wait_injective (ρ : Renaming) {a b : Wait} (same : ρ.wait a = ρ.wait b) : a = b := by
  cases a <;> cases b <;> simp only [Renaming.wait, Wait.flush.injEq, Wait.reply.injEq, Wait.choose.injEq,
    reduceCtorEq] at same ⊢
  · exact (Term.rename_injective ρ) same
  · exact ρ.name_injective same
  · exact map_injective_of (Term.rename_injective ρ) same

/-- Renaming inputs as keys hold them, with their turns erased, is one to one. -/
theorem renameInput_injective (ρ : Renaming) {a b : Input} (erasedA : a.eraseTurns = a) (erasedB : b.eraseTurns = b)
    (same : renameInput ρ a = renameInput ρ b) : a = b := by
  cases a <;> cases b <;>
    simp only [renameInput_env, renameInput_receive, renameInput_reply, renameInput_fused, renameInput_wait,
      renameInput_spawn, renameInput_start, renameInput_turn, renameInput_idle, renameInput_canceled, Input.env.injEq,
      Input.receive.injEq, Input.reply.injEq, Input.fused.injEq, Input.wait.injEq, Input.spawn.injEq,
      Input.start.injEq,
      Input.turn.injEq, Input.canceled.injEq, Input.eraseTurns, reduceCtorEq, Term.rename_inj,
      Renaming.name_inj] at same erasedA erasedB ⊢ <;>
    first
      | (intro same; exact ⟨by omega, same⟩)
      | exact envOf_injective ρ same
      | exact ⟨envOf_injective ρ same.1, same.2⟩
      | exact ⟨envOf_injective ρ same.1, same.2.1, same.2.2⟩
      | exact wait_injective ρ same
      | (revert same; simp [renameInput, Canonical.input])
      | omega
      | (obtain ⟨-, same⟩ := same; exact ⟨by omega, same⟩)
      | exact ⟨by omega, same.2⟩
      | simp_all
  all_goals first
    | exact fun same => ⟨erasedA.1.symm.trans erasedB.1, same⟩
    | exact fun views senders messages =>
        ⟨envOf_injective ρ views, ρ.sender_injective senders, messages⟩

/-- A process replaying an input other than a spawned child's first, renamed,
stays related to the process replaying it, renamed. -/
theorem replay_rename (elapsed : PID → Nat → Nat) (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count) (ρ : Renaming) {owner : PID} {task task' : Task Term}
    (renamed : TaskRenamed ρ owner (ResultRenamed.Same ρ) task task') (input : Input) (notChild : input ≠ .child)
    (erased : input.eraseTurns = input) (fits : InputFits ρ owner input) :
    TaskRenamed ρ owner (ResultRenamed.Same ρ) (task.replay elapsed input)
      (task'.replay elapsed (renameInput ρ input)) := by
  have renamed₀ := renamed
  rcases task with @⟨β, computation, finish, wait, loop⟩
  rcases task' with @⟨β', computation', finish', wait', loop'⟩
  unfold TaskRenamed at renamed
  obtain ⟨related, computes, finishes, waits, loops⟩ := renamed
  simp only at computes finishes waits loops
  cases input
  case child => exact absurd rfl notChild
  case continued staged =>
    have same : renameInput ρ (.continued staged) = .continued staged := rfl
    rw [same]
    cases waits with
    | some => cases computes <;> cases loops <;> exact renamed₀
    | none =>
      cases computes with
      | request nexts =>
        rename_i query next next'
        have replies : (ρ.request query).stagedReply = query.stagedReply.rename ρ := by
          cases query <;> simp_all [Renaming.request, Request.stagedReply, Term.rename, Term.mapNames]
        cases staged
        · exact ⟨related, .error .exhausted, finishes, .none, loops⟩
        · refine ⟨related, .request fun _ => ?_, finishes, .none, loops⟩
          rw [replies]
          exact nexts _
      | _ => cases loops <;> exact renamed₀
  case idle => simp [Input.eraseTurns] at erased
  case env view =>
    obtain ⟨owned, envFits⟩ := fits
    subst owned
    rw [renameInput_env]
    cases waits with
    | some => cases computes <;> cases loops <;> exact renamed₀
    | none =>
      cases computes with
      | get nexts => exact ⟨related, (nexts view envFits).pastWrite, finishes, .none, loops⟩
      | _ => cases loops <;> exact renamed₀
  case receive view sender message =>
    obtain ⟨owned, envFits⟩ := fits
    subst owned
    rw [renameInput_receive]
    cases waits with
    | some => cases computes <;> cases loops <;> exact renamed₀
    | none =>
      cases computes with
      | receive timeout matched selects continues =>
        exact ⟨related, continues _ _ (selects view sender message envFits), finishes, .none, loops⟩
      | _ => cases loops <;> exact renamed₀
  case timeout =>
    cases waits with
    | some => cases computes <;> cases loops <;> exact renamed₀
    | none =>
      cases computes with
      | receive timeout matched selects continues => exact ⟨related, continues _ _ .none, finishes, .none, loops⟩
      | _ => cases loops <;> exact renamed₀
  case next =>
    cases waits with
    | some => cases computes <;> cases loops <;> exact renamed₀
    | none =>
      cases computes with
      | set env nexts => exact ⟨related, nexts, finishes, .none, loops⟩
      | send target message nexts => exact ⟨related, nexts, finishes, .none, loops⟩
      | _ => cases loops <;> exact renamed₀
  case spawn child =>
    rw [renameInput_spawn]
    cases waits with
    | some => cases computes <;> cases loops <;> exact renamed₀
    | none =>
      cases computes with
      | schedule options children nexts => exact ⟨related, nexts child, finishes, .none, loops⟩
      | _ => cases loops <;> exact renamed₀
  case reply value =>
    rw [renameInput_reply]
    cases waits with
    | some waited =>
      rename_i waiting waiting'
      obtain ⟨-, nexts⟩ := waited
      cases computes <;> exact ⟨related, nexts value, finishes, .none, loops⟩
    | none =>
      cases computes with
      | request nexts =>
        rename_i query _ _
        have continued := ρ.continue_rename loops query nexts value
        exact ⟨related, continued.1, finishes, .none, continued.2⟩
      | _ => cases loops <;> exact renamed₀
  case fused value =>
    rw [renameInput_fused]
    cases waits with
    | some => cases computes <;> cases loops <;> exact renamed₀
    | none =>
      cases computes with
      | request nexts =>
        rename_i query _ _
        cases query
        case monitor target alias => exact ⟨related, (nexts value).pastSend, finishes, .none, loops⟩
        all_goals cases loops <;> exact renamed₀
      | _ => cases loops <;> exact renamed₀
  case canceled processId count duration =>
    rw [renameInput_canceled]
    cases waits with
    | some => cases computes <;> cases loops <;> exact renamed₀
    | none =>
      cases computes with
      | request nexts =>
        rename_i query _ _
        have continued := ρ.continue_rename loops query nexts
          (.integer ((duration : Int) - (elapsed processId count : Int)))
        simp only [Task.replay]
        rw [ignores (ρ.name processId) processId]
        exact ⟨related, continued.1, finishes, .none, continued.2⟩
      | _ => cases loops <;> exact renamed₀
  case wait w =>
    rw [renameInput_wait]
    cases waits with
    | some => cases computes <;> cases loops <;> exact renamed₀
    | none =>
      cases computes with
      | request nexts =>
        exact ⟨related, .request nexts, finishes, .some ⟨rfl, nexts⟩, loops⟩
      | _ => cases loops <;> exact renamed₀
  case start remaining argument =>
    have counted : remaining = Canonical.turnsLeft := by simpa [Input.eraseTurns] using erased.symm
    subst counted
    rw [renameInput_start]
    cases waits with
    | some => cases computes <;> cases loops <;> exact renamed₀
    | none =>
      cases computes with
      | request nexts =>
        rename_i query _ _
        cases query
        case iterate fuel argument₀ =>
          cases loops with
          | top => exact ⟨related, nexts argument, finishes, .none, .turns _ argument nexts⟩
          | _ => exact renamed₀
        all_goals cases loops <;> exact renamed₀
      | _ => cases loops <;> exact renamed₀
  case turn remaining argument =>
    have counted : remaining = Canonical.turnsLeft := by simpa [Input.eraseTurns] using erased.symm
    subst counted
    rw [renameInput_turn]
    cases loops with
    | turns _ _ bodies =>
      cases waits <;> cases computes <;> exact ⟨related, bodies argument, finishes, .none, .turns _ argument bodies⟩
    | _ => cases waits <;> cases computes <;> exact renamed₀

/-- A state key renamed, with the time elapsed, when it does not depend on the
process, is the renamed state. -/
theorem renameState_key (elapsed : PID → Nat → Nat) (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count) (ρ : Renaming) (key : StateKey) :
    (Canonical.sortStateKey (Id.run (Canonical.state (Canonical.ofRenaming ρ) key))).state elapsed =
      ρ.state (key.state elapsed) := by
  have := Canonical.state_ofRenaming ρ (key.state elapsed)
  have same : (key.state elapsed).key = key := rfl
  rw [same] at this
  rw [this]
  simp only [StateKey.state, State.key, Renaming.state]
  congr 1
  funext processId count
  exact ignores _ _ _

/-- A process that spawns another, each renamed, starts the child alike, whatever
its PID. -/
theorem replay_rename_child (elapsed : PID → Nat → Nat) (ρ : Renaming) {owner : PID} {task task' : Task Term}
    (renamed : TaskRenamed ρ owner (ResultRenamed.Same ρ) task task')
    (spawning : ∃ (β : Type) (options : SpawnOptions) (child : Result Term) (next : PID → Result β)
      (finish : Except Exception β → Option (Except Exception Term)) (loop : Loop β),
      task' = ⟨.schedule options child next, finish, none, loop⟩) (childPid : PID) :
    TaskRenamed ρ childPid (ResultRenamed.Same ρ) (task.replay elapsed .child)
      (task'.replay elapsed (renameInput ρ .child)) := by
  obtain ⟨β', options, child', next', finish', loop', rfl⟩ := spawning
  rcases task with @⟨β, computation, finish, wait, loop⟩
  unfold TaskRenamed at renamed
  obtain ⟨related, computes, finishes, waits, loops⟩ := renamed
  simp only at computes finishes waits loops
  cases waits
  cases computes with
  | schedule options children nexts =>
    refine ⟨ResultRenamed.Same ρ, children childPid, fun result result' related => ?_, .none, ?_⟩
    · exact .none
    · cases loops <;> first | exact .top _ | exact .within _

/-- Every history that starts a child does so as its process spawns it. -/
def ChildrenSpawned (elapsed : PID → Nat → Nat) (root : Task Term) : List Input → Prop
  | [] => True
  | .child :: rest => ChildrenSpawned elapsed root rest ∧
      ∃ (β : Type) (options : SpawnOptions) (child : Result Term) (next : PID → Result β)
        (finish : Except Exception β → Option (Except Exception Term)) (loop : Loop β),
        replayAll elapsed root rest = ⟨.schedule options child next, finish, none, loop⟩
  | _ :: rest => ChildrenSpawned elapsed root rest

/-- A history replayed from a root related to itself, renamed, gives the
process renamed. -/
theorem replayAll_rename (elapsed : PID → Nat → Nat) (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count) (ρ : Renaming) {origin : PID} {root root' : Task Term}
    (rooted : TaskRenamed ρ origin (ResultRenamed.Same ρ) root root') :
    ∀ {owner : PID} {inputs : List Input}, InputsFit ρ origin owner inputs →
      (∀ input ∈ inputs, input.eraseTurns = input) →
      ChildrenSpawned elapsed root' (inputs.map (renameInput ρ)) →
      TaskRenamed ρ owner (ResultRenamed.Same ρ) (replayAll elapsed root inputs)
        (replayAll elapsed root' (inputs.map (renameInput ρ)))
  | owner, [], fits, _, _ => by
    simp only [InputsFit] at fits
    subst fits
    exact rooted
  | owner, input :: rest, fits, erased, spawned => by
    rw [List.map_cons, replayAll_cons, replayAll_cons]
    by_cases child : input = .child
    · subst child
      simp only [InputsFit] at fits
      have renamedChild : renameInput ρ .child = .child := rfl
      simp only [List.map_cons, renamedChild, ChildrenSpawned] at spawned
      obtain ⟨spawnedRest, spawning⟩ := spawned
      have previous := replayAll_rename elapsed ignores ρ rooted fits
        (fun input mem => erased input (List.mem_cons_of_mem _ mem)) spawnedRest
      rw [← renamedChild]
      exact replay_rename_child elapsed ρ previous spawning owner
    · have fits' : InputFits ρ owner input ∧ InputsFit ρ origin owner rest := by
        cases input <;> first | exact absurd rfl child | exact fits
      have spawnedRest : ChildrenSpawned elapsed root' (rest.map (renameInput ρ)) := by
        cases input <;> first | exact absurd rfl child | exact spawned
      have previous := replayAll_rename elapsed ignores ρ rooted fits'.2
        (fun input mem => erased input (List.mem_cons_of_mem _ mem)) spawnedRest
      exact replay_rename elapsed ignores ρ previous input child (erased input List.mem_cons_self) fits'.1

/-- Mapping an option in `Id`. -/
theorem option_idRun_mapM {α β : Type} {f : α → Id β} : ∀ {o : Option α}, (o.mapM f).run = o.map (f · |>.run)
  | none => rfl
  | some _ => rfl

/-- The processes of a key renamed. -/
theorem rename_tasks (ρ : Renaming) (key : Canonical.Key) : (Canonical.rename ρ key).tasks =
    key.tasks.map fun (processId, history?) => (ρ.name processId, history?.map fun (origin, inputs) =>
      (ρ.name origin, (inputs.filter (· != .wait (.choose []))).map (renameInput ρ))) := by
  simp only [Canonical.rename, Canonical.key, Id.run_bind, Id.run_pure, List.idRun_mapM, option_idRun_mapM]
  rfl

/-- The state of a key renamed, sorted again. -/
theorem rename_state (ρ : Renaming) (key : Canonical.Key) :
    (Canonical.rename ρ key).state = Canonical.sortStateKey (Id.run (Canonical.state (Canonical.ofRenaming ρ) key.state)) := by
  simp only [Canonical.rename, Canonical.key, Id.run_bind, Id.run_pure]

/-- What rebuilding a history renamed needs of the renaming: it fits each
input for the process that took it in, the history is as keys hold it, and
the renamed history spawns its children. -/
def HistoryFits (elapsed : PID → Nat → Nat) (ρ : Renaming) (roots : List (PID × Task Term))
    (processId origin : PID) (inputs : List Input) : Prop :=
  InputsFit ρ origin processId inputs ∧
    (∀ input ∈ inputs, input.eraseTurns = input ∧ input ≠ .wait (.choose [])) ∧
    ∀ root, roots.lookup (ρ.name origin) = some root → ChildrenSpawned elapsed root (inputs.map (renameInput ρ))

/-- Histories without waiting for a choice from no values keep it all. -/
theorem filter_waits {inputs : List Input} (kept : ∀ input ∈ inputs, input ≠ .wait (.choose [])) :
    inputs.filter (· != .wait (.choose [])) = inputs :=
  List.filter_eq_self.mpr fun input mem => by simpa using kept input mem

/-- The processes rebuilt from a key's histories, renamed, are those rebuilt
from its renamed histories. -/
theorem entries_rename (elapsed : PID → Nat → Nat) (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count) (ρ : Renaming) {roots : List (PID × Task Term)}
    (rootsFixed : ∀ origin root, roots.lookup origin = some root →
      ∃ root', roots.lookup (ρ.name origin) = some root' ∧ TaskRenamed ρ origin (ResultRenamed.Same ρ) root root') :
    ∀ {tasks : List (PID × Option (PID × List Input))} {entries},
      tasks.mapM (entryOf elapsed roots) = some entries →
      (∀ processId origin inputs, (processId, some (origin, inputs)) ∈ tasks →
        HistoryFits elapsed ρ roots processId origin inputs) →
      ∃ entries', (tasks.map fun (processId, history?) => (ρ.name processId, history?.map fun (origin, inputs) =>
          (ρ.name origin, (inputs.filter (· != .wait (.choose []))).map (renameInput ρ)))).mapM
          (entryOf elapsed roots) = some entries' ∧
        TasksRenamed ρ (ResultRenamed.Same ρ) (entries.map (·.1)) (entries'.map (·.1)) ∧
        entries'.map (·.2) = (entries.map (·.2)).map fun (processId, origin, inputs, digest) =>
          (ρ.name processId, ρ.name origin, inputs.map (renameInput ρ), digest)
  | [], entries, found, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at found
    subst found
    exact ⟨[], rfl, .nil, rfl⟩
  | (processId, history?) :: rest, entries, found, fits => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at found
    cases history? with
    | none => simp [entryOf] at found
    | some history =>
      obtain ⟨origin, inputs⟩ := history
      cases rootFound : roots.lookup origin with
      | none => simp [entryOf, rootFound] at found
      | some root =>
        cases restFound : rest.mapM (entryOf elapsed roots) with
        | none => simp [entryOf, rootFound, restFound] at found
        | some restEntries =>
          simp only [entryOf, rootFound, restFound, Option.map_some, Option.bind_some, Option.some.injEq] at found
          subst found
          obtain ⟨inputsFit, kept, spawned⟩ := fits processId origin inputs List.mem_cons_self
          obtain ⟨root', renamedFound, rooted⟩ := rootsFixed origin root rootFound
          obtain ⟨restEntries', restFound', restRenamed, restHistories⟩ := entries_rename elapsed ignores ρ rootsFixed
            restFound fun processId' origin' inputs' mem => fits processId' origin' inputs' (List.mem_cons_of_mem _ mem)
          refine ⟨((ρ.name processId, replayAll elapsed root' (inputs.map (renameInput ρ))),
              (ρ.name processId, ρ.name origin, inputs.map (renameInput ρ), (0 : UInt64))) :: restEntries', ?_, ?_, ?_⟩
          · simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.pure_def, entryOf, renamedFound,
              restFound', Option.map_some, Option.bind_some, filter_waits fun input mem => (kept input mem).2]
          · exact .cons ⟨rfl, replayAll_rename elapsed ignores ρ rooted inputsFit (fun input mem => (kept input mem).1)
              (spawned root' renamedFound)⟩ restRenamed
          · simp only [List.map_cons, restHistories]

/-- The outcome of a key renamed. -/
theorem rename_finished (ρ : Renaming) (key : Canonical.Key) :
    Option.Rel (ExceptRenamed ρ (ResultRenamed.Same ρ)) key.finished (Canonical.rename ρ key).finished := by
  have same : (Canonical.rename ρ key).finished = key.finished.map fun
      | .ok value => .ok (value.rename ρ)
      | .error raised => .error (ρ.exception raised) := by
    simp only [Canonical.rename, Canonical.key, Id.run_bind, Id.run_pure, option_idRun_mapM]
    congr 1
    funext result
    cases result <;> simp [Canonical.term_ofRenaming, Canonical.exception_ofRenaming]
  rw [same]
  rcases key.finished with _ | (raised | value)
  · exact .none
  · exact .some (.error raised)
  · exact .some (.ok rfl)

/-- Renaming keeps whether a key's run exhausted. -/
theorem rename_exhausted (ρ : Renaming) (key : Canonical.Key) : (Canonical.rename ρ key).exhausted = key.exhausted := rfl

/-- Rebuilding a key renamed gives the configuration rebuilt from the key,
renamed. -/
theorem configOf_rename (elapsed : PID → Nat → Nat) (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count) (ρ : Renaming) {roots : List (PID × Task Term)}
    (rootsFixed : ∀ origin root, roots.lookup origin = some root →
      ∃ root', roots.lookup (ρ.name origin) = some root' ∧ TaskRenamed ρ origin (ResultRenamed.Same ρ) root root')
    {key : Canonical.Key} {config : Config Term} {hist : Hist} (rebuilt : configOf elapsed roots key = some (config, hist))
    (fits : ∀ processId origin inputs, (processId, some (origin, inputs)) ∈ key.tasks →
      HistoryFits elapsed ρ roots processId origin inputs) :
    ∃ config' hist', configOf elapsed roots (Canonical.rename ρ key) = some (config', hist') ∧
      ConfigRenamed ρ (ResultRenamed.Same ρ) config config' := by
  simp only [configOf, Option.map_eq_some_iff] at rebuilt
  obtain ⟨entries, found, same⟩ := rebuilt
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  obtain ⟨entries', found', renamed, -⟩ := entries_rename elapsed ignores ρ rootsFixed found fits
  refine ⟨.running ((Canonical.rename ρ key).state.state elapsed) (entries'.map (·.1))
      (Canonical.rename ρ key).finished (Canonical.rename ρ key).exhausted, entries'.map (·.2),
    by simp only [configOf, rename_tasks, found', Option.map_some], ?_⟩
  refine ⟨?_, renamed, rename_finished ρ key, rename_exhausted ρ key⟩
  rw [rename_state, renameState_key elapsed ignores]

/-! ### Steps alike

A process renamed, or below another, takes in the same inputs, renamed or with
turns erased, and a configuration below another takes the other's tagged
steps, so that their histories stay alike. -/

/-- A process renamed takes in the renamed input at its own step, as keys hold
it. -/
theorem ownInput_rename (ρ : Renaming) (state : State) (fits : ρ.Fits state)
    (refsSorted : state.RefsSorted) (processId : PID) (alive : state.alive processId) {α : Type} {outcome : α → α → Prop} {task task' : Task α}
    (renamed : TaskRenamed ρ processId outcome task task') :
    renameInput ρ (task.ownInput state processId) =
      (task'.ownInput (ρ.state state) (ρ.name processId)).eraseTurns := by
  rcases task with @⟨β, computation, finish, wait, loop⟩
  rcases task' with @⟨β', computation', finish', wait', loop'⟩
  unfold TaskRenamed at renamed
  obtain ⟨related, computes, finishes, waits, loops⟩ := renamed
  simp only at computes finishes waits loops
  cases computes with
  | get nexts =>
    simp only [Task.ownInput, renameInput_env, Renaming.view_state, Input.eraseTurns]
    rfl
  | schedule options child nexts =>
    simp only [Task.ownInput, ρ.state_spawnWith state fits processId alive options, renameInput_spawn,
      Input.eraseTurns]
  | receive timeout matched selects continues =>
    rename_i select select' next next'
    simp only [Task.ownInput, Renaming.view_state, Renaming.process_state, Renaming.process_mailbox]
    have found := ρ.selectMessage_rename (select := select (state.view processId))
      (select' := select' (ρ.envOf processId (state.view processId)))
      (fun sender message => selects _ sender message (ρ.view_fits fits alive)) (state.process processId).mailbox
    generalize selectMessage (select (state.view processId)) (state.process processId).mailbox = selected at found ⊢
    generalize selectMessage (select' (ρ.envOf processId (state.view processId)))
      ((state.process processId).mailbox.map ρ.mail) = selected' at found ⊢
    cases found with
    | none => rfl
    | some found =>
      rename_i selected selected'
      obtain ⟨message, -, -⟩ := found
      obtain ⟨m, v, r⟩ := selected
      obtain ⟨m', v', r'⟩ := selected'
      simp only at message ⊢
      rw [renameInput_receive, message]
      rfl
  | request nexts =>
    rename_i query next next'
    simp only [Task.ownInput]
    have answered := ρ.request_state state fits refsSorted processId alive nexts query
    revert answered
    generalize state.request processId next query = answer
    generalize (ρ.state state).request (ρ.name processId) next' (ρ.request query) = answer'
    intro answered
    cases answered with
    | reply value answeredState =>
      cases query
      case cancelTimer reference =>
        simp only [Renaming.request]
        simp only [Renaming.state_timers_sort, Kernel.find?_eq, find?_sort_reference (fun timer : Timer => timer.reference),
          Renaming.find?_map_ref ρ (fun timer : Timer => timer.reference) ρ.timer (fun _ => rfl)]
        split <;> split <;> rename_i found found' <;> simp_all [renameInput_canceled, renameInput_reply,
          Loop.input, Input.eraseTurns, Renaming.process_state, Renaming.process_cancels, Renaming.timer]
        · rw [← found']
        · obtain ⟨timer, found, -⟩ := found'
          have := List.find?_some found
          simp only [beq_iff_eq] at this
          exact ‹∀ x ∈ state.timers, ¬x.reference = reference› timer (List.mem_of_find?_eq_some found) this
      case iterate fuel argument =>
        simp only [Renaming.request]
        cases loops with
        | top => simp only [Loop.input, renameInput_start, Input.eraseTurns, State.fusedSend, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte]
        | turns remaining bodies =>
          cases remaining <;> simp only [Loop.input, renameInput_turn, renameInput_idle, Input.eraseTurns,
            State.fusedSend, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        | within => simp only [Loop.input, renameInput_reply, Input.eraseTurns, State.fusedSend, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte]
      case monitor target alias =>
        have continued := ρ.continue_rename loops (.monitor target alias) nexts value
        dsimp only
        rw [ρ.fusedSend_isSome_rename state processId (.monitor target alias) continued.1]
        split <;> simp only [Loop.input, renameInput_reply, renameInput_fused, Input.eraseTurns, Renaming.request]
      all_goals simp only [Loop.input, renameInput_reply, Renaming.request, Input.eraseTurns, State.fusedSend,
        Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    | wait w answeredState => rw [renameInput_wait]; rfl
    | «continue» answeredState computes =>
      cases computes <;> rfl
    | suspended => rfl
  | _ => rfl

/-- A process renamed takes in the renamed value as it handles a signal. -/
theorem handleInput_rename (ρ : Renaming) (state : State) (processId : PID) {α : Type} {outcome : α → α → Prop}
    {task task' : Task α} (renamed : TaskRenamed ρ processId outcome task task') :
    (task.handleInput state processId).map (renameInput ρ) = task'.handleInput (ρ.state state) (ρ.name processId) := by
  rcases task with @⟨β, computation, finish, wait, loop⟩
  rcases task' with @⟨β', computation', finish', wait', loop'⟩
  unfold TaskRenamed at renamed
  obtain ⟨related, computes, finishes, waits, loops⟩ := renamed
  simp only at computes finishes waits loops
  unfold Task.handleInput
  simp only [Renaming.process_state, Renaming.process_queue]
  cases (state.process processId).queue with
  | nil => rfl
  | cons entry rest =>
  simp only [List.map_cons]
  have waiting : wait'.map (·.1) = (wait.map (·.1)).map ρ.wait := by
    cases waits with
    | none => rfl
    | some related => rename_i w w'; simp [related.1]
  have start : ((ρ.state state).set (ρ.name processId)
      { ρ.process processId (state.process processId) with queue := rest.map ρ.entry }) =
      ρ.state (state.set processId { state.process processId with queue := rest }) := by
    rw [Renaming.state_set]; rfl
  simp only [waiting, start, Renaming.handle_state]
  generalize (state.set processId { state.process processId with queue := rest }).handle processId
    (wait.map (·.1)) entry = handled
  obtain ⟨handled, resumed, exits⟩ := handled
  cases waits <;> cases resumed <;> cases exits <;> simp [renameInput_reply]

/-- Loops alike take in their turns alike, once turns are erased. -/
theorem loopInput_below {β : Type} {loop loop' : Loop β} (loops : LoopBelow .positive loop loop')
    (query : Request) (value : Term) :
    (loop.input query value).eraseTurns = (loop'.input query value).eraseTurns := by
  cases query <;> try rfl
  cases loops with
  | top => rfl
  | turns body le =>
    rename_i remaining remaining' _
    cases remaining with
    | zero => cases remaining' <;> rfl
    | succ => cases remaining' with
      | zero => exact absurd (le (Nat.succ_pos _)) (Nat.lt_irrefl _)
      | succ => rfl
  | withinNone => rfl
  | withinSome => rfl

/-- A process below another, but for one waiting forever, takes in what the
other does at its own step, once turns are erased. -/
theorem ownInput_same (state : State) (processId : PID) {α β : Type} {computation : Result β}
    {finish : Except Exception β → Option (Except Exception α)} {wait : Option (Wait × (Term → Result β))}
    {loop loop' : Loop β} (loops : LoopBelow .positive loop loop') :
    (Task.ownInput state processId ⟨computation, finish, wait, loop⟩).eraseTurns =
      (Task.ownInput state processId ⟨computation, finish, wait, loop'⟩).eraseTurns := by
  cases computation <;> try rfl
  rename_i query next
  simp only [Task.ownInput, State.fusedSend_continue]
  split <;> try rfl
  repeat' split
  all_goals first | rfl | exact loopInput_below loops _ _ | simp_all

/-- Handling a signal resumes no process waiting for a choice from no values. -/
theorem handle_idle_resumed (state : State) (processId : PID) (entry : Entry) :
    (state.handle processId (some (.choose [])) entry).2.1 = none := by
  obtain ⟨source, signal⟩ := entry
  cases signal <;> simp only [State.handle] <;> (try split) <;> rfl

/-- A process below another rebuilt from its history takes in what the other
does as it handles a signal. -/
theorem handleInput_below (state : State) (processId : PID) {counts : Counts} {α : Type} {task task' : Task α}
    (rebuilt : TaskBelow counts task task') :
    task.handleInput state processId = task'.handleInput state processId := by
  have fresh := rebuilt.fresh
  have below := rebuilt
  cases below with
  | @same β computation finish wait loop loop' loops =>
    simp only [Task.handleInput]
    split <;> try rfl
    split <;> simp_all
  | @idle β finish loop loop' next wait wait' computation' waits =>
    have idle := Task.WaitsForever.handleInput (state := state) (processId := processId)
      (Task.WaitsForever.mk (α := α) (finish := finish) (loop := loop) waits)
    rw [idle]
    have fresh' := fresh (.mk waits)
    simp only at fresh'
    rcases wait' with _ | ⟨w, next'⟩
    · simp only [Task.handleInput]
      split <;> try rfl
      split <;> simp_all
    · obtain ⟨next'', same⟩ := fresh'.resolve_left (by simp)
      simp only [Option.some.injEq, Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      simp only [Task.handleInput]
      split <;> try rfl
      rename_i entry rest _
      have := handle_idle_resumed (state.set processId { state.process processId with queue := rest }) processId entry
      split
      · rename_i resumed _
        simp only [Option.map_some] at resumed
        rw [resumed] at this
        cases this
      · rfl

/-- Related lists relate their elements at each index. -/
theorem ListRel.zipIdx_mem {γ : Type u} {δ : Type v} {related : γ → δ → Prop} {l : List γ} {l' : List δ}
    (rel : ListRel related l l') : ∀ {start : Nat} {x : γ} {index : Nat}, (x, index) ∈ l.zipIdx start →
    ∃ x', (x', index) ∈ l'.zipIdx start ∧ related x x' := by
  induction rel with
  | nil => intro _ _ _ mem; simp at mem
  | @cons head head' tail tail' here _ ih =>
    intro start x index mem
    rw [List.zipIdx_cons, List.mem_cons] at mem
    rcases mem with same | mem
    · simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      exact ⟨head', by simp [List.zipIdx_cons], here⟩
    · obtain ⟨x', mem', related'⟩ := ih mem
      exact ⟨x', by rw [List.zipIdx_cons]; exact List.mem_cons_of_mem _ mem', related'⟩

/-- An own step of a configuration above another, of a process not waiting
forever in the one below, is a step of the one below too, with the same event
and forced alike: the processes are alike but for their loops' turns. -/
theorem ownTagged_above {α : Type} {state : State} {tasks tasks' : List (PID × Task α)}
    {finished : Option (Except Exception α)} (below : TasksBelow .positive tasks tasks') {processId : PID}
    {event : Event} {next' : Config α} {forced : Bool}
    (mem' : (.own processId, event, next', forced) ∈ (Config.running state tasks' finished false).taggedSteps)
    (notForever : ∀ task, (processId, task) ∈ tasks → ¬ task.WaitsForever) :
    ∃ next, (.own processId, event, next, forced) ∈ (Config.running state tasks finished false).taggedSteps ∧
      ConfigBelow .any next next' := by
  simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
    Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
    Prod.mk.injEq] at mem'
  rcases mem' with ((((⟨⟨before', ⟨processId', task'⟩, after'⟩, split', (own | choose) | handle⟩ | other) | other) |
    other) | other)
  · obtain ⟨transition', possible', sameKey, rfl, rfl, flag⟩ := own
    simp only [Key.own.injEq] at sameKey
    subst processId'
    obtain ⟨⟨before, ⟨processId'', task⟩, after⟩, split, befores, ⟨same, tasked⟩, afters⟩ :=
      ListRel.mem' (ListRel.splits below) _ split'
    simp only at same tasked befores afters split
    subst processId''
    have inside : (processId, task) ∈ tasks := by
      rw [eq_of_mem_splits split]; exact List.mem_append_right _ List.mem_cons_self
    cases tasked with
    | same loops =>
      obtain ⟨transition, possible, transitioned⟩ :=
        ListRel.mem' (own_same state processId loops .anyAfter) _ possible'
      have sameEvent := transitioned.1
      have sameState := transitioned.2.1
      refine ⟨_, ?_, apply_below transitioned (TasksBelow.any befores) (TasksBelow.any afters) finished⟩
      simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
        Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
        Prod.mk.injEq]
      refine .inl (.inl (.inl (.inl ⟨_, split, .inl (.inl ⟨transition, possible, rfl, sameEvent.symm, rfl, ?_⟩)⟩)))
      rw [← flag, sameEvent, sameState]
    | idle waits spent => exact absurd (.mk waits) (notForever _ inside)
  all_goals first
    | (obtain ⟨_, -, phase⟩ := other
       revert phase
       split <;> simp)
    | simp_all

/-- Whether handling a signal is forced does not depend on a loop's turns. -/
theorem forcedHead_loop {α β : Type} (state : State) (processId : PID) (computation : Result β)
    (finish : Except Exception β → Option (Except Exception α)) (wait : Option (Wait × (Term → Result β)))
    (loop loop' : Loop β) (entry : Entry) :
    Task.forcedHead state processId (⟨computation, finish, wait, loop⟩ : Task α) entry =
      Task.forcedHead state processId ⟨computation, finish, wait, loop'⟩ entry := by
  rcases wait with _ | ⟨_ | _ | _ | _, _⟩
  all_goals cases computation
  all_goals first | rfl | (rename_i timeout _ _; cases timeout <;> rfl)

/-- A process's handling of a signal in a configuration above is its handling
in the configuration below, with the same flag, when the process below does not
wait forever. -/
theorem handleTagged_above {α : Type} {state : State} {tasks tasks' : List (PID × Task α)}
    {finished : Option (Except Exception α)} (below : TasksBelow .positive tasks tasks') {processId : PID}
    {event : Event} {next' : Config α} {forced : Bool}
    (mem' : (.handle processId, event, next', forced) ∈ (Config.running state tasks' finished false).taggedSteps)
    (notForever : ∀ task, (processId, task) ∈ tasks → ¬ task.WaitsForever) :
    ∃ next, (.handle processId, event, next, forced) ∈ (Config.running state tasks finished false).taggedSteps ∧
      ConfigBelow .any next next' := by
  simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
    Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
    Prod.mk.injEq] at mem'
  rcases mem' with ((((⟨⟨before', ⟨processId', task'⟩, after'⟩, split', (own | choose) | handle⟩ | other) | other) |
    other) | other)
  · obtain ⟨_, -, sameKey, -⟩ := own; cases sameKey
  · obtain ⟨_, -, sameKey, -⟩ := choose; cases sameKey
  · obtain ⟨transition', possible', sameKey, rfl, rfl, flag⟩ := handle
    simp only [Key.handle.injEq] at sameKey
    subst processId'
    obtain ⟨⟨before, ⟨processId'', task⟩, after⟩, split, befores, ⟨same, tasked⟩, afters⟩ :=
      ListRel.mem' (ListRel.splits below) _ split'
    simp only at same tasked befores afters split
    subst processId''
    have inside : (processId, task) ∈ tasks := by
      rw [eq_of_mem_splits split]; exact List.mem_append_right _ List.mem_cons_self
    cases tasked with
    | same loops =>
      obtain ⟨transition, possible, transitioned⟩ := ListRel.mem' (handle_same state processId loops.any) _ possible'
      refine ⟨_, ?_, apply_below transitioned (TasksBelow.any befores) (TasksBelow.any afters) finished⟩
      simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
        Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
        Prod.mk.injEq]
      refine .inl (.inl (.inl (.inl ⟨_, split, .inr ⟨transition, possible, rfl, transitioned.1.symm, rfl, ?_⟩⟩)))
      rw [← flag]
      simp only
      cases (state.process processId).queue with
      | nil => rfl
      | cons entry _ => exact forcedHead_loop state processId _ _ _ _ _ entry
    | idle waits spent => exact absurd (.mk waits) (notForever _ inside)
  all_goals first
    | (obtain ⟨_, -, phase⟩ := other
       revert phase
       split <;> simp)
    | simp_all

/-- Each tagged step of a configuration below another is the other's step with
the same tag and event, or a process waiting forever starting to wait, which the
other stays above. -/
theorem taggedStep_below {counts counts' : Counts} {α : Type} {state : State} {tasks tasks' : List (PID × Task α)}
    {finished : Option (Except Exception α)} (below : TasksBelow counts tasks tasks')
    (steps : Counts.Steps counts counts')
    (normal : state.normalize = state) {key : Key} {event : Event} {next : Config α} {forced : Bool}
    (mem : (key, event, next, forced) ∈ (Config.running state tasks finished false).taggedSteps) :
    (∃ next' forced', (key, event, next', forced') ∈ (Config.running state tasks' finished false).taggedSteps ∧
      ConfigBelow counts' next next' ∧
      ∀ processId, key = .own processId → ∃ task task', (processId, task) ∈ tasks ∧ (processId, task') ∈ tasks' ∧
        (task.ownInput state processId).eraseTurns = (task'.ownInput state processId).eraseTurns) ∨
    (∃ processId task, key = .own processId ∧ (processId, task) ∈ tasks ∧ task.WaitsForever ∧
      event = .request processId (.choose []) none ∧
      ConfigBelow counts next (.running state tasks' finished false)) := by
  simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
    Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
    Prod.mk.injEq] at mem
  rcases mem with ((((⟨⟨before, ⟨processId, task⟩, after⟩, split, (own | choose) | handle⟩ |
    ⟨⟨processId, _⟩, records, (link | phase) | release⟩) | ⟨⟨processId, task⟩, inside, unpark⟩) |
    ⟨timer, fires, rfl, rfl, rfl, -⟩) |
    ⟨update, staged, rfl, rfl, rfl, -⟩)
  · -- a process's own step
    obtain ⟨transition, possible, rfl, rfl, rfl, -⟩ := own
    obtain ⟨⟨before', ⟨processId', task'⟩, after'⟩, split', befores, ⟨same, tasked⟩, afters⟩ :=
      ListRel.mem (ListRel.splits below) _ split
    simp only at same tasked befores afters split'
    subst same
    cases tasked with
    | same loops =>
      obtain ⟨transition', possible', transitioned⟩ := ListRel.mem (own_same state processId loops steps) _ possible
      exact .inl ⟨_, _, by
        simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
        Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
        Prod.mk.injEq]
        exact .inl (.inl (.inl (.inl ⟨_, split', .inl (.inl ⟨transition', possible', rfl, transitioned.1, rfl, rfl⟩)⟩))), apply_below transitioned (TasksBelow.mono steps.weaker befores)
          (TasksBelow.mono steps.weaker afters) finished,
        fun other same => by
          cases same
          exact ⟨_, _, by rw [eq_of_mem_splits split]; exact List.mem_append_right _ List.mem_cons_self,
            by rw [eq_of_mem_splits split']; exact List.mem_append_right _ List.mem_cons_self,
            ownInput_same state processId (loops.mono steps.positive)⟩⟩
    | idle waits spent fresh argument =>
      rcases waits with rfl | rfl
      · simp only [Task.own, State.request, List.mem_singleton] at possible
        subst possible
        refine .inr ⟨processId, _, rfl,
          by rw [eq_of_mem_splits split]; exact List.mem_append_right _ List.mem_cons_self, .mk (.inl rfl), rfl, ?_⟩
        rw [eq_of_mem_splits split']
        simp only [Transition.apply, normal, Kernel.append_eq, Option.orElse, Bool.false_eq_true, ↓reduceIte]
        simp only [List.append_assoc, List.singleton_append]
        exact ⟨rfl, befores.append (.cons ⟨rfl, .idle (.inr rfl) spent fresh argument⟩ afters), rfl, rfl⟩
      · simp [Task.own] at possible
  · -- a choice
    obtain ⟨⟨transition, index⟩, possible, rfl, rfl, rfl, -⟩ := choose
    obtain ⟨⟨before', ⟨processId', task'⟩, after'⟩, split', befores, ⟨same, tasked⟩, afters⟩ :=
      ListRel.mem (ListRel.splits below) _ split
    simp only at same tasked befores afters split'
    subst same
    cases tasked with
    | same loops =>
      obtain ⟨transition', possible', transitioned⟩ :=
        ListRel.zipIdx_mem (choices_same state processId (loops.mono steps.weaker)) possible
      exact .inl ⟨_, _, by
        simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
        Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
        Prod.mk.injEq]
        exact .inl (.inl (.inl (.inl ⟨_, split', .inl (.inr ⟨(transition', index), possible', rfl,
        transitioned.1, rfl, rfl⟩)⟩))), apply_below transitioned (TasksBelow.mono steps.weaker befores)
          (TasksBelow.mono steps.weaker afters) finished,
        fun _ same => by cases same⟩
    | idle waits =>
      rcases waits with rfl | rfl <;> simp [Task.choices] at possible
  · -- handling a signal
    obtain ⟨transition, possible, rfl, rfl, rfl, -⟩ := handle
    obtain ⟨⟨before', ⟨processId', task'⟩, after'⟩, split', befores, ⟨same, tasked⟩, afters⟩ :=
      ListRel.mem (ListRel.splits below) _ split
    simp only at same tasked befores afters split'
    subst same
    have handled : ListRel (TransitionBelow counts') (task.handle state processId) (task'.handle state processId) := by
      cases tasked with
      | same loops => exact handle_same state processId (loops.mono steps.weaker)
      | idle waits spent fresh argument => exact handle_idle_below state processId waits spent fresh argument
    obtain ⟨transition', possible', transitioned⟩ := ListRel.mem handled _ possible
    exact .inl ⟨_, _, by
      simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
      Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
      Prod.mk.injEq]
      exact .inl (.inl (.inl (.inl ⟨_, split', .inr ⟨transition', possible', rfl, transitioned.1, rfl, rfl⟩⟩))), apply_below transitioned (TasksBelow.mono steps.weaker befores)
          (TasksBelow.mono steps.weaker afters) finished,
        fun _ same => by cases same⟩
  · -- a link phase
    obtain ⟨target, links, found⟩ := link
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨phased, phases, rfl, rfl, rfl, -⟩ := found
    refine .inl ⟨_, false, ?_, ConfigBelow.running (below.mono steps.weaker), fun _ same => by cases same⟩
    simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
      List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap, Prod.mk.injEq, Option.map_eq_some_iff]
    exact .inl (.inl (.inl (.inr ⟨_, records, .inl (.inl ⟨target, links, phased, phases, by simp⟩)⟩)))
  · -- a phase
    split at phase
    · simp only [List.mem_singleton, Prod.mk.injEq] at phase
      obtain ⟨rfl, rfl, rfl, -⟩ := phase
      rename_i phased found
      refine .inl ⟨_, state.dropsDown processId, ?_, ConfigBelow.running (below.mono steps.weaker),
        fun _ same => by cases same⟩
      simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
        List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap, Prod.mk.injEq]
      refine .inl (.inl (.inl (.inr ⟨_, records, .inl (.inr ?_)⟩)))
      simp only [found, List.mem_singleton]
    · simp at phase
  · -- deleting a table of a process ending
    obtain ⟨reference, owned, found⟩ := release
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨released, phases, rfl, rfl, rfl, -⟩ := found
    refine .inl ⟨_, false, ?_, ConfigBelow.running (below.mono steps.weaker), fun _ same => by cases same⟩
    simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
      List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap, Prod.mk.injEq, Option.map_eq_some_iff]
    exact .inl (.inl (.inl (.inr ⟨_, records, .inr ⟨reference, owned, released, phases, by simp⟩⟩)))
  · -- unparking
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at unpark
    obtain ⟨parked, isParked, rfl, rfl, rfl, rfl⟩ := unpark
    obtain ⟨⟨processId', task'⟩, inside', same, -⟩ := ListRel.mem below _ inside
    simp only at same
    subst same
    refine .inl ⟨_, false, ?_, ConfigBelow.running (below.mono steps.weaker), fun _ same => by cases same⟩
    simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
      List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap, Prod.mk.injEq]
    refine .inl (.inl (.inr ⟨(processId, task'), inside', ?_⟩))
    simp [isParked]
  · -- a timer fires
    refine .inl ⟨_, false, ?_, ConfigBelow.running (below.mono steps.weaker), fun _ same => by cases same⟩
    simp only [Config.taggedSteps, Kernel.append_eq, Kernel.map_eq, List.mem_append, List.mem_map, Prod.mk.injEq]
    exact .inl (.inr ⟨timer, fires, by simp⟩)
  · -- a staged update commits
    refine .inl ⟨_, false, ?_, ConfigBelow.running (below.mono steps.weaker), fun _ same => by cases same⟩
    simp only [Config.taggedSteps, Kernel.append_eq, Kernel.map_eq, List.mem_append, List.mem_map, Prod.mk.injEq]
    exact .inr ⟨update, staged, by simp⟩

/-! ### Tagged steps renamed -/

/-- A step's tag renamed. -/
def renameKey (ρ : Renaming) : Key → Key
  | .own processId => .own (ρ.name processId)
  | .handle processId => .handle (ρ.name processId)
  | .link processId target => .link (ρ.name processId) (ρ.name target)
  | .phase processId => .phase (ρ.name processId)
  | .release processId reference => .release (ρ.name processId) (ρ.ref reference)
  | .unpark processId => .unpark (ρ.name processId)
  | .fire reference => .fire (ρ.ref reference)
  | .commit => .commit
  | .choose processId index => .choose (ρ.name processId) index

theorem ListRel.zipIdx {γ δ : Type 1} {related : γ → δ → Prop} {l : List γ} {l' : List δ}
    (rel : ListRel related l l') : ∀ {start : Nat}, ListRel (fun a b => related a.1 b.1 ∧ a.2 = b.2)
      (l.zipIdx start) (l'.zipIdx start) := by
  induction rel with
  | nil => intro _; exact .nil
  | cons head _ ih => intro start; exact .cons ⟨head, rfl⟩ ih

/-- Mapping a list two ways to related options keeps what each keeps, related. -/
theorem ListRel.filterMap_self {γ : Type} {ε ζ : Type 1} {related : ε → ζ → Prop} {f : γ → Option ε}
    {g : γ → Option ζ} : ∀ {l : List γ}, (∀ x ∈ l, Option.Rel related (f x) (g x)) →
      ListRel related (l.filterMap f) (l.filterMap g)
  | [], _ => .nil
  | x :: rest, all => by
    have rest' := ListRel.filterMap_self (f := f) (g := g) fun y mem => all y (List.mem_cons_of_mem _ mem)
    simp only [List.filterMap_cons]
    have here := all x List.mem_cons_self
    revert here
    cases f x <;> cases g x <;> intro here
    · exact rest'
    · cases here
    · cases here
    · cases here with
      | some head => exact .cons head rest'

/-- A transition renamed leads to the configuration renamed. -/
theorem apply_rename (ρ : Renaming) {α : Type} {outcome : α → α → Prop} {transition transition' : Transition α}
    (rel : TransitionRenamed ρ outcome transition transition') {before after before' after' : List (PID × Task α)}
    (befores : TasksRenamed ρ outcome before before') (afters : TasksRenamed ρ outcome after after')
    {finished finished' : Option (Except Exception α)}
    (finishes : Option.Rel (ExceptRenamed ρ outcome) finished finished') :
    ConfigRenamed ρ outcome (transition.apply before after finished false) (transition'.apply before' after' finished' false) := by
  simp only [Transition.apply, rel.exhausted]
  split
  · refine ⟨?_, .nil, .none, rfl⟩
    rw [rel.state]; rfl
  · refine ⟨by rw [rel.state, Renaming.state_normalize], ?_, ?_, rfl⟩
    · simp only [Kernel.append_eq]; exact (befores.append rel.tasks).append afters
    · have finished := rel.finished
      revert finished
      cases transition.finished <;> cases transition'.finished <;> intro finished
      · exact finishes
      · cases finished
      · cases finished
      · exact finished

theorem matches_ownForced (event : Event) :
    (event matches .internal _ | .receive .. | .request _ .persistentAwait (some _) |
      .request _ (.record _) (some _) | .request _ (.choose _) none | .request _ (.iterate ..) (some _)) =
      event.ownForced := by
  cases event <;> first | rfl | (rename_i query reply; cases query <;> cases reply <;> rfl)

/-- An own step forced, renamed, is forced: of the same kind, and allocating
no reference. -/
theorem ownFlag_rename (ρ : Renaming) {α : Type} {outcome : α → α → Prop} (state : State) (processId : PID)
    {transition transition' : Transition α} (rel : TransitionRenamed ρ outcome transition transition')
    (forced : ((transition.event matches .internal _ | .receive .. | .request _ .persistentAwait (some _) |
      .request _ (.record _) (some _) | .request _ (.choose _) none | .request _ (.iterate ..) (some _)) &&
      (transition.state.process processId).refCounter == (state.process processId).refCounter) = true) :
    ((transition'.event matches .internal _ | .receive .. | .request _ .persistentAwait (some _) |
      .request _ (.record _) (some _) | .request _ (.choose _) none | .request _ (.iterate ..) (some _)) &&
      (transition'.state.process (ρ.name processId)).refCounter ==
        ((ρ.state state).process (ρ.name processId)).refCounter) = true := by
  rw [matches_ownForced] at forced ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at forced ⊢
  refine ⟨by rw [rel.kind]; exact forced.1, ?_⟩
  rw [rel.state, Renaming.process_state, Renaming.process_state, Renaming.process_refCounter,
    Renaming.process_refCounter, forced.2]

/-- Whether a process is blocked, renamed, is whether it was. -/
theorem blocked_rename (ρ : Renaming) {α : Type} {outcome : α → α → Prop} (state : State) (fits : ρ.Fits state)
    (processId : PID) (alive : state.alive processId) {task task' : Task α}
    (tasked : TaskRenamed ρ processId outcome task task') :
    task'.blocked (ρ.state state) (ρ.name processId) = task.blocked state processId := by
  rcases task with @⟨β, computation, finish, wait, loop⟩
  rcases task' with @⟨β', computation', finish', wait', loop'⟩
  obtain ⟨related, computes, -, waits, -⟩ := tasked
  simp only at computes waits
  cases waits with
  | some waited =>
    rename_i waiting waiting'
    obtain ⟨w, next⟩ := waiting
    obtain ⟨w', next'⟩ := waiting'
    obtain ⟨same, -⟩ := waited
    simp only at same
    subst same
    cases w <;> rfl
  | none =>
    cases computes with
    | receive timeout matched selects continues =>
      rename_i select select' next next'
      have found := ρ.selectMessage_rename (select := select (state.view processId))
        (select' := select' (ρ.envOf processId (state.view processId)))
        (fun sender message => selects _ sender message (ρ.view_fits fits alive)) (state.process processId).mailbox
      have same : (selectMessage (select' (ρ.envOf processId (state.view processId)))
          ((state.process processId).mailbox.map ρ.mail)).isNone =
          (selectMessage (select (state.view processId)) (state.process processId).mailbox).isNone := by
        revert found
        generalize selectMessage (select (state.view processId)) (state.process processId).mailbox = selected
        generalize selectMessage (select' (ρ.envOf processId (state.view processId)))
          ((state.process processId).mailbox.map ρ.mail) = selected'
        intro found
        cases found <;> rfl
      cases timeout <;> simp only [Task.blocked, Renaming.view_state, Renaming.process_state,
        Renaming.process_mailbox, same]
    | _ => rfl

attribute [local instance high] Kernel.pidBEq in
/-- Whether handling a signal is forced, renamed, is whether it was. -/
theorem forcedHead_rename (ρ : Renaming) {α : Type} {outcome : α → α → Prop} (state : State) (fits : ρ.Fits state)
    (processId : PID) (alive : state.alive processId) {task task' : Task α}
    (tasked : TaskRenamed ρ processId outcome task task') (entry : Entry) :
    task'.forcedHead (ρ.state state) (ρ.name processId) (ρ.entry entry) = task.forcedHead state processId entry := by
  have blocked := blocked_rename ρ state fits processId alive tasked
  have waits : task'.waits = task.waits := by
    rcases task with @⟨β, computation, finish, wait, loop⟩
    rcases task' with @⟨β', computation', finish', wait', loop'⟩
    obtain ⟨related, -, -, waits, -⟩ := tasked
    simp only at waits
    cases waits with
    | none => rfl
    | some waited =>
      rename_i waiting waiting'
      obtain ⟨w, next⟩ := waiting
      obtain ⟨w', next'⟩ := waiting'
      obtain ⟨same, -⟩ := waited
      simp only at same
      subst same
      cases w <;> rfl
  obtain ⟨source, signal⟩ := entry
  simp only [Task.forcedHead, Renaming.inertEntry_state, Renaming.entry_signal, Renaming.entry_source, blocked,
    waits]
  cases signal
  case message =>
    by_cases same : source = clock
    · subst same; simp [Renaming.signal, Renaming.name_clock]
    · have differ : ρ.name source ≠ clock := fun renamed =>
        same ((Renaming.name_inj ρ).mp (renamed.trans (Renaming.name_clock ρ).symm))
      simp only [Renaming.signal]
      rw [show (ρ.name source != clock) = true from bne_iff_ne.mpr differ,
        show (source != clock) = true from bne_iff_ne.mpr same]
  all_goals simp -failIfUnchanged only [Renaming.signal, Renaming.process_state, Renaming.process_unlinks]

/-- The tagged steps of a renamed configuration are those of the configuration,
renamed, tag by tag. -/
theorem taggedSteps_rename (ρ : Renaming) {α : Type} {outcome : α → α → Prop} (state : State) (fits : ρ.Fits state)
    (refsSorted : state.RefsSorted)
    {tasks tasks' : List (PID × Task α)} (alive : ∀ entry ∈ tasks, state.alive entry.1)
    (renamed : TasksRenamed ρ outcome tasks tasks') {finished finished' : Option (Except Exception α)}
    (finishes : Option.Rel (ExceptRenamed ρ outcome) finished finished') :
    PermRel (fun (step : Key × Event × Config α × Bool) (step' : Key × Event × Config α × Bool) =>
        step'.1 = renameKey ρ step.1 ∧ ConfigRenamed ρ outcome step.2.2.1 step'.2.2.1 ∧
          (step.1.takenAlone = true → step.2.2.2 = true → step'.2.2.2 = true))
      (Config.running state tasks finished false).taggedSteps
      (Config.running (ρ.state state) tasks' finished' false).taggedSteps := by
  simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq]
  refine ((((PermRel.of (ListRel.flatMap (ListRel.splits renamed) ?_)).append ?_).append (PermRel.of ?_)).append
    ?_).append (PermRel.of ?_)
  · rintro ⟨before, ⟨processId, task⟩, after⟩ ⟨before', ⟨processId', task'⟩, after'⟩ inside
      ⟨befores, ⟨same, tasked⟩, afters⟩
    simp only at same tasked befores afters ⊢
    subst same
    have mine : state.alive processId := by
      have := eq_of_mem_splits inside
      exact alive (processId, task) (by rw [this]; simp)
    refine ListRel.append ?_ (ListRel.map (ρ.handle_rename state processId tasked)
      fun transition transition' rel => ⟨rfl, apply_rename ρ rel befores afters finishes, fun _ forced => by
        simp only at forced ⊢
        rw [Renaming.process_state, Renaming.process_queue]
        revert forced
        cases (state.process processId).queue with
        | nil => simp
        | cons entry rest =>
          simp only [List.map_cons]
          rw [forcedHead_rename ρ state fits processId mine tasked]
          exact id⟩)
    have tasked₀ := tasked
    rcases task with @⟨β, computation, finish, wait, loop⟩
    rcases task' with @⟨β', computation', finish', wait', loop'⟩
    unfold TaskRenamed at tasked
    obtain ⟨related, computes, finishes', waits, loops⟩ := tasked
    simp only at waits
    cases waits with
    | none =>
      simp only [Task.ownTagged, Kernel.map_eq]
      exact ListRel.map (ρ.own_rename state fits refsSorted processId mine tasked₀)
        fun transition transition' rel => ⟨rfl, apply_rename ρ rel befores afters finishes,
          fun _ forced => ownFlag_rename ρ state processId rel forced⟩
    | some waited =>
      rename_i waiting waiting'
      obtain ⟨w, next⟩ := waiting
      obtain ⟨w', next'⟩ := waiting'
      obtain ⟨same, -⟩ := waited
      simp only at same
      subst same
      cases w with
      | choose domain =>
        simp only [Task.ownTagged, Renaming.wait, Kernel.map_eq, Kernel.zipIdx_eq]
        exact ListRel.map (ListRel.zipIdx (ρ.choices_rename state processId tasked₀))
          fun step step' ⟨rel, index⟩ => ⟨by simp [index, renameKey], apply_rename ρ rel befores afters finishes,
            fun _ forced => by simp at forced⟩
      | _ => exact .nil
  · -- The phases of the records, sorted again, and of their links, sorted again.
    simp only [Renaming.state_processes, sortRecords, Renaming.records]
    refine PermRel.perm ?_ ((SortBy.perm_sort _).symm.flatMap_right _)
    rw [List.flatMap_map]
    refine PermRel.flatMap (ListRel.self (related := Eq) fun _ _ => rfl) fun entry entry' _ same => ?_
    subst same
    refine PermRel.append (PermRel.append ?_ (PermRel.of ?_)) ?_
    · rw [← Renaming.state_exitLinks]
      refine PermRel.perm (l' := List.filterMap (fun target => Option.map (fun next =>
          (Key.link (ρ.name entry.1) target, Event.phase (ρ.name entry.1), Config.running next.normalize tasks' finished' false,
            false)) ((ρ.state state).linkPhase (ρ.name entry.1) target)) ((state.exitLinks entry.1).map ρ.name))
        (PermRel.of ?_) ((SortBy.perm_sort _).symm.filterMap _)
      rw [List.filterMap_map]
      refine ListRel.filterMap_self fun target _ => ?_
      simp only [Function.comp_apply]
      rw [← Renaming.state_linkPhase, Option.map_map]
      cases state.linkPhase entry.1 target with
      | none => exact .none
      | some next =>
        exact .some ⟨rfl, (⟨(Renaming.state_normalize ρ next).symm, renamed, finishes, rfl⟩ :
          ConfigRenamed ρ outcome (.running next.normalize tasks finished false)
            (.running (ρ.state next).normalize tasks' finished' false)), fun alone _ => by simp [Key.takenAlone] at alone⟩
    · rw [← Renaming.state_phase]
      cases state.phase entry.1 with
      | none => exact .nil
      | some next =>
        exact .cons ⟨rfl, (⟨(Renaming.state_normalize ρ next).symm, renamed, finishes, rfl⟩ :
          ConfigRenamed ρ outcome (.running next.normalize tasks finished false)
            (.running (ρ.state next).normalize tasks' finished' false)), fun alone _ => by simp [Key.takenAlone] at alone⟩ .nil
    · refine PermRel.perm (l' := List.filterMap (fun reference => Option.map (fun next =>
          (Key.release (ρ.name entry.1) reference, Event.phase (ρ.name entry.1),
            Config.running next.normalize tasks' finished' false, false))
          ((ρ.state state).releasePhase (ρ.name entry.1) reference)) ((state.releases entry.1).map ρ.ref))
        (PermRel.of ?_) ((Renaming.state_releases ρ state entry.1).filterMap _)
      rw [List.filterMap_map]
      refine ListRel.filterMap_self fun reference _ => ?_
      simp only [Function.comp_apply]
      rw [← Renaming.state_releasePhase, Option.map_map]
      cases state.releasePhase entry.1 reference with
      | none => exact .none
      | some next =>
        exact .some ⟨rfl, (⟨(Renaming.state_normalize ρ next).symm, renamed, finishes, rfl⟩ :
          ConfigRenamed ρ outcome (.running next.normalize tasks finished false)
            (.running (ρ.state next).normalize tasks' finished' false)), fun alone _ => by simp [Key.takenAlone] at alone⟩
  · refine ListRel.filterMap renamed ?_
    rintro ⟨processId, task⟩ ⟨processId', task'⟩ inside ⟨same, tasked⟩
    simp only at same tasked ⊢
    subst same
    rw [Renaming.process_state, Renaming.process_parked]
    cases (state.process processId).parked with
    | none => exact .none
    | some _ => exact .some ⟨rfl, ⟨by rw [← Renaming.state_unpark, ← Renaming.state_normalize], renamed,
        finishes, rfl⟩, fun alone _ => by simp [Key.takenAlone] at alone⟩
  · -- The timers that can fire, sorted again.
    refine PermRel.perm (PermRel.of (ListRel.map_self (l := state.firing)
      (g := fun timer => (Key.fire (ρ.timer timer).reference, Event.fire (ρ.timer timer).reference,
        Config.running ((ρ.state state).fire (ρ.timer timer)).normalize tasks' finished' false, false))
      fun timer _ => ⟨rfl, (⟨by rw [← Renaming.state_fire, ← Renaming.state_normalize],
        renamed, finishes, rfl⟩ : ConfigRenamed ρ outcome (.running (state.fire timer).normalize tasks finished false)
          (.running ((ρ.state state).fire (ρ.timer timer)).normalize tasks' finished' false)),
        fun alone _ => by simp [Key.takenAlone] at alone⟩)) ?_
    have := (ρ.firing_state state).map (fun timer => (Key.fire timer.reference, Event.fire timer.reference,
      Config.running ((ρ.state state).fire timer).normalize tasks' finished' false, false))
    simpa [List.map_map, Function.comp_def] using this
  · have staged : (ρ.state state).persistent.staged = state.persistent.staged.map ρ.update := rfl
    rw [staged]
    cases state.persistent.staged with
    | none => exact .nil
    | some update => exact .cons ⟨rfl, ⟨by rw [← Renaming.state_commit, ← Renaming.state_normalize], renamed,
        finishes, rfl⟩, fun alone _ => by simp [Key.takenAlone] at alone⟩ .nil

/-- A process its history leaves waiting forever is rebuilt, from its history
erased, as asking to choose from no values, or starting a turn: a loop out of
turns waits forever where the process above it took another turn. -/
theorem replayAll_chooses {α : Type} (elapsed : PID → Nat → Nat) {root root' : Task α} (rootBelow : Rebuilt root root')
    (rootChooses : root.choosesNone = true → root'.choosesNone = true) :
    ∀ {inputs : List Input}, Settles elapsed root inputs → (replayAll elapsed root inputs).WaitsForever →
      (replayAll elapsed root' (eraseInputs inputs)).choosesNone = true ∨
        ∃ argument rest, eraseInputs inputs = .turn Canonical.turnsLeft argument :: rest
  | [], _, forever => .inl (rootChooses (choosesNone_of_forever forever))
  | input :: rest, ⟨settles, waits, continues, forever, _⟩, waiting => by
    have rebuilt := replayAll_below elapsed rootBelow settles
    by_cases same : input = .wait (.choose [])
    · have dropped : eraseInputs (input :: rest) = eraseInputs rest := by simp [eraseInputs, same]
      rw [dropped]
      exact replayAll_chooses elapsed rootBelow rootChooses settles (forever same)
    · have kept : eraseInputs (input :: rest) = input.eraseTurns :: eraseInputs rest := by
        simp [eraseInputs, same]
      rw [kept]
      by_cases idle : ∃ argument, input = .idle argument
      · obtain ⟨argument, rfl⟩ := idle
        exact .inr ⟨argument, _, rfl⟩
      · left
        have notForever : ¬ (replayAll elapsed root rest).WaitsForever := fun prev => same (waits prev)
        rw [replayAll_cons] at waiting ⊢
        have below := rebuilt
        revert below continues waiting notForever
        generalize replayAll elapsed root rest = prev
        generalize replayAll elapsed root' (eraseInputs rest) = prev'
        intro continues waiting notForever below
        cases below with
        | same loops =>
          exact replay_choosesNone elapsed (loops.mono Counts.slack_positive) input
            (fun argument same => idle ⟨argument, same⟩) continues
            (choosesNone_of_forever waiting)
        | idle waitsIdle spent => exact absurd (.mk waitsIdle) notForever

/-! ### Rebuilding a reached configuration

The configuration rebuilt from a reached configuration's key, erased, is above
it (`configOf_erase`). -/

/-- Erasing an input renames nothing, and erases its turns. -/
theorem input_unchanged (input : Input) :
    Id.run (Canonical.input Canonical.Names.unchanged input) = input.eraseTurns := by
  cases input <;> simp [Canonical.input, Canonical.environment_pure, Canonical.term_pure, Canonical.wait_pure,
    Input.eraseTurns] <;> first | rfl | exact Canonical.sender_pure _

/-- The key of a configuration, erased, holds its histories erased. -/
theorem erase_ofMemo (state : State) (tasks : List (PID × Task Term)) (hist : Hist)
    (finished : Option (Except Exception Term)) (exhausted : Bool) :
    Canonical.erase (Canonical.Key.ofMemo (MemoKey.of state tasks hist finished exhausted)) =
      ⟨state.key, tasks.map fun entry => (entry.1, (hist.lookup entry.1).map fun history =>
        (history.1, eraseInputs history.2.1)), finished, exhausted⟩ := by
  rw [Canonical.erase_eq]
  simp only [Canonical.Key.ofMemo, MemoKey.of, List.map_map]
  congr 1
  refine List.map_congr_left fun entry _ => ?_
  simp only [Function.comp_apply, Prod.mk.injEq, true_and]
  cases entry.1 |> hist.lookup with
  | none => rfl
  | some history =>
    simp only [Option.map_some, eraseInputs]
    rw [List.map_congr_left fun input _ => input_unchanged input]

/-- The roots a run starts from are below those the search explores: the
same processes, each below, as a run's loops take fewer turns. -/
def RootsBelow (rootsR roots : List (PID × Task Term)) : Prop :=
  ∀ origin rootR, rootsR.lookup origin = some rootR → ∃ root, roots.lookup origin = some root ∧ Rebuilt rootR root

theorem entries_erase (elapsed : PID → Nat → Nat) {rootsR roots : List (PID × Task Term)}
    (rootsBelow : RootsBelow rootsR roots) {hist : Hist} :
    ∀ {tasks : List (PID × Task Term)}, Explained elapsed rootsR tasks hist →
      ∃ entries, (tasks.map fun entry => (entry.1, (hist.lookup entry.1).map fun history =>
          (history.1, eraseInputs history.2.1))).mapM (entryOf elapsed roots) = some entries ∧
        ListRel (fun entry entry' => entry.1 = entry'.1 ∧ Rebuilt entry.2 entry'.2) tasks (entries.map (·.1))
  | [], _ => ⟨[], rfl, .nil⟩
  | (processId, task) :: rest, explained => by
    obtain ⟨origin, inputs, digest, rootR, history, rootedR, replayed, settles, -⟩ := explained (processId, task) (by simp)
    obtain ⟨root, rooted, rootBelow⟩ := rootsBelow origin rootR rootedR
    obtain ⟨entries, found, related⟩ := entries_erase elapsed rootsBelow (tasks := rest)
      fun entry mem => explained entry (List.mem_cons_of_mem _ mem)
    refine ⟨((processId, replayAll elapsed root (eraseInputs inputs)),
        (processId, origin, eraseInputs inputs, (0 : UInt64))) :: entries, ?_, ?_⟩
    · simp only at history
      simp only [List.map_cons, List.mapM_cons, history, Option.map_some, entryOf, rooted, found,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    · simp only at replayed
      exact .cons ⟨rfl, replayed ▸ replayAll_below elapsed rootBelow settles⟩ related

/-- A configuration is below the configuration rebuilt from its key, erased. -/
theorem configOf_erase (elapsed : PID → Nat → Nat) {rootsR roots : List (PID × Task Term)}
    (rootsBelow : RootsBelow rootsR roots) {state : State}
    {tasks : List (PID × Task Term)} {finished : Option (Except Exception Term)} {exhausted : Bool} {hist : Hist}
    (explained : Explained elapsed rootsR tasks hist) (within : state.elapsed = elapsed) :
    ∃ tasks' hist', configOf elapsed roots
        (Canonical.erase (Canonical.Key.ofMemo (MemoKey.of state tasks hist finished exhausted))) =
        some (.running state tasks' finished exhausted, hist') ∧
      ListRel (fun entry entry' => entry.1 = entry'.1 ∧ Rebuilt entry.2 entry'.2) tasks tasks' := by
  obtain ⟨entries, found, related⟩ := entries_erase elapsed rootsBelow explained
  refine ⟨entries.map (·.1), entries.map (·.2), ?_, related⟩
  rw [erase_ofMemo]
  simp only [configOf, found, Option.map_some]
  have same : state.key.state elapsed = state := by
    rw [← within]; rfl
  rw [same]

/-! ### Histories alike

The histories of processes a renaming relates, renamed, are those of the
renamed processes, erased (`HistRel`), and a step keeps them so when the inputs
the processes take in match. -/

/-- What an input is to anchoring a history: a turn, a first turn, a spawned
child's start, or anything else. -/
def _root_.Lynx.Concurrent.Kernel.Input.anchoring : Input → Nat
  | .turn .. | .idle .. => 1
  | .start .. => 2
  | .child => 3
  | _ => 0

/-- Where a history anchors, by what its latest input is to anchoring. -/
private theorem anchorOf_cons (input : Input) (rest : List Input) :
    anchorOf (input :: rest) =
      if input.anchoring = 1 then some rest else if input.anchoring = 2 then some (input :: rest)
      else if input.anchoring = 3 then none else anchorOf rest := by
  cases input <;> rfl

/-- Taking in one more input, by what it is to anchoring. -/
private theorem pushInput_eq (input : Input) (inputs : List Input) :
    pushInput input inputs =
      if input.anchoring = 1 then input :: (anchorOf inputs).getD inputs else input :: inputs := by
  cases input <;> rfl

/-- A history mapped input by input, keeping what each is to anchoring, and
dropping only inputs that are nothing to it, anchors where it did. -/
theorem anchorOf_filterMap {f : Input → Option Input}
    (kinds : ∀ input output, f input = some output → output.anchoring = input.anchoring)
    (dropped : ∀ input, f input = none → input.anchoring = 0) :
    ∀ inputs : List Input, anchorOf (inputs.filterMap f) = (anchorOf inputs).map (·.filterMap f)
  | [] => rfl
  | input :: rest => by
    have ih := anchorOf_filterMap kinds dropped rest
    cases found : f input with
    | none =>
      rw [List.filterMap_cons_none found, ih, anchorOf_cons, dropped input found]
      rfl
    | some output =>
      rw [List.filterMap_cons_some found, anchorOf_cons, anchorOf_cons, kinds input output found]
      split
      · rfl
      · split
        · simp only [Option.map_some, List.filterMap_cons_some found]
        · split
          · rfl
          · exact ih

/-- Taking in one more input commutes with mapping histories input by input,
keeping what each input is to anchoring. -/
theorem pushInput_filterMap {f : Input → Option Input}
    (kinds : ∀ input output, f input = some output → output.anchoring = input.anchoring)
    (dropped : ∀ input, f input = none → input.anchoring = 0) (input : Input) (inputs : List Input) :
    (pushInput input inputs).filterMap f = match f input with
      | none => inputs.filterMap f
      | some output => pushInput output (inputs.filterMap f) := by
  cases found : f input with
  | none =>
    simp only [pushInput_eq, dropped input found, Nat.zero_ne_one, ↓reduceIte,
      List.filterMap_cons_none found]
  | some output =>
    dsimp only
    rw [pushInput_eq, pushInput_eq, kinds input output found, anchorOf_filterMap kinds dropped inputs]
    split
    · rw [List.filterMap_cons_some found]
      cases anchorOf inputs <;> rfl
    · rw [List.filterMap_cons_some found]

theorem eraseInputs_filterMap : ∀ inputs : List Input, eraseInputs inputs = inputs.filterMap eraseStep
  | [] => rfl
  | input :: rest => by
    have ih := eraseInputs_filterMap rest
    simp only [eraseInputs] at ih ⊢
    by_cases same : input = .wait (.choose []) <;> simp [eraseStep, same, ih]

theorem renameHistory_filterMap (ρ : Renaming) : ∀ inputs : List Input,
    (inputs.filter (· != .wait (.choose []))).map (renameInput ρ) = inputs.filterMap (renameStep ρ)
  | [] => rfl
  | input :: rest => by
    have ih := renameHistory_filterMap ρ rest
    by_cases same : input = .wait (.choose []) <;> simp [renameStep, same, ih]

theorem eraseStep_kinds (input output : Input) (found : eraseStep input = some output) :
    output.anchoring = input.anchoring := by
  simp only [eraseStep] at found
  split at found
  · cases found
  · cases found; cases input <;> rfl

theorem eraseStep_dropped (input : Input) (found : eraseStep input = none) : input.anchoring = 0 := by
  simp only [eraseStep] at found
  split at found
  · rename_i same; subst same; rfl
  · cases found

theorem renameStep_kinds (ρ : Renaming) (input output : Input) (found : renameStep ρ input = some output) :
    output.anchoring = input.anchoring := by
  simp only [renameStep] at found
  split at found
  · cases found
  · cases found; cases input <;> rfl

theorem renameStep_dropped (ρ : Renaming) (input : Input) (found : renameStep ρ input = none) :
    input.anchoring = 0 := by
  simp only [renameStep] at found
  split at found
  · rename_i same; subst same; rfl
  · cases found

/-- Inputs that rename and erase alike. -/
def InputsMatch (ρ : Renaming) (input input' : Input) : Prop := renameStep ρ input = eraseStep input'

theorem lookup_extend (hist : Hist) (processId other : PID) (input : Input) :
    (hist.extend processId input).lookup other =
      if other = processId then (hist.lookup processId).map fun history =>
        (history.1, pushInput input history.2.1, pushDigest history.1 history.2.2 input)
      else hist.lookup other := by
  split
  · rename_i same; subst same
    cases found : hist.lookup other with
    | none => simp [Hist.extend, found]
    | some history => obtain ⟨o, ins, d⟩ := history; simp [Hist.extend, found]
  · rename_i differ
    have : (other == processId) = false := by simp [differ]
    unfold Hist.extend
    split
    · simp only [List.lookup_cons, this]
      exact lookup_filter_other hist differ
    · rfl

/-- Extending a process's history by matching inputs keeps histories related. -/
theorem HistRel.extend {ρ : Renaming} {alive : PID → Prop} {hist hist' : Hist} (related : HistRel ρ alive hist hist')
    (processId : PID) {input input' : Input} (matching : InputsMatch ρ input input') :
    HistRel ρ alive (hist.extend processId input) (hist'.extend (ρ.name processId) input') := by
  intro other inside
  rw [lookup_extend, lookup_extend]
  by_cases same : other = processId
  · subst same
    simp only [ite_true]
    have := related other inside
    revert this
    cases hist.lookup other <;> cases hist'.lookup (ρ.name other) <;> simp [renameHistory, eraseHistory]
    rename_i history history'
    intro same₁ same₂
    rw [pushInput_filterMap (renameStep_kinds ρ) (renameStep_dropped ρ),
      pushInput_filterMap eraseStep_kinds eraseStep_dropped]
    simp only [InputsMatch] at matching
    rw [matching]
    refine ⟨same₁, ?_⟩
    cases eraseStep input' <;> simp [same₂]
  · have differ : ρ.name other ≠ ρ.name processId := fun h => same (Renaming.name_inj ρ |>.mp h)
    simp only [same, differ, ite_false]
    exact related other inside

/-- A process's own step keeps histories related, the spawned child's included,
when the inputs it takes in match. -/
theorem HistRel.stepOwn {ρ : Renaming} {alive : PID → Prop} {hist hist' : Hist} (related : HistRel ρ alive hist hist')
    {state state' : State} {tasks tasks' : List (PID × Task Term)} {processId : PID} {task task' : Task Term}
    (found : tasks.lookup processId = some task) (found' : tasks'.lookup (ρ.name processId) = some task')
    (inside : alive processId) (tracked : (hist.lookup processId).isSome)
    (matching : InputsMatch ρ (task.ownInput state processId) (task'.ownInput state' (ρ.name processId)))
    {fresh fresh' : PID → List Input → PID → Bool}
    (agree : ∀ origin inputs digest origin' inputs' digest' child, task.ownInput state processId = .spawn child →
      hist.lookup processId = some (origin, inputs, digest) →
      hist'.lookup (ρ.name processId) = some (origin', inputs', digest') →
      fresh' origin' inputs' (ρ.name child) = fresh origin inputs child)
    (event event' : Event) :
    HistRel ρ (fun other => alive other ∨ task.ownInput state processId = .spawn other)
      (hist.step state tasks (.own processId) event fresh) (hist'.step state' tasks' (.own (ρ.name processId)) event' fresh') := by
  have extended := related.extend processId matching
  have zeroMatch : InputsMatch ρ (.spawn [0]) (.spawn [0]) := by
    simp only [InputsMatch, renameStep, eraseStep, reduceCtorEq, ↓reduceIte, renameInput_spawn, Input.eraseTurns]
    show some (Input.spawn [ρ.number [] 0]) = _
    rw [ρ.zero]
  have extendedZero := related.extend processId zeroMatch
  have here := related processId inside
  simp only [Hist.step, found, found']
  generalize task.ownInput state processId = input at matching extended agree ⊢
  generalize task'.ownInput state' (ρ.name processId) = input' at matching extended ⊢
  intro other alive'
  -- The child, if any, is renamed alike.
  have childRenamed : ∀ child, input = .spawn child → input' = .spawn (ρ.name child) := by
    intro child same
    subst same
    simp only [InputsMatch, renameStep, eraseStep] at matching
    split at matching
    · rename_i h; cases h
    · split at matching
      · cases matching
      · simp only [Option.some.injEq] at matching
        cases input' <;> simp_all [renameInput_spawn, Input.eraseTurns]
  -- And a spawn there is one here.
  have spawned : ∀ child', input' = .spawn child' → ∃ child, input = .spawn child := by
    intro child' same
    subst same
    simp only [InputsMatch, eraseStep, renameStep] at matching
    split at matching
    · simp_all
    · simp only [reduceCtorEq, ite_false, Option.some.injEq] at matching
      cases input <;> simp_all [renameInput_spawn, renameInput_env, renameInput_receive, renameInput_reply,
        renameInput_wait, renameInput_start, renameInput_turn, renameInput_idle, renameInput_canceled,
        Input.eraseTurns] <;> first | exact ⟨_, rfl⟩ | (revert matching; simp [renameInput, Canonical.input])
  by_cases spawning : ∃ child, input = .spawn child
  · obtain ⟨child, rfl⟩ := spawning
    have renamedChild := childRenamed child rfl
    subst renamedChild
    obtain ⟨⟨origin, inputs, digest⟩, found₁⟩ := Option.isSome_iff_exists.mp tracked
    have here' := here
    rw [found₁] at here'
    cases found₂ : hist'.lookup (ρ.name processId) with
    | none => rw [found₂] at here'; cases here'
    | some history' =>
      obtain ⟨origin', inputs', digest'⟩ := history'
      have agreed := agree origin inputs digest origin' inputs' digest' child rfl found₁ found₂
      rw [found₂] at here'
      simp only [Option.map_some, Option.some.injEq, renameHistory, eraseHistory, Prod.mk.injEq] at here'
      simp only [found₁, agreed]
      have differ : other ≠ child → (other == child) = false ∧ (ρ.name other == ρ.name child) = false := by
        intro same
        refine ⟨by simp [same], ?_⟩
        simp only [beq_eq_false_iff_ne, ne_eq, Renaming.name_inj]; exact same
      by_cases isFresh : fresh origin inputs child = true
      · simp only [isFresh, ↓reduceIte]
        by_cases same : other = child
        · subst same
          simp [renameHistory, eraseHistory]
        · simp only [List.lookup_cons, (differ same).1, (differ same).2]
          rcases alive' with alive' | spawned'
          · exact extendedZero other alive'
          · cases spawned'; exact absurd rfl same
      · simp only [isFresh, Bool.false_eq_true, ↓reduceIte]
        by_cases same : other = child
        · subst same
          simp only [List.lookup_cons, beq_self_eq_true, Option.map_some, renameHistory, eraseHistory,
            List.filterMap_cons]
          simp [renameStep, eraseStep, renameInput, Canonical.input, Input.eraseTurns, here']
        · simp only [List.lookup_cons, (differ same).1, (differ same).2]
          rcases alive' with alive' | spawned'
          · exact extended other alive'
          · cases spawned'; exact absurd rfl same
  · have notSpawn : ∀ child', input' ≠ .spawn child' := fun child' same' => spawning (spawned child' same')
    split
    · exact absurd ⟨_, rfl⟩ spawning
    split
    · exact absurd rfl (notSpawn _)
    rcases alive' with alive' | spawned'
    · exact extended other alive'
    · exact absurd ⟨other, spawned'⟩ spawning

/-- Handling a signal keeps histories related when the values the processes
resume with match. -/
theorem HistRel.stepHandle {ρ : Renaming} {alive : PID → Prop} {hist hist' : Hist} (related : HistRel ρ alive hist hist')
    {state state' : State} {tasks tasks' : List (PID × Task Term)} {processId : PID} {task task' : Task Term}
    (found : tasks.lookup processId = some task) (found' : tasks'.lookup (ρ.name processId) = some task')
    (matching : Option.Rel (InputsMatch ρ) (task.handleInput state processId) (task'.handleInput state' (ρ.name processId)))
    (event event' : Event) :
    HistRel ρ alive (hist.step state tasks (.handle processId) event)
      (hist'.step state' tasks' (.handle (ρ.name processId)) event') := by
  unfold Hist.step
  dsimp only
  rw [found, found']
  dsimp only
  revert matching
  generalize task.handleInput state processId = handled
  generalize task'.handleInput state' (ρ.name processId) = handled'
  intro matching
  cases matching with
  | none => exact related
  | some inputs => exact related.extend processId inputs


/-- The key of a configuration renamed is the key of another, erased, when their
states, processes and outcomes are renamed and their histories related. -/
theorem rename_ofMemo {ρ : Renaming} {state state' : State} {tasks tasks' : List (PID × Task Term)}
    {hist hist' : Hist} {finished finished' : Option (Except Exception Term)} {exhausted : Bool}
    (states : state' = ρ.state state) (pids : tasks'.map (·.1) = tasks.map fun entry => ρ.name entry.1)
    (hists : HistRel ρ (fun processId => processId ∈ tasks.map (·.1)) hist hist')
    (finishes : Option.Rel (ExceptRenamed ρ (ResultRenamed.Same ρ)) finished finished') :
    Canonical.rename ρ (Canonical.Key.ofMemo (MemoKey.of state tasks hist finished exhausted)) =
      Canonical.erase (Canonical.Key.ofMemo (MemoKey.of state' tasks' hist' finished' exhausted)) := by
  rw [erase_ofMemo]
  have stateEq : (Canonical.rename ρ (Canonical.Key.ofMemo (MemoKey.of state tasks hist finished exhausted))).state =
      state'.key := by
    rw [rename_state, states]
    exact Canonical.state_ofRenaming ρ state
  have tasksEq : (Canonical.rename ρ (Canonical.Key.ofMemo (MemoKey.of state tasks hist finished exhausted))).tasks =
      tasks'.map fun entry => (entry.1, (hist'.lookup entry.1).map fun history =>
        (history.1, eraseInputs history.2.1)) := by
    rw [rename_tasks]
    simp only [Canonical.Key.ofMemo, MemoKey.of, List.map_map]
    have : tasks'.map (fun entry => (entry.1, (hist'.lookup entry.1).map fun history =>
        (history.1, eraseInputs history.2.1))) =
        (tasks'.map (·.1)).map fun processId => (processId, (hist'.lookup processId).map fun history =>
          (history.1, eraseInputs history.2.1)) := by simp [List.map_map, Function.comp_def]
    rw [this, pids, List.map_map]
    refine List.map_congr_left fun entry mem => ?_
    have related := hists entry.1 (List.mem_map_of_mem mem)
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    revert related
    cases hist.lookup entry.1 <;> cases hist'.lookup (ρ.name entry.1) <;>
      simp [renameHistory, eraseHistory, eraseInputs_filterMap, renameHistory_filterMap]
  have finishedEq : (Canonical.rename ρ (Canonical.Key.ofMemo (MemoKey.of state tasks hist finished exhausted))).finished =
      finished' := by
    simp only [Canonical.rename, Canonical.key, Id.run_bind, Id.run_pure, option_idRun_mapM, Canonical.Key.ofMemo,
      MemoKey.of]
    cases finishes with
    | none => rfl
    | some related =>
      cases related with
      | ok same => simp [same, Canonical.term_ofRenaming]
      | error raised => simp [Canonical.exception_ofRenaming]
  rw [← stateEq, ← tasksEq, ← finishedEq]
  rfl


/-! ### Guards -/

theorem envFits_spec {ρ : Renaming} {owner : PID} {env : Environment} (fits : envFits ρ owner env = true) :
    env.currentPid = owner ∧ ρ.EnvFits owner env := by
  simp only [envFits, Bool.and_eq_true, beq_iff_eq] at fits
  obtain ⟨⟨owned, one⟩, two⟩ := fits
  exact ⟨owned, owned, one, two⟩

theorem inputsFit_spec {ρ : Renaming} {origin : PID} :
    ∀ {owner : PID} {inputs : List Input}, inputsFit ρ origin owner inputs = true → InputsFit ρ origin owner inputs
  | owner, [], fits => by simpa [inputsFit, InputsFit] using fits
  | owner, input :: rest, fits => by
    cases input
    case child => exact inputsFit_spec (owner := owner.dropLast) (by simpa [inputsFit] using fits)
    case env view =>
      simp only [inputsFit, Bool.and_eq_true] at fits
      exact ⟨envFits_spec fits.1, inputsFit_spec fits.2⟩
    case receive view message =>
      simp only [inputsFit, Bool.and_eq_true] at fits
      exact ⟨envFits_spec fits.1, inputsFit_spec fits.2⟩
    all_goals exact ⟨trivial, inputsFit_spec (by simpa [inputsFit] using fits)⟩

/-- Expanding no points renames nothing. -/
theorem expandAt_empty : ∀ n, Canonical.expandAt #[] n = n
  | 0 => rfl
  | n + 1 => by simp [Canonical.expandAt, expandAt_empty n]

theorem expandAt_shift {points : Array Nat} {start : Nat} (shifts : shiftsFrom points start = true) :
    ∀ n, start ≤ n → Canonical.expandAt points (n + 1) = Canonical.expandAt points n + 1 := by
  intro n le
  simp only [Canonical.expandAt]
  by_cases inside : n + 1 < points.size
  · have := List.all_eq_true.mp shifts n (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    rcases this with (less | outside) | consecutive
    · omega
    · omega
    · omega
  · have : points.getD (n + 1) 0 = 0 := by simp [Array.getD, show ¬ n + 1 < points.size from inside]
    omega

private theorem getD_unborn {points : Canonical.Points} {processId : PID} {children child : Nat} {rest : PID}
    (later : children < child)
    (none : (points.keys).all (fun owner => !unborn processId children owner) = true) :
    points.getD (processId ++ child :: rest) #[] = #[] := by
  apply Std.HashMap.getD_eq_fallback
  intro mem
  have := List.all_eq_true.mp none _ (Std.HashMap.mem_keys.mpr mem)
  simp [unborn, later] at this
  rw [List.isPrefixOf_iff_prefix.mpr (List.prefix_append _ _)] at this
  cases this

theorem stateFits_spec {counts numbers : Canonical.Points} {state : StateKey} (fits : stateFits counts numbers state = true)
    (elapsed : PID → Nat → Nat) : (Canonical.expansion counts numbers).Fits (state.state elapsed) := by
  intro processId process mem live
  have checked := List.all_eq_true.mp fits (processId, process) mem
  simp only [live, Option.isSome_none, Bool.false_or, Bool.and_eq_true, List.all_append] at checked
  obtain ⟨⟨counted, numbered⟩, countsUnborn, numbersUnborn⟩ := checked
  refine ⟨fun n le => expandAt_shift counted n le, fun n le => expandAt_shift numbered n le, ?_⟩
  intro child later rest n
  simp only [Canonical.expansion]
  rw [getD_unborn later numbersUnborn, getD_unborn later countsUnborn]
  simp [expandAt_empty]


/-- Renamings that fit an environment, and its renamed environment, compose. -/
theorem EnvFits.comp {first second : Renaming} {owner : PID} {env : Environment}
    (fits : first.EnvFits owner env) (fits' : second.EnvFits (first.name owner) (first.envOf owner env)) :
    (first.comp second).EnvFits owner env := by
  obtain ⟨owned, one, two⟩ := fits
  obtain ⟨-, one', two'⟩ := fits'
  simp only [Renaming.envOf] at one' two'
  refine ⟨owned, ?_, ?_⟩
  · show second.count (first.name owner) (first.count owner (env.refCounter + 1)) =
      second.count (first.name owner) (first.count owner env.refCounter) + 1
    rw [one, one']
  · show second.count (first.name owner) (first.count owner (env.refCounter + 2)) =
      second.count (first.name owner) (first.count owner env.refCounter) + 2
    rw [two, two']

/-- The name of a descendant renamed. -/
theorem name_append_cons (ρ : Renaming) (parent : PID) (child : Nat) (rest : List Nat) :
    ρ.name (parent ++ child :: rest) = ρ.name parent ++ ρ.number parent child :: ρ.namesFrom (parent ++ [child]) rest := by
  have : ∀ (start : PID) (names : List Nat), ρ.namesFrom start (names ++ child :: rest) =
      ρ.namesFrom start names ++ ρ.number (start ++ names) child :: ρ.namesFrom (start ++ names ++ [child]) rest := by
    intro start names
    induction names generalizing start with
    | nil => simp
    | cons n names ih =>
      simp only [List.cons_append, Renaming.namesFrom_cons, ih, List.append_assoc, List.nil_append]
  simpa [Renaming.name] using this [] parent

/-- Renamings that fit a state, and its renamed state, compose. -/
theorem Fits.comp {first second : Renaming} {state : State} (fits : first.Fits state)
    (fits' : second.Fits (first.state state)) : (first.comp second).Fits state := by
  intro processId process mem live
  obtain ⟨counts, numbers, unborn⟩ := fits processId process mem live
  have mem' : (first.name processId, first.process processId process) ∈ (first.state state).processes :=
    Renaming.mem_sortRecords.mpr (List.mem_map.mpr ⟨_, mem, rfl⟩)
  obtain ⟨counts', numbers', unborn'⟩ := fits' _ _ mem' (by simp [Renaming.process, live])
  simp only [Renaming.process] at counts' numbers' unborn'
  refine ⟨fun n le => ?_, fun n le => ?_, fun child later rest n => ?_⟩
  · show second.count (first.name processId) (first.count processId (n + 1)) =
      second.count (first.name processId) (first.count processId n) + 1
    rw [counts n le, counts' _ ((Renaming.count_le_iff first processId).mpr le)]
  · show second.number (first.name processId) (first.number processId (n + 1)) =
      second.number (first.name processId) (first.number processId n) + 1
    -- Past the counter, the first renaming shifts, past the renamed counter.
    refine (numbers n le).symm ▸ numbers' _ ?_
    unfold Renaming.nextFree
    split
    · exact Nat.zero_le _
    · rename_i renamedSome
      have some : process.children ≠ 0 := fun none => renamedSome (by simp [Renaming.renameChildren, none])
      have past : process.children + 1 ≤ n := by
        have := le; unfold Renaming.nextFree at this; simp only [some, ↓reduceIte] at this; exact this
      have := first.number_past numbers (n - (process.children + 1))
      rw [Nat.add_sub_cancel' past] at this
      have next := first.renameChildren_next numbers
      omega
  · obtain ⟨same, sameCount⟩ := unborn child later rest n
    have shifted := first.number_past numbers (child - (process.children + 1))
    rw [Nat.add_sub_cancel' later] at shifted
    have next := first.renameChildren_next numbers
    have later' : Renaming.renameChildren first processId process.children < first.number processId child := by
      omega
    have named := name_append_cons first processId child rest
    obtain ⟨renamedSame, renamedCount⟩ := unborn' _ later' (first.namesFrom (processId ++ [child]) rest) n
    refine ⟨?_, ?_⟩
    · show second.number (first.name (processId ++ child :: rest)) (first.number (processId ++ child :: rest) n) = n
      rw [same, named, renamedSame]
    · show second.count (first.name (processId ++ child :: rest)) (first.count (processId ++ child :: rest) n) = n
      rw [sameCount, named, renamedCount]

theorem tasksFit_spec {ρ : Renaming} {key : Canonical.Key} (fit : tasksFit ρ key = true) :
    ∀ entry ∈ key.tasks, ∃ origin inputs, entry.2 = some (origin, inputs) ∧ InputsFit ρ origin entry.1 inputs ∧
      ∀ input ∈ inputs, input.eraseTurns = input ∧ input ≠ .wait (.choose []) := by
  intro entry mem
  have := (List.all_eq_true.mp fit) entry mem
  obtain ⟨processId, history⟩ := entry
  cases history with
  | none => simp at this
  | some history =>
    obtain ⟨origin, inputs⟩ := history
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
    exact ⟨origin, inputs, rfl, inputsFit_spec this.1, fun input mem => this.2 input mem⟩

theorem fixesFit_spec {ρ : Renaming} {fixed : List (PID × Nat)} (fit : fixesFit ρ fixed = true) :
    ∀ entry ∈ fixed, ∀ n ≤ entry.2, ρ.count entry.1 n = n := by
  intro entry mem n le
  have := (List.all_eq_true.mp fit) entry mem
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at this
  exact this n (Nat.lt_succ_of_le le)

/-- What `keyGuards` checks of a key. -/
theorem keyGuards_spec {counts numbers : Canonical.Points} {fixed : List (PID × Nat)} {key : Canonical.Key}
    (guarded : keyGuards counts numbers fixed key = true) (elapsed : PID → Nat → Nat) :
    (Canonical.expansion counts numbers).Fits (key.state.state elapsed) ∧
    (∀ entry ∈ key.tasks, ∃ origin inputs, entry.2 = some (origin, inputs) ∧
      InputsFit (Canonical.expansion counts numbers) origin entry.1 inputs ∧
      ∀ input ∈ inputs, input.eraseTurns = input ∧ input ≠ .wait (.choose [])) ∧
    (∀ entry ∈ fixed, ∀ n ≤ entry.2, (Canonical.expansion counts numbers).count entry.1 n = n) ∧
    (∀ n, (Canonical.expansion counts numbers).number [] n = n) ∧ (key.state.state elapsed).RefsSorted := by
  simp only [keyGuards, Bool.and_eq_true] at guarded
  obtain ⟨⟨⟨⟨timed, stated⟩, histories⟩, fixes⟩, rooted⟩ := guarded
  exact ⟨stateFits_spec stated elapsed, tasksFit_spec histories, fixesFit_spec fixes,
    expandAt_rootFixed rooted, refsSorted_spec timed elapsed⟩

/-! ### Keys and histories -/

/-- A history as keys hold it spawns its children where the history did. -/
theorem childrenSpawned_erase (elapsed : PID → Nat → Nat) {rootR root : Task Term} (rootBelow : Rebuilt rootR root) :
    ∀ {inputs : List Input}, Settles elapsed rootR inputs → ChildrenSpawned elapsed root (eraseInputs inputs)
  | [], _ => trivial
  | input :: rest, ⟨settles, _, _, _, spawning⟩ => by
    have previous := childrenSpawned_erase elapsed rootBelow settles
    by_cases dropped : input = .wait (.choose [])
    · have : eraseInputs (input :: rest) = eraseInputs rest := by simp [eraseInputs, dropped]
      rw [this]; exact previous
    · have kept : eraseInputs (input :: rest) = input.eraseTurns :: eraseInputs rest := by
        simp [eraseInputs, dropped]
      rw [kept]
      by_cases child : input = .child
      · subst child
        refine ⟨previous, ?_⟩
        have below := replayAll_below elapsed rootBelow settles
        have parent := spawning rfl
        revert below parent
        generalize replayAll elapsed rootR rest = task
        generalize replayAll elapsed root (eraseInputs rest) = task'
        intro below parent
        cases parent with
        | mk =>
          cases below with
          | same => exact ⟨_, _, _, _, _, _, rfl⟩
      · cases input <;> first | exact absurd rfl child | exact previous

/-- The histories a key's processes are rebuilt with relate to those of a
configuration whose key, erased, is the key renamed. -/
theorem histRel_of_entries (ρ : Renaming) (elapsed : PID → Nat → Nat) {roots : List (PID × Task Term)} {hist : Hist} :
    ∀ {keyTasks : List (PID × Option (PID × List Input))} {tasks : List (PID × Task Term)} {entries},
      keyTasks.mapM (entryOf elapsed roots) = some entries →
      (keyTasks.map fun (processId, history?) => (ρ.name processId, history?.map fun (origin, inputs) =>
          (ρ.name origin, (inputs.filter (· != .wait (.choose []))).map (renameInput ρ)))) =
        tasks.map (fun entry => (entry.1, (hist.lookup entry.1).map fun history =>
          (history.1, eraseInputs history.2.1))) →
      HistRel ρ (fun processId => processId ∈ keyTasks.map (·.1)) (entries.map (·.2)) hist
  | [], _, _, _, _ => fun _ inside => by simp at inside
  | (processId, history?) :: rest, tasks, entries, found, same => by
    cases tasks with
    | nil => simp at same
    | cons head tail =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at same
      obtain ⟨⟨named, histories⟩, same⟩ := same
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at found
      cases history? with
      | none => simp [entryOf] at found
      | some history =>
        obtain ⟨origin, inputs⟩ := history
        cases rootFound : roots.lookup origin with
        | none => simp [entryOf, rootFound] at found
        | some root =>
          cases restFound : rest.mapM (entryOf elapsed roots) with
          | none => simp [entryOf, rootFound, restFound] at found
          | some restEntries =>
            simp only [entryOf, rootFound, restFound, Option.map_some, Option.bind_some, Option.some.injEq] at found
            subst found
            have previous := histRel_of_entries ρ elapsed restFound same
            intro other inside
            simp only [List.map_cons, List.mem_cons] at inside
            by_cases here : other = processId
            · subst here
              simp only [List.map_cons, List.lookup_cons, beq_self_eq_true, Option.map_some]
              rw [named]
              revert histories
              cases hist.lookup head.1 <;>
                simp [renameHistory, eraseHistory, renameHistory_filterMap, eraseInputs_filterMap]
            · have differ : (other == processId) = false := by simp [here]
              simp only [List.map_cons, List.lookup_cons, differ]
              exact previous other (inside.resolve_left here)

/-! ### Fitting after a step -/

theorem countersKept_unchanged (state : StateKey) : Canonical.CountersKept Canonical.Names.unchanged state :=
  fun entry _ => by
    by_cases zero : entry.2.children = 0
    · exact .inl zero
    · right; show 2 ≤ entry.2.children + 1; omega

/-- Renaming a key erased is renaming it, as renaming erases too. -/
theorem rename_erase (ρ : Renaming) (key : Canonical.Key) :
    Canonical.rename ρ (Canonical.erase key) = Canonical.rename ρ key := by
  have : Canonical.Names.unchanged.comp (Canonical.ofRenaming ρ) = Canonical.ofRenaming ρ := rfl
  have keys : Id.run (Canonical.key (Canonical.ofRenaming ρ) (Id.run (Canonical.key Canonical.Names.unchanged key))) =
      Id.run (Canonical.key (Canonical.ofRenaming ρ) key) := by
    rw [Canonical.key_comp _ _ _ (countersKept_unchanged _), this]
  simp only [Canonical.rename, Canonical.erase]
  rw [show (Canonical.key ⟨pure, pure, fun _ => pure, fun _ => pure⟩ key : Id Canonical.Key) =
    Canonical.key Canonical.Names.unchanged key from rfl, keys]

/-- The state of a key renamed, with the time elapsed, when it does not depend
on the process, is the state of the configuration whose key it is. -/
theorem state_of_rename {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count) {τ : Renaming} {key : Canonical.Key}
    {state : State} {tasks : List (PID × Task Term)} {hist : Hist} {finished : Option (Except Exception Term)}
    {exhausted : Bool} (renamed : Canonical.rename τ key =
      Canonical.erase (Canonical.Key.ofMemo (MemoKey.of state tasks hist finished exhausted)))
    (within : state.elapsed = elapsed) : τ.state (key.state.state elapsed) = state := by
  have states := congrArg Canonical.Key.state renamed
  rw [rename_state, erase_ofMemo] at states
  simp only at states
  rw [← renameState_key elapsed ignores, states, ← within]
  rfl

/-- The parent of a renamed process is the renamed parent. -/
theorem namesFrom_dropLast (ρ : Renaming) : ∀ (parent : PID) (names : List Nat),
    ρ.namesFrom parent names.dropLast = (ρ.namesFrom parent names).dropLast
  | _, [] => rfl
  | _, [_] => rfl
  | parent, n :: m :: rest => by
    simp only [List.dropLast_cons_cons, Renaming.namesFrom_cons]
    rw [namesFrom_dropLast ρ (parent ++ [n]) (m :: rest)]
    simp [Renaming.namesFrom_cons]

theorem name_dropLast (ρ : Renaming) (names : List Nat) : ρ.name names.dropLast = (ρ.name names).dropLast :=
  namesFrom_dropLast ρ [] names

/-- Renamings that fit a history, and the history renamed, compose. -/
theorem InputsFit.comp {first second : Renaming} {origin : PID} :
    ∀ {owner : PID} {inputs : List Input}, InputsFit first origin owner inputs →
      InputsFit second (first.name origin) (first.name owner) (inputs.map (renameInput first)) →
      InputsFit (first.comp second) origin owner inputs
  | owner, [], fits, _ => fits
  | owner, input :: rest, fits, fits' => by
    cases input
    case child =>
      have renamedChild : renameInput first .child = .child := rfl
      simp only [List.map_cons, renamedChild, InputsFit] at fits fits' ⊢
      rw [← name_dropLast] at fits'
      exact InputsFit.comp fits fits'
    case env view =>
      simp only [List.map_cons, renameInput_env, InputsFit, InputFits] at fits fits' ⊢
      obtain ⟨⟨owned, envFits⟩, restFits⟩ := fits
      obtain ⟨⟨-, envFits'⟩, restFits'⟩ := fits'
      subst owned
      exact ⟨⟨rfl, EnvFits.comp envFits envFits'⟩, InputsFit.comp restFits restFits'⟩
    case receive view message =>
      simp only [List.map_cons, renameInput_receive, InputsFit, InputFits] at fits fits' ⊢
      obtain ⟨⟨owned, envFits⟩, restFits⟩ := fits
      obtain ⟨⟨-, envFits'⟩, restFits'⟩ := fits'
      subst owned
      exact ⟨⟨rfl, EnvFits.comp envFits envFits'⟩, InputsFit.comp restFits restFits'⟩
    all_goals
      simp only [List.map_cons, renameInput_reply, renameInput_wait, renameInput_spawn, renameInput_start,
        renameInput_turn, renameInput_idle, renameInput_canceled, InputsFit, InputFits] at fits fits' ⊢
      first
        | exact ⟨trivial, InputsFit.comp fits.2 fits'.2⟩
        | exact ⟨trivial, InputsFit.comp fits.2 fits'⟩
        | exact ⟨trivial, InputsFit.comp fits fits'⟩

/-- Erasing a history keeps what it read. -/
theorem InputsFit.erase {ρ : Renaming} {origin : PID} :
    ∀ {owner : PID} {inputs : List Input}, InputsFit ρ origin owner inputs →
      InputsFit ρ origin owner (eraseInputs inputs)
  | owner, [], fits => fits
  | owner, input :: rest, fits => by
    by_cases dropped : input = .wait (.choose [])
    · subst dropped
      have : eraseInputs (.wait (.choose []) :: rest) = eraseInputs rest := by simp [eraseInputs]
      rw [this]
      exact InputsFit.erase (by simpa [InputsFit] using fits.2)
    · have kept : eraseInputs (input :: rest) = input.eraseTurns :: eraseInputs rest := by
        simp [eraseInputs, dropped]
      rw [kept]
      cases input
      case child => exact InputsFit.erase (owner := owner.dropLast) fits
      case env view => exact ⟨fits.1, InputsFit.erase fits.2⟩
      case receive view message => exact ⟨fits.1, InputsFit.erase fits.2⟩
      all_goals exact ⟨trivial, InputsFit.erase fits.2⟩

/-- The inputs a loop's later turns go on from fit as the history does. -/
theorem InputsFit.anchor {ρ : Renaming} {origin : PID} :
    ∀ {owner : PID} {inputs anchor : List Input}, InputsFit ρ origin owner inputs → anchorOf inputs = some anchor →
      InputsFit ρ origin owner anchor
  | _, [], _, _, found => by simp [anchorOf] at found
  | owner, input :: rest, anchor, fits, found => by
    cases input
    case child => simp [anchorOf] at found
    case turn =>
      simp only [anchorOf, Option.some.injEq] at found; subst found; exact fits.2
    case idle =>
      simp only [anchorOf, Option.some.injEq] at found; subst found; exact fits.2
    case start =>
      simp only [anchorOf, Option.some.injEq] at found; subst found; exact fits
    all_goals
      simp only [anchorOf] at found
      exact InputsFit.anchor fits.2 found

/-- Taking in an input that fits keeps a history fitting. -/
theorem InputsFit.push {ρ : Renaming} {origin owner : PID} {inputs : List Input} {input : Input}
    (fits : InputsFit ρ origin owner inputs) (fits' : InputFits ρ owner input) (notChild : input ≠ .child) :
    InputsFit ρ origin owner (pushInput input inputs) := by
  cases input
  case child => exact absurd rfl notChild
  case turn =>
    simp only [pushInput]
    refine ⟨trivial, ?_⟩
    cases found : anchorOf inputs with
    | none => exact fits
    | some anchor => exact fits.anchor found
  case idle =>
    simp only [pushInput]
    refine ⟨trivial, ?_⟩
    cases found : anchorOf inputs with
    | none => exact fits
    | some anchor => exact fits.anchor found
  all_goals exact ⟨fits', fits⟩

/-- What a live process takes in at its own step fits a renaming that fits the state. -/
theorem ownInput_fits {ρ : Renaming} {state : State} (fits : ρ.Fits state) {processId : PID}
    (alive : state.alive processId) {α : Type} (task : Task α) :
    InputFits ρ processId (task.ownInput state processId) := by
  rcases task with ⟨computation, finish, wait, loop⟩
  cases computation <;> simp only [Task.ownInput]
  case get => exact ⟨rfl, ρ.view_fits fits alive⟩
  case receive =>
    split
    · exact ⟨rfl, ρ.view_fits fits alive⟩
    · trivial
  case request =>
    repeat' split
    all_goals first | trivial | (unfold Loop.input; split <;> trivial)
  all_goals trivial

/-- A process spawns the child its counter gives next. -/
theorem ownInput_spawn_child {α : Type} {state : State} {processId child : PID} {task : Task α}
    (spawned : task.ownInput state processId = .spawn child) :
    child = processId ++ [(state.process processId).children + 1] := by
  rcases task with ⟨computation, finish, wait, loop⟩
  cases computation <;> simp only [Task.ownInput] at spawned
  case schedule options body next =>
    simp only [Input.spawn.injEq] at spawned
    subst spawned
    simp [State.spawnWith, Kernel.append_eq]
  case receive => split at spawned <;> cases spawned
  case request =>
    repeat' split at spawned
    all_goals first | cases spawned | (unfold Loop.input at spawned; split at spawned <;> cases spawned)
  all_goals cases spawned

/-- A child a process spawns is its own child. -/
theorem ownInput_spawn_parent {α : Type} {state : State} {processId child : PID} {task : Task α}
    (spawned : task.ownInput state processId = .spawn child) : child.dropLast = processId := by
  rcases task with ⟨computation, finish, wait, loop⟩
  cases computation <;> simp only [Task.ownInput] at spawned
  case schedule options body next =>
    simp only [Input.spawn.injEq] at spawned
    subst spawned
    simp [State.spawnWith, Kernel.append_eq]
  case receive => split at spawned <;> cases spawned
  case request =>
    repeat' split at spawned
    all_goals first | cases spawned | (unfold Loop.input at spawned; split at spawned <;> cases spawned)
  all_goals cases spawned

/-- Taking in an input that fits keeps histories fitting. -/
theorem HistFits.extend {ρ : Renaming} {alive : PID → Prop} {hist : Hist} (fits : HistFits ρ alive hist)
    {processId : PID} {input : Input} (fits' : InputFits ρ processId input) (notChild : input ≠ .child) :
    HistFits ρ alive (hist.extend processId input) := by
  intro other inside
  obtain ⟨origin, inputs, digest, found, fitting⟩ := fits other inside
  rw [lookup_extend]
  split
  · rename_i same; subst same
    rw [found]
    exact ⟨origin, _, _, rfl, fitting.push fits' notChild⟩
  · exact ⟨origin, inputs, digest, found, fitting⟩

/-- A process's own step keeps histories fitting, the child's included. -/
theorem HistFits.stepOwn {ρ : Renaming} {alive : PID → Prop} {hist : Hist} (fits : HistFits ρ alive hist)
    {state : State} {tasks : List (PID × Task Term)} {processId : PID} {task : Task Term}
    (found : tasks.lookup processId = some task) (inside : alive processId)
    (fits' : InputFits ρ processId (task.ownInput state processId)) (notChild : task.ownInput state processId ≠ .child)
    (event : Event) (fresh : PID → List Input → PID → Bool) :
    HistFits ρ (fun other => alive other ∨ task.ownInput state processId = .spawn other)
      (hist.step state tasks (.own processId) event fresh) := by
  have extended := fits.extend fits' notChild
  have extendedZero := fits.extend (processId := processId) (input := .spawn [0]) trivial (fun same => by cases same)
  obtain ⟨origin, inputs, digest, history, fitting⟩ := fits processId inside
  have parent : ∀ child, task.ownInput state processId = .spawn child → child.dropLast = processId :=
    fun _ spawned => ownInput_spawn_parent spawned
  simp only [Hist.step, found]
  generalize task.ownInput state processId = input at fits' notChild extended parent ⊢
  intro other alive'
  by_cases spawning : ∃ child, input = .spawn child
  · obtain ⟨child, rfl⟩ := spawning
    simp only [history]
    by_cases isFresh : fresh origin inputs child = true
    · simp only [isFresh, ↓reduceIte]
      by_cases same : other = child
      · subst same
        simp only [List.lookup_cons, beq_self_eq_true]
        exact ⟨other, [], _, rfl, rfl⟩
      · have differ : (other == child) = false := by simp [same]
        simp only [List.lookup_cons, differ]
        rcases alive' with alive' | spawned'
        · exact extendedZero other alive'
        · cases spawned'; exact absurd rfl same
    simp only [isFresh, Bool.false_eq_true, ↓reduceIte]
    by_cases same : other = child
    · subst same
      simp only [List.lookup_cons, beq_self_eq_true]
      refine ⟨origin, _, _, rfl, ?_⟩
      show InputsFit ρ origin other.dropLast inputs
      rw [parent other rfl]
      exact fitting
    · have differ : (other == child) = false := by simp [same]
      simp only [List.lookup_cons, differ]
      rcases alive' with alive' | spawned'
      · exact extended other alive'
      · cases spawned'; exact absurd rfl same
  · split
    · exact absurd ⟨_, rfl⟩ spawning
    · rcases alive' with alive' | spawned'
      · exact extended other alive'
      · exact absurd ⟨other, spawned'⟩ spawning

/-- A renaming that fits a state fits it after any step its live processes take. -/
theorem fits_step {ρ : Renaming} {state : State} {tasks : List (PID × Task Term)}
    {finished : Option (Except Exception Term)} (fits : ρ.Fits state) (alive : ∀ entry ∈ tasks, state.alive entry.1)
    {event : Event} {next : State} {tasks' : List (PID × Task Term)} {finished' : Option (Except Exception Term)}
    {exhausted' : Bool} (step : Step (.running state tasks finished false) event (.running next tasks' finished' exhausted')) :
    ρ.Fits next :=
  ρ.fits_grows fits (Grows.successors state alive (event, _) step next tasks' finished' exhausted' rfl)

/-! ### Histories across a step -/

/-- The processes after a step are those before, or a child a process spawned
at its own step. -/
theorem step_pids {α : Type} {state : State} {tasks : List (PID × Task α)} {finished : Option (Except Exception α)}
    {key : Key} {event : Event} {next : Config α} {forced : Bool}
    (mem : (key, event, next, forced) ∈ (Config.running state tasks finished false).taggedSteps) :
    ∀ entry ∈ next.tasks, entry.1 ∈ tasks.map (·.1) ∨
      ∃ processId task, key = .own processId ∧ (processId, task) ∈ tasks ∧ task.ownInput state processId = .spawn entry.1 := by
  simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
    Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
    Prod.mk.injEq] at mem
  have kept : ∀ (before after : List (PID × Task α)) (transition : Transition α) (processId : PID) (task : Task α),
      (before, (processId, task), after) ∈ splits tasks →
      (∀ entry ∈ transition.tasks, entry.1 = processId ∨ (key = .own processId ∧ task.ownInput state processId = .spawn entry.1)) →
      ∀ entry ∈ (transition.apply before after finished false).tasks, entry.1 ∈ tasks.map (·.1) ∨
        ∃ processId task, key = .own processId ∧ (processId, task) ∈ tasks ∧ task.ownInput state processId = .spawn entry.1 := by
    intro before after transition processId task split own entry inside
    have shape := eq_of_mem_splits split
    unfold Transition.apply at inside
    split at inside
    · simp [Config.tasks] at inside
    · simp only [Config.tasks, Kernel.append_eq, List.mem_append] at inside
      rcases inside with (inside | inside) | inside
      · exact .inl (List.mem_map.mpr ⟨entry, by rw [shape]; simp [inside], rfl⟩)
      · rcases own entry inside with same | ⟨keyed, spawned⟩
        · exact .inl (List.mem_map.mpr ⟨(processId, task), by rw [shape]; simp, same.symm⟩)
        · exact .inr ⟨processId, task, keyed, by rw [shape]; simp, spawned⟩
      · exact .inl (List.mem_map.mpr ⟨entry, by rw [shape]; simp [inside], rfl⟩)
  rcases mem with ((((⟨⟨before, ⟨processId, task⟩, after⟩, split, (own | choose) | handle⟩ |
    ⟨⟨processId, _⟩, -, (link | phase) | release⟩) | ⟨⟨processId, task⟩, -, unpark⟩) |
    ⟨timer, -, rfl, rfl, rfl, -⟩) | ⟨update, -, rfl, rfl, rfl, -⟩)
  · obtain ⟨transition, possible, rfl, rfl, rfl, -⟩ := own
    refine kept before after transition processId task split fun entry inside => ?_
    rcases Task.own_replay possible entry inside with ⟨same, -⟩ | ⟨-, spawned, -⟩
    · exact .inl same
    · exact .inr ⟨rfl, (Task.ownInput_spawn possible).mpr spawned⟩
  · obtain ⟨⟨transition, index⟩, possible, rfl, rfl, rfl, -⟩ := choose
    obtain ⟨domain, next, value, -, -, tasks'⟩ := Task.choices_index possible
    refine kept before after transition processId task split fun entry inside => ?_
    rw [tasks'] at inside
    simp only [List.mem_singleton] at inside
    subst inside
    exact .inl rfl
  · obtain ⟨transition, possible, rfl, rfl, rfl, -⟩ := handle
    refine kept before after transition processId task split fun entry inside => ?_
    exact .inl (Task.handle_replay possible entry inside).1
  · obtain ⟨target, -, found⟩ := link
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨_, -, rfl, rfl, rfl, -⟩ := found
    exact fun entry inside => .inl (List.mem_map_of_mem inside)
  · split at phase
    · simp only [List.mem_singleton, Prod.mk.injEq] at phase
      obtain ⟨rfl, rfl, rfl, -⟩ := phase
      exact fun entry inside => .inl (List.mem_map_of_mem inside)
    · simp at phase
  · obtain ⟨reference, -, found⟩ := release
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨_, -, rfl, rfl, rfl, -⟩ := found
    exact fun entry inside => .inl (List.mem_map_of_mem inside)
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at unpark
    obtain ⟨_, -, rfl, rfl, rfl, -⟩ := unpark
    exact fun entry inside => .inl (List.mem_map_of_mem inside)
  · exact fun entry inside => .inl (List.mem_map_of_mem inside)
  · exact fun entry inside => .inl (List.mem_map_of_mem inside)

/-- Looking up related lists, keyed by an injective map, finds related values. -/
theorem ListRel.lookup {β γ : Type 1} {entries : PID × β → PID × γ → Prop} {related : PID → β → γ → Prop}
    {f : PID → PID} (injective : ∀ p q, f p = f q → p = q)
    (conv : ∀ entry entry', entries entry entry' → entry'.1 = f entry.1 ∧ related entry.1 entry.2 entry'.2)
    (processId : PID) :
    ∀ {l : List (PID × β)} {l' : List (PID × γ)}, ListRel entries l l' →
      Option.Rel (related processId) (l.lookup processId) (l'.lookup (f processId))
  | [], [], .nil => .none
  | (p, x) :: _, (p', y) :: _, .cons head rest => by
    obtain ⟨same, rel⟩ := conv _ _ head
    simp only at same rel
    subst same
    simp only [List.lookup_cons]
    by_cases equal : processId = p
    · subst equal
      simp only [beq_self_eq_true]
      exact .some rel
    · have differ : (processId == p) = false := by simp [equal]
      have differ' : (f processId == f p) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h => equal (injective _ _ h)
      simp only [differ, differ']
      exact ListRel.lookup injective conv processId rest

/-- Inputs match when renaming one gives the other with its turns erased. -/
theorem inputsMatch_of {ρ : Renaming} {input input' : Input} (same : renameInput ρ input = input'.eraseTurns) :
    InputsMatch ρ input input' := by
  simp only [InputsMatch, renameStep, eraseStep]
  by_cases waiting : input = .wait (.choose [])
  · subst waiting
    rw [renameInput_wait] at same
    have waiting' : input' = .wait (.choose []) := by
      cases input' <;> simp_all [Input.eraseTurns, Renaming.wait]
    simp [waiting']
  · have waiting' : input' ≠ .wait (.choose []) := by
      rintro rfl
      exact waiting (Canonical.input_choose_nil (Canonical.ofRenaming ρ) (by simpa [Input.eraseTurns, renameInput] using same))
    simp [waiting, waiting', same]

/-- The value a process waiting for a choice is given at an index. -/
def choiceOf (task : Task Term) (index : Nat) : Option Term :=
  match task.wait with
  | some (.choose domain, _) => domain[index]?
  | _ => none

theorem step_choose (hist : Hist) (state : State) (tasks : List (PID × Task Term)) (processId : PID) (index : Nat)
    (event : Event) (fresh : PID → List Input → PID → Bool) :
    hist.step state tasks (.choose processId index) event fresh =
      match (tasks.lookup processId).bind fun task => choiceOf task index with
      | some value => hist.extend processId (.reply value)
      | none => hist := by
  simp only [Hist.step]
  cases tasks.lookup processId with
  | none => rfl
  | some task =>
    simp only [Option.bind_some, choiceOf]
    split <;> rename_i heq <;> simp only [heq] <;> split <;> simp_all

theorem choiceOf_rename {ρ : Renaming} {owner : PID} {outcome : Term → Term → Prop} {task task' : Task Term}
    (renamed : TaskRenamed ρ owner outcome task task') (index : Nat) :
    choiceOf task' index = (choiceOf task index).map (Term.rename ρ) := by
  obtain ⟨related, -, -, waits, -⟩ := renamed
  unfold choiceOf
  revert waits
  generalize task.wait = wait
  generalize task'.wait = wait'
  intro waits
  cases waits with
  | none => rfl
  | some same =>
    rename_i waiting waiting'
    obtain ⟨w, next⟩ := waiting
    obtain ⟨w', next'⟩ := waiting'
    obtain ⟨rfl, -⟩ := same
    cases w <;> simp [Renaming.wait]

theorem choiceOf_rebuilt {counts : Counts} {task task' : Task Term} (rebuilt : TaskBelow counts task task')
    (index : Nat) :
    choiceOf task index = choiceOf task' index := by
  have fresh := rebuilt.fresh
  have below := rebuilt
  cases below with
  | @same β computation finish wait loop loop' loops =>
    simp only [choiceOf]
    rcases wait with _ | ⟨w, n⟩
    · rfl
    · cases w <;> rfl
  | @idle β finish loop loop' next wait wait' computation' waits =>
    have fresh' := fresh (.mk waits)
    simp only at fresh'
    have left : choiceOf ⟨Result.request (.choose []) next, finish, wait, loop⟩ index = none := by
      rcases waits with rfl | rfl <;> simp [choiceOf]
    rw [left]
    rcases fresh' with rfl | ⟨next', rfl⟩ <;> simp [choiceOf]

/-- Renaming an input erases its turns. -/
theorem eraseTurns_renameInput (ρ : Renaming) (input : Input) :
    (renameInput ρ input).eraseTurns = renameInput ρ input := by
  cases input <;> rfl

theorem mem_of_lookup {β : Type u} : ∀ {l : List (PID × β)} {processId : PID} {value : β},
    l.lookup processId = some value → (processId, value) ∈ l
  | [], _, _, found => by simp at found
  | (p, x) :: rest, processId, value, found => by
    simp only [List.lookup_cons] at found
    split at found
    · rename_i same
      simp only [beq_iff_eq] at same
      subst same
      cases found
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup found)

theorem HistRel.mono {ρ : Renaming} {alive alive' : PID → Prop} {hist hist' : Hist}
    (related : HistRel ρ alive hist hist') (sub : ∀ processId, alive' processId → alive processId) :
    HistRel ρ alive' hist hist' := fun processId inside => related processId (sub processId inside)

/-! #### Children that start fresh

Histories of the closure's configurations and of the run's take the same
decisions to start a child fresh (`Fixed.fresh`), as renamings keep the ghosts'
inputs and are one to one on erased inputs, and the root's next child keeps its
number. -/

theorem renameInput_eraseTurns (ρ : Renaming) (input : Input) :
    renameInput ρ input.eraseTurns = renameInput ρ input := by
  cases input <;> simp [Input.eraseTurns, renameInput_start, renameInput_turn, renameInput_idle]

theorem eraseTurns_idem (input : Input) : input.eraseTurns.eraseTurns = input.eraseTurns := by
  cases input <;> rfl

theorem filterMap_renameStep (ρ : Renaming) :
    ∀ inputs : List Input, inputs.filterMap (renameStep ρ) = (inputs.filterMap eraseStep).map (renameInput ρ)
  | [] => rfl
  | input :: rest => by
    by_cases wait : input = .wait (.choose [])
    · simp [renameStep, eraseStep, wait, filterMap_renameStep ρ rest]
    · simp [renameStep, eraseStep, wait, filterMap_renameStep ρ rest, renameInput_eraseTurns]

theorem map_renameInput_injective (ρ : Renaming) :
    ∀ {a b : List Input}, (∀ x ∈ a, x.eraseTurns = x) → (∀ x ∈ b, x.eraseTurns = x) →
      a.map (renameInput ρ) = b.map (renameInput ρ) → a = b
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, same => by cases same
  | _ :: _, [], _, _, same => by cases same
  | x :: xs, y :: ys, erasedA, erasedB, same => by
    simp only [List.map_cons, List.cons.injEq] at same
    rw [renameInput_injective ρ (erasedA x List.mem_cons_self) (erasedB y List.mem_cons_self) same.1,
      map_renameInput_injective ρ (fun z inside => erasedA z (List.mem_cons_of_mem _ inside))
        (fun z inside => erasedB z (List.mem_cons_of_mem _ inside)) same.2]

/-- A history renamed is a ghost's inputs, which renaming keeps, exactly when
it is, erased. -/
theorem renamed_eq_ghost (ρ : Renaming) {ghost inputs : List Input} (kept : ghost.map (renameInput ρ) = ghost)
    (erased : ∀ input ∈ ghost, input.eraseTurns = input) :
    (inputs.filterMap (renameStep ρ) = ghost) ↔ (inputs.filterMap eraseStep = ghost) := by
  rw [filterMap_renameStep]
  constructor
  · intro same
    conv at same => rhs; rw [← kept]
    refine map_renameInput_injective ρ (fun x inside => ?_) erased same
    obtain ⟨original, -, found⟩ := List.mem_filterMap.mp inside
    simp only [eraseStep] at found
    split at found
    · cases found
    · simp only [Option.some.injEq] at found
      rw [← found, eraseTurns_idem]
  · intro same
    rw [same, kept]

/-! #### Ghost inputs every renaming keeps

A traversal by `keptNames` that finds every name keeps the input as it is
under every renaming the closure search uses. -/

section Kept

variable {check : Canonical.Names Option} {names : Canonical.Names Id}

mutual
theorem term_keeps (keeps : NamesKept check names) : ∀ (t t' : Term), Canonical.term check t = some t' →
    t' = t ∧ Id.run (Canonical.term names t) = t
  | .function _ _ _ _ ⟨captures⟩, t', found => by
    simp only [Canonical.term, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found ⊢
    obtain ⟨captures', inner, rfl⟩ := found
    obtain ⟨rfl, same⟩ := terms_keeps keeps captures captures' inner
    refine ⟨?_, ?_⟩ <;> first | trivial | rfl | (simp only [Id.run] at *; simp only [*]) | (simp only [Id.run] at *; simp only [*]; rfl)
  | .tuple ⟨elements⟩, t', found => by
    simp only [Canonical.term, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found ⊢
    obtain ⟨elements', inner, rfl⟩ := found
    obtain ⟨rfl, same⟩ := terms_keeps keeps elements elements' inner
    refine ⟨?_, ?_⟩ <;> first | trivial | rfl | (simp only [Id.run] at *; simp only [*]) | (simp only [Id.run] at *; simp only [*]; rfl)
  | .map entries, t', found => by
    simp only [Canonical.term, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found ⊢
    obtain ⟨entries', inner, rfl⟩ := found
    obtain ⟨rfl, same⟩ := pairs_keeps keeps entries entries' inner
    refine ⟨?_, ?_⟩ <;> first | trivial | rfl | (simp only [Id.run] at *; simp only [*]) | (simp only [Id.run] at *; simp only [*]; rfl)
  | .cons head tail, t', found => by
    simp only [Canonical.term, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found ⊢
    obtain ⟨head', inner, tail', inner', rfl⟩ := found
    obtain ⟨rfl, same⟩ := term_keeps keeps head head' inner
    obtain ⟨rfl, same'⟩ := term_keeps keeps tail tail' inner'
    refine ⟨?_, ?_⟩ <;> first | trivial | rfl | (simp only [Id.run] at *; simp only [*]) | (simp only [Id.run] at *; simp only [*]; rfl)
  | .reference r, t', found => by
    simp only [Canonical.term, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found ⊢
    obtain ⟨r', inner, rfl⟩ := found
    obtain ⟨rfl, same⟩ := keeps.ref r r' inner
    refine ⟨?_, ?_⟩ <;> first | trivial | rfl | (simp only [Id.run] at *; simp only [*]) | (simp only [Id.run] at *; simp only [*]; rfl)
  | .pid p, t', found => by
    simp only [Canonical.term, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found ⊢
    obtain ⟨p', inner, rfl⟩ := found
    obtain ⟨rfl, same⟩ := keeps.pid p p' inner
    refine ⟨?_, ?_⟩ <;> first | trivial | rfl | (simp only [Id.run] at *; simp only [*]) | (simp only [Id.run] at *; simp only [*]; rfl)
  | .atom _, _, found | .integer _, _, found | .float _, _, found | .bitstring .., _, found | .nil, _, found => by
    simp only [Canonical.term, pure, Option.some.injEq] at found
    exact ⟨found.symm, rfl⟩
theorem terms_keeps (keeps : NamesKept check names) : ∀ (ts ts' : List Term), Canonical.terms check ts = some ts' →
    ts' = ts ∧ Id.run (Canonical.terms names ts) = ts
  | [], ts', found => by
    simp only [Canonical.terms, pure, Option.some.injEq] at found
    exact ⟨found.symm, rfl⟩
  | t :: rest, ts', found => by
    simp only [Canonical.terms, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found ⊢
    obtain ⟨t', inner, rest', inner', rfl⟩ := found
    obtain ⟨rfl, same⟩ := term_keeps keeps t t' inner
    obtain ⟨rfl, same'⟩ := terms_keeps keeps rest rest' inner'
    refine ⟨?_, ?_⟩ <;> first | trivial | rfl | (simp only [Id.run] at *; simp only [*]) | (simp only [Id.run] at *; simp only [*]; rfl)
theorem pairs_keeps (keeps : NamesKept check names) : ∀ (ps ps' : List (Term × Term)), Canonical.pairs check ps = some ps' →
    ps' = ps ∧ Id.run (Canonical.pairs names ps) = ps
  | [], ps', found => by
    simp only [Canonical.pairs, pure, Option.some.injEq] at found
    exact ⟨found.symm, rfl⟩
  | (k, v) :: rest, ps', found => by
    simp only [Canonical.pairs, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found ⊢
    obtain ⟨k', inner, v', inner', rest', inner'', rfl⟩ := found
    obtain ⟨rfl, same⟩ := term_keeps keeps k k' inner
    obtain ⟨rfl, same'⟩ := term_keeps keeps v v' inner'
    obtain ⟨rfl, same''⟩ := pairs_keeps keeps rest rest' inner''
    refine ⟨?_, ?_⟩ <;> first | trivial | rfl | (simp only [Id.run] at *; simp only [*]) | (simp only [Id.run] at *; simp only [*]; rfl)
end


theorem environment_keeps (keeps : NamesKept check names) (env env' : Environment)
    (found : Canonical.environment check env = some env') :
    env' = env ∧ Id.run (Canonical.environment names env) = env ∧
      (∃ q, check.count env.currentPid (env.refCounter + 1) = some q) ∧
      (∃ q, check.count env.currentPid (env.refCounter + 2) = some q) ∧
      ∃ q, check.count env.currentPid env.refCounter = some q := by
  simp only [Canonical.environment, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
  obtain ⟨one, oneFound, two, twoFound, pid, pidFound, count, countFound, pdict, pdictFound, recorded, recordedFound,
    rfl⟩ := found
  obtain ⟨rfl, samePid⟩ := keeps.pid _ _ pidFound
  obtain ⟨rfl, sameCount⟩ := keeps.count _ _ _ countFound
  obtain ⟨rfl, samePdict⟩ := pairs_keeps keeps _ _ pdictFound
  have sameRecorded : recorded = env.recorded ∧ Id.run (env.recorded.mapM (Canonical.term names)) = env.recorded := by
    cases kept : env.recorded with
    | none => rw [kept] at recordedFound; simp at recordedFound; exact ⟨recordedFound.symm, rfl⟩
    | some value =>
      rw [kept] at recordedFound
      simp only [Option.mapM_some] at recordedFound
      revert recordedFound
      cases inner : Canonical.term check value with
      | none => intro recordedFound; cases recordedFound
      | some value' =>
      intro recordedFound
      cases recordedFound
      obtain ⟨rfl, same⟩ := term_keeps keeps _ _ inner
      refine ⟨rfl, ?_⟩
      simp only [Option.mapM_some, Id.run] at same ⊢
      rw [same]; rfl
  obtain ⟨rfl, sameRecorded⟩ := sameRecorded
  refine ⟨rfl, ?_, ⟨_, oneFound⟩, ⟨_, twoFound⟩, ⟨_, countFound⟩⟩
  simp only [Canonical.environment, Id.run_bind, Id.run_pure]
  simp only [Id.run] at samePid sameCount samePdict sameRecorded ⊢
  rw [samePid, sameCount, samePdict, sameRecorded]

theorem wait_keeps (keeps : NamesKept check names) (w w' : Wait) (found : Canonical.wait check w = some w') :
    w' = w ∧ Id.run (Canonical.wait names w) = w := by
  cases w with
  | flush reply =>
    simp only [Canonical.wait, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
    obtain ⟨reply', inner, rfl⟩ := found
    obtain ⟨rfl, same⟩ := term_keeps keeps _ _ inner
    exact ⟨rfl, by simp only [Canonical.wait, Id.run_bind, Id.run_pure]; rw [show Id.run _ = _ from same]⟩
  | reply source =>
    simp only [Canonical.wait, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
    obtain ⟨source', inner, rfl⟩ := found
    obtain ⟨rfl, same⟩ := keeps.pid _ _ inner
    exact ⟨rfl, by simp only [Canonical.wait, Id.run_bind, Id.run_pure]; rw [show Id.run _ = _ from same]⟩
  | choose domain =>
    simp only [Canonical.wait, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
    obtain ⟨domain', inner, rfl⟩ := found
    obtain ⟨rfl, same⟩ := terms_keeps keeps _ _ inner
    exact ⟨rfl, by simp only [Canonical.wait, Id.run_bind, Id.run_pure]; rw [show Id.run _ = _ from same]⟩
  | exit => simp only [Canonical.wait, pure, Option.some.injEq] at found; exact ⟨found.symm, rfl⟩


theorem sender_keeps (keeps : NamesKept check names) : ∀ (p p' : Sender),
    Canonical.sender check p = some p' → p' = p ∧ Id.run (Canonical.sender names p) = p
  | .timer, p', found | .untracked, p', found => by
    simp only [Canonical.sender, pure, Option.some.injEq] at found; subst found; exact ⟨rfl, rfl⟩
  | .process q, p', found => by
    simp only [Canonical.sender, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
    obtain ⟨q', inner, rfl⟩ := found
    obtain ⟨rfl, same⟩ := keeps.pid _ _ inner
    exact ⟨rfl, by simp only [Canonical.sender, Id.run_bind, Id.run_pure]; rw [show Id.run _ = _ from same]⟩

theorem input_keeps (keeps : NamesKept check names) (i i' : Input) (turnless : i.turnless = true)
    (found : Canonical.input check i = some i') : i' = i ∧ Id.run (Canonical.input names i) = i := by
  cases i with
  | env view =>
    simp only [Canonical.input, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
    obtain ⟨view', inner, rfl⟩ := found
    obtain ⟨rfl, same, -⟩ := environment_keeps keeps _ _ inner
    exact ⟨rfl, by simp only [Canonical.input, Id.run_bind, Id.run_pure]; rw [show Id.run _ = _ from same]⟩
  | receive view sender message =>
    simp only [Canonical.input, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
    obtain ⟨view', inner, sender', inner', message', inner'', rfl⟩ := found
    obtain ⟨rfl, same, -⟩ := environment_keeps keeps _ _ inner
    obtain ⟨rfl, same'⟩ := sender_keeps keeps _ _ inner'
    obtain ⟨rfl, same''⟩ := term_keeps keeps _ _ inner''
    exact ⟨rfl, by simp only [Canonical.input, Id.run_bind, Id.run_pure]; rw [show Id.run _ = _ from same,
      show Id.run _ = _ from same', show Id.run _ = _ from same'']⟩
  | reply value | fused value =>
    simp only [Canonical.input, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
    obtain ⟨value', inner, rfl⟩ := found
    obtain ⟨rfl, same⟩ := term_keeps keeps _ _ inner
    exact ⟨rfl, by simp only [Canonical.input, Id.run_bind, Id.run_pure]; rw [show Id.run _ = _ from same]⟩
  | wait w =>
    simp only [Canonical.input, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
    obtain ⟨w', inner, rfl⟩ := found
    obtain ⟨rfl, same⟩ := wait_keeps keeps _ _ inner
    exact ⟨rfl, by simp only [Canonical.input, Id.run_bind, Id.run_pure]; rw [show Id.run _ = _ from same]⟩
  | spawn child =>
    simp only [Canonical.input, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
    obtain ⟨child', inner, rfl⟩ := found
    obtain ⟨rfl, same⟩ := keeps.pid _ _ inner
    exact ⟨rfl, by simp only [Canonical.input, Id.run_bind, Id.run_pure]; rw [show Id.run _ = _ from same]⟩
  | canceled pid count duration =>
    simp only [Canonical.input, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
    obtain ⟨pid', inner, rfl⟩ := found
    obtain ⟨rfl, same⟩ := keeps.pid _ _ inner
    exact ⟨rfl, by simp only [Canonical.input, Id.run_bind, Id.run_pure]; rw [show Id.run _ = _ from same]⟩
  | start | turn | idle => cases turnless
  | next | timeout | continued | child =>
    simp only [Canonical.input, pure, Option.some.injEq] at found
    exact ⟨found.symm, rfl⟩


theorem keptNames_keeps {groups : List (List Nat)} {bound : Nat} {ρ : Renaming}
    (fixes : ∀ n ≤ bound, ρ.count [] n = n) (swaps : RootSwaps groups ρ) :
    NamesKept (keptNames groups bound) (Canonical.ofRenaming ρ) := by
  refine ⟨fun p q found => ?_, fun r q found => ?_, fun owner n q found => ?_⟩
  · match p, found with
    | [], found =>
      simp only [keptNames, Option.some.injEq] at found
      exact ⟨found.symm, Renaming.name_nil ρ⟩
    | [n], found =>
      simp only [keptNames] at found
      split at found
      · rename_i outside
        simp only [Option.some.injEq] at found
        refine ⟨found.symm, ?_⟩
        have fixed : ρ.number [] n = n := swaps.2 n fun group inside member => by
          simp only [List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at outside
          have := outside group inside
          simp [member] at this
        show ρ.name [n] = [n]
        simp [Renaming.name, Renaming.namesFrom, fixed]
      · cases found
    | _ :: _ :: _, found => simp [keptNames] at found
  · match r, found with
    | [count], found =>
      simp only [keptNames] at found
      split at found
      · rename_i le
        simp only [Option.some.injEq] at found
        refine ⟨found.symm, ?_⟩
        show ρ.ref [count] = [count]
        simp [Renaming.ref, Renaming.name_nil, fixes count le]
      · cases found
    | [], found => simp [keptNames] at found
    | _ :: _ :: _, found => simp [keptNames] at found
  · simp only [keptNames] at found
    split at found
    · rename_i both
      simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at both
      obtain ⟨rfl, le⟩ := both
      simp only [Option.some.injEq] at found
      exact ⟨found.symm, fixes n le⟩
    · cases found


/-- An environment the check keeps is the root's, and every renaming that keeps
the root's counts up to `bound` fits it. -/
theorem environment_kept {groups : List (List Nat)} {bound : Nat} {env env' : Environment}
    (found : Canonical.environment (keptNames groups bound) env = some env') :
    env.currentPid = [] ∧ env.refCounter + 2 ≤ bound := by
  simp only [Canonical.environment, bind, Option.bind_eq_some_iff] at found
  obtain ⟨-, -, two, twoFound, -⟩ := found
  simp only [keptNames] at twoFound
  split at twoFound
  · rename_i both
    simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at both
    exact both
  · cases twoFound

/-- An input the check keeps fits every renaming that keeps the root's counts
up to `bound`, as the root's. -/
theorem inputFits_of_kept {groups : List (List Nat)} {bound : Nat} {ρ : Renaming}
    (fixes : ∀ n ≤ bound, ρ.count [] n = n) {i i' : Input}
    (found : Canonical.input (keptNames groups bound) i = some i') : InputFits ρ [] i := by
  have envFits : ∀ env env', Canonical.environment (keptNames groups bound) env = some env' →
      env.currentPid = [] ∧ ρ.EnvFits [] env := by
    intro env env' found
    obtain ⟨owned, le⟩ := environment_kept found
    refine ⟨owned, owned, ?_, ?_⟩
    · rw [fixes _ (by omega), fixes _ (by omega)]
    · rw [fixes _ le, fixes _ (by omega)]
  cases i with
  | env view =>
    simp only [Canonical.input, bind, Option.bind_eq_some_iff] at found
    obtain ⟨view', inner, -⟩ := found
    exact envFits view view' inner
  | receive view message =>
    simp only [Canonical.input, bind, Option.bind_eq_some_iff] at found
    obtain ⟨view', inner, -⟩ := found
    exact envFits view view' inner
  | _ => trivial

end Kept

/-- A history that starts no child is of the process it started from. -/
theorem owner_of_noChild {ρ : Renaming} {origin : PID} :
    ∀ {owner : PID} {inputs : List Input}, InputsFit ρ origin owner inputs → (∀ input ∈ inputs, input ≠ .child) →
      owner = origin
  | _, [], fits, _ => fits
  | owner, input :: rest, fits, noChild => by
    have notChild := noChild input List.mem_cons_self
    have fitsRest : InputsFit ρ origin owner rest := by
      cases input <;> first | exact absurd rfl notChild | exact fits.2
    exact owner_of_noChild fitsRest fun x mem => noChild x (List.mem_cons_of_mem _ mem)

/-- A renaming that fits a state and keeps the root's children but those of the
groups keeps the number of the child the root spawns next. -/
theorem next_root_fixed {groups : List (List Nat)} {ρ : Renaming} (swaps : RootSwaps groups ρ) {children : Nat}
    (shift : ∀ n, Renaming.nextFree children ≤ n → ρ.number [] (n + 1) = ρ.number [] n + 1) :
    ρ.number [] (children + 1) = children + 1 := by
  let bound := groups.flatten.foldr max 0 + 1
  have below : ∀ (l : List Nat), ∀ n ∈ l, n ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => intro n mem; cases mem
    | cons head rest ih =>
      intro n mem
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp mem with rfl | later
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih n later) (Nat.le_max_right _ _)
  have outside : ∀ group ∈ groups, children + 1 + bound ∉ group := by
    intro group inside member
    have := below _ _ (List.mem_flatten.mpr ⟨group, inside, member⟩)
    omega
  have kept := swaps.2 _ outside
  have past := ρ.number_past shift bound
  omega

/-- The closure's and the run's histories of a process take the same decision
to start a child fresh. -/
theorem fresh_agree {elapsed : PID → Nat → Nat} {rootsR : List (PID × Task Term)} {fixed : Fixed}
    (ghosts : GhostsFit elapsed rootsR fixed) {ρ : Renaming}
    (fixes : ∀ entry ∈ fixed.counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n) (swaps : RootSwaps fixed.groups ρ)
    {owner origin origin' : PID} {inputs inputs' : List Input} (fits : InputsFit ρ origin owner inputs)
    (named : ρ.name origin = origin') (renamed : inputs.filterMap (renameStep ρ) = inputs'.filterMap eraseStep)
    {child : PID} (rootChild : owner = [] → ρ.name child = child) :
    fixed.fresh origin' inputs' (ρ.name child) = fixed.fresh origin inputs child := by
  unfold Fixed.fresh
  have empty : origin'.isEmpty = origin.isEmpty := by
    rw [← named]
    cases origin with
    | nil => rfl
    | cons n rest => simp [Renaming.name, Renaming.namesFrom_cons]
  rw [empty]
  cases isEmpty : origin.isEmpty with
  | false => rfl
  | true =>
  simp only [Bool.true_and]
  have rooted : origin = [] := List.isEmpty_iff.mp isEmpty
  -- A ghost's inputs start no child, so a history they match is the root's.
  have matched : ∀ ghost ∈ fixed.ghosts, inputs.filterMap eraseStep = ghost.2 → owner = [] := by
    intro ghost inside same
    have noChild : ∀ input ∈ inputs, input ≠ .child := by
      intro input mem isChild
      subst isChild
      have : Input.child ∈ inputs.filterMap eraseStep :=
        List.mem_filterMap.mpr ⟨.child, mem, by simp [eraseStep, Input.eraseTurns]⟩
      rw [same] at this
      exact (ghosts.erased ghost inside .child this).2 rfl
    rw [← rooted]
    exact owner_of_noChild fits noChild
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨ghost, inside, sameChild, sameInputs⟩
    have equal := (renamed_eq_ghost ρ (ghosts.kept ρ fixes swaps ghost inside)
      (fun x mem => (ghosts.erased ghost inside x mem).1)).mp (renamed.trans sameInputs)
    refine ⟨ghost, inside, ?_, equal⟩
    rw [sameChild, rootChild (matched ghost inside equal)]
  · rintro ⟨ghost, inside, sameChild, sameInputs⟩
    refine ⟨ghost, inside, ?_, ?_⟩
    · rw [sameChild, rootChild (matched ghost inside sameInputs)]
    · rw [← renamed]
      exact (renamed_eq_ghost ρ (ghosts.kept ρ fixes swaps ghost inside)
        (fun x mem => (ghosts.erased ghost inside x mem).1)).mpr sameInputs

/-- A step of a configuration and the same step of one it renames to, below
another, keep their histories related, the spawned child's included. -/
theorem histRel_step {counts : Counts} {ρ : Renaming} {stateD : State} {tasksD tasksX tasks : List (PID × Task Term)}
    {histD hist : Hist} (fitsD : ρ.Fits stateD) (timersD : stateD.RefsSorted)
    (aliveD : ∀ entry ∈ tasksD, stateD.alive entry.1)
    (renamed : TasksRenamed ρ (ResultRenamed.Same ρ) tasksD tasksX)
    (rebuilt : ListRel (fun entry entry' => entry.1 = entry'.1 ∧ TaskBelow counts entry.2 entry'.2) tasks tasksX)
    (distinctX : tasksX.Pairwise fun entry entry' => entry.1 ≠ entry'.1)
    (distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1)
    (related : HistRel ρ (fun processId => processId ∈ tasksD.map (·.1)) histD hist)
    (tracked : ∀ processId ∈ tasksD.map (·.1), (histD.lookup processId).isSome)
    {keyD : Key}
    (owns : ∀ processId, renameKey ρ keyD = .own processId → ∃ task task', (processId, task) ∈ tasks ∧
      (processId, task') ∈ tasksX ∧
      (task.ownInput (ρ.state stateD) processId).eraseTurns = (task'.ownInput (ρ.state stateD) processId).eraseTurns)
    {fresh fresh' : PID → List Input → PID → Bool}
    (agree : ∀ owner task origin inputs digest origin' inputs' digest' child, tasksD.lookup owner = some task →
      task.ownInput stateD owner = .spawn child →
      histD.lookup owner = some (origin, inputs, digest) → hist.lookup (ρ.name owner) = some (origin', inputs', digest') →
      fresh' origin' inputs' (ρ.name child) = fresh origin inputs child)
    (eventD event : Event) :
    HistRel ρ (fun processId => processId ∈ tasksD.map (·.1) ∨ ∃ owner task, keyD = .own owner ∧
        tasksD.lookup owner = some task ∧ task.ownInput stateD owner = .spawn processId)
      (histD.step stateD tasksD keyD eventD fresh) (hist.step (ρ.state stateD) tasks (renameKey ρ keyD) event fresh') := by
  have lookupX := fun processId => ListRel.lookup (related := fun owner task task' =>
    TaskRenamed ρ owner (ResultRenamed.Same ρ) task task') (fun _ _ same => (Renaming.name_inj ρ).mp same)
    (fun _ _ rel => rel) processId renamed
  have lookupC := fun processId => ListRel.lookup (related := fun _ task task' => TaskBelow counts task task')
    (f := id) (fun _ _ same => same) (fun _ _ rel => ⟨rel.1.symm, rel.2⟩) processId rebuilt
  simp only [id] at lookupC
  have lookups : ∀ owner, (tasksD.lookup owner = none ∧ tasks.lookup (ρ.name owner) = none) ∨
      ∃ taskD taskX taskC, tasksD.lookup owner = some taskD ∧ tasksX.lookup (ρ.name owner) = some taskX ∧
        tasks.lookup (ρ.name owner) = some taskC ∧ TaskRenamed ρ owner (ResultRenamed.Same ρ) taskD taskX ∧
        TaskBelow counts taskC taskX := by
    intro owner
    have foundX := lookupX owner
    have foundC := lookupC (ρ.name owner)
    revert foundX foundC
    cases tasksD.lookup owner <;> cases tasksX.lookup (ρ.name owner) <;> cases tasks.lookup (ρ.name owner) <;>
      intro foundX foundC <;> (try cases foundX) <;> (try cases foundC)
    · exact .inl ⟨rfl, rfl⟩
    · rename_i renamedX rebuiltC
      exact .inr ⟨_, _, _, rfl, rfl, rfl, renamedX, rebuiltC⟩
  cases keyD
  case own owner =>
    have foundX := lookupX owner
    cases foundD : tasksD.lookup owner with
    | none =>
      rw [foundD] at foundX
      cases foundX' : tasksX.lookup (ρ.name owner) with
      | some _ => rw [foundX'] at foundX; cases foundX
      | none =>
        have foundC := lookupC (ρ.name owner)
        rw [foundX'] at foundC
        cases foundC' : tasks.lookup (ρ.name owner) with
        | some _ => rw [foundC'] at foundC; cases foundC
        | none =>
          simp only [Hist.step, renameKey, foundD, foundC']
          exact related.mono fun processId inside => by
            rcases inside with inside | ⟨_, _, same, found, -⟩
            · exact inside
            · cases same; rw [foundD] at found; cases found
    | some taskD =>
      rw [foundD] at foundX
      cases foundX' : tasksX.lookup (ρ.name owner) with
      | none => rw [foundX'] at foundX; cases foundX
      | some taskX =>
      rw [foundX'] at foundX
      cases foundX with | some renamedX =>
      have foundC := lookupC (ρ.name owner)
      rw [foundX'] at foundC
      cases foundC' : tasks.lookup (ρ.name owner) with
      | none => rw [foundC'] at foundC; cases foundC
      | some taskC =>
      have memberD := mem_of_lookup foundD
      have inside : owner ∈ tasksD.map (·.1) := List.mem_map_of_mem memberD
      obtain ⟨task, task', member, member', erased⟩ := owns (ρ.name owner) rfl
      have sameC := lookup_of_mem distinct member
      rw [foundC'] at sameC
      cases sameC
      have sameX := lookup_of_mem distinctX member'
      rw [foundX'] at sameX
      cases sameX
      have matching : InputsMatch ρ (taskD.ownInput stateD owner) (taskC.ownInput (ρ.state stateD) (ρ.name owner)) := by
        apply inputsMatch_of
        rw [ownInput_rename ρ stateD fitsD timersD owner (aliveD _ memberD) renamedX, erased]
      have stepped := related.stepOwn foundD foundC' inside (tracked owner inside) matching
        (fun origin inputs digest origin' inputs' digest' child spawned =>
          agree owner taskD origin inputs digest origin' inputs' digest' child foundD spawned) eventD event
      refine stepped.mono fun processId alive' => ?_
      rcases alive' with alive' | ⟨_, _, same, found, spawned⟩
      · exact .inl alive'
      · cases same; rw [foundD] at found; cases found; exact .inr spawned
  case handle owner =>
    rcases lookups owner with ⟨foundD, foundC⟩ | ⟨taskD, taskX, taskC, foundD, foundX, foundC, renamedX, rebuiltC⟩
    · simp only [Hist.step, renameKey, foundD, foundC]
      exact related.mono fun processId inside => by
        rcases inside with inside | ⟨_, _, same, -⟩
        · exact inside
        · cases same
    · have matching : Option.Rel (InputsMatch ρ) (taskD.handleInput stateD owner)
          (taskC.handleInput (ρ.state stateD) (ρ.name owner)) := by
        rw [handleInput_below _ _ rebuiltC, ← handleInput_rename ρ stateD owner renamedX]
        cases taskD.handleInput stateD owner with
        | none => exact .none
        | some input => exact .some (inputsMatch_of (eraseTurns_renameInput ρ input).symm)
      refine (related.stepHandle foundD foundC matching eventD event).mono fun processId inside => ?_
      rcases inside with inside | ⟨_, _, same, -⟩
      · exact inside
      · cases same
  case choose owner index =>
    simp only [renameKey]
    rw [step_choose, step_choose]
    rcases lookups owner with ⟨foundD, foundC⟩ | ⟨taskD, taskX, taskC, foundD, foundX, foundC, renamedX, rebuiltC⟩
    · simp only [foundD, foundC, Option.bind_none]
      exact related.mono fun processId inside => by
        rcases inside with inside | ⟨_, _, same, -⟩
        · exact inside
        · cases same
    · simp only [foundD, foundC, Option.bind_some]
      rw [choiceOf_rebuilt rebuiltC, choiceOf_rename renamedX]
      have restrict : HistRel ρ (fun processId => processId ∈ tasksD.map (·.1) ∨ ∃ owner' task, Key.choose owner index = .own owner' ∧
          tasksD.lookup owner' = some task ∧ task.ownInput stateD owner' = .spawn processId) histD hist :=
        related.mono fun processId inside => by
          rcases inside with inside | ⟨_, _, same, -⟩
          · exact inside
          · cases same
      cases choiceOf taskD index with
      | none => exact restrict
      | some value =>
        exact restrict.extend owner (inputsMatch_of (by rw [renameInput_reply]; rfl))
  all_goals
    simp only [Hist.step, renameKey]
    exact related.mono fun processId inside => by
      rcases inside with inside | ⟨_, _, same, -⟩
      · exact inside
      · cases same


/-- A process never takes in being spawned at its own step. -/
theorem ownInput_ne_child {α : Type} (state : State) (processId : PID) (task : Task α) :
    task.ownInput state processId ≠ .child := by
  intro same
  rcases task with ⟨computation, finish, wait, loop⟩
  cases computation <;> simp only [Task.ownInput] at same
  case receive => split at same <;> cases same
  case request =>
    repeat' split at same
    all_goals first | cases same | (unfold Loop.input at same; split at same <;> cases same)
  all_goals cases same

/-- Each step keeps the histories of the processes fitting a renaming that fits
the state, the spawned child's included. -/
theorem histFits_step {ρ : Renaming} {state : State} {tasks : List (PID × Task Term)} {hist : Hist}
    (fitsState : ρ.Fits state) (alive : ∀ entry ∈ tasks, state.alive entry.1)
    (fits : HistFits ρ (fun processId => processId ∈ tasks.map (·.1)) hist) (key : Key) (event : Event)
    (fresh : PID → List Input → PID → Bool) :
    HistFits ρ (fun processId => processId ∈ tasks.map (·.1) ∨ ∃ owner task, key = .own owner ∧
        tasks.lookup owner = some task ∧ task.ownInput state owner = .spawn processId)
      (hist.step state tasks key event fresh) := by
  have restrict : ∀ key' : Key, (∀ owner, key' ≠ Key.own owner) → HistFits ρ (fun processId => processId ∈ tasks.map (·.1) ∨
      ∃ owner task, key' = Key.own owner ∧ tasks.lookup owner = some task ∧ task.ownInput state owner = .spawn processId)
      hist := by
    intro key' notOwn processId inside
    rcases inside with inside | ⟨owner, _, same, -⟩
    · exact fits processId inside
    · exact absurd same (notOwn owner)
  have replied : ∀ owner value, HistFits ρ (fun processId => processId ∈ tasks.map (·.1)) (hist.extend owner (.reply value)) := by
    intro owner value processId inside
    exact HistFits.extend fits (input := .reply value) (processId := owner) trivial (by simp) processId inside
  cases key
  case own owner =>
    cases found : tasks.lookup owner with
    | none =>
      simp only [Hist.step, found]
      intro processId inside
      rcases inside with inside | ⟨_, _, same, found', -⟩
      · exact fits processId inside
      · cases same; rw [found] at found'; cases found'
    | some task =>
      have member := mem_of_lookup found
      have stepped := fits.stepOwn (state := state) found (List.mem_map_of_mem member)
        (ownInput_fits fitsState (alive _ member) task) (ownInput_ne_child state owner task) event fresh
      intro processId inside
      refine stepped processId ?_
      rcases inside with inside | ⟨_, _, same, found', spawned⟩
      · exact .inl inside
      · cases same; rw [found] at found'; cases found'; exact .inr spawned
  case handle owner =>
    have base := restrict (.handle owner) (fun _ => by simp)
    simp only [Hist.step]
    cases found : tasks.lookup owner with
    | none => exact base
    | some task =>
      simp only
      cases handled : task.handleInput state owner with
      | none => exact base
      | some input =>
        obtain ⟨value, rfl⟩ := handleInput_reply handled
        intro processId inside
        rcases inside with inside | ⟨_, _, same, -⟩
        · exact replied owner value processId inside
        · cases same
  case choose owner index =>
    have base := restrict (.choose owner index) (fun _ => by simp)
    rw [step_choose]
    split
    · intro processId inside
      rcases inside with inside | ⟨_, _, same, -⟩
      · exact replied owner _ processId inside
      · cases same
    · exact base
  all_goals
    simp only [Hist.step]
    exact restrict _ (fun _ => by simp)

/-- The processes a key's configuration rebuilds are the key's, each with the
history the key holds for it. -/
theorem entries_spec (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) :
    ∀ {keyTasks : List (PID × Option (PID × List Input))} {entries},
      keyTasks.mapM (entryOf elapsed roots) = some entries →
      (entries.map (·.1)).map (·.1) = keyTasks.map (·.1) ∧
      ∀ processId ∈ keyTasks.map (·.1), ∃ origin inputs, (processId, some (origin, inputs)) ∈ keyTasks ∧
        (entries.map (·.2)).lookup processId = some (origin, inputs, 0)
  | [], _, found => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at found
    subst found
    simp
  | (processId, history?) :: rest, entries, found => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at found
    cases history? with
    | none => simp [entryOf] at found
    | some history =>
      obtain ⟨origin, inputs⟩ := history
      cases rootFound : roots.lookup origin with
      | none => simp [entryOf, rootFound] at found
      | some root =>
        cases restFound : rest.mapM (entryOf elapsed roots) with
        | none => simp [entryOf, rootFound, restFound] at found
        | some restEntries =>
          simp only [entryOf, rootFound, restFound, Option.map_some, Option.bind_some, Option.some.injEq] at found
          subst found
          obtain ⟨pids, histories⟩ := entries_spec elapsed roots restFound
          refine ⟨by simp only [List.map_cons] at pids ⊢; rw [pids], fun other inside => ?_⟩
          simp only [List.map_cons, List.mem_cons] at inside
          by_cases here : other = processId
          · subst here
            exact ⟨origin, inputs, List.mem_cons_self, by simp⟩
          · have differ : (other == processId) = false := by simp [here]
            obtain ⟨origin', inputs', member, lookedUp⟩ := histories other (inside.resolve_left here)
            refine ⟨origin', inputs', List.mem_cons_of_mem _ member, ?_⟩
            simp only [List.map_cons, List.lookup_cons, differ]
            exact lookedUp

/-- Processes renamed have distinct names when the renamed ones do. -/
theorem distinct_of_renamed {ρ : Renaming} {α : Type} {outcome : α → α → Prop} :
    ∀ {tasks tasks' : List (PID × Task α)}, TasksRenamed ρ outcome tasks tasks' →
      tasks'.Pairwise (fun entry entry' => entry.1 ≠ entry'.1) →
      tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons ⟨same, _⟩ rest, distinct => by
    rw [List.pairwise_cons] at distinct ⊢
    refine ⟨fun entry inside equal => ?_, distinct_of_renamed rest distinct.2⟩
    obtain ⟨entry', inside', same', _⟩ := ListRel.mem rest entry inside
    exact distinct.1 entry' inside' (by rw [same, same', equal])

/-- Processes renamed have the renamed names. -/
theorem pids_of_renamed {ρ : Renaming} {α : Type} {outcome : α → α → Prop} :
    ∀ {tasks tasks' : List (PID × Task α)}, TasksRenamed ρ outcome tasks tasks' →
      tasks'.map (·.1) = tasks.map fun entry => ρ.name entry.1
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons ⟨same, _⟩ rest => by
    simp only [List.map_cons, same, pids_of_renamed rest]

/-! ### Covering every reached configuration -/

theorem leastSwap_mem {candidates : List (List (Nat × Nat) × Canonical.Key)}
    {chosen : List (Nat × Nat) × Canonical.Key} (least : leastSwap candidates = some chosen) :
    chosen ∈ candidates := by
  have kept : ∀ (rest : List (List (Nat × Nat) × Canonical.Key)) best, (∀ c ∈ rest, c ∈ candidates) →
      (∀ c, best.map (·.2) = some c → c ∈ candidates) →
        ∀ c, (rest.foldl leastSwap.leastStep best).map (·.2) = some c → c ∈ candidates := by
    intro rest
    induction rest with
    | nil => intro best _ before c found; exact before c found
    | cons head rest ih =>
      intro best within before
      refine ih _ (fun c inside => within c (List.mem_cons_of_mem _ inside)) fun c found => ?_
      simp only [leastSwap.leastStep] at found
      split at found
      · split at found
        · simp only [Option.map_some, Option.some.injEq] at found
          subst found
          exact within _ List.mem_cons_self
        · exact before c found
      · simp only [Option.map_some, Option.some.injEq] at found
        subst found
        exact within _ List.mem_cons_self
  match candidates, least with
  | [single], least => simp only [leastSwap, Option.some.injEq] at least; subst least; exact List.mem_singleton_self _
  | [], least => simp [leastSwap] at least
  | first :: second :: rest, least =>
    exact kept _ none (fun _ inside => inside) (fun _ found => by cases found) chosen least

theorem symmetric_spec {groups : List (List Nat)} {key swapped : Canonical.Key} {swaps : List (Nat × Nat)}
    (found : symmetric groups key = some (swaps, swapped)) :
    swapped = Canonical.rename (swapsRenaming groups swaps) key ∧ rootSpawned groups key.state = true := by
  unfold symmetric at found
  split at found
  · cases found
  · rename_i spawned
    simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_or, Bool.not_eq_false] at spawned
    split at found
    · cases found
    obtain ⟨candidate, -, same⟩ := List.mem_map.mp (leastSwap_mem found)
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact ⟨rfl, spawned.2⟩

/-! #### Counters renamings keep apart from zero -/

theorem expandAt_ge (points : Array Nat) : ∀ n, n ≤ Canonical.expandAt points n
  | 0 => Nat.le_refl _
  | n + 1 => by
    have previous := expandAt_ge points n
    have step : Canonical.expandAt points n < Canonical.expandAt points (n + 1) :=
      Canonical.expandAt_lt points (Nat.lt_succ_self n)
    omega

theorem countersKept_expansion (counts numbers : Canonical.Points) (state : StateKey) :
    Canonical.CountersKept (Canonical.ofRenaming (Canonical.expansion counts numbers)) state := fun entry _ => by
  by_cases zero : entry.2.children = 0
  · exact .inl zero
  · right
    have := expandAt_ge (numbers.getD entry.1 #[]) (entry.2.children + 1)
    show 2 ≤ Canonical.expandAt (numbers.getD entry.1 #[]) (entry.2.children + 1)
    omega

/-- A record of a key renamed is a record of the key, renamed. -/
theorem mem_rename_processes {ρ : Renaming} {key : Canonical.Key} {entry : PID × ProcessState}
    (mem : entry ∈ (Canonical.rename ρ key).state.processes) :
    ∃ owner process, (owner, process) ∈ key.state.processes ∧ entry.1 = ρ.name owner ∧
      entry.2.children = Renaming.renameChildren ρ owner process.children := by
  rw [rename_state] at mem
  simp only [Canonical.sortStateKey] at mem
  obtain ⟨renamed, inside, same⟩ := List.mem_map.mp (Renaming.mem_sortRecords.mp mem)
  simp only [Canonical.state, Id.run_bind, Id.run_pure, List.idRun_mapM] at inside
  obtain ⟨⟨owner, process⟩, member, rfl⟩ := List.mem_map.mp inside
  subst same
  refine ⟨owner, process, member, rfl, ?_⟩
  simp only [Canonical.sortProcess, Canonical.process, Id.run_bind, Id.run_pure]
  exact Canonical.children_ofRenaming ρ owner process.children

/-- Swaps of the root's children it spawned keep every counter. -/
theorem swapsRenaming_children {groups : List (List Nat)} {swaps : List (Nat × Nat)} {state : StateKey}
    (spawned : rootSpawned groups state = true) :
    ∀ owner process, (owner, process) ∈ state.processes → process.children ≠ 0 →
      (swapsRenaming groups swaps).number owner (process.children + 1) = process.children + 1 := by
  intro owner process mem _
  simp only [rootSpawned, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at spawned
  by_cases root : owner = []
  · subst root
    rcases spawned _ mem with notRoot | spawnedAll
    · exact absurd rfl notRoot
    · refine (swapsRenaming_swaps groups swaps).2 _ fun group inside member => ?_
      have := spawnedAll group inside _ member
      simp only at this
      omega
  · exact swapsRenaming_inner groups swaps owner _ root

/-- A key `keyOf` gives is renamed to the configuration's key erased by a
renaming that fits it. -/
theorem keyOfAny_fits {fixed : Fixed} {state : State} {tasks : List (PID × Task Term)} {hist : Hist}
    {finished : Option (Except Exception Term)} {exhausted : Bool} {key : Canonical.Key}
    (keyed : keyOfAny fixed (.running state tasks finished exhausted) hist = some key) {elapsed : PID → Nat → Nat}
    (ignores : ∀ processId processId' count, elapsed processId count = elapsed processId' count) :
    ∃ τ : Renaming, Canonical.rename τ key =
        Canonical.erase (Canonical.Key.ofMemo (MemoKey.of state tasks hist finished exhausted)) ∧
      KeyFits elapsed fixed τ key ∧ Canonical.CountersKept (Canonical.ofRenaming τ) key.state ∧
      namedKey fixed (.running state tasks finished exhausted) hist = some (key, τ) := by
  simp only [keyOfAny] at keyed
  split at keyed
  · rename_i keyC counts numbers foundC
    have renamed := Canonical.rename_checked foundC
    split at keyed
    case isFalse => cases keyed
    rename_i guarded
    obtain ⟨fitsτ, historiesτ, fixesτ, rootτ, timersτ⟩ := keyGuards_spec guarded elapsed
    split at keyed
    · rename_i unswapped
      simp only [Option.some.injEq] at keyed
      subst keyed
      exact ⟨_, renamed, ⟨fitsτ, historiesτ, fixesτ, RootSwaps.of_fixed rootτ, timersτ⟩,
        countersKept_expansion _ _ _, by simp only [namedKey, foundC, guarded, ↓reduceIte, unswapped]⟩
    · rename_i swaps swapped found
      split at keyed
      · rename_i swapGuarded
        simp only [Option.some.injEq] at keyed
        subst keyed
        have named : namedKey fixed (.running state tasks finished exhausted) hist = some (swapped,
            (swapsRenaming fixed.groups swaps.reverse).comp (Canonical.expansion counts numbers)) := by
          simp only [namedKey, foundC, guarded, ↓reduceIte, found, swapGuarded]
        refine ⟨(swapsRenaming fixed.groups swaps.reverse).comp (Canonical.expansion counts numbers), ?_⟩
        suffices Canonical.rename ((swapsRenaming fixed.groups swaps.reverse).comp (Canonical.expansion counts numbers))
              swapped = Canonical.erase (Canonical.Key.ofMemo (MemoKey.of state tasks hist finished exhausted)) ∧
            KeyFits elapsed fixed ((swapsRenaming fixed.groups swaps.reverse).comp (Canonical.expansion counts numbers))
              swapped ∧ Canonical.CountersKept (Canonical.ofRenaming
                ((swapsRenaming fixed.groups swaps.reverse).comp (Canonical.expansion counts numbers))) swapped.state from
          ⟨this.1, this.2.1, this.2.2, named⟩
        obtain ⟨rfl, spawned⟩ := symmetric_spec found
        simp only [swapGuards, Bool.and_eq_true] at swapGuarded
        have stateSwapped : (Canonical.rename (swapsRenaming fixed.groups swaps) keyC).state.state elapsed =
            (swapsRenaming fixed.groups swaps).state (keyC.state.state elapsed) := by
          rw [rename_state, renameState_key elapsed ignores]
        refine ⟨?_,
          ⟨?_, tasksFit_spec swapGuarded.1, fixesFit_spec swapGuarded.2,
            RootSwaps.comp (swapsRenaming_swaps _ _) (RootSwaps.of_fixed rootτ), ?_⟩, ?_⟩
        · refine (Canonical.rename_comp _ _ _ fun entry inside => ?_).trans ?_
          · by_cases zero : entry.2.children = 0
            · exact .inl zero
            · right
              show 2 ≤ (swapsRenaming fixed.groups swaps).number entry.1 (entry.2.children + 1)
              rw [swapsRenaming_children spawned entry.1 entry.2 inside zero]
              omega
          · rw [swapsRenaming_undone]
            exact renamed
        · rw [stateSwapped]
          refine Fits.swapped (swapsRenaming_count _ _) (swapsRenaming_inner _ _) (swapsRenaming_swaps _ _)
            (swapsRenaming_count _ _) (swapsRenaming_inner _ _) (swapsRenaming_swaps _ _)
            (swapsRenaming_reverse _ _) ?_ fitsτ
          intro process mem group inside n member
          simp only [rootSpawned, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
            decide_eq_true_eq] at spawned
          rcases spawned _ mem with notRoot | spawnedAll
          · exact absurd rfl notRoot
          · exact spawnedAll group inside n member
        · rw [stateSwapped]
          exact ⟨SortBy.sorted_sort refBefore_order _, SortBy.sorted_sort refBefore_order _, SortBy.sorted_sort refBefore_order _⟩
        · intro entry inside
          obtain ⟨owner, process, member, named, counted⟩ := mem_rename_processes inside
          by_cases zero : process.children = 0
          · left; rw [counted]; simp [Renaming.renameChildren, zero]
          · right
            have kept := swapsRenaming_children (swaps := swaps) spawned owner process member zero
            have kept' := swapsRenaming_children (swaps := swaps.reverse) spawned owner process member zero
            have counter : entry.2.children = process.children := by
              rw [counted]; simp only [Renaming.renameChildren, zero, ↓reduceIte, kept]; omega
            rw [counter, named]
            show 2 ≤ (Canonical.expansion counts numbers).number
              ((swapsRenaming fixed.groups swaps.reverse).name ((swapsRenaming fixed.groups swaps).name owner))
              ((swapsRenaming fixed.groups swaps.reverse).number ((swapsRenaming fixed.groups swaps).name owner)
                (process.children + 1))
            rw [swapsRenaming_reverse]
            have fixedNext : (swapsRenaming fixed.groups swaps.reverse).number ((swapsRenaming fixed.groups swaps).name owner)
                (process.children + 1) = process.children + 1 := by
              by_cases root : owner = []
              · subst root; rw [Renaming.name_nil]; exact kept'
              · refine swapsRenaming_inner _ _ _ _ fun empty => root ?_
                have := congrArg List.length empty
                simp only [Renaming.length_name, List.length_nil, List.length_eq_zero_iff] at this
                exact this
            rw [fixedNext]
            have := expandAt_ge (numbers.getD owner #[]) (process.children + 1)
            show 2 ≤ Canonical.expandAt (numbers.getD owner #[]) (process.children + 1)
            omega
      · cases keyed
  · cases keyed

/-! #### Tasks in any order

Keys list processes by pid, so a configuration a key covers has its tasks in
some order the key's are in. What runs keep holds whatever that order. -/

theorem Config.Reachable.perm {elapsed : PID → Nat → Nat} {state : State} {tasks tasks' : List (PID × Task Term)}
    {finished : Option (Except Exception Term)} {exhausted : Bool}
    (reachable : (Config.running state tasks finished exhausted).Reachable elapsed) (perm : tasks.Perm tasks') :
    (Config.running state tasks' finished exhausted).Reachable elapsed := by
  obtain ⟨⟨within, normalized, once⟩, distinct, alive, unborn, dead⟩ := reachable
  refine ⟨⟨within, by cases exhausted <;> exact normalized, fun entry inside entry' inside' => once entry (perm.mem_iff.mpr inside) entry'
    (perm.mem_iff.mpr inside')⟩, (perm.pairwise_iff fun differ => Ne.symm differ).mp distinct,
    fun entry inside => alive entry (perm.mem_iff.mpr inside), fun entry inside entry' inside' =>
      unborn entry (perm.mem_iff.mpr inside) entry' (perm.mem_iff.mpr inside'),
    fun entry inside => dead entry (perm.mem_iff.mpr inside)⟩

theorem Explained.perm {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {tasks tasks' : List (PID × Task Term)}
    {hist : Hist} (explained : Explained elapsed roots tasks hist) (perm : tasks.Perm tasks') :
    Explained elapsed roots tasks' hist := fun entry inside => explained entry (perm.mem_iff.mpr inside)

theorem lookup_perm {tasks tasks' : List (PID × Task Term)}
    (distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1) (perm : tasks.Perm tasks') (processId : PID) :
    tasks.lookup processId = tasks'.lookup processId := by
  have distinct' : tasks'.Pairwise fun entry entry' => entry.1 ≠ entry'.1 :=
    (perm.pairwise_iff fun differ => Ne.symm differ).mp distinct
  cases found : tasks.lookup processId with
  | none =>
    cases found' : tasks'.lookup processId with
    | none => rfl
    | some task =>
      have := perm.mem_iff.mpr (mem_of_lookup found')
      rw [lookup_of_mem distinct this] at found
      cases found
  | some task => exact (lookup_of_mem distinct' (perm.mem_iff.mp (mem_of_lookup found))).symm

/-- Histories step alike whatever order the tasks are in. -/
theorem step_perm (hist : Hist) (state : State) {tasks tasks' : List (PID × Task Term)}
    (distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1) (perm : tasks.Perm tasks') (key : Key)
    (event : Event) (fresh : PID → List Input → PID → Bool) :
    hist.step state tasks key event fresh = hist.step state tasks' key event fresh := by
  have same := lookup_perm distinct perm
  cases key <;> simp only [Hist.step, same]

/-- A list mapped, then permuted, is a permutation of the list, mapped. -/
theorem exists_perm_of_map {β : Type _} {γ : Type _} (f : β → γ) {mapped permuted : List γ} (perm : mapped.Perm permuted) :
    ∀ {l : List β}, l.map f = mapped → ∃ l', l.Perm l' ∧ l'.map f = permuted := by
  induction perm with
  | nil => intro l same; exact ⟨l, .refl _, same⟩
  | cons x _ ih =>
    intro l same
    obtain ⟨a, rest, rfl, rfl, sameRest⟩ := List.map_eq_cons_iff.mp same
    obtain ⟨rest', perm', mapped'⟩ := ih sameRest
    exact ⟨a :: rest', perm'.cons a, by simp [mapped']⟩
  | swap x y rest =>
    intro l same
    obtain ⟨b, l₁, rfl, rfl, same₁⟩ := List.map_eq_cons_iff.mp same
    obtain ⟨a, l₂, rfl, rfl, same₂⟩ := List.map_eq_cons_iff.mp same₁
    exact ⟨a :: b :: l₂, .swap a b l₂, by simp [same₂]⟩
  | trans _ _ ih₁ ih₂ =>
    intro l same
    obtain ⟨l₁, perm₁, same₁⟩ := ih₁ same
    obtain ⟨l₂, perm₂, same₂⟩ := ih₂ same₁
    exact ⟨l₂, perm₁.trans perm₂, same₂⟩

theorem rename_withTasks (ρ : Renaming) (key : Canonical.Key) (tasks : List (PID × Option (PID × List Input))) :
    Canonical.rename ρ { key with tasks := tasks } = { Canonical.rename ρ key with tasks := (tasks.map
      fun (processId, history?) => (ρ.name processId, history?.map fun (origin, inputs) =>
        (ρ.name origin, (inputs.filter (· != .wait (.choose []))).map (renameInput ρ)))) } := by
  simp only [Canonical.rename, Canonical.key, Id.run_bind, Id.run_pure, List.idRun_mapM, option_idRun_mapM]
  rfl

/-- The key of a configuration, its tasks in pid order, renames back to the
configuration's key with its tasks in some order. -/
theorem keyOf_fits {fixed : Fixed} {state : State} {tasks : List (PID × Task Term)} {hist : Hist}
    {finished : Option (Except Exception Term)} {exhausted : Bool} {key : Canonical.Key}
    (keyed : keyOf fixed (.running state tasks finished exhausted) hist = some key) {elapsed : PID → Nat → Nat}
    (ignores : ∀ processId processId' count, elapsed processId count = elapsed processId' count) :
    ∃ τ : Renaming, ∃ tasks', tasks.Perm tasks' ∧ Canonical.rename τ key =
        Canonical.erase (Canonical.Key.ofMemo (MemoKey.of state tasks' hist finished exhausted)) ∧
      KeyFits elapsed fixed τ key ∧ Canonical.CountersKept (Canonical.ofRenaming τ) key.state ∧
      ∃ keyA, key = sortTasks keyA ∧ namedKey fixed (.running state tasks finished exhausted) hist = some (keyA, τ) := by
  simp only [keyOf, Option.map_eq_some_iff] at keyed
  obtain ⟨keyA, keyedA, rfl⟩ := keyed
  obtain ⟨τ, renamed, ⟨fitsτ, historiesτ, fixesτ, rootτ, timersτ⟩, counters, named⟩ := keyOfAny_fits keyedA ignores
  have sortedPerm : (sortRecords keyA.tasks).Perm keyA.tasks := SortBy.perm_sort _
  have permMapped : (Canonical.rename τ (sortTasks keyA)).tasks.Perm (Canonical.rename τ keyA).tasks := by
    rw [sortTasks, rename_withTasks, rename_tasks]
    exact sortedPerm.map _
  rw [renamed, erase_ofMemo] at permMapped
  simp only at permMapped
  obtain ⟨tasks', perm, mapped⟩ := exists_perm_of_map
    (fun entry : PID × Task Term => (entry.1, (hist.lookup entry.1).map fun history =>
      (history.1, eraseInputs history.2.1))) permMapped.symm rfl
  refine ⟨τ, tasks', perm, ?_, ⟨fitsτ, fun entry inside => historiesτ entry (sortedPerm.mem_iff.mp inside),
    fixesτ, rootτ, timersτ⟩, counters, keyA, rfl, named⟩
  have whole : ∀ k : Canonical.Key, Canonical.rename τ k = ⟨(Canonical.rename τ k).state, (Canonical.rename τ k).tasks,
      (Canonical.rename τ k).finished, (Canonical.rename τ k).exhausted⟩ := fun _ => rfl
  have sameState := congrArg Canonical.Key.state (rename_withTasks τ keyA (sortRecords keyA.tasks))
  have sameFinished := congrArg Canonical.Key.finished (rename_withTasks τ keyA (sortRecords keyA.tasks))
  have sameExhausted := congrArg Canonical.Key.exhausted (rename_withTasks τ keyA (sortRecords keyA.tasks))
  simp only at sameState sameFinished sameExhausted
  rw [whole (sortTasks keyA), sortTasks, sameState, sameFinished, sameExhausted, ← sortTasks, ← mapped, renamed,
    erase_ofMemo, erase_ofMemo]

theorem Covered.of_at {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : Fixed}
    {keys : Std.HashMap Canonical.Key Nat} {key : Canonical.Key} {ρ : Renaming} {config : Config Term} {hist : Hist}
    (member : key ∈ keys) (covered : CoveredAt elapsed roots fixed key ρ config hist) :
    Covered elapsed roots fixed keys config hist :=
  ⟨covered.reachable, covered.explained, key, member, ρ, covered.fits, covered.keyed⟩

theorem Covered.at {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : Fixed}
    {keys : Std.HashMap Canonical.Key Nat} {config : Config Term} {hist : Hist}
    (covered : Covered elapsed roots fixed keys config hist) :
    ∃ key ∈ keys, ∃ ρ, CoveredAt elapsed roots fixed key ρ config hist := by
  obtain ⟨reachable, explained, key, member, ρ, fits, keyed⟩ := covered
  exact ⟨key, member, ρ, reachable, explained, fits, keyed⟩

/-- A process waiting forever takes in starting to wait. -/
theorem ownInput_waitsForever {α : Type} {task : Task α} (forever : task.WaitsForever) (state : State) (processId : PID) :
    task.ownInput state processId = .wait (.choose []) := by
  obtain @⟨β, finish, loop, next, wait, waits⟩ := forever
  simp [Task.ownInput, State.request]

/-- Erasing a history that starts waiting forever drops the wait. -/
theorem eraseInputs_pushWait (inputs : List Input) :
    eraseInputs (pushInput (.wait (.choose [])) inputs) = eraseInputs inputs := by
  simp [pushInput, eraseInputs]

/-- A configuration's key, erased, is the same once a process waiting forever
starts waiting. -/
theorem erase_ofMemo_wait {state : State} {tasks tasks' : List (PID × Task Term)} {hist : Hist}
    {finished : Option (Except Exception Term)} {processId : PID}
    (pids : tasks'.map (·.1) = tasks.map (·.1)) :
    Canonical.erase (Canonical.Key.ofMemo (MemoKey.of state tasks' (hist.extend processId (.wait (.choose [])))
        finished false)) =
      Canonical.erase (Canonical.Key.ofMemo (MemoKey.of state tasks hist finished false)) := by
  rw [erase_ofMemo, erase_ofMemo]
  have each : ∀ other, ((hist.extend processId (.wait (.choose []))).lookup other).map
      (fun history => (history.1, eraseInputs history.2.1)) =
      (hist.lookup other).map fun history => (history.1, eraseInputs history.2.1) := by
    intro other
    rw [lookup_extend]
    split
    · rename_i same; subst same
      cases hist.lookup other <;> simp [eraseInputs_pushWait]
    · rfl
  have mapped : ∀ (l : List (PID × Task Term)), l.map (fun entry =>
      (entry.1, ((hist.extend processId (.wait (.choose []))).lookup entry.1).map
        fun history => (history.1, eraseInputs history.2.1))) =
      (l.map (·.1)).map fun other => (other, (hist.lookup other).map
        fun history => (history.1, eraseInputs history.2.1)) := by
    intro l; simp [List.map_map, Function.comp_def, each]
  have mapped' : tasks.map (fun entry => (entry.1, (hist.lookup entry.1).map
        fun history => (history.1, eraseInputs history.2.1))) =
      (tasks.map (·.1)).map fun other => (other, (hist.lookup other).map
        fun history => (history.1, eraseInputs history.2.1)) := by
    simp [List.map_map, Function.comp_def]
  rw [mapped, mapped', pids]

/-- Lists related with equal first components have the same first components. -/
theorem pids_of_rel {γ δ : Type 1} {related : γ → δ → Prop} {first : γ → PID} {second : δ → PID}
    {l : List γ} {l' : List δ} (rel : ListRel (fun x y => first x = second y ∧ related x y) l l') :
    l.map first = l'.map second := by
  induction rel with
  | nil => rfl
  | cons head _ ih => simp [head.1, ih]

/-- Processes rebuilt are above. -/
theorem tasksBelow_of_rebuilt {tasks tasks' : List (PID × Task Term)}
    (rebuilt : ListRel (fun entry entry' => entry.1 = entry'.1 ∧ Rebuilt entry.2 entry'.2) tasks tasks') :
    TasksBelow .positive tasks tasks' := by
  induction rebuilt with
  | nil => exact .nil
  | cons head _ ih => exact .cons ⟨head.1, head.2.mono Counts.slack_positive⟩ ih

/-- The histories of a key covering a reached configuration fit its renaming,
and rebuild the children they spawned. -/
theorem historiesFit {elapsed : PID → Nat → Nat} {rootsR roots : List (PID × Task Term)} {fixed : Fixed}
    (rootsBelow : RootsBelow rootsR roots)
    {ρ : Renaming} {keyK : Canonical.Key} (fitsK : KeyFits elapsed fixed ρ keyK)
    {state : State} {tasks : List (PID × Task Term)} {hist : Hist} {finished : Option (Except Exception Term)}
    (explained : Explained elapsed rootsR tasks hist)
    (renamedK : Canonical.rename ρ keyK = Canonical.erase (Canonical.Key.ofMemo (MemoKey.of state tasks hist finished false))) :
    ∀ processId origin inputs, (processId, some (origin, inputs)) ∈ keyK.tasks →
      HistoryFits elapsed ρ roots processId origin inputs := by
  intro processId origin inputs inside
  obtain ⟨origin', inputs', same, fits, erased⟩ := fitsK.histories _ inside
  simp only [Option.some.injEq, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  refine ⟨fits, erased, fun root found => ?_⟩
  -- The reached history of the renamed process, erased, is this one renamed.
  have renamedTasks := congrArg Canonical.Key.tasks renamedK
  rw [rename_tasks, erase_ofMemo] at renamedTasks
  simp only at renamedTasks
  have : (ρ.name processId, some (ρ.name origin, (inputs.filter (· != .wait (.choose []))).map (renameInput ρ))) ∈
      tasks.map fun entry => (entry.1, (hist.lookup entry.1).map fun history =>
        (history.1, eraseInputs history.2.1)) := by
    rw [← renamedTasks]
    exact List.mem_map.mpr ⟨_, inside, rfl⟩
  obtain ⟨⟨processId', task⟩, member, same⟩ := List.mem_map.mp this
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, historyOf⟩ := same
  obtain ⟨originC, inputsC, digest, rootC, history, rootedC, -, settles, -⟩ := explained _ member
  simp only at history
  rw [history] at historyOf
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at historyOf
  obtain ⟨sameOrigin, sameInputs⟩ := historyOf
  subst sameOrigin
  obtain ⟨root', found', below⟩ := rootsBelow _ _ rootedC
  rw [found] at found'
  simp only [Option.some.injEq] at found'
  subst found'
  rw [filter_waits fun input mem => (erased input mem).2] at sameInputs
  rw [← sameInputs]
  exact childrenSpawned_erase elapsed below settles

/-- A root computation related to itself gives a root task related to itself. -/
theorem taskRenamed_root {ρ : Renaming} {computation : Result Term} {turns : Option Nat}
    (related : Equivariant.Rel ρ [] computation computation) :
    TaskRenamed ρ [] (ResultRenamed.Same ρ) (Task.root computation turns) (Task.root computation turns) :=
  ⟨ResultRenamed.Same ρ, related, fun _ _ renamed => .some renamed, .none, .top _⟩

/-- A renaming that keeps the root's counts and children keeps the empty
environment. -/
theorem envOf_empty (ρ : Renaming) : ρ.envOf [] ({} : Environment) = {} := by
  simp [Renaming.envOf, Renaming.pairs, ρ.countZero]

theorem rel_set_inv {ρ : Renaming} {env : Environment} {next : Result Term}
    (related : Equivariant.Rel ρ [] (.set env next) (.set env next)) :
    ρ.envOf [] env = env ∧ Equivariant.Rel ρ [] next next := by
  have : ∀ first second, Equivariant.Rel ρ [] first second → first = .set env next → second = .set env next →
      ρ.envOf [] env = env ∧ Equivariant.Rel ρ [] next next := by
    intro first second rel same same'
    cases rel <;> simp_all <;> assumption
  exact this _ _ related rfl rfl

theorem rel_get_inv {ρ : Renaming} {next : Environment → Result Term}
    (related : Equivariant.Rel ρ [] (.get next) (.get next)) :
    ∀ env, ρ.EnvFits [] env → Equivariant.Rel ρ [] (next env) (next (ρ.envOf [] env)) := by
  have : ∀ first second, Equivariant.Rel ρ [] first second → first = .get next → second = .get next →
      ∀ env, ρ.EnvFits [] env → Equivariant.Rel ρ [] (next env) (next (ρ.envOf [] env)) := by
    intro first second rel same same'
    cases rel <;> simp_all <;> assumption
  exact this _ _ related rfl rfl

/-- The start phase of a program related to itself, through environments a
renaming keeps, ends in a running configuration whose root task is related to
itself. -/
theorem start_phase {elapsed : PID → Nat → Nat} {turns : Option Nat} {bound : Nat} {ρ : Renaming}
    (fixes : ∀ n ≤ bound, ρ.count [] n = n) :
    ∀ (fuel : Nat) (env : Environment) (computation : Result Term) (result : Config Term),
      started.go (.start env computation elapsed turns) fuel = some result →
      startsAt bound (.start env computation elapsed turns) fuel = true →
      Equivariant.Rel ρ [] computation computation → ρ.envOf [] env = env →
      ∃ env' computation', result = .running (State.initial env' elapsed)
          [(env'.currentPid, Task.root computation' turns)] none false ∧
        env'.currentPid = [] ∧ Equivariant.Rel ρ [] computation' computation'
  | 0, _, _, _, found, _, _, _ => by simp [started.go] at found
  | fuel + 1, env, computation, result, found, starts, related, kept => by
    simp only [startsAt, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at starts
    obtain ⟨⟨owned, below⟩, rest⟩ := starts
    cases computation with
    | get next =>
      simp only [started.go, Config.successors] at found rest
      have fits : ρ.EnvFits [] env := ⟨owned, by rw [fixes _ (by omega), fixes _ (by omega)],
        by rw [fixes _ (by omega), fixes _ (by omega)]⟩
      have related' := rel_get_inv related env fits
      rw [kept] at related'
      exact start_phase fixes fuel env (next env) result found rest related' kept
    | set updated next =>
      simp only [started.go, Config.successors] at found rest
      obtain ⟨kept', related'⟩ := rel_set_inv related
      exact start_phase fixes fuel updated next result found rest related' kept'
    | ok value => simp [started.go, Config.successors, isRequest] at found
    | error exception => simp [started.go, Config.successors, isRequest] at found
    | _ =>
      simp only [started.go, Config.successors, isRequest, ite_true] at found
      cases fuel with
      | zero => simp [started.go] at found
      | succ fuel =>
        simp only [started.go, Option.some.injEq] at found
        exact ⟨env, _, found.symm, owned, related⟩

/-- The first processes of a program related to itself are their own
renamings, for renamings that keep what they allocated before the run started,
when its start phase reads only the root's environments, which those renamings
keep. -/
theorem rooted_of_equivariant {groups : List (List Nat)} {computation : Result Term} {elapsed : PID → Nat → Nat}
    {state : State} {counts : List (PID × Nat)}
    {tasks : List (PID × Task Term)} {finished : Option (Except Exception Term)} {exhausted : Bool}
    (found : started computation elapsed = some (.running state tasks finished exhausted))
    (starts : startsAt (((counts).lookup []).getD 0)
      (.start {} computation elapsed (some Canonical.turnsLeft)) 1000 = true)
    (equivariant : ∀ ρ : Renaming, RootSwaps groups ρ → Equivariant.Rel ρ [] computation computation) :
    ∀ ρ : Renaming, (∀ entry ∈ counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → RootSwaps groups ρ →
      ∀ origin root, tasks.lookup origin = some root → ρ.name origin = origin ∧
        TaskRenamed ρ origin (ResultRenamed.Same ρ) root root := by
  intro ρ fixes children origin root lookedUp
  have fixes' : ∀ n ≤ ((counts).lookup []).getD 0, ρ.count [] n = n := by
    intro n le
    cases bound : (counts).lookup [] with
    | none => rw [bound] at le; simp only [Option.getD_none, Nat.le_zero] at le; subst le; exact ρ.countZero []
    | some upTo =>
      rw [bound] at le
      exact fixes ([], upTo) (mem_of_lookup bound) n le
  obtain ⟨env', computation', same, owned, related⟩ :=
    start_phase fixes' 1000 {} computation _ found starts (equivariant ρ children) (envOf_empty ρ)
  simp only [Config.running.injEq] at same
  obtain ⟨-, rfl, -, -⟩ := same
  rw [owned] at lookedUp
  simp only [List.lookup_cons] at lookedUp
  split at lookedUp
  · rename_i same
    simp only [beq_iff_eq] at same
    subst same
    cases lookedUp
    exact ⟨rfl, taskRenamed_root related⟩
  · cases lookedUp

/-! ### Soundness -/

theorem turn_of_renameInput {ρ : Renaming} {input : Input} {remaining : Nat} {argument : Term}
    (renamed : renameInput ρ input = .turn remaining argument) :
    (∃ remaining' argument', input = .turn remaining' argument') ∨ ∃ argument', input = .idle argument' := by
  cases input
  case turn => exact .inl ⟨_, _, rfl⟩
  case idle => exact .inr ⟨_, rfl⟩
  case env view => rw [renameInput_env] at renamed; cases renamed
  case receive view message => rw [renameInput_receive] at renamed; cases renamed
  case reply value => rw [renameInput_reply] at renamed; cases renamed
  case wait w => rw [renameInput_wait] at renamed; cases renamed
  case spawn child => rw [renameInput_spawn] at renamed; cases renamed
  case start => rw [renameInput_start] at renamed; cases renamed
  all_goals (revert renamed; simp [renameInput, Canonical.input])

theorem renameKey_own {ρ : Renaming} {key : Key} {processId : PID} (renamed : renameKey ρ key = .own (ρ.name processId)) :
    key = .own processId := by
  cases key <;> simp only [renameKey, reduceCtorEq, Key.own.injEq] at renamed
  rw [(Renaming.name_inj ρ).mp renamed]

/-- Whether a request asks to choose from no values. -/
def _root_.Lynx.Request.isChooseNone : Request → Bool
  | .choose [] => true
  | _ => false

theorem choosesNone_request {α β : Type} (query : Request) (next : Term → Result β)
    (finish : Except Exception β → Option (Except Exception α)) (wait : Option (Wait × (Term → Result β)))
    (loop : Loop β) : (⟨.request query next, finish, wait, loop⟩ : Task α).choosesNone = query.isChooseNone := by
  cases query
  case choose domain => cases domain <;> rfl
  all_goals rfl

theorem isChooseNone_renamed {ρ : Renaming} (query : Request) :
    (ρ.request query).isChooseNone = query.isChooseNone := by
  cases query <;> first | rfl | (rename_i values; cases values <;> rfl)

theorem choosesNone_renamed {ρ : Renaming} {owner : PID} {outcome : Term → Term → Prop} {task task' : Task Term}
    (renamed : TaskRenamed ρ owner outcome task task') : task'.choosesNone = task.choosesNone := by
  obtain ⟨computation, finish, wait, loop⟩ := task
  obtain ⟨computation', finish', wait', loop'⟩ := task'
  obtain ⟨related, computes, -, -, -⟩ := renamed
  simp only at computes
  cases computes with
  | request nexts =>
    rw [choosesNone_request, choosesNone_request]
    exact isChooseNone_renamed _
  | _ => rfl

theorem entryOf_task (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) :
    ∀ {keyTasks : List (PID × Option (PID × List Input))} {entries}, keyTasks.mapM (entryOf elapsed roots) = some entries →
      ∀ {processId origin inputs}, (processId, some (origin, inputs)) ∈ keyTasks →
        ∃ root, roots.lookup origin = some root ∧ (processId, replayAll elapsed root inputs) ∈ entries.map (·.1)
  | [], _, _, _, _, _, mem => by cases mem
  | (processId', history?) :: rest, entries, found, processId, origin, inputs, mem => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at found
    cases history? with
    | none => simp [entryOf] at found
    | some history =>
      obtain ⟨origin', inputs'⟩ := history
      cases rooted : roots.lookup origin' with
      | none => simp [entryOf, rooted] at found
      | some root' =>
        simp only [entryOf, rooted, Option.map_some, Option.bind_some] at found
        cases rested : rest.mapM (entryOf elapsed roots) with
        | none => simp [rested] at found
        | some entries' =>
          simp only [rested, Option.bind_some, Option.some.injEq] at found
          subst found
          rcases List.mem_cons.mp mem with same | inside
          · simp only [Prod.mk.injEq, Option.some.injEq] at same
            obtain ⟨rfl, rfl, rfl⟩ := same
            exact ⟨_, rooted, by simp⟩
          · obtain ⟨root, foundRoot, member⟩ := entryOf_task elapsed roots rested inside
            exact ⟨root, foundRoot, by simp only [List.map_cons, List.mem_cons]; exact .inr member⟩

attribute [local instance high] Kernel.pidBEq in
theorem mem_of_kernelLookup {β : Type _} {processId : PID} {value : β} :
    ∀ {entries : List (PID × β)}, Kernel.lookup processId entries = some value → (processId, value) ∈ entries
  | [], found => by simp [Kernel.lookup_eq] at found
  | (key, value') :: rest, found => by
      by_cases same : processId = key
      · subst same
        simp only [Kernel.lookup_eq, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at found
        subst found; simp
      · have differ : (processId == key) = false := by simp [same]
        simp only [Kernel.lookup_eq, List.lookup_cons, differ] at found
        exact List.mem_cons_of_mem _ (mem_of_kernelLookup (by simpa [Kernel.lookup_eq] using found))

/-- A configuration's process asking to choose from no values is seen as such. -/
theorem choosesNoneAt_of_mem {state : State} {tasks : List (PID × Task Term)}
    {finished : Option (Except Exception Term)} {exhausted : Bool} {processId : PID} {task : Task Term}
    (inside : (processId, task) ∈ tasks) (chooses : task.choosesNone = true) :
    choosesNoneAt (.running state tasks finished exhausted) (some processId) = true := by
  simp only [choosesNoneAt, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨_, inside, rfl, chooses⟩

theorem renameKey_handle {ρ : Renaming} {key : Key} {processId : PID}
    (renamed : renameKey ρ key = .handle (ρ.name processId)) : key = .handle processId := by
  cases key <;> simp only [renameKey, reduceCtorEq, Key.handle.injEq] at renamed
  rw [(Renaming.name_inj ρ).mp renamed]

theorem Key.kind_of_takenAlone {key : Key} (alone : key.takenAlone = true) :
    ∃ processId, key = .own processId ∨ key = .handle processId := by
  cases key <;> simp only [Key.takenAlone, reduceCtorEq] at alone
  · exact ⟨_, .inl rfl⟩
  · exact ⟨_, .inr rfl⟩

theorem forcedPick_spec {config : Config Term} {hist : Hist} {step : Key × Event × Config Term × Bool}
    (picked : forcedPick config hist = some step) :
    step ∈ config.taggedSteps ∧ step.2.2.2 = true ∧ step.1.takenAlone = true ∧ atTurn hist step.1.owner = false ∧
      choosesNoneAt config step.1.owner = false := by
  rw [forcedPick_eq] at picked
  have found := List.find?_some picked
  simp only [forcedPick.pickable, Bool.and_eq_true, Bool.not_eq_true'] at found
  exact ⟨List.mem_of_find?_eq_some picked, found.1.1.1, found.1.1.2, found.1.2, found.2⟩

/-! ### Following forced steps without keys

A chain follows forced steps of the configuration a key stands for, then of
those it reaches, keying only where it stops. A configuration a run reaches
tracks one the chain passes (`Tracks`): its tasks are below those of the chain's
configuration renamed, with loops that took as many turns alike, and their
histories relate as keys erase them. -/

/-- The tasks after a step: those of other processes as they were, a child
spawned at the owner's own step, replaying being spawned, and the owner's,
replaying what it took in. -/
theorem step_entries {α : Type} {state : State} {tasks : List (PID × Task α)} {finished : Option (Except Exception α)}
    {key : Key} {event : Event} {next : Config α} {forced : Bool}
    (distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1)
    (mem : (key, event, next, forced) ∈ (Config.running state tasks finished false).taggedSteps) :
    ∀ entry ∈ next.tasks, (key.owner ≠ some entry.1 ∧ entry ∈ tasks) ∨
      (∃ owner task, key = .own owner ∧ owner ≠ entry.1 ∧ (owner, task) ∈ tasks ∧
        task.ownInput state owner = .spawn entry.1 ∧ entry.2 = task.replay state.elapsed .child) ∨
      (key.owner = some entry.1 ∧ ∃ task, (entry.1, task) ∈ tasks ∧
        ((key = .own entry.1 ∧ task.wait = none ∧ entry.2 = task.replay state.elapsed (task.ownInput state entry.1)) ∨
         (key = .handle entry.1 ∧ entry.2 = (task.handleInput state entry.1).elim task (task.replay state.elapsed)) ∨
         (∃ index domain next value, key = .choose entry.1 index ∧ task.wait = some (.choose domain, next) ∧
            domain[index]? = some value ∧ entry.2 = task.replay state.elapsed (.reply value)))) := by
  simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
    Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
    Prod.mk.injEq] at mem
  -- Entries a transition keeps around the process are as they were.
  have around : ∀ (before after : List (PID × Task α)) (transition : Transition α) (processId : PID) (task : Task α),
      (before, (processId, task), after) ∈ splits tasks →
      ∀ entry ∈ (transition.apply before after finished false).tasks, entry ∈ transition.tasks ∨
        (entry.1 ≠ processId ∧ entry ∈ tasks) := by
    intro before after transition processId task split entry inside
    have shape := eq_of_mem_splits split
    have apart : ∀ other ∈ before ++ after, other.1 ≠ processId := by
      intro other inside' same
      rw [shape] at distinct
      rcases List.mem_append.mp inside' with inside' | inside'
      · exact (List.pairwise_append.mp distinct).2.2 other inside' (processId, task) (by simp) same
      · have := (List.pairwise_cons.mp (List.pairwise_append.mp distinct).2.1).1 other inside'
        exact this same.symm
    unfold Transition.apply at inside
    split at inside
    · simp [Config.tasks] at inside
    · simp only [Config.tasks, Kernel.append_eq, List.mem_append] at inside
      rcases inside with (inside | inside) | inside
      · exact .inr ⟨apart entry (by simp [inside]), by rw [shape]; simp [inside]⟩
      · exact .inl inside
      · exact .inr ⟨apart entry (by simp [inside]), by rw [shape]; simp [inside]⟩
  have member : ∀ {before after : List (PID × Task α)} {processId : PID} {task : Task α},
      (before, (processId, task), after) ∈ splits tasks → (processId, task) ∈ tasks := by
    intro before after processId task split
    rw [eq_of_mem_splits split]; simp
  rcases mem with ((((⟨⟨before, ⟨processId, task⟩, after⟩, split, (own | choose) | handle⟩ |
    ⟨⟨processId, _⟩, -, (link | phase) | release⟩) | ⟨⟨processId, task⟩, -, unpark⟩) |
    ⟨timer, -, rfl, rfl, rfl, -⟩) |
    ⟨update, -, rfl, rfl, rfl, -⟩)
  · obtain ⟨transition, possible, rfl, rfl, rfl, -⟩ := own
    intro entry inside
    rcases around before after transition processId task split entry inside with inside | ⟨differ, old⟩
    · rcases Task.own_replay possible entry inside with ⟨same, replayed⟩ | ⟨differ, spawned, replayed⟩
      · obtain ⟨processId', task'⟩ := entry
        simp only at same replayed
        subst same
        have waits : task.wait = none := by
          rcases task with ⟨computation, finish, wait, loop⟩
          cases wait
          · rfl
          · simp [Task.own] at possible
        exact .inr (.inr ⟨rfl, task, member split, .inl ⟨rfl, waits, replayed⟩⟩)
      · exact .inr (.inl ⟨processId, task, rfl, Ne.symm differ, member split,
          (Task.ownInput_spawn possible).mpr spawned, replayed⟩)
    · exact .inl ⟨by simp [Key.owner]; exact Ne.symm differ, old⟩
  · obtain ⟨⟨transition, index⟩, possible, rfl, rfl, rfl, -⟩ := choose
    obtain ⟨domain, next, value, waits, found, tasks'⟩ := Task.choices_index possible
    intro entry inside
    rcases around before after transition processId task split entry inside with inside | ⟨differ, old⟩
    · rw [tasks'] at inside
      simp only [List.mem_singleton] at inside
      subst inside
      exact .inr (.inr ⟨rfl, task, member split, .inr (.inr ⟨index, domain, next, value, rfl, waits, found, rfl⟩)⟩)
    · exact .inl ⟨by simp [Key.owner]; exact Ne.symm differ, old⟩
  · obtain ⟨transition, possible, rfl, rfl, rfl, -⟩ := handle
    intro entry inside
    rcases around before after transition processId task split entry inside with inside | ⟨differ, old⟩
    · obtain ⟨same, replayed⟩ := Task.handle_replay possible entry inside
      obtain ⟨processId', task'⟩ := entry
      simp only at same replayed
      subst same
      exact .inr (.inr ⟨rfl, task, member split, .inr (.inl ⟨rfl, replayed⟩)⟩)
    · exact .inl ⟨by simp [Key.owner]; exact Ne.symm differ, old⟩
  · obtain ⟨target, -, found⟩ := link
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨_, -, rfl, rfl, rfl, -⟩ := found
    exact fun entry inside => .inl ⟨by simp [Key.owner], inside⟩
  · split at phase
    · simp only [List.mem_singleton, Prod.mk.injEq] at phase
      obtain ⟨rfl, rfl, rfl, -⟩ := phase
      exact fun entry inside => .inl ⟨by simp [Key.owner], inside⟩
    · simp at phase
  · obtain ⟨reference, -, found⟩ := release
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨_, -, rfl, rfl, rfl, -⟩ := found
    exact fun entry inside => .inl ⟨by simp [Key.owner], inside⟩
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at unpark
    obtain ⟨_, -, rfl, rfl, rfl, -⟩ := unpark
    exact fun entry inside => .inl ⟨by simp [Key.owner], inside⟩
  · exact fun entry inside => .inl ⟨by simp [Key.owner], inside⟩
  · exact fun entry inside => .inl ⟨by simp [Key.owner], inside⟩


/-- The histories after a step keep those of processes other than its owner and
the child it spawns. -/
theorem step_lookup_other {α : Type} (hist : Hist) (state : State) (tasks : List (PID × Task α)) (key : Key)
    (event : Event) (fresh : PID → List Input → PID → Bool) {processId : PID} (notOwner : key.owner ≠ some processId)
    (notChild : ∀ owner task, key = .own owner → tasks.lookup owner = some task →
      task.ownInput state owner ≠ .spawn processId) :
    (hist.step state tasks key event fresh).lookup processId = hist.lookup processId := by
  cases key
  case own owner =>
    have differ : processId ≠ owner := fun same => notOwner (by simp [Key.owner, same])
    simp only [Hist.step]
    cases found : tasks.lookup owner with
    | none => rfl
    | some task =>
      simp only
      have other := notChild owner task rfl found
      generalize task.ownInput state owner = input at other
      cases input
      case spawn child =>
        have apart : processId ≠ child := fun same => other (by rw [same])
        cases hist.lookup owner with
        | none => simp only [lookup_extend, differ, ↓reduceIte]
        | some history =>
          obtain ⟨origin, inputs, digest⟩ := history
          simp only
          split
          all_goals
            have : (processId == child) = false := by simp [apart]
            rw [List.lookup_cons, this]
            simp only [lookup_extend, differ, ↓reduceIte]
      all_goals simp only [lookup_extend, differ, ↓reduceIte]
  case handle owner =>
    have differ : processId ≠ owner := fun same => notOwner (by simp [Key.owner, same])
    simp only [Hist.step]
    cases tasks.lookup owner with
    | none => rfl
    | some task =>
      simp only
      cases task.handleInput state owner with
      | none => rfl
      | some input => simp only [lookup_extend, differ, ↓reduceIte]
  case choose owner index =>
    have differ : processId ≠ owner := fun same => notOwner (by simp [Key.owner, same])
    simp only [Hist.step]
    cases tasks.lookup owner with
    | none => rfl
    | some task =>
      simp only
      split
      · split
        · simp only [lookup_extend, differ, ↓reduceIte]
        · rfl
      · rfl
  all_goals rfl

/-- A process taking a turn at its own step, or running out of them, has it as
its latest input. -/
theorem atTurn_step_own {α : Type} {hist : Hist} {state : State} {tasks : List (PID × Task α)} {processId : PID}
    {task : Task α} {event : Event} {fresh : PID → List Input → PID → Bool}
    (found : tasks.lookup processId = some task) (tracked : (hist.lookup processId).isSome)
    (turn : (∃ remaining argument, task.ownInput state processId = .turn remaining argument) ∨
      ∃ argument, task.ownInput state processId = .idle argument) :
    atTurn (hist.step state tasks (.own processId) event fresh) (some processId) = true := by
  obtain ⟨history, foundH⟩ := Option.isSome_iff_exists.mp tracked
  rcases turn with ⟨remaining, argument, turn⟩ | ⟨argument, turn⟩ <;>
    simp only [Hist.step, found, turn, atTurn, lookup_extend, ↓reduceIte, foundH, Option.map_some, pushInput]

theorem eraseTurns_spawn {input : Input} {child : PID} (erased : input.eraseTurns = .spawn child) :
    input = .spawn child := by
  cases input <;> simp_all [Input.eraseTurns]

theorem eraseTurns_wait {input : Input} {w : Wait} (erased : input.eraseTurns = .wait w) : input = .wait w := by
  cases input <;> simp_all [Input.eraseTurns]

theorem eraseTurns_turn {input : Input} {argument : Term}
    (erased : input.eraseTurns = .turn Canonical.turnsLeft argument) :
    (∃ remaining, input = .turn remaining argument) ∨ input = .idle argument := by
  cases input <;> simp_all [Input.eraseTurns]

theorem Tracks.tracked {elapsed : PID → Nat → Nat} {rootsR : List (PID × Task Term)} {fixed : Fixed}
    {ρ : Renaming} {slack : Nat} {state : State} {tasks : List (PID × Task Term)}
    {finished : Option (Except Exception Term)} {hist : Hist} {tasksX : List (PID × Task Term)} {stateD : State}
    {tasksD : List (PID × Task Term)} {finishedD : Option (Except Exception Term)} {histD : Hist}
    (tracks : Tracks elapsed rootsR fixed ρ slack state tasks finished hist tasksX stateD tasksD finishedD histD) :
    ∀ processId ∈ tasksD.map (·.1), (histD.lookup processId).isSome := by
  intro processId inside
  obtain ⟨_, _, _, found, -⟩ := tracks.histFits processId inside
  rw [found]; rfl

/-- A configuration a key covers, its tasks in the key's order, tracks the
configuration the key stands for. -/
theorem Tracks.of_covered {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count)
    {roots : List (PID × Task Term)} {fixed : Fixed}
    (rooted : ∀ ρ : Renaming, (∀ entry ∈ fixed.counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → RootSwaps fixed.groups ρ →
      ∀ origin root, roots.lookup origin = some root → ∃ root', roots.lookup (ρ.name origin) = some root' ∧
        TaskRenamed ρ origin (ResultRenamed.Same ρ) root root')
    {rootsR : List (PID × Task Term)} (rootsBelow : RootsBelow rootsR roots)
    (rootsChoose : ∀ origin rootR root, rootsR.lookup origin = some rootR → roots.lookup origin = some root →
      rootR.choosesNone = true → root.choosesNone = true)
    {state : State} {tasks : List (PID × Task Term)} {finished : Option (Except Exception Term)} {hist : Hist}
    {keyK : Canonical.Key} {ρ : Renaming}
    (reachable : (Config.running state tasks finished false).Reachable elapsed)
    (explained : Explained elapsed rootsR tasks hist) (fitsK : KeyFits elapsed fixed ρ keyK)
    (renamedK : Canonical.rename ρ keyK =
      Canonical.erase (Canonical.Key.ofMemo (MemoKey.of state tasks hist finished false)))
    {configD : Config Term} {histD : Hist} (rebuiltD : configOf elapsed roots keyK = some (configD, histD)) :
    ∃ tasksX stateD tasksD finishedD, configD = .running stateD tasksD finishedD false ∧
      stateD.RefsSorted ∧
      Tracks elapsed rootsR fixed ρ rebuiltSlack state tasks finished hist tasksX stateD tasksD finishedD histD := by
  have within : state.elapsed = elapsed := reachable.1.1.2.1
  have distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1 := reachable.2.1
  obtain ⟨tasksX, histX, rebuiltX, rebuiltTasks⟩ := configOf_erase (roots := roots) (finished := finished)
    (exhausted := false) elapsed rootsBelow explained within
  have historiesK := historiesFit rootsBelow fitsK explained renamedK
  obtain ⟨configX', histX', rebuiltX', renamedD⟩ := configOf_rename elapsed ignores ρ
    (rooted ρ fitsK.fixes fitsK.rootSwaps) rebuiltD historiesK
  rw [renamedK, rebuiltX] at rebuiltX'
  simp only [Option.some.injEq, Prod.mk.injEq] at rebuiltX'
  obtain ⟨rfl, rfl⟩ := rebuiltX'
  rcases configD with _ | ⟨stateD, tasksD, finishedD, exhaustedD⟩
  · exact absurd renamedD id
  obtain ⟨stateRenamed, tasksRenamed, finishes, exhaustedSame⟩ := renamedD
  subst exhaustedSame
  simp only [configOf, Option.map_eq_some_iff] at rebuiltD
  obtain ⟨entries, foundEntries, sameD⟩ := rebuiltD
  simp only [Prod.mk.injEq, Config.running.injEq] at sameD
  obtain ⟨⟨stateD_eq, tasksD_eq, -⟩, histD_eq⟩ := sameD
  subst tasksD_eq histD_eq
  obtain ⟨pidsD, historiesD⟩ := entries_spec elapsed roots foundEntries
  have fitsD : ρ.Fits stateD := stateD_eq ▸ fitsK.state
  have timersD : stateD.RefsSorted := stateD_eq ▸ fitsK.refs
  have pidsX := pids_of_rel (first := fun entry : PID × Task Term => entry.1)
    (second := fun entry : PID × Task Term => entry.1) rebuiltTasks
  have aliveX : ∀ entry ∈ tasksX, (ρ.state stateD).alive entry.1 := by
    intro entry inside
    have : entry.1 ∈ tasks.map (·.1) := by rw [pidsX]; exact List.mem_map_of_mem inside
    obtain ⟨entry', inside', same⟩ := List.mem_map.mp this
    rw [← stateRenamed, ← same]
    exact reachable.2.2.1 entry' inside'
  have aliveD := ρ.alive_of_renamed tasksRenamed aliveX
  have distinctX : tasksX.Pairwise fun entry entry' => entry.1 ≠ entry'.1 := by
    have mapped := List.pairwise_map.mpr distinct
    rw [pidsX] at mapped
    exact List.pairwise_map.mp mapped
  have renamedTasks := congrArg Canonical.Key.tasks renamedK
  rw [rename_tasks, erase_ofMemo] at renamedTasks
  simp only at renamedTasks
  have relatedD := histRel_of_entries ρ elapsed foundEntries renamedTasks
  rw [← pidsD] at relatedD historiesD
  refine ⟨tasksX, stateD, entries.map (·.1), finishedD, rfl, timersD, reachable, explained, fitsK.fixes,
    fitsK.rootSwaps, fitsD, aliveD, stateRenamed, finishes, tasksRenamed, rebuiltTasks, relatedD, ?_, ?_⟩
  · intro processId inside
    obtain ⟨origin, inputs, member, found⟩ := historiesD processId inside
    obtain ⟨origin', inputs', same, fits, -⟩ := fitsK.histories _ member
    simp only [Option.some.injEq, Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact ⟨origin, inputs, 0, found, fits⟩
  · -- A process waiting forever rebuilt asks to choose from no values, or took a turn last.
    intro processId task taskX inside insideX forever
    obtain ⟨origin, inputs, digest, rootR, history, rootedR, replayed, settles, -⟩ := explained _ inside
    simp only at history replayed
    obtain ⟨root, rootedK, rootBelow⟩ := rootsBelow origin rootR rootedR
    rcases replayAll_chooses elapsed rootBelow (rootsChoose origin rootR root rootedR rootedK) settles
        (by rw [replayed]; exact forever) with choosesX | ⟨argument, rest, headTurn⟩
    · left
      have memberX : (processId, some (origin, eraseInputs inputs)) ∈
          tasks.map fun entry => (entry.1, (hist.lookup entry.1).map fun history =>
            (history.1, eraseInputs history.2.1)) :=
        List.mem_map.mpr ⟨_, inside, by simp only [history, Option.map_some]⟩
      have rebuiltX₀ := rebuiltX
      rw [erase_ofMemo] at rebuiltX₀
      simp only [configOf, Option.map_eq_some_iff] at rebuiltX₀
      obtain ⟨entriesX, foundX, sameX⟩ := rebuiltX₀
      simp only [Prod.mk.injEq, Config.running.injEq] at sameX
      obtain ⟨⟨-, tasksX_eq, -⟩, -⟩ := sameX
      obtain ⟨root', rootedK', insideX'⟩ := entryOf_task elapsed roots foundX memberX
      rw [rootedK] at rootedK'
      simp only [Option.some.injEq] at rootedK'
      subst rootedK'
      rw [tasksX_eq] at insideX'
      have same := (lookup_of_mem distinctX insideX).symm.trans (lookup_of_mem distinctX insideX')
      simp only [Option.some.injEq] at same
      rw [same]; exact choosesX
    · right
      have pidX : processId ∈ tasksX.map (·.1) := by rw [← pidsX]; exact List.mem_map_of_mem inside
      rw [pids_of_renamed tasksRenamed] at pidX
      obtain ⟨⟨processD, taskD⟩, insideD, named⟩ := List.mem_map.mp pidX
      simp only at named
      subst named
      refine ⟨processD, rfl, ?_⟩
      have pidD : processD ∈ (entries.map (·.1)).map (·.1) := List.mem_map.mpr ⟨_, insideD, rfl⟩
      obtain ⟨originD, inputsD, memberK, foundD⟩ := historiesD processD pidD
      have rel := relatedD processD pidD
      rw [foundD, history] at rel
      simp only [Option.map_some, Option.some.injEq, renameHistory, eraseHistory, Prod.mk.injEq] at rel
      have renamedInputs : inputsD.filterMap (renameStep ρ) = eraseInputs inputs := by
        rw [rel.2, eraseInputs_filterMap]
      rw [← renamedInputs] at headTurn
      obtain ⟨originK, inputsK, sameK, -, clean⟩ := fitsK.histories _ memberK
      simp only [Option.some.injEq, Prod.mk.injEq] at sameK
      obtain ⟨rfl, rfl⟩ := sameK
      cases inputsD with
      | nil => simp at headTurn
      | cons input restD =>
        have notWait := (clean input List.mem_cons_self).2
        simp only [List.filterMap_cons, renameStep, notWait, ↓reduceIte, List.cons.injEq] at headTurn
        rcases turn_of_renameInput headTurn.1 with ⟨remaining', argument', rfl⟩ | ⟨argument', rfl⟩
        · simp [atTurn, foundD]
        · have := (clean _ List.mem_cons_self).1
          simp [Input.eraseTurns] at this

/-- Where the configuration tracked has a key, that key covers the run's. -/
theorem Tracks.covered {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count)
    {rootsR : List (PID × Task Term)} {fixed : Fixed} (rootPids : ∀ entry ∈ fixed.counts, entry.1 = [])
    {ρ : Renaming} {slack : Nat} {state : State} {tasks : List (PID × Task Term)}
    {finished : Option (Except Exception Term)} {hist : Hist} {tasksX : List (PID × Task Term)} {stateD : State}
    {tasksD : List (PID × Task Term)} {finishedD : Option (Except Exception Term)} {histD : Hist}
    (tracks : Tracks elapsed rootsR fixed ρ slack state tasks finished hist tasksX stateD tasksD finishedD histD)
    {key : Canonical.Key} (keyed : keyOf fixed (.running stateD tasksD finishedD false) histD = some key) :
    ∃ ρ', CoveredAt elapsed rootsR fixed key ρ' (.running state tasks finished false) hist ∧
      ∃ keyA back, key = sortTasks keyA ∧ namedKey fixed (.running stateD tasksD finishedD false) histD = some (keyA, back) ∧
        ρ' = back.comp ρ := by
  have within : state.elapsed = elapsed := tracks.reachable.1.1.2.1
  have withinD : stateD.elapsed = elapsed := by
    funext processId count
    rw [← ρ.state_elapsed stateD processId, ← tracks.stateRenamed, within, ignores]
  obtain ⟨τ, tasksD', permD, renamedK, ⟨fitsτ, historiesτ, fixesτ, rootτ, timersτ⟩, countersτ, keyA, sorted, named⟩ :=
    keyOf_fits keyed ignores
  refine ⟨τ.comp ρ, ⟨tracks.reachable, tracks.explained, ⟨?_, ?_, ?_, ?_, timersτ⟩, ?_⟩, keyA, τ, sorted, named, rfl⟩
  · refine Fits.comp fitsτ ?_
    rw [state_of_rename ignores renamedK withinD]
    exact tracks.fitsD
  · intro entry inside
    obtain ⟨origin, inputs, isSome, fitsT, erased⟩ := historiesτ entry inside
    refine ⟨origin, inputs, isSome, InputsFit.comp fitsT ?_, erased⟩
    have renamedTasks := congrArg Canonical.Key.tasks renamedK
    rw [rename_tasks, erase_ofMemo] at renamedTasks
    simp only at renamedTasks
    have member : (τ.name entry.1,
        some (τ.name origin, (inputs.filter (· != .wait (.choose []))).map (renameInput τ))) ∈
        tasksD'.map fun entry => (entry.1, (histD.lookup entry.1).map fun history =>
          (history.1, eraseInputs history.2.1)) := by
      rw [← renamedTasks]
      refine List.mem_map.mpr ⟨entry, inside, ?_⟩
      obtain ⟨processId, history?⟩ := entry
      simp only at isSome
      subst isSome
      rfl
    obtain ⟨entryD, insideD, same⟩ := List.mem_map.mp member
    simp only [Prod.mk.injEq] at same
    obtain ⟨namedD, historyD⟩ := same
    obtain ⟨originD, inputsD, digestD, foundD, fitsD⟩ :=
      tracks.histFits entryD.1 ((permD.map _).mem_iff.mpr (List.mem_map_of_mem insideD))
    rw [foundD] at historyD
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at historyD
    obtain ⟨sameOrigin, sameInputs⟩ := historyD
    rw [filter_waits fun input mem => (erased input mem).2] at sameInputs
    rw [← sameOrigin, ← namedD, ← sameInputs]
    exact fitsD.erase
  · intro entry inside n le
    have root := rootPids entry inside
    have fixesτ' := fixesτ entry inside n le
    have fixesρ := tracks.fixes entry inside n le
    show ρ.count (τ.name entry.1) (τ.count entry.1 n) = n
    rw [fixesτ', root]
    rw [root] at fixesρ
    exact fixesρ
  · exact RootSwaps.comp rootτ tracks.rootSwaps
  · have pids : tasks.map (·.1) = tasksD.map fun entry => ρ.name entry.1 := by
      rw [pids_of_rel (first := fun entry : PID × Task Term => entry.1)
        (second := fun entry : PID × Task Term => entry.1) tracks.below, pids_of_renamed tracks.renamed]
    have permPids : (tasks.map (·.1)).Perm (tasksD'.map fun entry => ρ.name entry.1) := by
      rw [pids]; exact permD.map _
    obtain ⟨tasks', perm, pids'⟩ := exists_perm_of_map (fun entry : PID × Task Term => entry.1) permPids rfl
    refine ⟨state, tasks, finished, rfl, tasks', perm, ?_⟩
    rw [← Canonical.rename_comp _ _ _ countersτ, renamedK, rename_erase, tracks.stateRenamed]
    exact rename_ofMemo rfl pids' (tracks.related.mono fun processId inside =>
      (permD.map _).mem_iff.mpr inside) tracks.finishes

/-- The forced step the configuration tracked takes alone (`forcedPick`) is a
forced step of the run's configuration, renamed, whose process does not wait
forever, and the only step the tracked configuration takes with its key. -/
theorem Tracks.forced {elapsed : PID → Nat → Nat} {rootsR : List (PID × Task Term)} {fixed : Fixed}
    {ρ : Renaming} {slack : Nat} {state : State} {tasks : List (PID × Task Term)}
    {finished : Option (Except Exception Term)} {hist : Hist} {tasksX : List (PID × Task Term)} {stateD : State}
    {tasksD : List (PID × Task Term)} {finishedD : Option (Except Exception Term)} {histD : Hist}
    (tracks : Tracks elapsed rootsR fixed ρ slack state tasks finished hist tasksX stateD tasksD finishedD histD)
    (timersD : stateD.RefsSorted) {step : Key × Event × Config Term × Bool}
    (picked : forcedPick (.running stateD tasksD finishedD false) histD = some step) :
    ∃ processId event next, (renameKey ρ step.1 = .own processId ∨ renameKey ρ step.1 = .handle processId) ∧
      (renameKey ρ step.1, event, next, true) ∈ (Config.running state tasks finished false).taggedSteps ∧
      (∀ task, (processId, task) ∈ tasks → ¬ task.WaitsForever) ∧
      ∀ keyD eventD nextD forcedD, (keyD, eventD, nextD, forcedD) ∈
          (Config.running stateD tasksD finishedD false).taggedSteps →
        renameKey ρ keyD = renameKey ρ step.1 → keyD = step.1 ∧ eventD = step.2.1 ∧ nextD = step.2.2.1 := by
  have distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1 := tracks.reachable.2.1
  have pidsX := pids_of_rel (first := fun entry : PID × Task Term => entry.1)
    (second := fun entry : PID × Task Term => entry.1) tracks.below
  have distinctX : tasksX.Pairwise fun entry entry' => entry.1 ≠ entry'.1 := by
    have mapped := List.pairwise_map.mpr distinct
    rw [pidsX] at mapped
    exact List.pairwise_map.mp mapped
  have distinctD := distinct_of_renamed tracks.renamed distinctX
  have belowX : TasksBelow .positive tasks tasksX := TasksBelow.mono Counts.slack_positive tracks.below
  obtain ⟨memD, forcedD, aloneD, notTurn, notChoose⟩ := forcedPick_spec picked
  obtain ⟨keyD, eventD, nextD, forcedD'⟩ := step
  simp only at memD forcedD aloneD notTurn notChoose ⊢
  subst forcedD
  obtain ⟨processD, kindD⟩ := Key.kind_of_takenAlone aloneD
  have ownerD : keyD.owner = some processD := by rcases kindD with rfl | rfl <;> rfl
  -- Its renaming is a forced step of the configuration above the run's.
  have related := taggedSteps_rename ρ stateD tracks.fitsD timersD tracks.aliveD tracks.renamed tracks.finishes
  rw [← tracks.stateRenamed] at related
  obtain ⟨⟨keyX, eventX, nextXX, forcedX⟩, memXX, sameKey, -, flagged⟩ := PermRel.mem related _ memD
  simp only at sameKey
  have forcedTrue : forcedX = true := flagged aloneD rfl
  subst sameKey forcedTrue
  -- The process does not wait forever in the run's configuration.
  obtain ⟨taskD, insideD⟩ : ∃ taskD, (processD, taskD) ∈ tasksD := by
    rcases kindD with rfl | rfl
    · obtain ⟨task, transition, lookup, -, -⟩ := Config.stepOf_own (Config.stepOf_of_tagged distinctD memD)
      exact ⟨task, mem_of_kernelLookup lookup⟩
    · obtain ⟨task, transition, lookup, -, -⟩ := Config.stepOf_handle (Config.stepOf_of_tagged distinctD memD)
      exact ⟨task, mem_of_kernelLookup lookup⟩
  have notForever : ∀ task, (ρ.name processD, task) ∈ tasks → ¬ task.WaitsForever := by
    intro task inside forever
    obtain ⟨⟨processX, taskX⟩, insideX, sameX, -⟩ := ListRel.mem tracks.below _ inside
    simp only at sameX
    subst sameX
    rcases tracks.idle _ task taskX inside insideX forever with choosesX | ⟨processD', named, turned⟩
    · obtain ⟨⟨processX', taskX'⟩, insideX', sameName, renamedTask⟩ := ListRel.mem tracks.renamed _ insideD
      simp only at sameName renamedTask
      have same := (lookup_of_mem distinctX insideX).symm.trans (sameName ▸ lookup_of_mem distinctX insideX')
      simp only [Option.some.injEq] at same
      subst same
      have choosesD : taskD.choosesNone = true := by rw [← choosesNone_renamed renamedTask]; exact choosesX
      have chooses := choosesNoneAt_of_mem (state := stateD) (finished := finishedD) (exhausted := false) insideD
        choosesD
      rw [ownerD, chooses] at notChoose
      cases notChoose
    · have same : processD' = processD := (Renaming.name_inj ρ).mp named
      subst same
      rw [ownerD, turned] at notTurn
      cases notTurn
  obtain ⟨nextX, memX⟩ : ∃ nextX, (renameKey ρ keyD, eventX, nextX, true) ∈
      (Config.running state tasks finished false).taggedSteps := by
    rcases kindD with rfl | rfl
    · obtain ⟨nextX, memX, -⟩ := ownTagged_above belowX memXX notForever
      exact ⟨nextX, memX⟩
    · obtain ⟨nextX, memX, -⟩ := handleTagged_above belowX memXX notForever
      exact ⟨nextX, memX⟩
  refine ⟨ρ.name processD, eventX, nextX, by rcases kindD with rfl | rfl <;> simp [renameKey], memX, notForever, ?_⟩
  intro keyD' eventD' nextD' forcedD'' memD' renamed'
  have sameKey : keyD' = keyD := by
    rcases kindD with rfl | rfl
    · exact renameKey_own renamed'
    · exact renameKey_handle renamed'
  subst sameKey
  have one := Config.stepOf_of_tagged distinctD memD'
  rw [Config.stepOf_of_tagged distinctD memD] at one
  simp only [Option.some.injEq, Prod.mk.injEq] at one
  obtain ⟨rfl, rfl⟩ := one
  exact ⟨rfl, rfl, rfl⟩

theorem renameKey_owner (ρ : Renaming) (key : Key) : (renameKey ρ key).owner = key.owner.map ρ.name := by
  cases key <;> rfl

/-- Whether a process asks to choose from no values depends on its computation
alone. -/
theorem choosesNone_same {α β : Type} (computation : Result β) (finish : Except Exception β → Option (Except Exception α))
    (wait wait' : Option (Wait × (Term → Result β))) (loop loop' : Loop β) :
    (⟨computation, finish, wait, loop⟩ : Task α).choosesNone =
      (⟨computation, finish, wait', loop'⟩ : Task α).choosesNone := by
  cases computation
  case request query next =>
    cases query
    case choose domain => cases domain <;> rfl
    all_goals rfl
  all_goals rfl

/-- Starting to wait leaves a process's computation. -/
theorem choosesNone_replay_wait {α : Type} (elapsed : PID → Nat → Nat) (task : Task α) (w : Wait) :
    (task.replay elapsed (.wait w)).choosesNone = task.choosesNone := by
  rcases task with ⟨computation, finish, wait, loop⟩
  cases computation <;> cases wait <;> simp only [Task.replay] <;> exact choosesNone_same _ _ _ _ _ _

/-- A process in the turns of its loop running out of them asks to choose from
no values. -/
theorem choosesNone_replay_idle {α : Type} (elapsed : PID → Nat → Nat) {task : Task α} (looping : task.Looping)
    (argument : Term) : (task.replay elapsed (.idle argument)).choosesNone = true := by
  obtain ⟨remaining, body, argument₀, same⟩ := looping
  rcases task with ⟨computation, finish, wait, loop⟩
  cases loop <;> simp only [Loop.turns.injEq, reduceCtorEq] at same
  cases computation <;> cases wait <;> rfl

/-- Replaying an input with its turns erased asks to choose from no values
only if replaying it does: a turn's count does not change the computation. -/
theorem choosesNone_replay_erase {α : Type} (elapsed : PID → Nat → Nat) (task : Task α) (input : Input)
    (chooses : (task.replay elapsed input.eraseTurns).choosesNone = true) :
    (task.replay elapsed input).choosesNone = true := by
  rcases task with ⟨computation, finish, wait, loop⟩
  cases input <;> simp only [Input.eraseTurns] at chooses <;> try exact chooses
  all_goals
    cases loop <;> cases computation <;> cases wait <;> (try (rename_i query _; cases query)) <;>
      simp only [Task.replay] at chooses ⊢ <;>
      first | exact chooses | rfl | (rw [choosesNone_same] at chooses; exact chooses)

/-- Processes alike but for their loops spawn children alike. -/
theorem choosesNone_replay_child {α β : Type} (elapsed : PID → Nat → Nat) {computation : Result β}
    {finish : Except Exception β → Option (Except Exception α)} {wait : Option (Wait × (Term → Result β))}
    {loop loop' : Loop β}
    (chooses : (Task.replay elapsed (⟨computation, finish, wait, loop⟩ : Task α) .child).choosesNone = true) :
    (Task.replay elapsed (⟨computation, finish, wait, loop'⟩ : Task α) .child).choosesNone = true := by
  cases computation <;> cases wait <;> simp only [Task.replay] at chooses ⊢ <;>
    first | exact chooses | (rw [choosesNone_same] at chooses; exact chooses)

/-- A process resumes as it handles a signal only while waiting. -/
theorem handleInput_waiting {α : Type} {state : State} {processId : PID} {task : Task α} {input : Input}
    (found : task.handleInput state processId = some input) : task.wait ≠ none := by
  intro none'
  simp only [Task.handleInput, none'] at found
  split at found <;> (try split at found) <;> simp_all

/-- A step of a configuration below another renamed, and the matching steps of
those, keep each process waiting forever below asking above to choose from no
values, or at a turn it took there: a process that ran out of turns below took
its turn above. -/
theorem idle_step {ρ : Renaming} {counts : Counts}
    (positive : ∀ {remaining remaining'}, counts remaining remaining' → Counts.positive remaining remaining')
    {state : State} {tasks tasksX : List (PID × Task Term)} {finished : Option (Except Exception Term)}
    (fresh : TasksFresh state tasks)
    (below : ListRel (fun entry entry' => entry.1 = entry'.1 ∧ TaskBelow counts entry.2 entry'.2) tasks tasksX)
    {stateD : State} {tasksD : List (PID × Task Term)} {histD : Hist}
    (fitsD : ρ.Fits stateD) (timersD : stateD.RefsSorted) (aliveD : ∀ entry ∈ tasksD, stateD.alive entry.1)
    (renamed : TasksRenamed ρ (ResultRenamed.Same ρ) tasksD tasksX) (stateRenamed : state = ρ.state stateD)
    (tracked : ∀ processId ∈ tasksD.map (·.1), (histD.lookup processId).isSome)
    (idle : ∀ processId task taskX, (processId, task) ∈ tasks → (processId, taskX) ∈ tasksX → task.WaitsForever →
      taskX.choosesNone = true ∨ ∃ processD, ρ.name processD = processId ∧ atTurn histD (some processD) = true)
    {key : Key} {event : Event} {state' : State} {tasks' : List (PID × Task Term)}
    {finished' : Option (Except Exception Term)} {forced : Bool}
    (mem : (key, event, .running state' tasks' finished' false, forced) ∈
      (Config.running state tasks finished false).taggedSteps)
    {nextX : Config Term} {forcedX : Bool}
    (memX : (key, event, nextX, forcedX) ∈ (Config.running state tasksX finished false).taggedSteps)
    (owns : ∀ processId, key = .own processId → ∃ task task', (processId, task) ∈ tasks ∧ (processId, task') ∈ tasksX ∧
      (task.ownInput state processId).eraseTurns = (task'.ownInput state processId).eraseTurns)
    {keyD : Key} {eventD : Event} (sameKey : key = renameKey ρ keyD) (freshD : PID → List Input → PID → Bool) :
    ∀ processId task' taskX', (processId, task') ∈ tasks' → (processId, taskX') ∈ nextX.tasks → task'.WaitsForever →
      taskX'.choosesNone = true ∨ ∃ processD, ρ.name processD = processId ∧
        atTurn (histD.step stateD tasksD keyD eventD freshD) (some processD) = true := by
  intro processId task' taskX' inside' insideX' forever
  have distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1 := fresh.1
  have pidsX := pids_of_rel (first := fun entry : PID × Task Term => entry.1)
    (second := fun entry : PID × Task Term => entry.1) below
  have distinctX : tasksX.Pairwise fun entry entry' => entry.1 ≠ entry'.1 := by
    have mapped := List.pairwise_map.mpr distinct
    rw [pidsX] at mapped
    exact List.pairwise_map.mp mapped
  have distinctD := distinct_of_renamed renamed distinctX
  -- The tasks below and above at a process.
  have belowAt : ∀ {processId task taskX}, (processId, task) ∈ tasks → (processId, taskX) ∈ tasksX →
      TaskBelow counts task taskX := by
    intro processId task taskX inside insideX
    obtain ⟨⟨processId', taskX''⟩, insideX'', same, related⟩ := ListRel.mem below _ inside
    simp only at same related
    subst same
    have equal := (lookup_of_mem distinctX insideX).symm.trans (lookup_of_mem distinctX insideX'')
    simp only [Option.some.injEq] at equal
    rw [equal]; exact related
  -- A child spawned below is none of the processes before.
  have childFresh : ∀ owner task child, (owner, task) ∈ tasks → task.ownInput state owner = .spawn child →
      ∀ entry ∈ tasks, entry.1 ≠ child := by
    intro owner task child inside spawned entry insideE same
    have named := ownInput_spawn_child spawned
    refine fresh.2.2.1 (owner, task) inside entry insideE ((state.process owner).children + 1) (Nat.lt_succ_self _) ?_
    rw [Kernel.append_eq, same, named]
    exact List.prefix_refl _
  -- A child spawned above is spawned below.
  have spawnsX : ∀ owner taskX child, key = .own owner → (owner, taskX) ∈ tasksX →
      taskX.ownInput state owner = .spawn child → ∃ task, (owner, task) ∈ tasks ∧ task.ownInput state owner = .spawn child := by
    intro owner taskX child keyed insideX spawned
    obtain ⟨task, taskX'', inside, insideX'', erased⟩ := owns owner keyed
    have equal := (lookup_of_mem distinctX insideX).symm.trans (lookup_of_mem distinctX insideX'')
    simp only [Option.some.injEq] at equal
    subst equal
    rw [spawned] at erased
    exact ⟨task, inside, eraseTurns_spawn erased⟩
  -- The process renamed above.
  have renamedAt : ∀ {processId taskX}, (processId, taskX) ∈ tasksX → ∃ processD taskD, ρ.name processD = processId ∧
      (processD, taskD) ∈ tasksD ∧ TaskRenamed ρ processD (ResultRenamed.Same ρ) taskD taskX := by
    intro processId taskX insideX
    obtain ⟨⟨processD, taskD⟩, insideD, named, related⟩ := ListRel.mem' renamed _ insideX
    simp only at named related
    exact ⟨processD, taskD, named.symm, insideD, related⟩
  rcases step_entries distinct mem (processId, task') inside' with ⟨notOwner, old⟩ |
    ⟨owner, taskO, keyed, differ, insideO, spawned, replayed⟩ | ⟨owner, taskC, insideC, kind⟩
  · -- A process the step leaves as it was, above too.
    simp only at notOwner
    rcases step_entries distinctX memX (processId, taskX') insideX' with ⟨-, oldX⟩ |
      ⟨owner, taskXO, keyed, -, insideXO, spawnedX, -⟩ | ⟨ownerX, -⟩
    · rcases idle processId task' taskX' old oldX forever with chooses | ⟨processD, named, turned⟩
      · exact .inl chooses
      refine .inr ⟨processD, named, ?_⟩
      have notOwnerD : keyD.owner ≠ some processD := fun same => by
        apply notOwner
        rw [sameKey, renameKey_owner, same, Option.map_some, named]
      have notChildD : ∀ owner task, keyD = .own owner → tasksD.lookup owner = some task →
          task.ownInput stateD owner ≠ .spawn processD := by
        intro ownerD taskD keyedD foundD spawnedD
        obtain ⟨⟨ownerX, taskXO⟩, insideXO, nameO, renamedO⟩ := ListRel.mem renamed _ (mem_of_lookup foundD)
        simp only at nameO renamedO
        have renamedInput := ownInput_rename ρ stateD fitsD timersD ownerD (aliveD _ (mem_of_lookup foundD)) renamedO
        rw [spawnedD, renameInput_spawn, ← stateRenamed, named] at renamedInput
        have spawnedX := eraseTurns_spawn renamedInput.symm
        rw [nameO] at insideXO
        obtain ⟨taskO, insideO, spawnedC⟩ := spawnsX (ρ.name ownerD) taskXO processId
          (by rw [sameKey, keyedD]; rfl) insideXO spawnedX
        exact childFresh _ taskO processId insideO spawnedC (processId, task') old rfl
      have same := step_lookup_other histD stateD tasksD keyD eventD freshD notOwnerD notChildD
      simp only [atTurn, same]
      simpa only [atTurn] using turned
    · exfalso
      obtain ⟨taskO, insideO, spawnedC⟩ := spawnsX owner taskXO processId keyed insideXO spawnedX
      exact childFresh owner taskO processId insideO spawnedC (processId, task') old rfl
    · exact absurd ownerX notOwner
  · -- A child spawned at the step, alike above.
    rcases step_entries distinctX memX (processId, taskX') insideX' with ⟨-, oldX⟩ |
      ⟨ownerX, taskXO, keyedX, -, insideXO, -, replayedX⟩ | ⟨ownerX, -⟩
    · exfalso
      have : processId ∈ tasks.map (·.1) := by rw [pidsX]; exact List.mem_map_of_mem oldX
      obtain ⟨entry, insideE, same⟩ := List.mem_map.mp this
      exact childFresh owner taskO processId insideO spawned entry insideE same
    · rw [keyed] at keyedX
      cases keyedX
      left
      simp only at replayedX replayed
      rw [replayedX]
      have chooses : (taskO.replay state.elapsed .child).choosesNone = true := by
        rw [← replayed]; exact choosesNone_of_forever forever
      cases belowAt insideO insideXO with
      | same loops => exact choosesNone_replay_child state.elapsed chooses
      | idle waits =>
        rw [ownInput_waitsForever (.mk waits)] at spawned
        cases spawned
    · rw [keyed] at ownerX
      simp only [Key.owner, Option.some.injEq] at ownerX
      exact absurd ownerX differ
  · -- The step's owner, and its task above and renamed.
    simp only at owner insideC kind
    rcases step_entries distinctX memX (processId, taskX') insideX' with ⟨notOwnerX, -⟩ |
      ⟨ownerX, -, keyedX, differX, -⟩ | ⟨-, taskXq, insideXq, kindX⟩
    · exact absurd owner notOwnerX
    · rw [keyedX] at owner
      simp only [Key.owner, Option.some.injEq] at owner
      exact absurd owner differX
    simp only at insideXq kindX
    have related := belowAt insideC insideXq
    obtain ⟨processD, taskD, named, insideD, renamedD⟩ := renamedAt insideXq
    subst named
    have foundD : tasksD.lookup processD = some taskD := lookup_of_mem distinctD insideD
    have trackedD := tracked processD (List.mem_map_of_mem insideD)
    have keyedD : ∀ {other : Key}, other = renameKey ρ keyD → (other = .own (ρ.name processD) → keyD = .own processD) ∧
        (other = .handle (ρ.name processD) → keyD = .handle processD) := by
      intro other same
      subst same
      refine ⟨fun keyed => ?_, fun keyed => ?_⟩ <;> cases keyD <;> simp only [renameKey, reduceCtorEq] at keyed <;>
        simp only [Key.own.injEq, Key.handle.injEq] at keyed ⊢ <;> exact (Renaming.name_inj ρ).mp keyed
    rcases kind with ⟨keyOwn, -, replayed⟩ | ⟨keyHandle, replayed⟩ |
      ⟨index, domain, next, value, keyChoose, waits, found, replayed⟩
    · -- Its own step.
      obtain ⟨waitsX, replayedX⟩ : taskXq.wait = none ∧
          taskX' = taskXq.replay state.elapsed (taskXq.ownInput state (ρ.name processD)) := by
        rcases kindX with ⟨-, waitsX, replayedX⟩ | ⟨keyHandle, -⟩ | ⟨_, _, _, _, keyChoose, -⟩
        · exact ⟨waitsX, replayedX⟩
        · rw [keyOwn] at keyHandle; cases keyHandle
        · rw [keyOwn] at keyChoose; cases keyChoose
      obtain ⟨task₁, task₂, inside₁, inside₂, erased⟩ := owns _ keyOwn
      have same₁ := (lookup_of_mem distinct inside₁).symm.trans (lookup_of_mem distinct insideC)
      have same₂ := (lookup_of_mem distinctX inside₂).symm.trans (lookup_of_mem distinctX insideXq)
      simp only [Option.some.injEq] at same₁ same₂
      subst same₁ same₂
      have keyDOwn := (keyedD (sameKey.symm.trans keyOwn).symm).1 rfl
      by_cases foreverC : task₁.WaitsForever
      · left
        rw [ownInput_waitsForever foreverC] at erased
        have waitX := eraseTurns_wait erased.symm
        rw [replayedX, waitX, choosesNone_replay_wait]
        exact choosesNone_of_forever (Task.waitsForever_of_ownInput waitsX waitX)
      by_cases idleC : ∃ argument, task₁.ownInput state (ρ.name processD) = .idle argument
      · obtain ⟨argument, idleC⟩ := idleC
        rw [idleC] at erased
        rcases eraseTurns_turn erased.symm with ⟨remaining, turnX⟩ | idleX
        · -- It took a turn above: so did the process renamed.
          right
          refine ⟨processD, rfl, ?_⟩
          have renamedInput := ownInput_rename ρ stateD fitsD timersD processD (aliveD _ insideD) renamedD
          rw [← stateRenamed, turnX] at renamedInput
          rw [keyDOwn]
          refine atTurn_step_own foundD trackedD ?_
          rcases turn_of_renameInput renamedInput with ⟨remaining', argument', turnD⟩ | ⟨argument', idleD⟩
          · exact .inl ⟨remaining', argument', turnD⟩
          · exact .inr ⟨argument', idleD⟩
        · left
          rw [replayedX, idleX]
          exact choosesNone_replay_idle _ ((ownInput_valid state.elapsed waitsX).2.2.2 argument idleX) argument
      cases related with
      | idle waits => exact absurd (.mk waits) foreverC
      | same loops =>
        left
        rw [replayedX]
        apply choosesNone_replay_erase
        rw [← erased]
        exact replay_choosesNone state.elapsed (loops.mono positive) _
          (fun argument same => idleC ⟨argument, same⟩) (Task.continues_ownInput _ _ _)
          (by rw [← replayed]; exact choosesNone_of_forever forever)
    · -- Its handling of a signal.
      have replayedX : taskX' = (taskXq.handleInput state (ρ.name processD)).elim taskXq
          (taskXq.replay state.elapsed) := by
        rcases kindX with ⟨keyOwn, -⟩ | ⟨-, replayedX⟩ | ⟨_, _, _, _, keyChoose, -⟩
        · rw [keyHandle] at keyOwn; cases keyOwn
        · exact replayedX
        · rw [keyHandle] at keyChoose; cases keyChoose
      have keyDHandle := (keyedD (sameKey.symm.trans keyHandle).symm).2 rfl
      have sameInput := handleInput_below state (ρ.name processD) related
      cases inputC : taskC.handleInput state (ρ.name processD) with
      | none =>
        rw [inputC] at replayed
        rw [← sameInput, inputC] at replayedX
        simp only [Option.elim] at replayed replayedX
        subst replayed replayedX
        rcases idle _ task' taskX' insideC insideXq forever with chooses | ⟨processD', named, turned⟩
        · exact .inl chooses
        have same : processD' = processD := (Renaming.name_inj ρ).mp named
        subst same
        refine .inr ⟨processD', rfl, ?_⟩
        have renamedInput := handleInput_rename ρ stateD processD' renamedD
        rw [← stateRenamed, ← sameInput, inputC, Option.map_eq_none_iff] at renamedInput
        rw [keyDHandle]
        simp only [Hist.step, foundD, renamedInput]
        exact turned
      | some input =>
        have notForever : ¬ taskC.WaitsForever := fun forever => by
          rw [Task.WaitsForever.handleInput forever] at inputC; cases inputC
        rw [inputC] at replayed
        rw [← sameInput, inputC] at replayedX
        simp only [Option.elim] at replayed replayedX
        obtain ⟨value, rfl⟩ := handleInput_reply inputC
        have waiting : taskC.wait ≠ none := handleInput_waiting inputC
        cases related with
        | idle waits => exact absurd (.mk waits) notForever
        | same loops =>
          left
          rw [replayedX]
          apply choosesNone_replay_erase
          exact replay_choosesNone state.elapsed (loops.mono positive) _ (by simp)
            (Task.continues_waiting waiting _) (by rw [← replayed]; exact choosesNone_of_forever forever)
    · -- Its choice.
      obtain ⟨domainX, nextX', valueX, waitsX, foundX, replayedX⟩ : ∃ domainX nextX' valueX,
          taskXq.wait = some (.choose domainX, nextX') ∧ domainX[index]? = some valueX ∧
          taskX' = taskXq.replay state.elapsed (.reply valueX) := by
        rcases kindX with ⟨keyOwn, -⟩ | ⟨keyHandle, -⟩ | ⟨indexX, domainX, nextX', valueX, keyChooseX, waitsX, foundX, replayedX⟩
        · rw [keyChoose] at keyOwn; cases keyOwn
        · rw [keyChoose] at keyHandle; cases keyHandle
        · rw [keyChoose] at keyChooseX
          simp only [Key.choose.injEq] at keyChooseX
          obtain ⟨-, rfl⟩ := keyChooseX
          exact ⟨domainX, nextX', valueX, waitsX, foundX, replayedX⟩
      have choices := choiceOf_rebuilt related index
      simp only [choiceOf, waits, waitsX, found, foundX, Option.some.injEq] at choices
      subst choices
      have notForever : ¬ taskC.WaitsForever := fun forever => by
        obtain ⟨waits'⟩ := forever
        rcases waits' with same | same <;> rw [same] at waits <;> simp only [reduceCtorEq, Option.some.injEq,
          Prod.mk.injEq, Wait.choose.injEq] at waits
        obtain ⟨rfl, -⟩ := waits
        simp at found
      cases related with
      | idle waits' => exact absurd (.mk waits') notForever
      | same loops =>
        left
        rw [replayedX]
        apply choosesNone_replay_erase
        exact replay_choosesNone state.elapsed (loops.mono positive) _ (by simp)
          (Task.continues_waiting (by rw [waits]; simp) _) (by rw [← replayed]; exact choosesNone_of_forever forever)

/-- Histories related stay so once a process starts waiting forever, which keys
erase. -/
theorem HistRel.extend_wait {ρ : Renaming} {alive : PID → Prop} {hist hist' : Hist}
    (related : HistRel ρ alive hist hist') (processId : PID) :
    HistRel ρ alive hist (hist'.extend processId (.wait (.choose []))) := by
  intro other inside
  rw [lookup_extend]
  split
  · rename_i same
    rw [related other inside, same]
    cases hist'.lookup processId <;> simp [eraseHistory, pushInput, eraseStep]
  · exact related other inside

end Lynx.Concurrent.Kernel.Closure
