module

import all Lynx.Concurrent.Closure.Fairness
import all Lynx.Concurrent.Closure.Progress
import all Lynx.Concurrent.Closure
import all Lynx.Concurrent.Closure.Core
import all Lynx.Concurrent.Memo
import all Lynx.Concurrent.Canonical
import all Lynx.Concurrent.Rename
import all Lynx.Concurrent.Turns
import all Lynx.Concurrent.Sleep
import all Lynx.Concurrent.Diamond
import all Lynx.Concurrent.Elapsed
import all Lynx.Concurrent.Forced
import all Lynx.Concurrent.Fair
import all Lynx.Concurrent.Frames

/-! The stages of a trail against the progress check that takes forced steps
alone, and how they move, for its soundness (`progress_sound`,
`Lynx/Concurrent/Closure/Reduced.lean`).

Which actors a configuration has a step of (`Able`), paths of steps with the
histories of their processes (`Steps`), and the same paths with every loop given
more turns (`ShiftSteps`). A stage (`Stage`) relates a trail's step to a shadow
above it and a configuration a key covers, which the shadow reaches by forced
steps pending (`PendingChain`). A stage moves (`Micro.move`): it hops along the
forced step a key takes alone, or takes the trail's step, which takes a forced
step pending (`Pushed`) or goes along an edge of the key. The moves take every
step of the trail and edges again and again, no forced step pending is kept
first forever, and an actor able at a key, renamed, is enabled in the trail
unless a forced step pending is its process's (`Micro.enables`).

The structures and inductive propositions come first, ahead of every proof, so
that none waits for the proofs before it. -/

namespace Lynx.Concurrent.Kernel.Closure

open Lynx

/-- Steps from a configuration with the histories of its processes, each a
tagged step, the histories following it. -/
inductive Steps (fresh : PID → List Input → PID → Bool) : Config Term × Hist → Config Term × Hist → Prop
  | refl (pair : Config Term × Hist) : Steps fresh pair pair
  | step {config : Config Term} {hist : Hist} {key : Key} {event : Event} {next : Config Term} {forced : Bool}
      {last : Config Term × Hist} : (key, event, next, forced) ∈ config.taggedSteps →
      Steps fresh (next, histStep config hist key event fresh) last → Steps fresh (config, hist) last

/-- A forced step pending, as the proof follows it: its key, its event, and
the step of the path that took it earlier, along an edge of the closure graph. -/
structure Pend where
  key : Key
  event : Event
  tag : Nat

/-- Forced steps from a configuration with its histories, each a process's own
step or its handling of a signal, of a process that does not wait forever,
to a configuration covered at a key, renamed. -/
inductive PendingTo (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (fixed : Fixed)
    (key : Canonical.Key) (ρ : Renaming) : Config Term → Hist → List Pend → Prop
  | covered {config : Config Term} {hist : Hist} : CoveredAt elapsed roots fixed key ρ config hist →
      PendingTo elapsed roots fixed key ρ config hist []
  | forced {config next : Config Term} {hist : Hist} {pend : Pend} {rest : List Pend} {processId : PID} :
      (pend.key = .own processId ∨ pend.key = .handle processId) →
      (pend.key, pend.event, next, true) ∈ config.taggedSteps →
      (∀ state tasks finished, config = .running state tasks finished false →
        ∀ task, (processId, task) ∈ tasks → ¬ task.WaitsForever) →
      PendingTo elapsed roots fixed key ρ next (histStep config hist pend.key pend.event fixed.fresh) rest →
      PendingTo elapsed roots fixed key ρ config hist (pend :: rest)

/-- The forced steps `chain` follows from a successor (`forcedPick`), with
their keys and events, to where it stops. -/
inductive ChainTo (fixed : Fixed) : Config Term × Hist → List (Key × Event) → Config Term × Hist → Prop
  | stop {pair : Config Term × Hist} : (∃ state tasks finished, pair.1 = .running state tasks finished false) →
      ChainTo fixed pair [] pair
  | step {pair last : Config Term × Hist} {state : State} {tasks : List (PID × Task Term)}
      {finished : Option (Except Exception Term)} {picked : Key × Event × Config Term × Bool}
      {steps : List (Key × Event)} :
      pair.1 = .running state tasks finished false → state.RefsSorted → forcedPick pair.1 pair.2 = some picked →
      ChainTo fixed (stepped pair.1 pair.2 picked fixed.fresh) steps last →
      ChainTo fixed pair ((picked.1, picked.2.1) :: steps) last

/-- What the progress check computes of each key it numbered, taking forced
steps alone or not: the configuration it stands for, the actors able there,
and its edges, one for each of its steps, or only that of the forced step it
takes alone, toward a key found after it or one whose configuration takes no
forced step alone. -/
def KeyDataR (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (fixed : Fixed)
    (seen : Std.HashMap Canonical.Key Nat) (keys : List (Config Term × List Actor × List Edge)) : Prop :=
  ∀ key index, seen.get? key = some index → ∃ config hist edges, configOf elapsed roots key = some (config, hist) ∧
    keys[index]? = some (config, able config.taggedSteps, edges) ∧
    (config.taggedSteps.mapM (fun step => (edgeOf fixed seen config hist step).map (·.1)) = some edges ∨
      ∃ step edge endKey, forcedPick config hist = some step ∧ edgeOf fixed seen config hist step = some (edge, endKey) ∧
        edges = [edge] ∧ (index < edge.target ∨ unforced elapsed roots endKey = true))

/-- A loop with `slack` more turns, before and after its first turn. -/
def _root_.Lynx.Concurrent.Kernel.Loop.shift {β : Type} (slack : Nat) : Loop β → Loop β
  | .top (some turns) => .top (some (turns + slack))
  | .turns remaining body argument => .turns (remaining + slack) body argument
  | loop => loop

/-- A process with its loop shifted by `slack` turns. -/
def _root_.Lynx.Concurrent.Kernel.Task.shift {α : Type} (slack : Nat) (task : Task α) : Task α :=
  ⟨task.computation, task.finish, task.wait, task.loop.shift slack⟩

/-- Processes with their loops shifted. -/
def shiftTasks {α : Type} (slack : Nat) (tasks : List (PID × Task α)) : List (PID × Task α) :=
  tasks.map fun entry => (entry.1, entry.2.shift slack)

def _root_.Lynx.Concurrent.Kernel.Transition.shift {α : Type} (slack : Nat) (transition : Transition α) : Transition α :=
  { transition with tasks := shiftTasks slack transition.tasks }

/-- A configuration with every loop shifted by `slack` turns. -/
def _root_.Lynx.Concurrent.Kernel.Config.shift {α : Type} (slack : Nat) : Config α → Config α
  | .running state tasks finished exhausted => .running state (shiftTasks slack tasks) finished exhausted
  | config => config

/-- A loop that shifts exactly: it starts from a number of turns and has turns
left. -/
def _root_.Lynx.Concurrent.Kernel.Loop.Shiftable {β : Type} : Loop β → Prop
  | .top none => False
  | .turns 0 .. => False
  | _ => True

/-- A process whose loop shifts exactly, or that waits forever, which no
loop's turns change. -/
def _root_.Lynx.Concurrent.Kernel.Task.Shiftable {α : Type} (task : Task α) : Prop :=
  task.loop.Shiftable ∨ task.WaitsForever

/-- Every process of a configuration shifts exactly. -/
def _root_.Lynx.Concurrent.Kernel.Config.Shiftable {α : Type} (config : Config α) : Prop :=
  ∀ entry ∈ config.tasks, entry.2.Shiftable

/-- Steps from a configuration, each from one whose loops shift exactly. -/
inductive ShiftSteps (fresh : PID → List Input → PID → Bool) : Config Term × Hist → Config Term × Hist → Prop
  | refl (pair : Config Term × Hist) : ShiftSteps fresh pair pair
  | step {config : Config Term} {hist : Hist} {key : Key} {event : Event} {next : Config Term} {forced : Bool}
      {last : Config Term × Hist} : config.Shiftable → (key, event, next, forced) ∈ config.taggedSteps →
      ShiftSteps fresh (next, histStep config hist key event fresh) last → ShiftSteps fresh (config, hist) last

/-- A loop with more than `m` turns left, in whatever turn it is. -/
def _root_.Lynx.Concurrent.Kernel.Loop.Above {β : Type} (m : Nat) : Loop β → Prop
  | .top (some turns) => m < turns
  | .top none => False
  | .turns remaining .. => m < remaining
  | .within _ => True

/-- A process whose loop has more than `m` turns left, or that waits forever. -/
def _root_.Lynx.Concurrent.Kernel.Task.Above {α : Type} (m : Nat) (task : Task α) : Prop :=
  task.loop.Above m ∨ task.WaitsForever

/-- A configuration whose processes all have more than `m` turns left. -/
def _root_.Lynx.Concurrent.Kernel.Config.Above {α : Type} (m : Nat) (config : Config α) : Prop :=
  ∀ entry ∈ config.tasks, entry.2.Above m

/-- Forced steps from a configuration to another, each a process's own step,
of a process that does not wait forever, or its handling of a signal. -/
inductive PendingChain : Config Term → List Pend → Config Term → Prop
  | nil (config : Config Term) : PendingChain config [] config
  | forced {config next last : Config Term} {pend : Pend} {rest : List Pend} {processId : PID} :
      (pend.key = .own processId ∨ pend.key = .handle processId) →
      (pend.key, pend.event, next, true) ∈ config.taggedSteps →
      (pend.key = .own processId → ∀ state tasks finished, config = .running state tasks finished false →
        ∀ task, (processId, task) ∈ tasks → ¬ task.WaitsForever) →
      PendingChain next rest last → PendingChain config (pend :: rest) last

end Lynx.Concurrent.Kernel.Closure

namespace Lynx.Concurrent.Kernel.Closure

attribute [local instance high] Kernel.pidBEq
open Lynx

/-- How forced steps pending relate after a step pushed through them: each
kept, with its key and tag, and starting a process's next turn if it did, or
absorbed by the step, or, if the step takes one of them, that one taken. -/
inductive Pushed (key : Key) : Bool → List Pend → List Pend → Prop
  | nil : Pushed key false [] []
  | pop {pend : Pend} {rest : List Pend} : pend.key = key → Pushed key true (pend :: rest) rest
  | keep {pend pend' : Pend} {rest rest' : List Pend} {popped : Bool} : pend.key ≠ key → pend'.key = pend.key →
      pend'.tag = pend.tag → (∀ processId, pend.event.iterates processId = true → pend'.event.iterates processId = true) →
      (pend'.event.unsettled = true → pend.event.unsettled = true) →
      Pushed key popped rest rest' → Pushed key popped (pend :: rest) (pend' :: rest')
  | drop {pend : Pend} {rest rest' : List Pend} {popped : Bool} : pend.key ≠ key → Pushed key popped rest rest' →
      Pushed key popped (pend :: rest) rest'

end Lynx.Concurrent.Kernel.Closure

namespace Lynx.Concurrent.Kernel.Closure

open Lynx

/-- A trail's step `n` against the reduced search: from where the start phase
ends with `turns` turns (`base turns`), one path reaches a shadow above the
trail's configuration, with histories alike, and another, through the forced
steps pending after the shadow, a configuration the key covers. -/
structure Stage (trail : Trail) (elapsed : PID → Nat → Nat) (roots : Nat → List (PID × Task Term)) (fixed : Fixed)
    (base : Nat → Config Term × Hist) (n turns margin slack : Nat) (shadow covered : Config Term × Hist)
    (pends : List Pend) (key : Canonical.Key) (ρ : Renaming) : Prop where
  shadowPath : ShiftSteps fixed.fresh (base turns) shadow
  coveredPath : ShiftSteps fixed.fresh (base turns) covered
  above : shadow.1.Above (pends.length + margin)
  below : ConfigBelow (.above slack) (trail.config n) shadow.1
  erased : HistErased shadow.2 (trail.hist fixed.fresh n)
  pending : PendingChain shadow.1 pends covered.1
  coveredAt : CoveredAt elapsed (roots turns) fixed key ρ covered.1 covered.2

end Lynx.Concurrent.Kernel.Closure

namespace Lynx.Concurrent.Kernel.Closure

-- Keys compare and hash terms as written.
attribute [local instance] Lynx.Term.decEqWritten Lynx.Term.hashableWritten
open Lynx

/-- What the moves assume of the search and of where the start phase ends,
with each number of turns. -/
structure Setting (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (rootsR : Nat → List (PID × Task Term))
    (fixed : Fixed) (computation : Result Term) (base : Nat → Config Term × Hist)
    (seen : Std.HashMap Canonical.Key Nat) (keys : List (Config Term × List Actor × List Edge)) : Prop where
  ignores : ∀ processId processId' count, elapsed processId count = elapsed processId' count
  rootPids : ∀ entry ∈ fixed.counts, entry.1 = []
  rooted : ∀ ρ : Renaming, (∀ entry ∈ fixed.counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → RootSwaps fixed.groups ρ →
    ∀ origin root, roots.lookup origin = some root → ∃ root', roots.lookup (ρ.name origin) = some root' ∧
      TaskRenamed ρ origin (ResultRenamed.Same ρ) root root'
  rootsBelow : ∀ turns, RootsBelow (rootsR turns) roots
  ghosts : ∀ turns, GhostsFit elapsed (rootsR turns) fixed
  rootsChoose : ∀ turns origin rootR root, (rootsR turns).lookup origin = some rootR → roots.lookup origin = some root →
    rootR.choosesNone = true → root.choosesNone = true
  shifted : ∀ turns more, (base turns).1.shift more = (base (turns + more)).1
  erasedBase : ∀ turns more, HistErased (base turns).2 (base (turns + more)).2
  readyBase : ∀ turns, (base turns).1.Ready elapsed
  explainedBase : ∀ turns, Explained elapsed (rootsR turns) (base turns).1.tasks (base turns).2
  baseRun : ∀ turns, ∃ events, Run (.start {} computation elapsed (some turns)) events (base turns).1
  data : KeyDataR elapsed roots fixed seen keys

/-- Where a trail stands after some moves. -/
structure Micro where
  n : Nat
  turns : Nat
  margin : Nat
  slack : Nat
  shadow : Config Term × Hist
  covered : Config Term × Hist
  pends : List Pend
  key : Canonical.Key
  ρ : Renaming
  index : Nat

end Lynx.Concurrent.Kernel.Closure

/-! ## Able actors

What a step leaves of the processes it does not take, and which actors a
configuration has a step of (`Able`): the actors able at a key are able, renamed,
in a configuration it covers (`able_of_covered`), and in one below it but for
turns (`able_below`), and forced steps of other processes keep them able
(`able_back`). -/

namespace Lynx.Concurrent.Kernel.Closure

-- Keys compare and hash terms as written.
attribute [local instance] Lynx.Term.decEqWritten Lynx.Term.hashableWritten
attribute [local instance high] Kernel.pidBEq
open Lynx

/-- A step of another key leaves a process that does not wait as it is, or
ends it. -/
theorem task_kept {state : State} {tasks : List (PID × Task Term)}
    {finished : Option (Except Exception Term)} {key : Key} {event : Event} {next : Config Term}
    (fresh : (Config.running state tasks finished false).Fresh)
    (found : (Config.running state tasks finished false).stepOf key = some (event, next))
    {processId : PID} {task : Task Term} (lookup : Kernel.lookup processId tasks = some task)
    (notWaiting : task.wait = none) (notOwn : key ≠ .own processId) :
    ∀ state' tasks' finished' exhausted', next = .running state' tasks' finished' exhausted' →
      Kernel.lookup processId tasks' = none ∨ Kernel.lookup processId tasks' = some task := by
  intro state' tasks' finished' exhausted' same
  -- Rewriting another process's task by entries that are not the process keeps it.
  have other : ∀ {other : PID} {entries : List (PID × Task Term)}, other ≠ processId →
      (∀ entry ∈ entries, entry.1 ≠ processId) →
      Kernel.lookup processId (rewriteTask other (fun _ => entries) tasks) = some task := by
    intro other entries differ missing
    rw [lookup_rewriteTask (Ne.symm differ) (fun _ entry mem => missing entry mem)]
    exact lookup
  cases key with
  | own other' =>
    have differ : other' ≠ processId := fun equal => notOwn (by rw [equal])
    obtain ⟨task', transition, lookup', head, rfl⟩ := Config.stepOf_own found
    split at same
    · simp only [Config.running.injEq] at same
      obtain ⟨-, rfl, -⟩ := same
      exact .inl (by simp [Kernel.lookup_eq])
    · simp only [Config.running.injEq] at same
      obtain ⟨-, rfl, -⟩ := same
      refine .inr (other differ fun entry mem equal => ?_)
      rcases Task.own_pids (List.mem_of_head? head) entry mem with own | ⟨child, -⟩
      · exact differ (own.symm.trans equal)
      · exact fresh.child lookup' lookup (child.symm.trans equal)
  | handle other' =>
    obtain ⟨task', transition, lookup', head, rfl⟩ := Config.stepOf_handle found
    have pids := (Task.handle_pids (List.mem_of_head? head)).1
    split at same
    · simp only [Config.running.injEq] at same
      obtain ⟨-, rfl, -⟩ := same
      exact .inl (by simp [Kernel.lookup_eq])
    simp only [Config.running.injEq] at same
    obtain ⟨-, rfl, -⟩ := same
    by_cases differ : other' = processId
    · subst differ
      rw [lookup] at lookup'
      cases lookup'
      obtain ⟨view, -, changed, -⟩ := Task.handle_change (List.mem_of_head? head)
      rw [changed]
      unfold handleChange
      split
      · exact .inl (lookup_rewriteTask_remove fresh.1)
      · obtain ⟨computation, finish, wait, loop⟩ := task
        simp only at notWaiting
        subst notWaiting
        split
        · rename_i h; cases h
        · exact .inr (lookup_rewriteTask_self lookup)
    · exact .inr (other differ fun entry mem equal => differ ((pids entry mem).symm.trans equal))
  | choose other' index =>
    obtain ⟨task', domain, resume, value, lookup', waiting, -, -, rfl⟩ := Config.stepOf_choose found
    simp only [Config.running.injEq] at same
    obtain ⟨-, rfl, -⟩ := same
    by_cases differ : other' = processId
    · subst differ
      rw [lookup] at lookup'
      cases lookup'
      rw [notWaiting] at waiting
      cases waiting
    · exact .inr (other differ fun entry mem equal => by
        simp only [List.mem_singleton] at mem; subst mem; exact differ equal)
  | _ =>
    obtain ⟨state'', rfl⟩ := Config.stepOf_keeps rfl found
    simp only [Config.running.injEq] at same
    obtain ⟨-, rfl, -⟩ := same
    exact .inr lookup

end Lynx.Concurrent.Kernel.Closure

namespace Lynx.Concurrent.Kernel.Closure

attribute [local instance high] Kernel.pidBEq
open Lynx

/-- Whether a request suspends its process reads only the staged persistent
term update. -/
theorem request_suspended_congr {state state' : State}
    (staged : state'.persistent.staged = state.persistent.staged) (processId : PID) {β : Type}
    (next : Term → Result β) (query : Request) :
    state'.request processId next query = .suspended ↔ state.request processId next query = .suspended := by
  cases query <;> simp only [State.request, staged] <;> (repeat' split) <;> simp_all [State.stage]

/-- Whether a process has a step of its own reads only its record, which
processes are gone, and the staged persistent term update. -/
theorem own_ne_nil_congr {state state' : State} {processId : PID} {task : Task Term}
    (process : state'.process processId = state.process processId) (gone : state'.gone = state.gone)
    (staged : state'.persistent.staged = state.persistent.staged) :
    task.own state' processId ≠ [] ↔ task.own state processId ≠ [] := by
  have view : state'.view processId = state.view processId := by simp only [State.view, process]
  have awaited : state'.awaitedEntry processId = state.awaitedEntry processId := by
    funext entry
    simp only [State.awaitedEntry, State.inertEntry, State.allocated, process, gone]
  obtain ⟨computation, finish, wait, loop⟩ := task
  cases wait with
  | some => simp [Task.own]
  | none =>
  cases computation with
  | receive timeout select next =>
    simp only [Task.own, view, process, awaited]
    split
    · simp
    · split <;> simp
  | request query next =>
    have same := request_suspended_congr staged processId next query
    simp only [Task.own]
    revert same
    cases state'.request processId next query <;> cases state.request processId next query <;> simp <;>
      (repeat' split) <;> simp
  | error exception => cases exception <;> simp [Task.own]
  | _ => simp [Task.own]

theorem mem_of_klookup {β : Type _} {processId : PID} {value : β} :
    ∀ {entries : List (PID × β)}, Kernel.lookup processId entries = some value → (processId, value) ∈ entries
  | [], found => by simp [Kernel.lookup_eq] at found
  | (key, value') :: rest, found => by
      simp only [Kernel.lookup_eq, List.lookup_cons] at found
      split at found
      · rename_i same
        simp only [Option.some.injEq] at found
        subst found
        have same' : processId = key := (Kernel.pidEq_iff _ _).mp same
        subst same'
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_klookup (by simpa [Kernel.lookup_eq] using found))

theorem klookup_of_mem {β : Type _} {tasks : List (PID × β)} {processId : PID} {value : β}
    (distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1) (mem : (processId, value) ∈ tasks) :
    Kernel.lookup processId tasks = some value := by
  rw [Kernel.lookup_eq, Kernel.pidBEq_eq]
  exact lookup_of_mem distinct mem

/-- Choosing reads only what the process waits for. -/
theorem choices_ne_nil_congr (state state' : State) (processId : PID) (task : Task Term) :
    task.choices state' processId ≠ [] ↔ task.choices state processId ≠ [] := by
  obtain ⟨computation, finish, wait, loop⟩ := task
  rcases wait with _ | ⟨_ | _ | _ | domain, next⟩ <;> simp [Task.choices]

/-- Which actors a configuration has a step of, for a process's own steps
and its handling of signals: a process with a step of its own or a choice, or
with a signal queued, for the sending of a monitor signal a process parked: a
process that parked one, and for those its state alone enables: a process that
ended with links or watchers left to signal or requests left to answer, a
timer, or a staged persistent term update. -/
def Able : Config Term → Actor → Prop
  | .running state tasks _ false, .own processId =>
      ∃ task, (processId, task) ∈ tasks ∧ (task.own state processId ≠ [] ∨ task.choices state processId ≠ [])
  | .running state tasks _ false, .handle processId =>
      ∃ task, (processId, task) ∈ tasks ∧ (state.process processId).queue ≠ []
  | .running state tasks _ false, .unpark processId =>
      ∃ task, (processId, task) ∈ tasks ∧ (state.process processId).parked.isSome = true
  | .running state _ _ false, .ended processId =>
      (∃ process exiting, state.record processId = some process ∧ process.exiting = some exiting ∧
        (exiting.links ≠ [] ∨ exiting.downs ≠ [] ∨ process.queue ≠ [])) ∨
      ∃ process, state.record processId = some process ∧ process.exiting = none ∧ process.dying.isSome
  | .running state _ _ false, .timer reference => ∃ timer ∈ state.timers, timer.reference = reference
  | .running state _ _ false, .commit => state.persistent.staged.isSome
  | _, _ => False

/-- A timer of the state has one with its reference among those that can fire. -/
theorem firstOfEach_mem {timer : Timer} {timers : List Timer} (inside : timer ∈ timers) :
    ∃ first ∈ firstOfEach [] timers, first.reference = timer.reference := by
  obtain ⟨first, found⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨timer, inside, beq_self_eq_true _⟩ : (timers.find? (·.reference == timer.reference)).isSome)
  have named : first.reference = timer.reference := beq_iff_eq.mp (List.find?_some (p := fun other : Timer => other.reference == timer.reference) found)
  refine ⟨first, firstOfEach_mem_iff.mpr ⟨by simp, ?_⟩, named⟩
  rw [named]
  exact found

/-- A step of a process that ended, of a timer, or of the staged persistent
term update makes its actor able, with any tasks: its state alone enables it. -/
theorem able_of_stateStep {state : State} {tasks : List (PID × Task Term)} {finished : Option (Except Exception Term)}
    {key : Key} {event : Event} {next : Config Term} {forced : Bool}
    (mem : (key, event, next, forced) ∈ (Config.running state tasks finished false).taggedSteps)
    (kind : match key with
      | .phase _ | .link .. | .release .. | .fire _ | .commit => True
      | _ => False)
    (tasks' : List (PID × Task Term)) (finished' : Option (Except Exception Term)) :
    Able (.running state tasks' finished' false) key.actor := by
  simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
    Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
    Prod.mk.injEq] at mem
  rcases mem with ((((⟨⟨before, ⟨processId', task⟩, after⟩, split, (own | choose) | handle⟩ |
    ⟨⟨processId, _⟩, -, (link | phase) | release⟩) | ⟨⟨_, _⟩, -, unpark⟩) | ⟨timer, firing, rfl, -⟩) |
    ⟨update, staged, rfl, -⟩)
  · obtain ⟨_, -, rfl, -⟩ := own
    exact kind.elim
  · obtain ⟨_, -, rfl, -⟩ := choose
    exact kind.elim
  · obtain ⟨_, -, rfl, -⟩ := handle
    exact kind.elim
  · obtain ⟨target, -, found⟩ := link
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨_, linked, rfl, -⟩ := found
    simp only [State.linkPhase] at linked
    split at linked
    · rename_i process found
      split at linked
      · rename_i exiting exits
        split at linked
        · rename_i contained
          refine .inl ⟨process, exiting, found, exits, .inl fun empty => ?_⟩
          simp [empty, Kernel.contains_eq] at contained
        · cases linked
      · cases linked
    · cases linked
  · split at phase
    · rename_i next phased
      simp only [List.mem_singleton, Prod.mk.injEq] at phase
      obtain ⟨rfl, -⟩ := phase
      simp only [State.phase] at phased
      split at phased
      · rename_i process found
        split at phased
        · rename_i exiting exits
          refine .inl ⟨process, exiting, found, exits, ?_⟩
          split at phased
          · cases phased
          · rename_i downs
            exact .inr (.inl (by simp [downs]))
          · split at phased
            · rename_i queued
              exact .inr (.inr (by simp [queued]))
            · cases phased
        · rename_i live
          split at phased
          · rename_i reason dying
            exact .inr ⟨process, found, live, by simp [dying]⟩
          · cases phased
      · cases phased
    · cases phase
  · obtain ⟨reference, -, found⟩ := release
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨_, released, rfl, -⟩ := found
    simp only [State.releasePhase] at released
    split at released
    · rename_i process found
      split at released
      · rename_i ending
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at ending
        exact .inr ⟨process, found, ending.1.1, ending.1.2⟩
      · cases released
    · cases released
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at unpark
    obtain ⟨_, -, rfl, -⟩ := unpark
    exact kind.elim
  · exact ⟨timer, mem_firstOfEach firing, rfl⟩
  · show state.persistent.staged.isSome = true
    cases found : state.persistent.staged with
    | none => simp [found] at staged
    | some _ => rfl

/-- A step sending a monitor signal a process parked makes its actor able. -/
theorem able_of_unparkStep {state : State} {tasks : List (PID × Task Term)} {finished : Option (Except Exception Term)}
    {processId : PID} {event : Event} {next : Config Term} {forced : Bool}
    (mem : (Key.unpark processId, event, next, forced) ∈ (Config.running state tasks finished false).taggedSteps) :
    Able (.running state tasks finished false) (.unpark processId) := by
  simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
    Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
    Prod.mk.injEq] at mem
  rcases mem with ((((⟨⟨before, ⟨processId', task⟩, after⟩, split, (own | choose) | handle⟩ |
    ⟨⟨_, _⟩, -, (link | phase) | release⟩) | ⟨⟨processId', task⟩, inside, unpark⟩) | ⟨_, -, key, -⟩) |
    ⟨_, -, key, -⟩)
  · obtain ⟨_, -, key, -⟩ := own
    cases key
  · obtain ⟨_, -, key, -⟩ := choose
    cases key
  · obtain ⟨_, -, key, -⟩ := handle
    cases key
  · obtain ⟨_, -, found⟩ := link
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨_, -, key, -⟩ := found
    cases key
  · split at phase
    · simp only [List.mem_singleton, Prod.mk.injEq] at phase
      obtain ⟨key, -⟩ := phase
      cases key
    · cases phase
  · obtain ⟨_, -, found⟩ := release
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨_, -, key, -⟩ := found
    cases key
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at unpark
    obtain ⟨_, parked, key, -⟩ := unpark
    cases key
    exact ⟨task, inside, by simp [parked]⟩
  · cases key
  · cases key

theorem Able.enables {config : Config Term} {actor : Actor} (able : Able config actor)
    (distinct : ∀ state tasks finished, config = .running state tasks finished false →
      tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1) : config.Enables actor := by
  match config, actor, able with
  | .running state tasks finished false, .own processId, able =>
    obtain ⟨task, inside, own | choices⟩ := able
    · exact (enables_of_task (distinct _ _ _ rfl) inside).1 own
    · exact (enables_of_task (distinct _ _ _ rfl) inside).2.1 choices
  | .running state tasks finished false, .handle processId, able =>
    obtain ⟨task, inside, queued⟩ := able
    exact (enables_of_task (distinct _ _ _ rfl) inside).2.2 queued
  | .running state tasks finished false, .unpark processId, able =>
    obtain ⟨task, inside, parked⟩ := able
    obtain ⟨target, found⟩ := Option.isSome_iff_exists.mp parked
    have mem : (Key.unpark processId, Event.unpark processId,
        Config.running (state.unpark processId).normalize tasks finished false, false) ∈
        (Config.running state tasks finished false).taggedSteps := by
      simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
        List.mem_append, List.mem_filterMap]
      exact .inl (.inl (.inr ⟨_, inside, by simp [found]⟩))
    exact ⟨_, _, Config.step_of_stepOf (Config.stepOf_of_tagged (distinct _ _ _ rfl) mem), tagged_actor mem⟩
  | .running state tasks finished false, .ended processId, able =>
    have taggedOf : ∀ {key event next forced}, (key, event, next, forced) ∈
        (Config.running state tasks finished false).taggedSteps →
        (Config.running state tasks finished false).Enables key.actor :=
      fun mem => ⟨_, _, Config.step_of_stepOf (Config.stepOf_of_tagged (distinct _ _ _ rfl) mem), tagged_actor mem⟩
    rcases able with ⟨process, exiting, found, exits, left⟩ | ⟨process, found, live, dying⟩
    rotate_left
    · -- A process ending owning tables deletes one, or ends once it owns none.
      have recorded : (processId, process) ∈ state.processes := mem_of_klookup found
      obtain ⟨reason, dying⟩ := Option.isSome_iff_exists.mp dying
      cases owns : state.ownsTables processId with
      | false =>
        refine taggedOf (key := .phase processId) (event := .phase processId)
          (next := .running (state.terminate processId reason).normalize tasks finished false)
          (forced := state.dropsDown processId) ?_
        simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
          List.mem_append, List.mem_flatMap]
        refine .inl (.inl (.inl (.inr ⟨_, recorded, .inl (.inr ?_)⟩)))
        simp [State.phase, found, live, dying, owns]
      | true =>
        obtain ⟨table, inside, owner⟩ : ∃ table ∈ state.tables, table.owner = processId := by
          simpa [State.ownsTables] using owns
        refine taggedOf (key := .release processId table.reference) (event := .phase processId)
          (next := .running (state.bequeath processId table.reference).normalize tasks finished false) (forced := false) ?_
        simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
          List.mem_append, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff]
        refine .inl (.inl (.inl (.inr ⟨_, recorded, .inr ⟨table.reference, ?_, _, ?_, rfl⟩⟩)))
        · simp only [State.releases, found, live, dying, Option.isNone_none, Option.isSome_some, Bool.and_self,
            ↓reduceIte, Kernel.map_eq, Kernel.filter_eq, List.mem_map, List.mem_filter]
          exact ⟨table, ⟨inside, by simp [owner]⟩, rfl⟩
        · have owned : Kernel.any state.tables (fun other => other.reference == table.reference &&
              other.owner == processId) = true := by
            simp only [Kernel.any_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
            exact ⟨table, inside, rfl, owner⟩
          simp only [State.releasePhase, found, live, dying, Option.isNone_none, Option.isSome_some, Bool.true_and,
            owned, ↓reduceIte]
    have recorded : (processId, process) ∈ state.processes := mem_of_klookup found
    have processed : state.process processId = process := by simp [State.process, found]
    by_cases linked : exiting.links = []
    · have next : ∃ next, state.phase processId = some next := by
        simp only [State.phase, found, exits, linked]
        cases downsEq : exiting.downs with
        | cons => exact ⟨_, rfl⟩
        | nil =>
          cases queueEq : process.queue with
          | cons => exact ⟨_, rfl⟩
          | nil =>
            rcases left with links | downs | queued
            · exact absurd linked links
            · exact absurd downsEq downs
            · exact absurd queueEq queued
      obtain ⟨next, phased⟩ := next
      refine taggedOf (key := .phase processId) (event := .phase processId)
        (next := .running next.normalize tasks finished false) (forced := state.dropsDown processId) ?_
      simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
        List.mem_append, List.mem_flatMap]
      exact .inl (.inl (.inl (.inr ⟨_, recorded, .inl (.inr (by rw [phased]; exact List.mem_singleton_self _))⟩)))
    · obtain ⟨target, rest, links⟩ := List.exists_cons_of_ne_nil linked
      have linking : ∃ next, state.linkPhase processId target = some next := by
        simp only [State.linkPhase, found, exits, links, Kernel.contains_eq, List.contains_cons, beq_self_eq_true,
          Bool.true_or, ↓reduceIte]
        exact ⟨_, rfl⟩
      obtain ⟨next, linked'⟩ := linking
      refine taggedOf (key := .link processId target) (event := .phase processId)
        (next := .running next.normalize tasks finished false) (forced := false) ?_
      simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
        List.mem_append, List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff]
      refine .inl (.inl (.inl (.inr ⟨_, recorded, .inl (.inl ⟨target, ?_, next, linked', rfl⟩)⟩)))
      simp [State.exitLinks, processed, exits, links]
  | .running state tasks finished false, .timer reference, able =>
    obtain ⟨timer, inside, rfl⟩ := able
    obtain ⟨first, firing, named⟩ := firstOfEach_mem inside
    have mem : (Key.fire first.reference, Event.fire first.reference,
        Config.running (state.fire first).normalize tasks finished false, false) ∈
        (Config.running state tasks finished false).taggedSteps := by
      simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
        List.mem_append, List.mem_map]
      exact .inl (.inr ⟨first, firing, rfl⟩)
    rw [← named]
    exact ⟨_, _, Config.step_of_stepOf (Config.stepOf_of_tagged (distinct _ _ _ rfl) mem), tagged_actor mem⟩
  | .running state tasks finished false, .commit, able =>
    obtain ⟨update, staged⟩ := Option.isSome_iff_exists.mp able
    have mem : (Key.commit, Event.commit update.owner,
        Config.running state.commit.normalize tasks finished false, false) ∈
        (Config.running state tasks finished false).taggedSteps := by
      simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
        List.mem_append, List.mem_map, staged]
      exact .inr ⟨update, by simp, rfl⟩
    exact ⟨_, _, Config.step_of_stepOf (Config.stepOf_of_tagged (distinct _ _ _ rfl) mem), tagged_actor mem⟩

/-- A process's own forced step or forced handling of a signal changes only
its record and task, and keeps its parked monitor signal: the actors of other
processes able after it are able before it, and so are the process's handling
of signals after its own step and its sending of the monitor signal it
parked. -/
theorem able_back {elapsed : PID → Nat → Nat} {config next : Config Term} (reachable : config.Reachable elapsed)
    {keyF : Key} {eventF : Event} (forced : (keyF, eventF, next, true) ∈ config.taggedSteps) {processF : PID}
    (kind : keyF = .own processF ∨ keyF = .handle processF) {actor : Actor} (able : Able next actor)
    (differ : ∀ processId, (actor = .own processId → processId ≠ processF) ∧
      (actor = .handle processId → keyF ≠ .handle processId)) :
    Able config actor := by
  obtain ⟨state, tasks, finished, rfl⟩ := Config.Reachable.running forced
  obtain ⟨process, process', task, task', found, -, lookup, -, rfl, live', queue', parked'⟩ :=
    Config.alone_forced_next reachable forced kind
  have distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1 := reachable.2.1
  have reachable' := reachable.step (Config.step_of_stepOf (reachable.stepOf forced))
  have distinct' := reachable'.2.1
  have aliveF : state.alive processF = true := reachable.2.2.1 _ (mem_of_klookup lookup)
  have gone : (state.set processF process').gone = state.gone := by
    funext other
    simp only [State.gone, State.alive, State.record_set]
    by_cases same : other = processF
    · subst same
      obtain ⟨process₀, found₀, live₀⟩ := State.alive_iff.mp aliveF
      simp [found₀, live₀, live']
    · simp [same]
  have processOther : ∀ other, other ≠ processF → (state.set processF process').process other = state.process other := by
    intro other differ
    simp [State.process, State.record_set, differ]
  -- A process other than the forced one keeps its task.
  have taskOther : ∀ other otherTask, other ≠ processF →
      (other, otherTask) ∈ rewriteTask processF (fun _ => [(processF, task')]) tasks → (other, otherTask) ∈ tasks := by
    intro other otherTask differ inside
    have found' := klookup_of_mem distinct' inside
    rw [lookup_rewriteTask differ (fun _ entry mem => by
      simp only [List.mem_singleton] at mem; subst mem; exact Ne.symm differ)] at found'
    exact mem_of_klookup found'
  match actor, able with
  | .own processId, ⟨otherTask, inside, steps⟩ =>
    have differ' := (differ processId).1 rfl
    refine ⟨otherTask, taskOther _ _ differ' inside, ?_⟩
    rcases steps with own | choices
    · exact .inl ((own_ne_nil_congr (processOther _ differ') gone rfl).mp own)
    · exact .inr ((choices_ne_nil_congr state _ processId otherTask).mp choices)
  | .handle processId, ⟨otherTask, inside, queued⟩ =>
    by_cases same : processId = processF
    · subst same
      refine ⟨task, mem_of_klookup lookup, ?_⟩
      have own : keyF = .own processId := by
        rcases kind with own | handle
        · exact own
        · exact absurd handle ((differ processId).2 rfl)
      have record : (state.set processId process').process processId = process' := by
        simp [State.process, State.record_set]
      have record₀ : state.process processId = process := by simp [State.process, found]
      rw [record, queue' own] at queued
      rw [record₀]
      exact queued
    · exact ⟨otherTask, taskOther _ _ same inside, by rw [← processOther _ same]; exact queued⟩
  | .unpark processId, ⟨otherTask, inside, parked⟩ =>
    by_cases same : processId = processF
    · subst same
      refine ⟨task, mem_of_klookup lookup, ?_⟩
      have record : (state.set processId process').process processId = process' := by
        simp [State.process, State.record_set]
      have record₀ : state.process processId = process := by simp [State.process, found]
      rw [record, parked'] at parked
      rw [record₀]
      exact parked
    · exact ⟨otherTask, taskOther _ _ same inside, by rw [← processOther _ same]; exact parked⟩
  | .ended processId, .inl ⟨process₀, exiting, found₀, exits, left⟩ =>
    by_cases same : processId = processF
    · subst same
      simp only [State.record_set, ↓reduceIte, Option.some.injEq] at found₀
      subst found₀
      rw [live'] at exits
      cases exits
    · simp only [State.record_set, same, ↓reduceIte] at found₀
      exact .inl ⟨process₀, exiting, found₀, exits, left⟩
  | .ended processId, .inr ⟨process₀, found₀, live₀, dying₀⟩ =>
    by_cases same : processId = processF
    · subst same
      simp only [State.record_set, ↓reduceIte, Option.some.injEq] at found₀
      subst found₀
      -- The forced process keeps a task, so it is not ending.
      have dead := reachable'.2.2.2.2 (processId, _) (lookup_rewriteTask_self lookup |> mem_of_klookup)
      simp [State.process, State.record_set] at dead
      rw [dead] at dying₀
      cases dying₀
    · simp only [State.record_set, same, ↓reduceIte] at found₀
      exact .inr ⟨process₀, found₀, live₀, dying₀⟩
  | .timer _, able => exact able
  | .commit, able => exact able

/-- An actor able in a configuration is able in one below it, alike but for
fewer turns, none of whose processes waits forever. -/
theorem able_below {slack : Nat} {state : State} {tasks tasks' : List (PID × Task Term)}
    {finished : Option (Except Exception Term)} (below : TasksBelow (.above slack) tasks tasks')
    (busy : ∀ entry ∈ tasks, entry.2.idle = false) {actor : Actor}
    (able : Able (.running state tasks' finished false) actor) : Able (.running state tasks finished false) actor := by
  have positive : ∀ {remaining remaining' : Nat}, Counts.above slack remaining remaining' →
      Counts.positive remaining remaining' := fun more _ => by
    simp only [Counts.above] at more; omega
  match actor, able with
  | .own processId, ⟨task', inside', steps⟩ =>
    obtain ⟨⟨processId₀, task⟩, inside, same, tasked⟩ := ListRel.mem' below _ inside'
    simp only at same tasked
    subst same
    refine ⟨task, inside, ?_⟩
    cases tasked with
    | same loops =>
      rcases steps with own | choices
      · exact .inl (ListRel.ne_nil' (own_same state processId₀ (loops.mono positive) Counts.Steps.anyAfter) own)
      · exact .inr (ListRel.ne_nil' (choices_same state processId₀ loops) choices)
    | idle waits spent fresh =>
      rcases waits with rfl | rfl
      · exact .inl (by simp [Task.own, State.request])
      · have := busy _ inside
        simp [Task.idle] at this
  | .handle processId, ⟨task', inside', queued⟩ =>
    obtain ⟨⟨processId₀, task⟩, inside, same, -⟩ := ListRel.mem' below _ inside'
    simp only at same
    subst same
    exact ⟨task, inside, queued⟩
  | .unpark processId, ⟨task', inside', parked⟩ =>
    obtain ⟨⟨processId₀, task⟩, inside, same, -⟩ := ListRel.mem' below _ inside'
    simp only at same
    subst same
    exact ⟨task, inside, parked⟩
  | .ended _, able => exact able
  | .timer _, able => exact able
  | .commit, able => exact able

end Lynx.Concurrent.Kernel.Closure

namespace Lynx.Concurrent.Kernel.Closure

open Lynx

section Covered

variable {elapsed : PID → Nat → Nat} {roots rootsR : List (PID × Task Term)} {fixed : Fixed}

/-- The actors able in the configuration a key stands for are able in one the
key covers, renamed, but for a process's own steps when it waits forever
there, and the processes alive there are the key's, renamed. -/
theorem able_of_covered (ignores : ∀ processId processId' count, elapsed processId count = elapsed processId' count)
    (rooted : ∀ ρ : Renaming, (∀ entry ∈ fixed.counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → RootSwaps fixed.groups ρ →
      ∀ origin root, roots.lookup origin = some root → ∃ root', roots.lookup (ρ.name origin) = some root' ∧
        TaskRenamed ρ origin (ResultRenamed.Same ρ) root root')
    (rootsBelow : RootsBelow rootsR roots)
    (rootsChoose : ∀ origin rootR root, rootsR.lookup origin = some rootR → roots.lookup origin = some root →
      rootR.choosesNone = true → root.choosesNone = true)
    {key : Canonical.Key} {ρ : Renaming} {config : Config Term} {hist : Hist}
    (covered : CoveredAt elapsed rootsR fixed key ρ config hist)
    {configK : Config Term} {histK : Hist} (rebuilt : configOf elapsed roots key = some (configK, histK)) :
    (∀ actor ∈ able configK.taggedSteps, (∀ processId, actor = .own processId →
        ∀ state tasks finished task, config = .running state tasks finished false → (ρ.name processId, task) ∈ tasks →
          ¬ task.WaitsForever) →
      Able config (actor.rename ρ)) ∧
      ∀ processId, config.runs processId = true → ∃ processId' ∈ pidsOf configK, ρ.name processId' = processId := by
  obtain ⟨reachable, explained, fitsK, state, tasks, finished, rfl, tasksV, permV, renamedK⟩ := covered
  have readyV := Config.Reachable.perm reachable permV
  obtain ⟨tasksX, stateD, tasksD, finishedD, rfl, timersD, tracks⟩ := Tracks.of_covered ignores rooted rootsBelow
    rootsChoose readyV (Explained.perm explained permV) fitsK renamedK rebuilt
  -- A process of the key's configuration, renamed, and the covered one's.
  have locate : ∀ {processId task}, (processId, task) ∈ tasksD → ∃ taskX taskV,
      (ρ.name processId, taskX) ∈ tasksX ∧ TaskRenamed ρ processId (ResultRenamed.Same ρ) task taskX ∧
      (ρ.name processId, taskV) ∈ tasks ∧ TaskBelow (.slack rebuiltSlack) taskV taskX := by
    intro processId task insideD
    obtain ⟨⟨processX, taskX⟩, insideX, sameX, renamedX⟩ := ListRel.mem tracks.renamed _ insideD
    simp only at sameX renamedX
    subst sameX
    obtain ⟨⟨processV, taskV⟩, insideV, sameV, belowV⟩ := ListRel.mem' tracks.below _ insideX
    simp only at sameV belowV
    subst sameV
    exact ⟨taskX, taskV, insideX, renamedX, permV.mem_iff.mpr insideV, belowV⟩
  refine ⟨fun actor member busy => ?_, fun processId running => ?_⟩
  · obtain ⟨⟨keyS, eventS, nextS, forcedS⟩, inStep, processId, choice⟩ := mem_able member
    obtain ⟨owns, chooses, handles⟩ := tagged_task inStep
    rcases choice with ⟨rfl, keyed⟩ | ⟨rfl, keyed⟩ | ⟨rfl, keyed⟩ | stateOnly
    rotate_left 3
    · -- A step its state alone enables, which the renamed configuration has, renamed.
      have shared : ∀ {keyS : Key} {eventS : Event} {nextS : Config Term} {forcedS : Bool},
          (keyS, eventS, nextS, forcedS) ∈ (Config.running stateD tasksD finishedD false).taggedSteps →
          (match keyS with
            | .phase _ | .link .. | .release .. | .fire _ | .commit => True
            | _ => False) →
          Able (.running state tasks finished false) (keyS.actor.rename ρ) := by
        intro keyS eventS nextS forcedS inStep kind
        obtain ⟨⟨keyX, eventX, nextX, forcedX⟩, memX, sameX, -⟩ := PermRel.mem (taggedSteps_rename ρ stateD
          tracks.fitsD timersD tracks.aliveD tracks.renamed tracks.finishes) _ inStep
        simp only at sameX
        subst sameX
        have renamedAble := able_of_stateStep memX (by revert kind; cases keyS <;> simp [renameKey]) tasks finished
        rw [renameKey_actor, ← tracks.stateRenamed] at renamedAble
        exact renamedAble
      rcases stateOnly with ⟨same, keyed | ⟨target, keyed⟩ | ⟨reference, keyed⟩⟩ | ⟨reference, same, keyed⟩ |
          ⟨same, keyed⟩ <;>
        simp only at keyed <;> subst keyed <;> subst same
      · exact shared inStep trivial
      · exact shared inStep trivial
      · exact shared inStep trivial
      · exact shared inStep trivial
      · exact shared inStep trivial
    · simp only at keyed
      have nonempty : ∃ task, (processId, task) ∈ tasksD ∧ (task.own stateD processId ≠ [] ∨
          task.choices stateD processId ≠ []) := by
        rcases keyed with keyed | ⟨index, keyed⟩
        · obtain ⟨task, inside, own⟩ := owns processId keyed
          exact ⟨task, inside, .inl own⟩
        · obtain ⟨task, inside, choices⟩ := chooses processId index keyed
          exact ⟨task, inside, .inr choices⟩
      obtain ⟨task, insideD, steps⟩ := nonempty
      obtain ⟨taskX, taskV, -, renamedX, insideV, belowV⟩ := locate insideD
      show Able (.running state tasks finished false) (.own (ρ.name processId))
      refine ⟨taskV, insideV, ?_⟩
      cases belowV with
      | idle waits => exact absurd (.mk waits) (busy processId rfl _ _ _ _ rfl insideV)
      | same loopsV =>
      rw [tracks.stateRenamed]
      rcases steps with own | choices
      · have ownX := ListRel.ne_nil (ρ.own_rename stateD tracks.fitsD timersD processId (tracks.aliveD _ insideD) renamedX) own
        exact .inl (ListRel.ne_nil' (own_same (ρ.state stateD) (ρ.name processId)
          (loopsV.mono Counts.slack_positive) Counts.Steps.anyAfter) ownX)
      · have choicesX := ListRel.ne_nil (ρ.choices_rename stateD processId renamedX) choices
        exact .inr (ListRel.ne_nil' (choices_same (ρ.state stateD) (ρ.name processId) loopsV) choicesX)
    · simp only at keyed
      obtain ⟨task, insideD, queued⟩ := handles processId keyed
      obtain ⟨taskX, taskV, -, -, insideV, -⟩ := locate insideD
      refine ⟨taskV, insideV, ?_⟩
      rw [tracks.stateRenamed, Renaming.process_state, Renaming.process_queue]
      simpa using queued
    · -- The sending of a parked monitor signal, which the renamed configuration has, renamed, and so the covered
      -- one.
      simp only at keyed
      obtain ⟨⟨keyX, eventX, nextX, forcedX⟩, memX, sameX, -⟩ := PermRel.mem (taggedSteps_rename ρ stateD
        tracks.fitsD timersD tracks.aliveD tracks.renamed tracks.finishes) _ inStep
      simp only at sameX
      subst sameX keyed
      obtain ⟨taskX, insideX, parked⟩ := able_of_unparkStep memX
      obtain ⟨⟨_, taskV⟩, insideV, rfl, -⟩ := ListRel.mem' tracks.below _ insideX
      show Able (.running state tasks finished false) (.unpark (ρ.name processId))
      rw [← tracks.stateRenamed] at parked
      exact ⟨taskV, permV.mem_iff.mpr insideV, parked⟩
  · simp only [Config.runs, Kernel.any_eq, List.any_eq_true] at running
    obtain ⟨⟨processId₀, task⟩, inside, same⟩ := running
    have : processId ∈ tasksV.map (·.1) := by
      rw [show processId = processId₀ from (Kernel.pidEq_iff _ _).mp same |>.symm]
      exact (permV.map (·.1)).mem_iff.mp (List.mem_map_of_mem inside)
    rw [pids_of_rel (first := fun entry : PID × Task Term => entry.1)
      (second := fun entry : PID × Task Term => entry.1) tracks.below, pids_of_renamed tracks.renamed] at this
    obtain ⟨entry, insideD, named⟩ := List.mem_map.mp this
    exact ⟨entry.1, List.mem_map_of_mem insideD, named⟩

end Covered

/-! ## Paths of steps

Paths of steps from a configuration with the histories of its processes
(`Steps`), and configurations alike but for more turns (`Counts.plus`), whose
forced steps are alike (`forced_below`). -/

/-- What a configuration a path reaches from a ready one satisfies. -/
theorem Steps.ready {elapsed : PID → Nat → Nat} {fresh : PID → List Input → PID → Bool}
    {first last : Config Term × Hist} (steps : Steps fresh first last) (ready : first.1.Ready elapsed) :
    last.1.Ready elapsed := by
  induction steps with
  | refl => exact ready
  | @step config hist key event next forced last mem _ ih =>
    obtain ⟨state, tasks, finished, rfl⟩ := Config.Reachable.running mem
    exact ih (ready.step (Config.step_of_stepOf (ready.1.stepOf mem)))

/-- Every process of a configuration a path reaches is its first task
replaying the inputs its history holds. -/
theorem Steps.explained {elapsed : PID → Nat → Nat} {rootsR : List (PID × Task Term)} {fixed : Fixed}
    (ghosts : GhostsFit elapsed rootsR fixed) {first last : Config Term × Hist}
    (steps : Steps fixed.fresh first last) (ready : first.1.Ready elapsed)
    (explained : Explained elapsed rootsR first.1.tasks first.2) : Explained elapsed rootsR last.1.tasks last.2 := by
  induction steps with
  | refl => exact explained
  | @step config hist key event next forced last mem _ ih =>
    obtain ⟨state, tasks, finished, rfl⟩ := Config.Reachable.running mem
    have step := Config.step_of_stepOf (ready.1.stepOf mem)
    have ready' := ready.step step
    obtain ⟨state', tasks', finished', exhausted', rfl⟩ := Config.successors_running _ step
    exact ih ready' (Explained.step explained ready.1.1.1.2.1 ghosts.templates ready.1.2.1 mem
      (distinctTasks_of_pairwise ready'.1.2.1))

/-- Loops of the second configuration with at least `slack` turns more. -/
abbrev _root_.Lynx.Concurrent.Kernel.Counts.plus (slack : Nat) : Counts := fun remaining remaining' =>
  remaining + slack ≤ remaining'

/-- Below one configuration alike but for more turns, then another with more
turns again, is below the last. -/
theorem _root_.Lynx.Concurrent.Kernel.TaskBelow.plus {slack more : Nat} {task task₁ task₂ : Task Term}
    (below : TaskBelow (.above slack) task task₁) (plus : TaskBelow (.plus more) task₁ task₂) :
    TaskBelow (.above (slack + more)) task task₂ := by
  cases below with
  | same loops =>
    cases plus with
    | same loops' =>
      refine .same ?_
      cases loops with
      | top chosen chosen' le =>
        cases loops' with
        | top _ chosen'' le' => exact .top _ _ fun fuel => Nat.lt_of_lt_of_le (Nat.add_lt_add_right (le fuel) more) (le' fuel)
      | turns body le =>
        cases loops' with
        | turns _ le' => exact .turns body (Nat.lt_of_lt_of_le (Nat.add_lt_add_right le more) le')
      | withinNone => cases loops'; exact .withinNone
      | withinSome remaining => cases loops'; exact .withinSome remaining
    | idle waits spent fresh argument =>
      exact .idle waits (fun spent' => spent (loops.spent spent')) fresh (loops.argument.trans argument)
  | idle waits spent fresh argument =>
    cases plus with
    | same loops' =>
      exact .idle waits (fun spent' => loops'.spent (spent spent')) fresh (argument.trans loops'.argument)
    | idle waits' spent' fresh' argument' =>
      exact .idle waits (fun s => spent' (spent s)) fresh' (argument.trans argument')

theorem _root_.Lynx.Concurrent.Kernel.ConfigBelow.plus {slack more : Nat} {config config₁ config₂ : Config Term}
    (below : ConfigBelow (.above slack) config config₁) (plus : ConfigBelow (.plus more) config₁ config₂) :
    ConfigBelow (.above (slack + more)) config config₂ := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩ <;>
    rcases config₁ with _ | ⟨state₁, tasks₁, finished₁, exhausted₁⟩ <;>
    rcases config₂ with _ | ⟨state₂, tasks₂, finished₂, exhausted₂⟩
  all_goals try exact absurd below id
  all_goals try exact absurd plus id
  obtain ⟨rfl, tasksBelow, rfl, rfl⟩ := below
  obtain ⟨rfl, tasksPlus, rfl, rfl⟩ := plus
  refine ⟨rfl, ?_, rfl, rfl⟩
  induction tasksBelow generalizing tasks₂ with
  | nil => cases tasksPlus; exact .nil
  | cons head _ ih =>
    cases tasksPlus with
    | cons head' rest' => exact .cons ⟨head.1.trans head'.1, head.2.plus head'.2⟩ (ih _ rest')

theorem ListRel.head? {γ δ : Type _} {related : γ → δ → Prop} {l : List γ} {l' : List δ} (rel : ListRel related l l')
    {x : γ} (head : l.head? = some x) : ∃ x', l'.head? = some x' ∧ related x x' := by
  cases rel with
  | nil => cases head
  | cons first _ => simp only [List.head?_cons, Option.some.injEq] at head ⊢; subst head; exact ⟨_, rfl, first⟩

attribute [local instance high] Kernel.pidBEq in
/-- A process's own forced step, or forced handling of a signal, of a process
that does not wait forever, is forced in a configuration alike but for turns. -/
theorem forced_below {counts counts' : Counts} (steps : Counts.Steps counts counts') {state : State}
    {tasks tasks' : List (PID × Task Term)}
    {finished : Option (Except Exception Term)} (below : TasksBelow counts tasks tasks')
    (distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1) {key : Key} {processId : PID}
    (kind : key = .own processId ∨ key = .handle processId)
    (busy : ∀ task, (processId, task) ∈ tasks → ¬ task.WaitsForever)
    {event : Event} {next next' : Config Term} {forced' : Bool}
    (mem : (key, event, next, true) ∈ (Config.running state tasks finished false).taggedSteps)
    (mem' : (key, event, next', forced') ∈ (Config.running state tasks' finished false).taggedSteps) :
    forced' = true := by
  have pids := pids_of_rel (first := fun entry : PID × Task Term => entry.1)
    (second := fun entry : PID × Task Term => entry.1) below
  have distinct' : tasks'.Pairwise fun entry entry' => entry.1 ≠ entry'.1 := by
    have mapped := List.pairwise_map.mpr distinct
    rw [pids] at mapped
    exact List.pairwise_map.mp mapped
  -- The process, and its task below.
  obtain ⟨task, task', inside, inside', tasked⟩ : ∃ task task', (processId, task) ∈ tasks ∧
      (processId, task') ∈ tasks' ∧ TaskBelow counts task task' := by
    obtain ⟨owns, -, handles⟩ := tagged_task mem
    obtain ⟨task, inside, -⟩ : ∃ task, (processId, task) ∈ tasks ∧ True := by
      rcases kind with rfl | rfl
      · obtain ⟨task, inside, -⟩ := owns _ rfl; exact ⟨task, inside, trivial⟩
      · obtain ⟨task, inside, -⟩ := handles _ rfl; exact ⟨task, inside, trivial⟩
    obtain ⟨⟨processId', task'⟩, inside', same, tasked⟩ := ListRel.mem below _ inside
    simp only at same tasked
    subst same
    exact ⟨task, task', inside, inside', tasked⟩
  have lookup := klookup_of_mem distinct inside
  have lookup' := klookup_of_mem distinct' inside'
  obtain ⟨computation, finish, wait, loop⟩ := task
  cases tasked with
  | idle waits => exact absurd (.mk waits) (busy _ inside)
  | @same β computation finish wait loop loop' loops =>
  rcases kind with rfl | rfl
  · obtain ⟨transition, head⟩ : ∃ transition, (Task.own state processId
        ⟨computation, finish, wait, loop⟩).head? = some transition := by
      obtain ⟨owns, -, -⟩ := tagged_task mem
      obtain ⟨task₀, inside₀, own⟩ := owns _ rfl
      rw [klookup_of_mem distinct inside₀] at lookup
      cases lookup
      obtain ⟨transition, _⟩ := List.exists_mem_of_ne_nil _ own
      exact ⟨_, List.head?_eq_some_head own⟩
    obtain ⟨transition', head', related⟩ := ListRel.head?
      (own_same state processId loops steps) head
    rw [Config.forced_own distinct lookup head mem, Config.forced_own distinct' lookup' head' mem', related.1,
      related.2.1]
  · refine (Config.forced_handle distinct' lookup' mem').trans (Eq.trans ?_ (Config.forced_handle distinct lookup mem).symm)
    cases (state.process processId).queue with
    | nil => rfl
    | cons entry rest => exact forcedHead_loop state processId computation finish wait loop' loop entry

/-! ## Forced steps pending along edges

Forced steps pending (`Pend`) from a configuration to one a key covers
(`PendingTo`), the chains of forced steps that follow each edge of the
closure graph (`ChainTo`, `chain_pendingTo`), and what the search computes of
each key, taking forced steps alone (`KeyDataR`). -/

/-! ### Forced steps pending -/

/-- A configuration covered at a key is covered alike from one alike but for
turns, with histories alike as keys erase them. -/
theorem CoveredAt.lift {elapsed : PID → Nat → Nat} {roots roots' : List (PID × Task Term)} {fixed : Fixed}
    {key : Canonical.Key} {ρ : Renaming} {counts : Counts} {config config' : Config Term} {hist hist' : Hist}
    (covered : CoveredAt elapsed roots fixed key ρ config hist) (below : ConfigBelow counts config config')
    (erased : HistErased hist hist') (reachable : config'.Reachable elapsed)
    (explained : Explained elapsed roots' config'.tasks hist') :
    CoveredAt elapsed roots' fixed key ρ config' hist' := by
  obtain ⟨-, -, fits, state, tasks, finished, rfl, tasksV, perm, renamed⟩ := covered
  rcases config' with _ | ⟨state', tasks', finished', exhausted'⟩
  · exact absurd below id
  obtain ⟨rfl, tasksBelow, rfl, rfl⟩ := below
  have pids := pids_of_rel (first := fun entry : PID × Task Term => entry.1)
    (second := fun entry : PID × Task Term => entry.1) tasksBelow
  obtain ⟨tasksV', permV', pidsV'⟩ := exists_perm_of_map (fun entry : PID × Task Term => entry.1)
    (perm.map (·.1)) pids.symm
  refine ⟨reachable, explained, fits, _, tasks', _, rfl, tasksV', permV', ?_⟩
  rw [renamed]
  exact erase_ofMemo_congr pidsV'.symm erased

/-! ### Edges with the forced steps that follow them -/

theorem ChainTo.head {fixed : Fixed} {pair last : Config Term × Hist} {steps : List (Key × Event)}
    (chained : ChainTo fixed pair steps last) : ∃ state tasks finished, pair.1 = .running state tasks finished false := by
  cases chained with
  | stop running => exact running
  | step running => exact ⟨_, _, _, running⟩

theorem chainTrace_spec {fixed : Fixed} :
    ∀ (fuel : Nat) (pair : Config Term × Hist) (events latest : List Event) (last : Config Term × Hist),
      chainTrace fixed fuel pair events = some (latest, last) →
      ∃ steps, ChainTo fixed pair steps last ∧ steps.length ≤ fuel ∧
        latest = (steps.map (·.2)).reverse ++ events ∧
        ∃ state tasks finished, last.1 = .running state tasks finished false
  | fuel, pair, events, latest, last, found => by
    obtain ⟨config, hist⟩ := pair
    rcases config with _ | ⟨state, tasks, finished, _ | _⟩
    · simp [chainTrace] at found
    rotate_left
    · simp [chainTrace] at found
    cases fuel with
    | zero =>
      unfold chainTrace at found
      simp only [Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl⟩ := found
      exact ⟨[], .stop ⟨_, _, _, rfl⟩, Nat.le_refl _, by simp, _, _, _, rfl⟩
    | succ fuel =>
      unfold chainTrace at found
      simp only at found
      cases sorted : refsSorted state.key
      · simp only [sorted, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at found
        obtain ⟨rfl, rfl⟩ := found
        exact ⟨[], .stop ⟨_, _, _, rfl⟩, Nat.zero_le _, by simp, _, _, _, rfl⟩
      · simp only [sorted, ↓reduceIte] at found
        cases picked : forcedPick (.running state tasks finished false) hist with
        | none =>
          simp only [picked, Option.some.injEq, Prod.mk.injEq] at found
          obtain ⟨rfl, rfl⟩ := found
          exact ⟨[], .stop ⟨_, _, _, rfl⟩, Nat.zero_le _, by simp, _, _, _, rfl⟩
        | some step =>
          simp only [picked] at found
          obtain ⟨steps, chained, bound, latestEq, running⟩ := chainTrace_spec fuel _ _ _ _ found
          refine ⟨(step.1, step.2.1) :: steps, .step rfl (refsSorted_state sorted) picked chained,
            Nat.succ_le_succ bound, ?_, running⟩
          rw [latestEq]
          simp

/-- An actor an edge renames, as `edgeOf` lists them, is named alike through
the renaming back and the source's. -/
theorem lookup_renamed {back ρ : Renaming} :
    ∀ {actors : List Actor} {actor actor' : Actor},
      List.lookup actor (actors.map fun actor => (actor.rename back, actor)) = some actor' →
        actor'.rename (back.comp ρ) = actor.rename ρ
  | [], _, _, found => by simp at found
  | first :: rest, actor, actor', found => by
    simp only [List.map_cons, List.lookup_cons] at found
    split at found
    · rename_i same
      simp only [Option.some.injEq] at found
      subst found
      rw [beq_iff_eq.mp same, Actor.rename_comp]
    · exact lookup_renamed found

theorem le_foldr_max {α : Type u} (f : α → Nat) {l : List α} {x : α} (inside : x ∈ l) :
    f x ≤ l.foldr (fun entry most => max (f entry) most) 0 := by
  induction l with
  | nil => cases inside
  | cons y l ih =>
    rcases List.mem_cons.mp inside with rfl | later
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih later) (Nat.le_max_right _ _)

theorem any_congr_mem {α : Type u} {l : List α} {f g : α → Bool} (same : ∀ x ∈ l, f x = g x) :
    l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    simp only [List.any_cons, same y List.mem_cons_self,
      ih fun x inside => same x (List.mem_cons_of_mem _ inside)]

/-- A loop argument whose verdict at a position rejects its state holds more
verdicts than that position. -/
theorem lt_verdictCount {obligation : Nat} {argument : Term} (lapsed : lapsedArgument obligation argument = true) :
    obligation < verdictCount argument := by
  have rejects : ∀ (n : Nat) (verdicts : List Term), rejectsAt n verdicts = true → n < verdicts.length := by
    intro n verdicts
    induction verdicts generalizing n with
    | nil => simp [rejectsAt]
    | cons verdict verdicts ih =>
      cases n with
      | zero => intro; simp
      | succ n => intro held; have := ih n held; simp only [List.length_cons]; omega
  unfold lapsedArgument at lapsed
  split at lapsed
  · exact rejects _ _ lapsed
  · cases lapsed

/-- No turn an event starts with fewer verdicts than a position is rejected
at that position. -/
theorem marks_lapsed_of_le {event : Event} {obligation : Nat} (le : eventObligations event ≤ obligation) :
    event.marks (lapsedArgument obligation) = false := by
  unfold Event.marks
  split
  · rename_i argument _
    simp only [eventObligations] at le
    cases lapsed : lapsedArgument obligation argument
    · rfl
    · have := lt_verdictCount lapsed; omega
  · rfl

/-- The processes an edge built by `recursOf` keeps at each position start
their next turn along it with a state the predicate at that position does not
reject, past those it keeps too. -/
theorem recursAt_recursOf {pids : List PID} {events : List Event} {edge : Edge}
    (iterates : edge.iterates = pids.filter (fun processId => events.any (·.iterates processId)))
    (recurs : edge.recurs = recursOf pids events) (obligation : Nat) :
    edge.recursAt obligation = pids.filter (fun processId => events.any (·.recurs processId obligation)) := by
  rw [Edge.recursAt, iterates, recurs]
  unfold recursOf
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases below : obligation < (events.foldr (fun event most => max (eventObligations event) most) 0)
  · rw [List.getElem?_range below]
    rfl
  · rw [List.getElem?_eq_none (by simp only [List.length_range]; omega)]
    simp only [Option.map_none, Option.getD_none]
    congr 1
    funext processId
    apply any_congr_mem
    intro event inside
    simp only [Event.recurs,
      marks_lapsed_of_le (Nat.le_trans (le_foldr_max eventObligations inside) (Nat.le_of_not_lt below)),
      Bool.not_false,
      Bool.and_true]

/-- An edge of a key: the step, then the forced steps its chain follows, to a
running configuration whose key the search found, renamed as `namedKey`
names it. -/
theorem edgeOf_chain {fixed : Fixed} {seen : Std.HashMap Canonical.Key Nat}
    {config : Config Term} {hist : Hist} {step : Key × Event × Config Term × Bool} {edge : Edge}
    {endKey : Canonical.Key} (found : edgeOf fixed seen config hist step = some (edge, endKey)) :
    ∃ steps last lastHist keyA back, ChainTo fixed (stepped config hist step fixed.fresh) steps (last, lastHist) ∧
      steps.length ≤ fixed.chainFuel ∧ (∃ state tasks finished, last = .running state tasks finished false) ∧
      namedKey fixed last lastHist = some (keyA, back) ∧ endKey = sortTasks keyA ∧
      seen.get? endKey = some edge.target ∧
      edge.actors = (step.2.1 :: steps.map (·.2)).map Event.actor ∧
      edge.iterates = (pidsOf last).filter (fun processId => (step.2.1 :: steps.map (·.2)).any (·.iterates processId)) ∧
      edge.rename = keyA.tasks.map (fun entry => (back.name entry.1, entry.1)) ∧
      edge.renamed = (namedActors keyA.state).map (fun actor => (actor.rename back, actor)) ∧
      edge.unsettled = (step.2.1 :: steps.map (·.2)).any Event.unsettled ∧
      ∀ obligation, edge.recursAt obligation =
        (pidsOf last).filter (fun processId => (step.2.1 :: steps.map (·.2)).any (·.recurs processId obligation)) := by
  unfold edgeOf at found
  cases traced : chainTrace fixed fixed.chainFuel (stepped config hist step fixed.fresh) [] with
  | none => rw [traced] at found; cases found
  | some result =>
  obtain ⟨latest, last, lastHist⟩ := result
  rw [traced] at found
  simp only at found
  obtain ⟨steps, chained, bound, latestEq, running⟩ := chainTrace_spec _ _ _ _ _ traced
  split at found
  · cases found
  rename_i keyA back named
  split at found
  · cases found
  rename_i target foundKey
  split at found
  · cases found
  simp only [Option.some.injEq, Prod.mk.injEq] at found
  obtain ⟨rfl, rfl⟩ := found
  rw [latestEq, List.append_nil, List.reverse_reverse]
  exact ⟨steps, last, lastHist, keyA, back, chained, bound, running, named, rfl, foundKey, rfl, rfl, rfl, rfl, rfl,
    recursAt_recursOf rfl rfl⟩

/-- The key of a configuration is the one `namedKey` names, sorted. -/
theorem keyOf_of_named {fixed : Fixed} {config : Config Term} {hist : Hist} {keyA : Canonical.Key}
    {back : Renaming} (named : namedKey fixed config hist = some (keyA, back)) :
    keyOf fixed config hist = some (sortTasks keyA) := by
  simp only [keyOf, keyOfAny_namedKey]
  rw [named]
  rfl

/-- A process's own step, of a process renamed and below one about to start
its next turn and that does not wait forever, starts it. -/
theorem iterates_of_tracks {elapsed : PID → Nat → Nat} {rootsR : List (PID × Task Term)} {fixed : Fixed}
    {ρ : Renaming} {slack : Nat} {state : State} {tasks : List (PID × Task Term)}
    {finished : Option (Except Exception Term)} {hist : Hist} {tasksX : List (PID × Task Term)} {stateD : State}
    {tasksD : List (PID × Task Term)} {finishedD : Option (Except Exception Term)} {histD : Hist}
    (tracks : Tracks elapsed rootsR fixed ρ slack state tasks finished hist tasksX stateD tasksD finishedD histD)
    {keyD : Key} {eventD : Event} {nextD : Config Term} {forcedD : Bool}
    (memD : (keyD, eventD, nextD, forcedD) ∈ (Config.running stateD tasksD finishedD false).taggedSteps)
    {event : Event} {next : Config Term} {forced : Bool}
    (mem : (renameKey ρ keyD, event, next, forced) ∈ (Config.running state tasks finished false).taggedSteps)
    {processId : PID} (notIdle : ∀ task, (ρ.name processId, task) ∈ tasks → task.WaitsForever →
      event ≠ .request (ρ.name processId) (.choose []) none)
    (iterates : eventD.iterates processId = true) : event.iterates (ρ.name processId) = true := by
  have distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1 := tracks.reachable.2.1
  have pidsX := pids_of_rel (first := fun entry : PID × Task Term => entry.1)
    (second := fun entry : PID × Task Term => entry.1) tracks.below
  obtain ⟨rfl, taskD, insideD, iteratingD⟩ := tagged_iterates memD iterates
  obtain ⟨⟨processX, taskX⟩, insideX, sameX, renamedX⟩ := ListRel.mem tracks.renamed _ insideD
  simp only at sameX renamedX
  subst sameX
  obtain ⟨⟨processV, taskV⟩, insideV, sameV, belowV⟩ := ListRel.mem' tracks.below _ insideX
  simp only at sameV belowV
  subst sameV
  simp only [renameKey] at mem
  rcases iterating_below belowV (iterating_renamed renamedX iteratingD) with iteratingV | forever
  · exact (tagged_own distinct mem insideV).1 iteratingV
  · exact absurd ((tagged_own distinct mem insideV).2 forever) (notIdle _ insideV forever)

/-- A process's own step, of a process about to start its next turn with an
argument a selection that renaming keeps picks, below one renamed, starts it
so there too. -/
theorem marks_of_tracks {select : Term → Bool} (keeps : Renaming.Keeps select) {elapsed : PID → Nat → Nat}
    {rootsR : List (PID × Task Term)} {fixed : Fixed}
    {ρ : Renaming} {slack : Nat} {state : State} {tasks : List (PID × Task Term)}
    {finished : Option (Except Exception Term)} {hist : Hist} {tasksX : List (PID × Task Term)} {stateD : State}
    {tasksD : List (PID × Task Term)} {finishedD : Option (Except Exception Term)} {histD : Hist}
    (tracks : Tracks elapsed rootsR fixed ρ slack state tasks finished hist tasksX stateD tasksD finishedD histD)
    {keyD : Key} {eventD : Event} {nextD : Config Term} {forcedD : Bool}
    (memD : (keyD, eventD, nextD, forcedD) ∈ (Config.running stateD tasksD finishedD false).taggedSteps)
    {event : Event} {next : Config Term} {forced : Bool}
    (mem : (renameKey ρ keyD, event, next, forced) ∈ (Config.running state tasks finished false).taggedSteps)
    (marked : event.marks select = true) : eventD.marks select = true := by
  have distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1 := tracks.reachable.2.1
  obtain ⟨processId, task, keyed, inside, starting⟩ := tagged_marks mem marked
  cases keyD with
  | own processD =>
    simp only [renameKey, Key.own.injEq] at keyed
    subst keyed
    obtain ⟨taskD, insideD, same⟩ := tagged_own_task memD
    obtain ⟨⟨processX, taskX⟩, insideX, sameX, renamedX⟩ := ListRel.mem tracks.renamed _ insideD
    simp only at sameX renamedX
    subst sameX
    obtain ⟨⟨processV, taskV⟩, insideV, sameV, belowV⟩ := ListRel.mem' tracks.below _ insideX
    simp only at sameV belowV
    subst sameV
    have equal := (lookup_of_mem distinct insideV).symm.trans (lookup_of_mem distinct inside)
    simp only [Option.some.injEq] at equal
    subst equal
    rw [same, ← starting_renamed keeps renamedX]
    exact starting_below belowV starting
  | _ => simp [renameKey] at keyed

/-- A configuration a run reaches that tracks one from which `chain`'s forced
steps go, with as much slack as they take, takes those steps, renamed, as
forced steps pending toward one covered at the key they stop at. -/
theorem chain_pendingTo {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count)
    {fixed : Fixed} (rootPids : ∀ entry ∈ fixed.counts, entry.1 = [])
    {rootsR : List (PID × Task Term)} (ghosts : GhostsFit elapsed rootsR fixed) (tag : Nat) :
    ∀ {pairD : Config Term × Hist} {stepsD : List (Key × Event)} {lastD : Config Term × Hist},
      ChainTo fixed pairD stepsD lastD →
      ∀ {keyA : Canonical.Key} {back : Renaming}, namedKey fixed lastD.1 lastD.2 = some (keyA, back) →
      ∀ {ρ : Renaming} {slack : Nat} {state : State} {tasks : List (PID × Task Term)}
        {finished : Option (Except Exception Term)} {hist : Hist} {tasksX : List (PID × Task Term)} {stateD : State}
        {tasksD : List (PID × Task Term)} {finishedD : Option (Except Exception Term)}, stepsD.length ≤ slack →
        pairD.1 = .running stateD tasksD finishedD false →
        Tracks elapsed rootsR fixed ρ slack state tasks finished hist tasksX stateD tasksD finishedD pairD.2 →
        (Config.running state tasks finished false).Ready elapsed →
        ∃ pends ρ', PendingTo elapsed rootsR fixed (sortTasks keyA) ρ' (.running state tasks finished false) hist pends ∧
          ListRel (fun (pend : Pend) (step : Key × Event) => pend.key = renameKey ρ step.1 ∧ pend.tag = tag ∧
            (∀ processId, step.2.iterates processId = true → pend.event.iterates (ρ.name processId) = true) ∧
            (∀ select, Renaming.Keeps select → pend.event.marks select = true → step.2.marks select = true)) pends stepsD ∧
          ρ' = back.comp ρ := by
  intro pairD stepsD lastD chained
  induction chained with
  | stop _ =>
    intro keyA back named ρ slack state tasks finished hist tasksX stateD tasksD finishedD _ same tracks _
    have keyed := keyOf_of_named named
    rw [same] at keyed
    obtain ⟨ρ', covered, keyA', back', -, named', names⟩ := tracks.covered ignores rootPids keyed
    rw [← same] at named'
    rw [named] at named'
    simp only [Option.some.injEq, Prod.mk.injEq] at named'
    obtain ⟨-, rfl⟩ := named'
    exact ⟨[], ρ', .covered covered, .nil, names⟩
  | @step pair last stateD' tasksD' finishedD' picked steps running sorted picked' rest ih =>
    intro keyA back named ρ slack state tasks finished hist tasksX stateD tasksD finishedD bound same tracks ready
    rw [same] at running
    simp only [Config.running.injEq, and_true] at running
    obtain ⟨rfl, rfl, rfl⟩ := running
    obtain ⟨slack, rfl⟩ : ∃ slack', slack = slack' + 1 := ⟨slack - 1, by simp at bound; omega⟩
    rw [same] at picked'
    obtain ⟨processId, eventF, nextF, kind, memF, notForever, unique⟩ := tracks.forced sorted picked'
    obtain ⟨memD, -, -, -, -⟩ := forcedPick_spec picked'
    obtain ⟨stateN, tasksN, finishedN, headRunning⟩ := rest.head
    rw [same] at headRunning
    simp only [stepped] at headRunning
    rcases tracks.step ghosts sorted memF (fun keyD eventD nextD forcedD memD renamed => by
        obtain ⟨rfl, rfl, rfl⟩ := unique keyD eventD nextD forcedD memD renamed.symm
        exact ⟨_, _, _, headRunning⟩) with
      ⟨keyD, eventD, nextD, forcedD, memD', renamed, state', tasks', finished', tasksX', stateD'', tasksD'',
        finishedD'', sameNext, sameNextD, tracks'⟩ | ⟨other, task, sameOther, inside, forever, -⟩
    · obtain ⟨rfl, rfl, rfl⟩ := unique keyD eventD nextD forcedD memD' renamed.symm
      subst sameNext
      have ready' := ready.step (Config.step_of_stepOf (ready.1.stepOf memF))
      have runningNext : (stepped pair.1 pair.2 picked fixed.fresh).1 =
          .running stateD'' tasksD'' finishedD'' false := by
        rw [same]; exact sameNextD
      have tracksNext : Tracks elapsed rootsR fixed ρ slack state' tasks' finished'
          (hist.step state tasks (renameKey ρ picked.1) picked.2.1 fixed.fresh) tasksX' stateD'' tasksD'' finishedD''
          (stepped pair.1 pair.2 picked fixed.fresh).2 := by
        rw [same]; exact tracks'
      obtain ⟨pends, ρ', pending, related, names⟩ := ih named (by simp at bound; omega) runningNext tracksNext ready'
      refine ⟨⟨renameKey ρ picked.1, eventF, tag⟩ :: pends, ρ', .forced kind memF (fun state₀ tasks₀ finished₀ same₀ => by
          simp only [Config.running.injEq, and_true] at same₀
          obtain ⟨rfl, rfl, rfl⟩ := same₀
          exact notForever) pending, .cons ⟨rfl, rfl, fun processId' iterates => ?_,
          fun _ keeps marked => marks_of_tracks keeps tracks memD memF marked⟩ related, names⟩
      have named' : ρ.name processId' = processId := by
        obtain ⟨keyed, -⟩ := tagged_iterates memD iterates
        rw [keyed] at kind
        rcases kind with own | handle
        · simpa [renameKey] using own
        · simp [renameKey] at handle
      exact iterates_of_tracks tracks memD memF (fun task inside forever => absurd forever (notForever task
        (named' ▸ inside))) iterates
    · exfalso
      rcases kind with same' | same' <;> rw [same'] at sameOther
      · simp only [Key.own.injEq] at sameOther
        subst sameOther
        exact notForever task inside forever
      · cases sameOther

/-- Forced steps pending toward a key are pending alike from a configuration
alike but for the order of its tasks. -/
theorem PendingTo.perm {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : Fixed}
    {key : Canonical.Key} {ρ : Renaming} {config : Config Term} {hist : Hist} {pends : List Pend}
    (pending : PendingTo elapsed roots fixed key ρ config hist pends) :
    config.Reachable elapsed → ∀ {config'}, TaskPerm.ConfigPerm config config' →
      PendingTo elapsed roots fixed key ρ config' hist pends := by
  induction pending with
  | covered covered =>
    intro _ config' perm
    obtain ⟨state, tasks, finished, rfl, -⟩ := covered.keyed
    rcases config' with _ | ⟨state', tasks', finished', exhausted'⟩
    · cases perm
    obtain ⟨rfl, perm, rfl, rfl⟩ := perm
    exact .covered (covered.perm perm)
  | @forced config next hist pend rest processId kind mem busy _ ih =>
    intro reachable config' perm
    obtain ⟨state, tasks, finished, rfl⟩ := Config.Reachable.running mem
    rcases config' with _ | ⟨state', tasks', finished', exhausted'⟩
    · cases perm
    obtain ⟨rfl, permTasks, rfl, rfl⟩ := perm
    obtain ⟨⟨key', event', next', forced'⟩, mem', sameKey, sameEvent, permNext, sameForced⟩ :=
      PermRel.mem (TaskPerm.taggedSteps_perm (state := _) (finished := _) reachable.2.1 permTasks) _ mem
    simp only at sameKey sameEvent permNext sameForced
    rw [sameKey, sameEvent, sameForced] at mem'
    have pending' := ih (reachable.step (Config.step_of_stepOf (reachable.stepOf mem))) permNext
    refine .forced kind mem' (fun state₀ tasks₀ finished₀ same₀ task inside => ?_) ?_
    · simp only [Config.running.injEq, and_true] at same₀
      obtain ⟨rfl, rfl, rfl⟩ := same₀
      exact busy _ _ _ rfl task (permTasks.mem_iff.mpr inside)
    · simp only [histStep] at pending' ⊢
      rw [← step_perm hist _ reachable.2.1 permTasks]
      exact pending'

/-! ### What the search computes of each key -/

/-! ## Shifted loops

Configurations with every loop given more turns (`Config.shift`): a
configuration whose loops shift exactly (`Config.Shiftable`) takes the same
steps shifted (`taggedSteps_shift`), so that paths of such steps, with their
histories (`ShiftSteps`), are taken alike from the configuration shifted
(`ShiftSteps.shift`). -/

/-- A loop that is not out of turns and starts from a number of turns takes
its next turn alike with more turns. -/
theorem Loop.continue_shift {β : Type} (slack : Nat) (loop : Loop β) (query : Request) (next : Term → Result β)
    (value : Term) (chosen : ∀ fuel, loop ≠ .top none ∨ ∀ fuel', query ≠ .iterate fuel' fuel)
    (positive : ∀ body argument, loop ≠ .turns 0 body argument) :
    (loop.shift slack).continue query next value =
      ((loop.continue query next value).1, (loop.continue query next value).2.shift slack) := by
  cases query
  case iterate fuel argument =>
    rcases loop with ⟨_ | turns⟩ | ⟨_ | remaining, body, argument₀⟩ | ⟨_ | _ | remaining⟩
    · exact absurd (chosen argument) (by simp)
    · simp [Loop.shift, Loop.continue]
    · exact absurd (positive body argument₀) (by simp)
    · simp only [Loop.shift, Loop.continue]
      rw [show remaining + 1 + slack = (remaining + slack) + 1 by omega]
    all_goals rfl
  all_goals cases loop <;> rfl

/-- The loop of a child spawned in a shifted loop is the shifted child's. -/
theorem Loop.child_shift {β : Type} (slack : Nat) (loop : Loop β) :
    (loop.shift slack).child = loop.child.shift slack := by
  rcases loop with ⟨_ | _⟩ | _ | _ <;> rfl

theorem Loop.continue_shift' {β : Type} (slack : Nat) {loop : Loop β} (shiftable : loop.Shiftable)
    (query : Request) (next : Term → Result β) (value : Term) :
    (loop.shift slack).continue query next value =
      ((loop.continue query next value).1, (loop.continue query next value).2.shift slack) :=
  Loop.continue_shift slack loop query next value
    (fun _ => .inl fun same => by subst same; exact shiftable)
    (fun body argument same => by subst same; exact shiftable)

theorem own_shift {α : Type} (slack : Nat) (state : State) (processId : PID) (task : Task α)
    (shiftable : task.Shiftable) :
    Task.own state processId (task.shift slack) = (Task.own state processId task).map (Transition.shift slack) := by
  rcases shiftable with shiftable | forever
  rotate_left
  · cases forever with
    | mk waits =>
    rcases waits with rfl | rfl
    · simp [Task.shift, Task.own, State.request, Transition.shift, shiftTasks]
    · rfl
  obtain ⟨computation, finish, wait, loop⟩ := task
  cases wait with
  | some => rfl
  | none =>
  cases computation with
  | error exception => cases exception <;> rfl
  | schedule options child next =>
    simp only [Task.shift, Task.own, List.map_cons, List.map_nil, Transition.shift, shiftTasks, Loop.child_shift]
    rfl
  | request query next =>
    simp only [Task.shift, Task.own]
    split
    · rw [Loop.continue_shift' slack shiftable]; dsimp only; split <;> rfl
    all_goals rfl
  | receive timeout select next =>
    simp only [Task.shift, Task.own]
    repeat' split
    all_goals rfl
  | _ => rfl

theorem handle_shift {α : Type} (slack : Nat) (state : State) (processId : PID) (task : Task α) :
    Task.handle state processId (task.shift slack) = (Task.handle state processId task).map (Transition.shift slack) := by
  obtain ⟨computation, finish, wait, loop⟩ := task
  simp only [Task.handle, Task.shift]
  split
  · rfl
  · generalize State.handle .. = handled
    obtain ⟨handled, resumed, exits⟩ := handled
    rcases exits with _ | reason
    · rcases resumed with _ | value <;> rcases wait with _ | ⟨_, next⟩ <;> rfl
    · rfl

theorem choices_shift {α : Type} (slack : Nat) (state : State) (processId : PID) (task : Task α) :
    Task.choices state processId (task.shift slack) =
      (Task.choices state processId task).map (Transition.shift slack) := by
  obtain ⟨computation, finish, wait, loop⟩ := task
  rcases wait with _ | ⟨_ | _ | _ | domain, next⟩ <;> try rfl
  simp only [Task.choices, Task.shift, Kernel.map_eq, List.map_map]
  rfl

theorem splits_map {γ δ : Type _} (f : γ → δ) :
    ∀ l : List γ, splits (l.map f) = (splits l).map fun split => (split.1.map f, f split.2.1, split.2.2.map f)
  | [] => rfl
  | head :: rest => by
    simp only [List.map_cons, splits, Kernel.map_eq, splits_map f rest, List.map_map]
    rfl

theorem apply_shift {α : Type} (slack : Nat) (transition : Transition α) (before after : List (PID × Task α))
    (finished : Option (Except Exception α)) :
    (transition.shift slack).apply (shiftTasks slack before) (shiftTasks slack after) finished false =
      (transition.apply before after finished false).shift slack := by
  by_cases exhausted : transition.exhausted = true
  · simp [Transition.apply, Transition.shift, exhausted, Config.shift, shiftTasks]
  · simp [Transition.apply, Transition.shift, exhausted, Config.shift, shiftTasks, List.map_append]

/-- A tagged step with its configuration shifted. -/
abbrev shiftStep {α : Type} (slack : Nat) (step : Key × Event × Config α × Bool) : Key × Event × Config α × Bool :=
  (step.1, step.2.1, step.2.2.1.shift slack, step.2.2.2)

theorem ownTagged_shift (slack : Nat) {α : Type} (state : State) (processId : PID) (before after : List (PID × Task α))
    (finished : Option (Except Exception α)) (task : Task α) (shiftable : task.Shiftable) :
    Task.ownTagged state processId (shiftTasks slack before) (shiftTasks slack after) finished (task.shift slack) =
      (Task.ownTagged state processId before after finished task).map (shiftStep slack) := by
  rw [Task.ownTagged_eq, Task.ownTagged_eq, own_shift slack state processId task shiftable,
    choices_shift slack state processId task]
  simp only [Kernel.append_eq, Kernel.map_eq, Kernel.zipIdx_eq, List.map_append, List.map_map, ← List.map_zipIdx]
  congr 1
  · apply List.map_congr_left
    intro transition _
    simp only [Function.comp_apply, shiftStep, apply_shift]
    rfl
  · apply List.map_congr_left
    intro pair _
    simp only [Function.comp_apply, shiftStep, Prod.map, id, apply_shift]
    rfl

theorem handleTagged_shift (slack : Nat) {α : Type} (state : State) (processId : PID) (before after : List (PID × Task α))
    (finished : Option (Except Exception α)) (task : Task α) :
    List.map (fun transition => (Key.handle processId, transition.event,
      transition.apply (shiftTasks slack before) (shiftTasks slack after) finished false,
      (match (state.process processId).queue with
      | entry :: _ => (task.shift slack).forcedHead state processId entry
      | [] => false))) ((task.shift slack).handle state processId) =
    List.map (shiftStep slack) (List.map (fun transition => (Key.handle processId, transition.event,
      transition.apply before after finished false,
      (match (state.process processId).queue with
      | entry :: _ => task.forcedHead state processId entry
      | [] => false))) (task.handle state processId)) := by
  rw [handle_shift, List.map_map, List.map_map]
  apply List.map_congr_left
  intro transition _
  simp only [Function.comp_apply, shiftStep, apply_shift]
  obtain ⟨computation, finish, wait, loop⟩ := task
  cases (state.process processId).queue with
  | nil => rfl
  | cons entry _ =>
    simp only [Task.shift]
    rw [forcedHead_loop state processId computation finish wait (loop.shift slack) loop]
    rfl

/-- The tagged steps of a configuration whose loops shift exactly are its
steps, each shifted. -/
theorem taggedSteps_shift (slack : Nat) {α : Type} {config : Config α} (shiftable : config.Shiftable) :
    (config.shift slack).taggedSteps = config.taggedSteps.map (shiftStep slack) := by
  rcases config with _ | ⟨state, tasks, finished, _ | _⟩
  · rfl
  rotate_left
  · rfl
  have each : ∀ split ∈ splits tasks, split.2.1.2.Shiftable := fun split mem => by
    obtain ⟨before, ⟨processId, task⟩, after⟩ := split
    exact shiftable _ (by rw [eq_of_mem_splits mem]; simp [Config.tasks])
  simp only [Config.shift, Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq,
    Kernel.filterMap_eq, List.map_append, List.map_flatMap]
  rw [show shiftTasks slack tasks = tasks.map fun entry => (entry.1, entry.2.shift slack) from rfl, splits_map,
    List.flatMap_map]
  congr 1
  congr 1
  congr 1
  congr 1
  · apply flatMap_congr
    intro split mem
    have own := ownTagged_shift slack state split.2.1.1 split.1 split.2.2 finished _ (each split mem)
    have handle := handleTagged_shift slack state split.2.1.1 split.1 split.2.2 finished split.2.1.2
    simp only [shiftTasks] at own handle
    rw [own]
    congr 1
  · apply flatMap_congr
    intro entry _
    simp only [List.map_filterMap, Option.map_map]
    congr 1
    split <;> rfl
  · rw [List.filterMap_map, List.map_filterMap]
    apply filterMap_congr
    intro entry _
    simp only [Function.comp_apply, Option.map_map]
    rfl
  · rw [List.map_map]; rfl
  · rw [List.map_map]; rfl

/-- Loops of the second configuration with exactly `slack` turns more. -/
abbrev exactly (slack : Nat) : Counts := fun remaining remaining' => remaining' = remaining + slack

theorem loopBelow_shift (slack : Nat) {β : Type} {loop : Loop β} (shiftable : loop.Shiftable) :
    LoopBelow (exactly slack) loop (loop.shift slack) := by
  rcases loop with ⟨_ | turns⟩ | ⟨_ | remaining, body⟩ | ⟨_ | remaining⟩
  · exact absurd shiftable id
  · exact .top _ _ fun _ => rfl
  · exact absurd shiftable id
  · exact .turns body rfl
  · exact .withinNone
  · exact .withinSome _

theorem taskBelow_shift (slack : Nat) {α : Type} {task : Task α} (shiftable : task.Shiftable) :
    TaskBelow (exactly slack) task (task.shift slack) := by
  rcases shiftable with shiftable | forever
  · obtain ⟨computation, finish, wait, loop⟩ := task
    exact .same (loopBelow_shift slack shiftable)
  · cases forever with
    | @mk β finish loop next wait waits =>
      refine .idle waits (fun spent => ?_) (waits.imp id fun same => ⟨next, same⟩)
        (by rcases loop with ⟨_ | _⟩ | _ | _ <;> rfl)
      rcases loop with ⟨_ | _⟩ | ⟨_ | _, _⟩ | ⟨_ | _⟩ <;> first | exact spent | simp [Loop.spent] at spent

theorem tasksBelow_shift (slack : Nat) {α : Type} :
    ∀ {tasks : List (PID × Task α)}, (∀ entry ∈ tasks, entry.2.Shiftable) →
      TasksBelow (exactly slack) tasks (shiftTasks slack tasks)
  | [], _ => .nil
  | _ :: _, shiftable =>
    .cons ⟨rfl, taskBelow_shift slack (shiftable _ List.mem_cons_self)⟩
      (tasksBelow_shift slack fun entry mem => shiftable entry (List.mem_cons_of_mem _ mem))

theorem Loop.shiftable_shift (slack : Nat) {β : Type} {loop : Loop β} (shiftable : loop.Shiftable) :
    (loop.shift slack).Shiftable := by
  rcases loop with ⟨_ | turns⟩ | ⟨_ | remaining, body, argument⟩ | ⟨_ | remaining⟩
  · exact absurd shiftable id
  · trivial
  · exact absurd shiftable id
  · show Loop.Shiftable (.turns (remaining + 1 + slack) body argument)
    rw [show remaining + 1 + slack = (remaining + slack) + 1 by omega]
    trivial
  all_goals trivial

theorem Config.shiftable_shift (slack : Nat) {α : Type} {config : Config α} (shiftable : config.Shiftable) :
    (config.shift slack).Shiftable := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩
  · exact shiftable
  intro entry mem
  simp only [Config.shift, shiftTasks, Config.tasks, List.mem_map] at mem
  obtain ⟨entry₀, mem₀, rfl⟩ := mem
  rcases shiftable entry₀ mem₀ with loop | forever
  · exact .inl (Loop.shiftable_shift slack loop)
  · obtain ⟨processId, task⟩ := entry₀
    cases forever with
    | mk waits => exact .inr (.mk waits)

theorem lookup_shiftTasks (slack : Nat) {α : Type} (processId : PID) :
    ∀ tasks : List (PID × Task α), (shiftTasks slack tasks).lookup processId =
      (tasks.lookup processId).map (Task.shift slack)
  | [] => rfl
  | (other, task) :: rest => by
    simp only [shiftTasks, List.map_cons, List.lookup_cons]
    split
    · rfl
    · exact lookup_shiftTasks slack processId rest

theorem ShiftSteps.trans {fresh : PID → List Input → PID → Bool} {first middle last : Config Term × Hist}
    (steps : ShiftSteps fresh first middle) (more : ShiftSteps fresh middle last) : ShiftSteps fresh first last := by
  induction steps with
  | refl => exact more
  | step shiftable mem _ ih => exact .step shiftable mem (ih more)

theorem ShiftSteps.steps {fresh : PID → List Input → PID → Bool} {first last : Config Term × Hist}
    (steps : ShiftSteps fresh first last) : Steps fresh first last := by
  induction steps with
  | refl => exact .refl _
  | step _ mem _ ih => exact .step mem ih

/-- A path whose loops shift exactly is taken alike with every loop shifted,
with histories alike as keys erase them. -/
theorem ShiftSteps.shift {fixed : Fixed} (slack : Nat) {first last : Config Term × Hist}
    (steps : ShiftSteps fixed.fresh first last) :
    ∀ {hist : Hist}, HistErased first.2 hist → ∃ hist', ShiftSteps fixed.fresh (first.1.shift slack, hist)
      (last.1.shift slack, hist') ∧ HistErased last.2 hist' := by
  induction steps with
  | refl => intro hist erased; exact ⟨hist, .refl _, erased⟩
  | @step config histP key event next forced last shiftable mem _ ih =>
    intro hist erased
    obtain ⟨state, tasks, finished, rfl⟩ := Config.Reachable.running mem
    have mem' : (key, event, next.shift slack, forced) ∈
        (Config.running state tasks finished false |>.shift slack).taggedSteps := by
      rw [taggedSteps_shift slack shiftable]
      exact List.mem_map_of_mem (f := shiftStep slack) mem
    have below := tasksBelow_shift slack shiftable
    obtain ⟨hist', steps', erased'⟩ := ih (hist := histStep (Config.running state tasks finished false |>.shift slack)
      hist key event fixed.fresh) (by
        simp only [histStep, Config.shift]
        refine histStep_erased (event := event) (event' := event) below erased ?_ ?_
        · intro origin inputs inputs' child same
          simp only [Fixed.fresh, same]
        · intro processId _ task task' found found'
          rw [lookup_shiftTasks, found] at found'
          cases found'
          rcases shiftable _ (mem_of_lookup found) with loop | forever
          · obtain ⟨computation, finish, wait, loop⟩ := task
            exact ownInput_same state processId ((loopBelow_shift slack loop).mono fun same _ => by omega)
          · cases forever with
            | mk waits => rcases waits with rfl | rfl <;> rfl)
    exact ⟨hist', .step (Config.shiftable_shift slack shiftable) mem' steps', erased'⟩

/-! ## Turns left above a bound

Turns left above a bound: a configuration whose loops all have more than
`m + 1` turns left, or wait forever, has loops with more than `m` after any
step, and shifts exactly while it has any. -/

/-- Loops alike with more than `m` turns left. -/
abbrev eqAbove (m : Nat) : Counts := fun remaining remaining' => remaining = remaining' ∧ m < remaining

theorem Counts.Steps.eqAbove (m : Nat) : Counts.Steps (eqAbove (m + 1)) (eqAbove m) :=
  ⟨fun more _ => by omega, fun more => by omega, fun more => by omega⟩

theorem _root_.Lynx.Concurrent.Kernel.Loop.Above.mono {β : Type} {m m' : Nat} (le : m' ≤ m) {loop : Loop β} (above : loop.Above m) :
    loop.Above m' := by
  rcases loop with ⟨_ | _⟩ | _ | _ <;> simp_all [Loop.Above] <;> omega

theorem _root_.Lynx.Concurrent.Kernel.Config.Above.mono {α : Type} {m m' : Nat} (le : m' ≤ m) {config : Config α} (above : config.Above m) :
    config.Above m' :=
  fun entry mem => (above entry mem).imp (Loop.Above.mono le) id

theorem _root_.Lynx.Concurrent.Kernel.Loop.Above.shiftable {β : Type} {m : Nat} {loop : Loop β} (above : loop.Above m) : loop.Shiftable := by
  rcases loop with ⟨_ | _⟩ | ⟨_ | _, _⟩ | _ <;> simp_all [Loop.Above, Loop.Shiftable]

theorem _root_.Lynx.Concurrent.Kernel.Config.Above.shiftable {α : Type} {m : Nat} {config : Config α} (above : config.Above m) :
    config.Shiftable :=
  fun entry mem => (above entry mem).imp Loop.Above.shiftable id

theorem _root_.Lynx.Concurrent.Kernel.Loop.Above.shift {β : Type} {m : Nat} (slack : Nat) {loop : Loop β} (above : loop.Above m) :
    (loop.shift slack).Above (m + slack) := by
  rcases loop with ⟨_ | _⟩ | _ | _ <;> simp_all [Loop.Above, Loop.shift]

theorem _root_.Lynx.Concurrent.Kernel.Config.Above.shift {α : Type} {m : Nat} (slack : Nat) {config : Config α} (above : config.Above m) :
    (config.shift slack).Above (m + slack) := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩
  · intro entry mem; simp [Config.shift, Config.tasks] at mem
  intro entry mem
  simp only [Config.shift, shiftTasks, Config.tasks, List.mem_map] at mem
  obtain ⟨entry₀, mem₀, rfl⟩ := mem
  rcases above entry₀ mem₀ with loop | forever
  · exact .inl (Loop.Above.shift slack loop)
  · obtain ⟨processId, task⟩ := entry₀
    cases forever with
    | mk waits => exact .inr (.mk waits)

theorem loopBelow_eqAbove {β : Type} {m : Nat} {loop : Loop β} (above : loop.Above m) :
    LoopBelow (eqAbove m) loop loop := by
  rcases loop with ⟨_ | turns⟩ | ⟨remaining, body⟩ | ⟨_ | remaining⟩
  · exact absurd above id
  · exact .top _ _ fun _ => ⟨rfl, above⟩
  · exact .turns body ⟨rfl, above⟩
  · exact .withinNone
  · exact .withinSome _

theorem taskBelow_eqAbove {α : Type} {m : Nat} {task : Task α} (above : task.Above m) :
    TaskBelow (eqAbove m) task task := by
  rcases above with above | forever
  · obtain ⟨computation, finish, wait, loop⟩ := task
    exact .same (loopBelow_eqAbove above)
  · cases forever with
    | mk waits => exact .idle waits id (waits.imp id fun same => ⟨_, same⟩) rfl

theorem tasksBelow_eqAbove {α : Type} {m : Nat} :
    ∀ {tasks : List (PID × Task α)}, (∀ entry ∈ tasks, entry.2.Above m) → TasksBelow (eqAbove m) tasks tasks
  | [], _ => .nil
  | _ :: _, above =>
    .cons ⟨rfl, taskBelow_eqAbove (above _ List.mem_cons_self)⟩
      (tasksBelow_eqAbove fun entry mem => above entry (List.mem_cons_of_mem _ mem))

theorem _root_.Lynx.Concurrent.Kernel.LoopBelow.above_of_eqAbove {β : Type} {m : Nat} {loop loop' : Loop β}
    (below : LoopBelow (eqAbove m) loop loop') : loop.Above m := by
  cases below with
  | top chosen chosen' le =>
    rcases chosen with _ | turns
    · exact absurd (le 0).2 (by simp)
    · exact (le 0).2
  | turns body le => exact le.2
  | withinNone => trivial
  | withinSome => trivial

theorem _root_.Lynx.Concurrent.Kernel.TaskBelow.above_of_eqAbove {α : Type} {m : Nat} {task task' : Task α}
    (below : TaskBelow (eqAbove m) task task') : task.Above m := by
  cases below with
  | same loops => exact .inl loops.above_of_eqAbove
  | idle waits => exact .inr (.mk waits)

theorem _root_.Lynx.Concurrent.Kernel.ConfigBelow.above_of_eqAbove {α : Type} {m : Nat} {config config' : Config α}
    (below : ConfigBelow (eqAbove m) config config') : config.Above m := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩ <;> rcases config' with _ | ⟨state', tasks', finished', exhausted'⟩
  all_goals try exact absurd below id
  intro entry mem
  obtain ⟨entry', -, -, below⟩ := ListRel.mem below.2.1 entry mem
  exact below.above_of_eqAbove

/-- A step from a configuration whose loops have more than `m + 1` turns left
leaves them more than `m`. -/
theorem _root_.Lynx.Concurrent.Kernel.Config.Above.step {elapsed : PID → Nat → Nat} {m : Nat} {config : Config Term} (above : config.Above (m + 1))
    (reachable : config.Reachable elapsed) {key : Key} {event : Event} {next : Config Term} {forced : Bool}
    (mem : (key, event, next, forced) ∈ config.taggedSteps) : next.Above m := by
  obtain ⟨state, tasks, finished, rfl⟩ := Config.Reachable.running mem
  have normal : state.normalize = state := reachable.1.2.1
  rcases taggedStep_below (tasksBelow_eqAbove above) (Counts.Steps.eqAbove m) normal mem with
    ⟨next', forced', -, below, -⟩ | ⟨processId, task, -, -, -, -, below⟩
  · exact below.above_of_eqAbove
  · exact below.above_of_eqAbove.mono (Nat.le_succ m)

/-! ## Chains of forced steps pending

Forced steps pending between a trail's shadow and the configuration a key
covers, on configurations alone: within one run both are reached from the
start, so pushing a trail step through them needs no histories to agree.
Forced steps pending toward a covered configuration with histories
(`PendingTo`) give such a chain and the path that takes them
(`PendingTo.chain`). -/

theorem PendingChain.append {first middle last : Config Term} {pends pends' : List Pend}
    (pending : PendingChain first pends middle) (more : PendingChain middle pends' last) :
    PendingChain first (pends ++ pends') last := by
  induction pending with
  | nil => exact more
  | forced kind mem busy _ ih => exact .forced kind mem busy (ih more)

theorem PendingChain.ready {elapsed : PID → Nat → Nat} {first last : Config Term} {pends : List Pend}
    (pending : PendingChain first pends last) (ready : first.Ready elapsed) : last.Ready elapsed := by
  induction pending with
  | nil => exact ready
  | forced _ mem _ _ ih => exact ih (ready.step (Config.step_of_stepOf (ready.1.stepOf mem)))

theorem PendingChain.above {elapsed : PID → Nat → Nat} {first last : Config Term} {pends : List Pend}
    (pending : PendingChain first pends last) (reachable : first.Reachable elapsed) {m : Nat}
    (above : first.Above (pends.length + m)) : last.Above m := by
  induction pending with
  | nil => simpa using above
  | @forced config next last pend rest processId _ mem _ _ ih =>
    refine ih (reachable.step (Config.step_of_stepOf (reachable.stepOf mem))) ?_
    have := Config.Above.step (m := rest.length + m) (by simpa [Nat.add_right_comm] using above) reachable mem
    exact this

theorem Task.waitsForever_shift {α : Type} (slack : Nat) {task : Task α} (forever : (task.shift slack).WaitsForever) :
    task.WaitsForever := by
  obtain ⟨computation, finish, wait, loop⟩ := task
  simp only [Task.shift] at forever
  cases forever with
  | mk waits => exact .mk waits

/-- Forced steps pending are taken alike with every loop shifted, while loops
have turns left. -/
theorem PendingChain.shift {elapsed : PID → Nat → Nat} (slack : Nat) {first last : Config Term} {pends : List Pend}
    (pending : PendingChain first pends last) (reachable : first.Reachable elapsed)
    (above : first.Above pends.length) : PendingChain (first.shift slack) pends (last.shift slack) := by
  induction pending with
  | nil => exact .nil _
  | @forced config next last pend rest processId kind mem busy _ ih =>
    have reachable' := reachable.step (Config.step_of_stepOf (reachable.stepOf mem))
    have above' : next.Above rest.length := Config.Above.step (by simpa using above) reachable mem
    have shiftable := above.shiftable
    obtain ⟨state, tasks, finished, rfl⟩ := Config.Reachable.running mem
    have mem' : (pend.key, pend.event, next.shift slack, true) ∈
        (Config.running state tasks finished false |>.shift slack).taggedSteps := by
      rw [taggedSteps_shift slack shiftable]
      exact List.mem_map_of_mem (f := shiftStep slack) mem
    refine .forced kind mem' (fun own state' tasks' finished' same task inside forever => ?_) (ih reachable' above')
    simp only [Config.shift, Config.running.injEq, and_true] at same
    obtain ⟨rfl, rfl, rfl⟩ := same
    simp only [shiftTasks, List.mem_map, Prod.mk.injEq] at inside
    obtain ⟨⟨processId', task₀⟩, inside₀, rfl, rfl⟩ := inside
    exact busy own _ _ _ rfl task₀ inside₀ (Task.waitsForever_shift slack forever)

/-- Forced steps pending toward a key, from a configuration whose loops have
turns enough, are a chain of forced steps to a configuration the key covers,
taken by a path whose loops shift exactly. -/
theorem PendingTo.chain {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : Fixed}
    {key : Canonical.Key} {ρ : Renaming} {config : Config Term} {hist : Hist} {pends : List Pend}
    (pending : PendingTo elapsed roots fixed key ρ config hist pends) (reachable : config.Reachable elapsed) {m : Nat}
    (above : config.Above (pends.length + m)) :
    ∃ last lastHist, PendingChain config pends last ∧ CoveredAt elapsed roots fixed key ρ last lastHist ∧
      ShiftSteps fixed.fresh (config, hist) (last, lastHist) ∧ last.Above m := by
  induction pending with
  | @covered config hist covered => exact ⟨config, hist, .nil _, covered, .refl _, by simpa using above⟩
  | @forced config next hist pend rest processId kind mem busy _ ih =>
    have reachable' := reachable.step (Config.step_of_stepOf (reachable.stepOf mem))
    have above' : next.Above (rest.length + m) :=
      Config.Above.step (by simpa [Nat.add_right_comm] using above) reachable mem
    obtain ⟨last, lastHist, chain, covered, steps, aboveLast⟩ := ih reachable' above'
    exact ⟨last, lastHist, .forced kind mem (fun _ => busy) chain, covered,
      .step (above.shiftable) mem steps, aboveLast⟩

end Lynx.Concurrent.Kernel.Closure

/-! ## Steps pushed through forced steps pending

A step of a trail's shadow pushed through the forced steps pending after
it: it takes one of them (`Config.forced_process_square` keeps each forced
step forced, or absorbs it), or reaches the configuration they lead to,
where it is a step with the same key. -/

namespace Lynx.Concurrent.Kernel.Closure

attribute [local instance high] Kernel.pidBEq
open Lynx

/-- A process with a forced step of its own keeps its task through another
key's step that keeps that step. -/
theorem own_task_kept {elapsed : PID → Nat → Nat} {config middle next last : Config Term} {processId : PID}
    {key' : Key} {event event' event'' : Event} {forced forced'' : Bool} (reachable : config.Reachable elapsed)
    (mem : (.own processId, event, next, forced) ∈ config.taggedSteps)
    (step' : config.stepOf key' = some (event', middle)) (differ : key' ≠ .own processId)
    (mem'' : (.own processId, event'', last, forced'') ∈ middle.taggedSteps) :
    ∃ task, (processId, task) ∈ config.tasks ∧ (processId, task) ∈ middle.tasks := by
  obtain ⟨state, tasks, finished, rfl⟩ := Config.Reachable.running mem
  obtain ⟨state', tasks', finished', rfl⟩ := Config.Reachable.running mem''
  have reachable' := reachable.step (Config.step_of_stepOf step')
  obtain ⟨task, inside, owns⟩ := (tagged_task mem).1 processId rfl
  obtain ⟨task', inside', -⟩ := (tagged_task mem'').1 processId rfl
  have notWaiting : task.wait = none := by
    obtain ⟨computation, finish, wait, loop⟩ := task
    cases wait with
    | none => rfl
    | some => simp [Task.own] at owns
  rcases task_kept reachable.2 step' (klookup_of_mem reachable.2.1 inside) notWaiting
      (fun same => differ same) _ _ _ _ rfl with gone | kept
  · rw [klookup_of_mem reachable'.2.1 inside'] at gone; cases gone
  · exact ⟨task, inside, mem_of_klookup kept⟩

/-- A process about to start its next turn takes it as its own step, to a task
of its own that differs: its loop or its computation changes. -/
theorem own_iterating_changes {state : State} {processId : PID} {task : Task Term} {transition : Transition Term}
    (iterating : task.iterating = true) (mem : transition ∈ task.own state processId) :
    ∃ task', transition.tasks = [(processId, task')] ∧ task' ≠ task ∧ task'.wait = none ∧
      transition.exhausted = false := by
  obtain ⟨computation, finish, wait, loop⟩ := task
  cases wait with
  | some => simp [Task.iterating] at iterating
  | none =>
  cases computation with
  | request query next =>
    cases query with
    | iterate fuel argument =>
      simp only [Task.own, State.request, State.fusedSend, List.mem_singleton] at mem
      subst mem
      refine ⟨_, rfl, fun same => ?_, rfl, rfl⟩
      simp only [Task.mk.injEq] at same
      obtain ⟨-, computationSame, -, -, loopSame⟩ := same
      rcases loop with chosen | ⟨_ | remaining, body⟩ | ⟨_ | _ | remaining⟩ <;>
        simp only [Loop.continue] at computationSame loopSame
      all_goals first
        | (unfold Loop.idle at computationSame; cases eq_of_heq computationSame)
        | simp at loopSame
    | _ => simp [Task.iterating, Request.isIterate] at iterating
  | _ => simp [Task.iterating] at iterating

/-- A step of another key that absorbs a process's own step starting its next
turn leaves the process with no task: the step keeps the task the process had
before its turn and the one it had after, which differ. -/
theorem absorbed_iterate_gone {elapsed : PID → Nat → Nat} {config next middle : Config Term} {processId other : PID}
    {key' : Key} {event event' absorbed : Event} {forced : Bool} (reachable : config.Reachable elapsed)
    (mem : (.own processId, event, next, forced) ∈ config.taggedSteps) (iterates : event.iterates other = true)
    (step' : config.stepOf key' = some (event', middle)) (differ : key' ≠ .own processId)
    (absorbing : next.stepOf key' = some (absorbed, middle)) :
    ∀ task, (other, task) ∉ middle.tasks := by
  obtain ⟨state, tasks, finished, rfl⟩ := Config.Reachable.running mem
  obtain ⟨keyed, task, inside, iterating⟩ := tagged_iterates mem iterates
  cases keyed
  intro τ insideM
  have stepF := reachable.stepOf mem
  have notWaiting : task.wait = none := by
    obtain ⟨computation, finish, wait, loop⟩ := task
    cases wait with
    | none => rfl
    | some => simp [Task.iterating] at iterating
  obtain ⟨task₀, transition, lookup, head, nextEq⟩ := Config.stepOf_own stepF
  have lookupT := klookup_of_mem reachable.2.1 inside
  rw [lookupT] at lookup
  cases lookup
  obtain ⟨task1, tasksEq, differs, waitNone, notExhausted⟩ := own_iterating_changes iterating (List.mem_of_head? head)
  rw [notExhausted, tasksEq] at nextEq
  simp only [Bool.false_eq_true, ↓reduceIte] at nextEq
  subst nextEq
  have reachableN := reachable.step (Config.step_of_stepOf stepF)
  rcases middle with _ | ⟨stateM, tasksM, finishedM, exhaustedM⟩
  · simp [Config.tasks] at insideM
  have reachableM := reachable.step (Config.step_of_stepOf step')
  have lookupM := klookup_of_mem reachableM.2.1 insideM
  rcases task_kept reachable.2 step' lookupT notWaiting differ _ _ _ _ rfl with gone | kept
  · rw [lookupM] at gone; cases gone
  rcases task_kept reachableN.2 absorbing (lookup_rewriteTask_self lookupT) waitNone differ _ _ _ _ rfl with gone | kept'
  · rw [lookupM] at gone; cases gone
  rw [lookupM] at kept kept'
  cases kept
  cases kept'
  exact differs rfl

end Lynx.Concurrent.Kernel.Closure

/-! ## Stages

Where a trail stands against the reduced search: a shadow above the trail
and the configuration a key covers, both reached in one run from where the
start phase ends, the second from the first by forced steps pending. -/

namespace Lynx.Concurrent.Kernel.Closure

open Lynx

theorem HistErased.trans {hist hist' hist'' : Hist} (erased : HistErased hist hist')
    (erased' : HistErased hist' hist'') : HistErased hist hist'' :=
  fun processId => (erased processId).trans (erased' processId)

/-- Loops shifted have at least as many turns more. -/
theorem ConfigBelow.shift {counts : Counts} {other config : Config Term} (slack : Nat)
    (running : ConfigBelow counts other config) (shiftable : config.Shiftable) :
    ConfigBelow (.plus slack) config (config.shift slack) := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩
  · rcases other <;> exact absurd running id
  · exact ⟨rfl, (tasksBelow_shift slack shiftable).mono fun same => by simp only [Counts.plus]; omega, rfl, rfl⟩

/-- A stage whose loops run short is a stage alike from where the start phase
ends with more turns: both paths are taken alike with every loop shifted. -/
theorem Stage.shift {trail : Trail} {elapsed : PID → Nat → Nat} {roots : Nat → List (PID × Task Term)} {fixed : Fixed}
    (ghosts : ∀ turns, GhostsFit elapsed (roots turns) fixed) {base : Nat → Config Term × Hist}
    (shifted : ∀ turns more, (base turns).1.shift more = (base (turns + more)).1)
    (erasedBase : ∀ turns more, HistErased (base turns).2 (base (turns + more)).2)
    (readyBase : ∀ turns, (base turns).1.Ready elapsed)
    (explainedBase : ∀ turns, Explained elapsed (roots turns) (base turns).1.tasks (base turns).2)
    {n turns margin slack : Nat} {shadow covered : Config Term × Hist} {pends : List Pend}
    {key : Canonical.Key} {ρ : Renaming} (stage : Stage trail elapsed roots fixed base n turns margin slack shadow covered pends key ρ)
    (more : Nat) : ∃ shadowHist coveredHist, Stage trail elapsed roots fixed base n (turns + more) (margin + more)
      (slack + more) (shadow.1.shift more, shadowHist) (covered.1.shift more, coveredHist) pends key ρ := by
  obtain ⟨shadowHist, shadowPath, shadowErased⟩ := stage.shadowPath.shift more (erasedBase turns more)
  obtain ⟨coveredHist, coveredPath, coveredErased⟩ := stage.coveredPath.shift more (erasedBase turns more)
  rw [shifted] at shadowPath coveredPath
  have readyShadow := stage.shadowPath.steps.ready (readyBase turns)
  have readyCovered' := coveredPath.steps.ready (readyBase (turns + more))
  refine ⟨shadowHist, coveredHist, shadowPath, coveredPath, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Nat.add_assoc] using stage.above.shift more
  · exact stage.below.plus (ConfigBelow.shift more stage.below stage.above.shiftable)
  · exact shadowErased.symm.trans stage.erased
  · exact stage.pending.shift more readyShadow.1 (stage.above.mono (Nat.le_add_right _ _))
  · obtain ⟨state, tasks, finished, same, -⟩ := stage.coveredAt.keyed
    have running : ConfigBelow (eqAbove 0) covered.1 covered.1 := by
      rw [same]; exact ⟨rfl, tasksBelow_eqAbove fun entry mem => by
        have := (stage.pending.above readyShadow.1 (m := 0) (stage.above.mono (by omega))) entry
        rw [same] at this; exact this mem, rfl, rfl⟩
    exact stage.coveredAt.lift (ConfigBelow.shift more running
      (stage.pending.above readyShadow.1 stage.above).shiftable)
      coveredErased readyCovered'.1
      (Steps.explained (ghosts _) coveredPath.steps (readyBase _) (explainedBase _))

end Lynx.Concurrent.Kernel.Closure

/-! ## Steps that end a process

Which steps end a process: only its own steps and its handling of a
signal, so forced steps pending end a process only by one of these. -/

namespace Lynx.Concurrent.Kernel.Closure

attribute [local instance high] Kernel.pidBEq
open Lynx

/-- A step of a key other than a process's own steps and its handling of a
signal, to a running configuration, keeps the process. -/
theorem present_kept {elapsed : PID → Nat → Nat} {state : State} {tasks : List (PID × Task Term)}
    {finished : Option (Except Exception Term)} {key : Key} {event : Event} {next : Config Term}
    (reachable : (Config.running state tasks finished false).Reachable elapsed)
    (found : (Config.running state tasks finished false).stepOf key = some (event, next))
    {processId : PID} {task : Task Term} (lookup : Kernel.lookup processId tasks = some task)
    (notOwn : key ≠ .own processId) (notHandle : key ≠ .handle processId)
    {state' : State} {tasks' : List (PID × Task Term)} {finished' : Option (Except Exception Term)}
    (same : next = .running state' tasks' finished' false) : ∃ task', Kernel.lookup processId tasks' = some task' := by
  have fresh := reachable.2
  have other : ∀ {other : PID} {entries : List (PID × Task Term)}, other ≠ processId →
      (∀ entry ∈ entries, entry.1 ≠ processId) →
      Kernel.lookup processId (rewriteTask other (fun _ => entries) tasks) = some task := by
    intro other entries differ missing
    rw [lookup_rewriteTask (Ne.symm differ) (fun _ entry mem => missing entry mem)]
    exact lookup
  cases key with
  | own other' =>
    have differ : other' ≠ processId := fun equal => notOwn (by rw [equal])
    obtain ⟨task', transition, lookup', head, rfl⟩ := Config.stepOf_own found
    split at same
    · simp only [Config.running.injEq] at same
      exact absurd same.2.2.2 (by simp)
    · simp only [Config.running.injEq] at same
      obtain ⟨-, rfl, -⟩ := same
      refine ⟨task, other differ fun entry mem equal => ?_⟩
      rcases Task.own_pids (List.mem_of_head? head) entry mem with own | ⟨child, -⟩
      · exact differ (own.symm.trans equal)
      · exact fresh.child lookup' lookup (child.symm.trans equal)
  | handle other' =>
    have differ : other' ≠ processId := fun equal => notHandle (by rw [equal])
    obtain ⟨task', transition, lookup', head, rfl⟩ := Config.stepOf_handle found
    have pids := (Task.handle_pids (List.mem_of_head? head)).1
    split at same
    · simp only [Config.running.injEq] at same
      exact absurd same.2.2.2 (by simp)
    simp only [Config.running.injEq] at same
    obtain ⟨-, rfl, -⟩ := same
    exact ⟨task, other differ fun entry mem equal => differ ((pids entry mem).symm.trans equal)⟩
  | choose other' index =>
    obtain ⟨task', domain, resume, value, lookup', waiting, -, -, rfl⟩ := Config.stepOf_choose found
    simp only [Config.running.injEq] at same
    obtain ⟨-, rfl, -⟩ := same
    by_cases differ : other' = processId
    · subst differ
      exact ⟨_, lookup_rewriteTask_self lookup'⟩
    · exact ⟨task, other differ fun entry mem equal => by
        simp only [List.mem_singleton] at mem; subst mem; exact differ equal⟩
  | _ =>
    obtain ⟨state'', rfl⟩ := Config.stepOf_keeps rfl found
    simp only [Config.running.injEq] at same
    obtain ⟨-, rfl, -⟩ := same
    exact ⟨task, lookup⟩

/-- Whether a configuration runs a process. -/
def _root_.Lynx.Concurrent.Kernel.Config.Runs (config : Config Term) (processId : PID) : Prop :=
  ∃ task, (processId, task) ∈ config.tasks

/-- Forced steps pending from a configuration running a process to one that
does not: the first after which it no longer runs is its own step or its
handling of a signal. -/
theorem PendingChain.gone {elapsed : PID → Nat → Nat} {first last : Config Term} {pends : List Pend}
    (pending : PendingChain first pends last) (reachable : first.Reachable elapsed) {processId : PID}
    (runs : first.Runs processId) (notRuns : ¬ last.Runs processId)
    (running : ∃ state tasks finished, last = .running state tasks finished false) :
    ∃ before pend after middle next, pends = before ++ pend :: after ∧ PendingChain first before middle ∧
      middle.Runs processId ∧ (pend.key, pend.event, next, true) ∈ middle.taggedSteps ∧ ¬ next.Runs processId ∧
      PendingChain next after last ∧ (pend.key = .own processId ∨ pend.key = .handle processId) := by
  induction pending with
  | nil => exact absurd runs notRuns
  | @forced config next last pend rest processId' kind mem busy rest' ih =>
    have reachable' := reachable.step (Config.step_of_stepOf (reachable.stepOf mem))
    by_cases runsNext : next.Runs processId
    · obtain ⟨before, pend', after, middle, next', same, chain, runsMiddle, mem', notRuns', chain', key⟩ :=
        ih reachable' runsNext notRuns running
      exact ⟨pend :: before, pend', after, middle, next', by rw [same]; rfl, .forced kind mem busy chain,
        runsMiddle, mem', notRuns', chain', key⟩
    · refine ⟨[], pend, rest, config, next, rfl, .nil _, runs, mem, runsNext, rest', ?_⟩
      refine Classical.byContradiction fun neither => ?_
      simp only [not_or] at neither
      obtain ⟨state, tasks, finished, rfl⟩ := Config.Reachable.running mem
      obtain ⟨task, inside⟩ := runs
      obtain ⟨stateN, tasksN, finishedN, exhaustedN, rfl⟩ := Config.successors_running _
        (Config.step_of_stepOf (reachable.stepOf mem))
      have notExhausted : exhaustedN = false := by
        cases rest' with
        | nil =>
          obtain ⟨_, _, _, same⟩ := running
          simp only [Config.running.injEq] at same
          exact same.2.2.2
        | forced _ memR _ _ =>
          obtain ⟨_, _, _, same⟩ := Config.Reachable.running memR
          simp only [Config.running.injEq] at same
          exact same.2.2.2
      subst notExhausted
      obtain ⟨task', lookup'⟩ := present_kept reachable (reachable.stepOf mem)
        (klookup_of_mem reachable.2.1 inside) neither.1 neither.2 rfl
      exact runsNext ⟨task', mem_of_klookup lookup'⟩

end Lynx.Concurrent.Kernel.Closure

/-! ## Hops

A key that takes its forced step alone: a configuration it covers takes
that step and the chain after it, renamed, as forced steps pending toward one
covered at the key the edge leads to. -/

namespace Lynx.Concurrent.Kernel.Closure

-- Keys compare and hash terms as written.
attribute [local instance] Lynx.Term.decEqWritten Lynx.Term.hashableWritten
open Lynx

theorem ListRel.length {γ δ : Type _} {related : γ → δ → Prop} {l : List γ} {l' : List δ}
    (rel : ListRel related l l') : l.length = l'.length := by
  induction rel with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- The steps of a chain are each its key's. -/
theorem ChainTo.actors {fixed : Fixed} {pair last : Config Term × Hist} {steps : List (Key × Event)}
    (chained : ChainTo fixed pair steps last) : ∀ step ∈ steps, step.2.actor = step.1.actor := by
  induction chained with
  | stop => simp
  | step _ _ picked _ ih =>
    intro step mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact tagged_actor (forcedPick_spec picked).1
    · exact ih step mem

/-- A configuration a key covers takes the forced step the key takes alone,
and the chain of its edge, renamed, as forced steps pending toward one covered
at the key the edge leads to, which names each process the edge renames as
the key named it. -/
theorem CoveredAt.hop {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count)
    {roots : List (PID × Task Term)} {fixed : Fixed}
    (rootPids : ∀ entry ∈ fixed.counts, entry.1 = [])
    (rooted : ∀ ρ : Renaming, (∀ entry ∈ fixed.counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → RootSwaps fixed.groups ρ →
      ∀ origin root, roots.lookup origin = some root → ∃ root', roots.lookup (ρ.name origin) = some root' ∧
        TaskRenamed ρ origin (ResultRenamed.Same ρ) root root')
    {rootsR : List (PID × Task Term)} (rootsBelow : RootsBelow rootsR roots)
    (ghosts : GhostsFit elapsed rootsR fixed)
    (rootsChoose : ∀ origin rootR root, rootsR.lookup origin = some rootR → roots.lookup origin = some root →
      rootR.choosesNone = true → root.choosesNone = true)
    {key : Canonical.Key} {ρ : Renaming} {config : Config Term} {hist : Hist}
    (covered : CoveredAt elapsed rootsR fixed key ρ config hist) (ready : config.Ready elapsed)
    {configK : Config Term} {histK : Hist} (rebuilt : configOf elapsed roots key = some (configK, histK))
    {step : Key × Event × Config Term × Bool} (picked : forcedPick configK histK = some step)
    {seen : Std.HashMap Canonical.Key Nat} {edge : Edge} {endKey : Canonical.Key}
    (found : edgeOf fixed seen configK histK step = some (edge, endKey)) (tag : Nat) :
    ∃ pends ρ' steps, PendingTo elapsed rootsR fixed endKey ρ' config hist pends ∧
      ListRel (fun (pend : Pend) (step : Key × Event) => pend.key = renameKey ρ step.1 ∧ pend.tag = tag ∧
        (∀ processId, step.2.iterates processId = true → pend.event.iterates (ρ.name processId) = true) ∧
        (∀ select, Renaming.Keeps select → pend.event.marks select = true → step.2.marks select = true)) pends steps ∧
      edge.actors = steps.map (·.2.actor) ∧ steps.length ≤ fixed.chainFuel + 1 ∧ seen.get? endKey = some edge.target ∧
      (∀ processId processId', List.lookup processId edge.rename = some processId' →
        ρ'.name processId' = ρ.name processId) ∧
      (∀ actor actor', List.lookup actor edge.renamed = some actor' → actor'.rename ρ' = actor.rename ρ) ∧
      (∀ processId' ∈ endKey.tasks.map (·.1), ∃ processId, List.lookup processId edge.rename = some processId') ∧
      (∀ processId ∈ edge.iterates, ∃ step ∈ steps, step.2.iterates processId = true) ∧
      (∀ step ∈ steps, step.2.actor = step.1.actor) ∧
      (∀ step ∈ steps, step.2.unsettled = true → edge.unsettled = true) ∧
      (∀ obligation, ∀ processId ∈ edge.recursAt obligation, ∃ step ∈ steps, step.2.recurs processId obligation = true) := by
  obtain ⟨steps, last, lastHist, keyA, back, chained, bound, -, named, rfl, target, actors, iteratesE, rename,
    renamedE, unsettledE, recursE⟩ := edgeOf_chain found
  obtain ⟨reachable, explained, fitsK, state, tasks, finished, rfl, tasksV, permV, renamedK⟩ := covered
  have readyV := Config.Ready.perm ready permV
  obtain ⟨tasksX, stateD, tasksD, finishedD, rfl, timersD, tracks⟩ := Tracks.of_covered ignores rooted rootsBelow
    rootsChoose readyV.1 (Explained.perm explained permV) fitsK renamedK rebuilt
  have chainedAll : ChainTo fixed (Config.running stateD tasksD finishedD false, histK)
      ((step.1, step.2.1) :: steps) (last, lastHist) := .step rfl timersD picked chained
  have enough : fixed.chainFuel + 1 ≤ rebuiltSlack :=
    Nat.le_trans (Nat.succ_le_succ fixed.chainFuel_le) (by decide)
  obtain ⟨pends, ρ', pending, related, names⟩ := chain_pendingTo ignores rootPids ghosts tag chainedAll named
    (by simp only [List.length_cons]; omega) rfl tracks readyV
  have backInjective : ∀ p q, back.name p = back.name q → p = q := fun _ _ same => Renaming.name_injective _ same
  refine ⟨pends, ρ', (step.1, step.2.1) :: steps, PendingTo.perm pending readyV.1 ⟨rfl, permV.symm, rfl, rfl⟩,
    related, by rw [actors]; simp, by simp; omega, target, fun processId processId' looked => ?_,
    fun actor actor' looked => ?_, fun processId' inside => ?_, fun processId inside => ?_, chainedAll.actors,
    fun step' inside unsettled => ?_, fun obligation processId inside => ?_⟩
  · rw [rename] at looked
    obtain ⟨same, -⟩ := lookup_map_back looked
    rw [names, Renaming.comp_name, same]
  · rw [renamedE] at looked
    rw [names]
    exact lookup_renamed looked
  · rw [rename]
    refine ⟨back.name processId', lookup_back backInjective ?_⟩
    simp only [sortTasks] at inside
    exact (List.Perm.map _ (SortBy.perm_sort _)).mem_iff.mp inside
  · rw [iteratesE] at inside
    simp only [List.mem_filter, List.any_cons, List.any_map, Bool.or_eq_true, List.any_eq_true,
      Function.comp_apply] at inside
    rcases inside.2 with first | ⟨step', mem, iterates⟩
    · exact ⟨_, List.mem_cons_self .., first⟩
    · exact ⟨_, List.mem_cons_of_mem _ mem, iterates⟩
  · rw [unsettledE, List.any_eq_true]
    rcases List.mem_cons.mp inside with rfl | later
    · exact ⟨_, List.mem_cons_self .., unsettled⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, later, rfl⟩), unsettled⟩
  · rw [recursE obligation] at inside
    simp only [List.mem_filter, List.any_cons, List.any_map, Bool.or_eq_true, List.any_eq_true,
      Function.comp_apply] at inside
    rcases inside.2 with first | ⟨step', mem, recurs⟩
    · exact ⟨_, List.mem_cons_self .., first⟩
    · exact ⟨_, List.mem_cons_of_mem _ mem, recurs⟩

/-- A stage whose key takes its forced step alone, with turns enough for its
edge, moves to the key the edge leads to, the edge's steps pending after the
others. -/
theorem Stage.hop {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count)
    {roots : List (PID × Task Term)} {fixed : Fixed}
    (rootPids : ∀ entry ∈ fixed.counts, entry.1 = [])
    (rooted : ∀ ρ : Renaming, (∀ entry ∈ fixed.counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → RootSwaps fixed.groups ρ →
      ∀ origin root, roots.lookup origin = some root → ∃ root', roots.lookup (ρ.name origin) = some root' ∧
        TaskRenamed ρ origin (ResultRenamed.Same ρ) root root')
    {rootsR : Nat → List (PID × Task Term)} (rootsBelow : ∀ turns, RootsBelow (rootsR turns) roots)
    (ghosts : ∀ turns, GhostsFit elapsed (rootsR turns) fixed)
    (rootsChoose : ∀ turns origin rootR root, (rootsR turns).lookup origin = some rootR → roots.lookup origin = some root →
      rootR.choosesNone = true → root.choosesNone = true)
    {trail : Trail} {base : Nat → Config Term × Hist} (readyBase : ∀ turns, (base turns).1.Ready elapsed)
    {n turns margin slack : Nat} {shadow covered : Config Term × Hist} {pends : List Pend}
    {key : Canonical.Key} {ρ : Renaming}
    (stage : Stage trail elapsed rootsR fixed base n turns (fixed.chainFuel + 1 + margin) slack shadow covered pends key ρ)
    {configK : Config Term} {histK : Hist} (rebuilt : configOf elapsed roots key = some (configK, histK))
    {step : Key × Event × Config Term × Bool} (picked : forcedPick configK histK = some step)
    {seen : Std.HashMap Canonical.Key Nat} {edge : Edge} {endKey : Canonical.Key}
    (found : edgeOf fixed seen configK histK step = some (edge, endKey)) (tag : Nat) :
    ∃ more ρ' steps covered' margin', margin ≤ margin' ∧
      Stage trail elapsed rootsR fixed base n turns margin' slack shadow covered' (pends ++ more) endKey ρ' ∧
      ListRel (fun (pend : Pend) (step : Key × Event) => pend.key = renameKey ρ step.1 ∧ pend.tag = tag ∧
        (∀ processId, step.2.iterates processId = true → pend.event.iterates (ρ.name processId) = true) ∧
        (∀ select, Renaming.Keeps select → pend.event.marks select = true → step.2.marks select = true)) more steps ∧
      edge.actors = steps.map (·.2.actor) ∧ seen.get? endKey = some edge.target ∧
      (∀ processId processId', List.lookup processId edge.rename = some processId' →
        ρ'.name processId' = ρ.name processId) ∧
      (∀ actor actor', List.lookup actor edge.renamed = some actor' → actor'.rename ρ' = actor.rename ρ) ∧
      (∀ processId' ∈ endKey.tasks.map (·.1), ∃ processId, List.lookup processId edge.rename = some processId') ∧
      (∀ processId ∈ edge.iterates, ∃ step ∈ steps, step.2.iterates processId = true) ∧
      (∀ step ∈ steps, step.2.actor = step.1.actor) ∧
      (∀ step ∈ steps, step.2.unsettled = true → edge.unsettled = true) ∧
      (∀ obligation, ∀ processId ∈ edge.recursAt obligation, ∃ step ∈ steps, step.2.recurs processId obligation = true) := by
  have readyShadow := stage.shadowPath.steps.ready (readyBase turns)
  have readyCovered := stage.coveredPath.steps.ready (readyBase turns)
  obtain ⟨more, ρ', steps, pending, related, actors, bound, target, renames, renamedA, named, iteratesE, actorsE,
    unsettledE, recursE⟩ :=
    CoveredAt.hop ignores rootPids rooted (rootsBelow turns) (ghosts turns) (rootsChoose turns) stage.coveredAt readyCovered rebuilt picked
      found tag
  have length : more.length ≤ fixed.chainFuel + 1 := by
    rw [ListRel.length related]; exact bound
  have aboveCovered := stage.pending.above readyShadow.1 stage.above
  obtain ⟨last, lastHist, chain, coveredAt, path, -⟩ := pending.chain readyCovered.1
    (m := fixed.chainFuel + 1 + margin - more.length) (by rwa [Nat.add_sub_cancel' (by omega)])
  refine ⟨more, ρ', steps, (last, lastHist), fixed.chainFuel + 1 + margin - more.length, by omega,
    ⟨stage.shadowPath, stage.coveredPath.trans path, ?_, stage.below, stage.erased, stage.pending.append chain,
      coveredAt⟩, related, actors, target, renames, renamedA, named, iteratesE, actorsE, unsettledE, recursE⟩
  have := stage.above
  simp only [List.length_append]
  rwa [Nat.add_assoc, Nat.add_sub_cancel' (by omega)]

/-- A process's own step, of a process waiting forever. -/
def Idles (config : Config Term) (key : Key) : Prop :=
  ∃ processId task, key = .own processId ∧ (processId, task) ∈ config.tasks ∧ task.WaitsForever

/-- A step of a configuration a key covers, when the key explores every
successor: along an edge of the key, its first step the step renamed, then the
edge's chain, renamed, pending toward a configuration covered at the key the
edge leads to, or a process waiting forever starting to wait, still covered at
the key. -/
theorem CoveredAt.through {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count)
    {roots : List (PID × Task Term)} {fixed : Fixed}
    (rootPids : ∀ entry ∈ fixed.counts, entry.1 = [])
    (rooted : ∀ ρ : Renaming, (∀ entry ∈ fixed.counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → RootSwaps fixed.groups ρ →
      ∀ origin root, roots.lookup origin = some root → ∃ root', roots.lookup (ρ.name origin) = some root' ∧
        TaskRenamed ρ origin (ResultRenamed.Same ρ) root root')
    {rootsR : List (PID × Task Term)} (rootsBelow : RootsBelow rootsR roots)
    (ghosts : GhostsFit elapsed rootsR fixed)
    (rootsChoose : ∀ origin rootR root, rootsR.lookup origin = some rootR → roots.lookup origin = some root →
      rootR.choosesNone = true → root.choosesNone = true)
    {key : Canonical.Key} {ρ : Renaming} {config : Config Term} {hist : Hist}
    (covered : CoveredAt elapsed rootsR fixed key ρ config hist) (ready : config.Ready elapsed)
    {configK : Config Term} {histK : Hist} (rebuilt : configOf elapsed roots key = some (configK, histK))
    {seen : Std.HashMap Canonical.Key Nat} {edges : List Edge}
    (mapped : configK.taggedSteps.mapM (fun step => (edgeOf fixed seen configK histK step).map (·.1)) = some edges)
    {keyS : Key} {event : Event} {next : Config Term} {forced : Bool}
    (mem : (keyS, event, next, forced) ∈ config.taggedSteps) (tag : Nat) :
    (∃ edge ∈ edges, ∃ endKey pends ρ' eventD steps,
      PendingTo elapsed rootsR fixed endKey ρ' next (histStep config hist keyS event fixed.fresh) pends ∧
      ListRel (fun (pend : Pend) (step : Key × Event) => pend.key = renameKey ρ step.1 ∧ pend.tag = tag ∧
        (∀ processId, step.2.iterates processId = true → pend.event.iterates (ρ.name processId) = true) ∧
        (∀ select, Renaming.Keeps select → pend.event.marks select = true → step.2.marks select = true)) pends steps ∧
      edge.actors = (eventD :: steps.map (·.2)).map Event.actor ∧ event.actor = eventD.actor.rename ρ ∧
      steps.length ≤ fixed.chainFuel ∧ seen.get? endKey = some edge.target ∧
      (∀ processId processId', List.lookup processId edge.rename = some processId' →
        ρ'.name processId' = ρ.name processId) ∧
      (∀ actor actor', List.lookup actor edge.renamed = some actor' → actor'.rename ρ' = actor.rename ρ) ∧
      (∀ processId' ∈ endKey.tasks.map (·.1), ∃ processId, List.lookup processId edge.rename = some processId') ∧
      (∀ processId ∈ edge.iterates, eventD.iterates processId = true ∨ ∃ step ∈ steps, step.2.iterates processId = true) ∧ (∀ step ∈ steps, step.2.actor = step.1.actor) ∧
      (∀ processId, eventD.iterates processId = true → event.iterates (ρ.name processId) = true ∨ Idles config keyS) ∧
      (event.unsettled = true → edge.unsettled = true) ∧
      (∀ step ∈ steps, step.2.unsettled = true → edge.unsettled = true) ∧
      (∀ select, Renaming.Keeps select → event.marks select = true → eventD.marks select = true) ∧
      (∀ obligation, ∀ processId ∈ edge.recursAt obligation, eventD.recurs processId obligation = true ∨ ∃ step ∈ steps, step.2.recurs processId obligation = true)) ∨
    Idles config keyS ∧ CoveredAt elapsed rootsR fixed key ρ next (histStep config hist keyS event fixed.fresh) := by
  obtain ⟨reachable, explained, fitsK, state, tasks, finished, rfl, tasksV, permV, renamedK⟩ := covered
  have distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1 := reachable.2.1
  obtain ⟨⟨keyV, eventV, nextV, forcedV⟩, memV, sameKey, sameEvent, permNext, -⟩ :=
    PermRel.mem (TaskPerm.taggedSteps_perm (state := state) (finished := finished) distinct permV) _ mem
  simp only at sameKey sameEvent permNext
  rw [sameKey, sameEvent] at memV
  have histSame := step_perm hist state distinct permV keyS event fixed.fresh
  have readyV := Config.Ready.perm ready permV
  have readyNextV := readyV.step (Config.step_of_stepOf (readyV.1.stepOf memV))
  obtain ⟨tasksX, stateD, tasksD, finishedD, rfl, timersD, tracks⟩ := Tracks.of_covered ignores rooted rootsBelow
    rootsChoose readyV.1 (Explained.perm explained permV) fitsK renamedK rebuilt
  obtain ⟨slack, slackEq, enough⟩ : ∃ slack, rebuiltSlack = slack + 1 ∧ chainSteps ≤ slack :=
    ⟨rebuiltSlack - 1, by decide, by decide⟩
  rw [slackEq] at tracks
  have edgeFor : ∀ {step}, step ∈ (Config.running stateD tasksD finishedD false).taggedSteps →
      ∃ edge ∈ edges, ∃ endKey, edgeOf fixed seen (.running stateD tasksD finishedD false) histK step =
        some (edge, endKey) := by
    intro step inside
    obtain ⟨edge, member, found⟩ := List.mapM_some_mem mapped inside
    revert found
    cases edgeOf fixed seen (.running stateD tasksD finishedD false) histK step with
    | none => simp
    | some pair => simp only [Option.map_some, Option.some.injEq]; intro same; exact ⟨edge, member, pair.2, by rw [← same]⟩
  rcases tracks.step ghosts timersD memV (fun keyD eventD nextD forcedD memD _ => by
      obtain ⟨edge, -, endKey, found⟩ := edgeFor memD
      obtain ⟨steps, last, lastHist, keyA, back, chained, -⟩ := edgeOf_chain found
      obtain ⟨stateC, tasksC, finishedC, running⟩ := chained.head
      exact ⟨stateC, tasksC, finishedC, running⟩) with
    ⟨keyD, eventD, nextD, forcedD, memD, keyEq, state', tasks', finished', tasksX', stateD', tasksD', finishedD', rfl,
      nextDEq, tracks'⟩ | ⟨processId, task, rfl, inside, forever, tasks', rfl, tracks'⟩
  · obtain ⟨edge, edgeIn, endKey, foundE⟩ := edgeFor memD
    obtain ⟨steps, last, lastHist, keyA, back, chained, bound, -, named, rfl, target, actors, iteratesE, rename,
      renamedE, unsettledE, recursE⟩ := edgeOf_chain foundE
    obtain ⟨pends, ρ', pending, related, names⟩ := chain_pendingTo ignores rootPids ghosts tag chained named
      (Nat.le_trans bound (Nat.le_trans fixed.chainFuel_le enough)) nextDEq tracks' readyNextV
    have backInjective : ∀ p q, back.name p = back.name q → p = q := fun _ _ same => Renaming.name_injective _ same
    refine .inl ⟨edge, edgeIn, _, pends, ρ', eventD, steps, ?_, related, actors, ?_, bound, target,
      fun processId processId' looked => ?_, fun actor actor' looked => ?_, fun processId' inside => ?_,
      fun processId inside => ?_, chained.actors, fun processId iterates => ?_, fun unsettled => ?_,
      fun step' inside unsettled => ?_, fun _ keeps marked => marks_of_tracks keeps tracks memD (keyEq ▸ memV) marked,
      fun obligation processId inside => ?_⟩
    · simp only [histStep]
      rw [histSame]
      exact PendingTo.perm pending readyNextV.1 (TaskPerm.configPerm_symm permNext)
    · rw [tagged_actor memV, keyEq, renameKey_actor, ← tagged_actor memD]
    · rw [rename] at looked
      obtain ⟨same, -⟩ := lookup_map_back looked
      rw [names, Renaming.comp_name, same]
    · rw [renamedE] at looked
      rw [names]
      exact lookup_renamed looked
    · rw [rename]
      refine ⟨back.name processId', lookup_back backInjective ?_⟩
      simp only [sortTasks] at inside
      exact (List.Perm.map _ (SortBy.perm_sort _)).mem_iff.mp inside
    · rw [iteratesE] at inside
      simp only [List.mem_filter, List.any_cons, List.any_map, Bool.or_eq_true, List.any_eq_true,
        Function.comp_apply] at inside
      exact inside.2
    · by_cases idles : Idles (.running state tasks finished false) keyS
      · exact .inr idles
      refine .inl (iterates_of_tracks tracks memD (keyEq ▸ memV) (fun task inside forever same => idles ?_) iterates)
      obtain ⟨rfl, -⟩ := tagged_iterates memD iterates
      exact ⟨_, task, keyEq, permV.mem_iff.mpr inside, forever⟩
    · rw [unsettledE, List.any_eq_true]
      exact ⟨_, List.mem_cons_self .., marks_of_tracks unsettledArgument_rename tracks memD (keyEq ▸ memV) unsettled⟩
    · rw [unsettledE, List.any_eq_true]
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, inside, rfl⟩), unsettled⟩
    · rw [recursE obligation] at inside
      simp only [List.mem_filter, List.any_cons, List.any_map, Bool.or_eq_true, List.any_eq_true,
        Function.comp_apply] at inside
      exact inside.2
  · -- A process waiting forever starts waiting: the key covers the configuration reached.
    have found : tasksV.lookup processId = some task := lookup_of_mem readyV.1.2.1 inside
    have stepped : hist.step state tasksV (.own processId) event fixed.fresh =
        hist.extend processId (.wait (.choose [])) := by
      simp only [Hist.step, found, ownInput_waitsForever forever]
    have pids : tasks'.map (·.1) = tasksV.map (·.1) := by
      rw [pids_of_rel (first := fun entry : PID × Task Term => entry.1)
        (second := fun entry : PID × Task Term => entry.1) tracks'.below,
        ← pids_of_rel (first := fun entry : PID × Task Term => entry.1)
        (second := fun entry : PID × Task Term => entry.1) tracks.below]
    rcases next with _ | ⟨stateN, tasksN, finishedN, exhaustedN⟩
    · cases permNext
    obtain ⟨rfl, permN, rfl, rfl⟩ := permNext
    refine .inr ⟨⟨processId, task, rfl, permV.mem_iff.mpr inside, forever⟩,
      (ready.step (Config.step_of_stepOf (ready.1.stepOf mem))).1, ?_, fitsK, _, _, _, rfl, tasks', permN, ?_⟩
    · simp only [histStep]; rw [histSame]; exact Explained.perm tracks'.explained permN.symm
    · simp only [histStep]; rw [histSame, stepped, renamedK]
      exact (erase_ofMemo_wait pids).symm

end Lynx.Concurrent.Kernel.Closure

/-! ## Processes not started again

A process a step of its own ends is not started again by the step after:
only a process's own step starts one, its next child, and a step of another
process leaves its count of children as it was. -/

namespace Lynx.Concurrent.Kernel.Closure

attribute [local instance high] Kernel.pidBEq
open Lynx

/-- A step that exhausts the run leaves no task. -/
theorem stepOf_exhausted_tasks {state : State} {tasks : List (PID × Task Term)}
    {finished : Option (Except Exception Term)} {key : Key} {event : Event} {state' : State}
    {tasks' : List (PID × Task Term)} {finished' : Option (Except Exception Term)}
    (found : (Config.running state tasks finished false).stepOf key = some (event, .running state' tasks' finished' true)) :
    tasks' = [] := by
  cases key with
  | own parent =>
    obtain ⟨task, transition, -, -, same⟩ := Config.stepOf_own found
    split at same <;> simp only [Config.running.injEq] at same
    · exact same.2.1
    · exact absurd same.2.2.2 (by simp)
  | handle parent =>
    obtain ⟨task, transition, -, -, same⟩ := Config.stepOf_handle found
    split at same <;> simp only [Config.running.injEq] at same
    · exact same.2.1
    · exact absurd same.2.2.2 (by simp)
  | choose parent index =>
    obtain ⟨task, domain, resume, value, -, -, -, -, same⟩ := Config.stepOf_choose found
    simp only [Config.running.injEq] at same
    exact absurd same.2.2.2 (by simp)
  | _ =>
    obtain ⟨state'', same⟩ := Config.stepOf_keeps rfl found
    simp only [Config.running.injEq] at same
    exact absurd same.2.2.2 (by simp)

/-- A process's own step, or its handling of a signal, keeps the count of
children of every other process with a task. -/
theorem children_kept {elapsed : PID → Nat → Nat} {state : State} {tasks : List (PID × Task Term)}
    {finished : Option (Except Exception Term)} {key : Key} {event : Event} {next : Config Term}
    (reachable : (Config.running state tasks finished false).Reachable elapsed)
    (found : (Config.running state tasks finished false).stepOf key = some (event, next))
    {processId : PID} (kind : key = .own processId ∨ key = .handle processId)
    {other : PID} {task : Task Term} (lookup : Kernel.lookup other tasks = some task) (differ : other ≠ processId)
    {state' : State} {tasks' : List (PID × Task Term)} {finished' : Option (Except Exception Term)}
    (same : next = .running state' tasks' finished' false) :
    (state'.process other).children = (state.process other).children := by
  have fresh := reachable.2
  have within : state.Within elapsed := reachable.1.1
  obtain ⟨process, atOther, live⟩ := State.alive_iff.mp (fresh.2.1 _ (mem_of_klookup lookup))
  rcases kind with rfl | rfl
  · obtain ⟨task', transition, lookup', head, rfl⟩ := Config.stepOf_own found
    have mem := List.mem_of_head? head
    split at same
    · simp only [Config.running.injEq] at same; exact absurd same.2.2.2 (by simp)
    simp only [Config.running.injEq] at same
    obtain ⟨rfl, -, -⟩ := same
    have keeps := ((Realizes.own mem).keepsLive (Task.ownEffect_steady mem).1).trans
      (State.keepsLive_normalize (within.own mem).1)
    obtain ⟨process', found', -, children⟩ := keeps other (fun inside => inside.elim
      (fun inside' => inside'.elim differ fun child => fresh.child lookup' lookup child.symm) id) process atOther live
    rw [State.process_of_record found', ProcessState.children_of_census children, State.process_of_record atOther]
  · obtain ⟨task', transition, lookup', head, rfl⟩ := Config.stepOf_handle found
    have mem := List.mem_of_head? head
    split at same
    · simp only [Config.running.injEq] at same; exact absurd same.2.2.2 (by simp)
    simp only [Config.running.injEq] at same
    obtain ⟨rfl, -, -⟩ := same
    have keeps := ((Realizes.handleStep mem).keepsLive (Task.handleEffect_steady mem).1).trans
      (State.keepsLive_normalize (within.handleStep mem).1)
    obtain ⟨process', found', -, children⟩ := keeps other (fun inside => inside.elim differ id) process atOther live
    rw [State.process_of_record found', ProcessState.children_of_census children, State.process_of_record atOther]

/-- A step that starts a process starts its own next child. -/
theorem added_child {state : State} {tasks : List (PID × Task Term)}
    {finished : Option (Except Exception Term)} {key : Key} {event : Event} {next : Config Term}
    (found : (Config.running state tasks finished false).stepOf key = some (event, next))
    {processId : PID} (missing : Kernel.lookup processId tasks = none)
    {state' : State} {tasks' : List (PID × Task Term)} {finished' : Option (Except Exception Term)}
    (same : next = .running state' tasks' finished' false) {task' : Task Term}
    (lookup' : Kernel.lookup processId tasks' = some task') :
    ∃ parent task, key = .own parent ∧ Kernel.lookup parent tasks = some task ∧
      processId = Kernel.append parent [(state.process parent).children + 1] := by
  have unchanged : ∀ {other : PID} {entries : List (PID × Task Term)}, other ≠ processId →
      (∀ entry ∈ entries, entry.1 ≠ processId) →
      Kernel.lookup processId (rewriteTask other (fun _ => entries) tasks) = none := by
    intro other entries differ outside
    rw [lookup_rewriteTask (Ne.symm differ) (fun _ entry mem => outside entry mem)]
    exact missing
  cases key with
  | own parent =>
    obtain ⟨task, transition, lookupP, head, rfl⟩ := Config.stepOf_own found
    split at same
    · simp only [Config.running.injEq] at same; exact absurd same.2.2.2 (by simp)
    simp only [Config.running.injEq] at same
    obtain ⟨-, rfl, -⟩ := same
    have differ : parent ≠ processId := fun equal => by rw [equal, missing] at lookupP; cases lookupP
    by_cases child : processId = Kernel.append parent [(state.process parent).children + 1]
    · exact ⟨parent, task, rfl, lookupP, child⟩
    · rw [unchanged differ fun entry mem equal => by
        rcases Task.own_pids (List.mem_of_head? head) entry mem with own | spawned
        · exact differ (own.symm.trans equal)
        · exact child (equal.symm.trans spawned.1)] at lookup'
      cases lookup'
  | handle parent =>
    obtain ⟨task, transition, lookupP, head, rfl⟩ := Config.stepOf_handle found
    split at same
    · simp only [Config.running.injEq] at same; exact absurd same.2.2.2 (by simp)
    simp only [Config.running.injEq] at same
    obtain ⟨-, rfl, -⟩ := same
    have differ : parent ≠ processId := fun equal => by rw [equal, missing] at lookupP; cases lookupP
    rw [unchanged differ fun entry mem equal =>
      differ (((Task.handle_pids (List.mem_of_head? head)).1 entry mem).symm.trans equal)] at lookup'
    cases lookup'
  | choose parent index =>
    obtain ⟨task, domain, resume, value, lookupP, -, -, -, rfl⟩ := Config.stepOf_choose found
    simp only [Config.running.injEq] at same
    obtain ⟨-, rfl, -⟩ := same
    have differ : parent ≠ processId := fun equal => by rw [equal, missing] at lookupP; cases lookupP
    rw [unchanged differ fun entry mem equal => by
      simp only [List.mem_singleton] at mem; subst mem; exact differ equal] at lookup'
    cases lookup'
  | _ =>
    obtain ⟨state'', rfl⟩ := Config.stepOf_keeps rfl found
    simp only [Config.running.injEq] at same
    obtain ⟨-, rfl, -⟩ := same
    rw [missing] at lookup'
    cases lookup'

theorem append_ne_append_self (processId other : PID) (index index' : Nat)
    (one : processId = Kernel.append other [index]) (two : other = Kernel.append processId [index']) : False := by
  have := congrArg List.length one
  have := congrArg List.length two
  simp only [Kernel.append_eq, List.length_append, List.length_singleton] at *
  omega

/-- A process ended by a step, which is its own or its handling of a signal,
is not started again by the next step. -/
theorem not_respawned {elapsed : PID → Nat → Nat} {config middle next : Config Term}
    (reachable : config.Reachable elapsed) {processId : PID} (runs : config.Runs processId)
    {key : Key} {event : Event} (step : config.stepOf key = some (event, middle)) (gone : ¬ middle.Runs processId)
    {key' : Key} {event' : Event} (step' : middle.stepOf key' = some (event', next)) : ¬ next.Runs processId := by
  rintro ⟨task', inside'⟩
  obtain ⟨state, tasks, finished, rfl⟩ := Config.running_of_stepOf step
  obtain ⟨stateM, tasksM, finishedM, rfl⟩ := Config.running_of_stepOf step'
  -- Only a step of the process, or its handling of a signal, ends it.
  have kind : key = .own processId ∨ key = .handle processId := by
    refine Classical.byContradiction fun neither => ?_
    simp only [not_or] at neither
    obtain ⟨task, inside⟩ := runs
    obtain ⟨task'', lookup''⟩ := present_kept reachable step (klookup_of_mem reachable.2.1 inside)
      neither.1 neither.2 rfl
    exact gone ⟨task'', mem_of_klookup lookup''⟩
  have reachableM := reachable.step (Config.step_of_stepOf step)
  obtain ⟨stateN, tasksN, finishedN, exhaustedN, rfl⟩ :=
    Config.successors_running _ (Config.step_of_stepOf step')
  cases exhaustedN with
  | true =>
    rw [stepOf_exhausted_tasks step'] at inside'
    simp [Config.tasks] at inside'
  | false =>
  have reachableN := reachableM.step (Config.step_of_stepOf step')
  have missing : Kernel.lookup processId tasksM = none := by
    cases found : Kernel.lookup processId tasksM with
    | none => rfl
    | some task => exact absurd ⟨task, mem_of_klookup found⟩ gone
  obtain ⟨parent, taskP, -, lookupPM, child⟩ := added_child step' missing rfl
    (klookup_of_mem reachableN.2.1 inside')
  have differ : parent ≠ processId := fun equal => by rw [equal, missing] at lookupPM; cases lookupPM
  obtain ⟨task, inside⟩ := runs
  have lookup := klookup_of_mem reachable.2.1 inside
  -- The parent had a task already: the step of the process starts only its own child.
  obtain ⟨taskP', lookupP⟩ : ∃ taskP', Kernel.lookup parent tasks = some taskP' := by
    cases found : Kernel.lookup parent tasks with
    | some taskP' => exact ⟨taskP', rfl⟩
    | none =>
      obtain ⟨grand, -, same, -, child'⟩ := added_child step found rfl lookupPM
      have : grand = processId := by rcases kind with h | h <;> rw [h] at same <;> cases same <;> rfl
      subst this
      exact (append_ne_append_self _ _ _ _ child child').elim
  have children := children_kept reachable step kind lookupP differ rfl
  rw [children] at child
  exact reachable.2.child lookupP lookup child.symm

/-! ## Where forced steps pending end a process

Where forced steps pending end a process that runs where they start, or
start its next turn, and how a step pushed through them moves that place:
never later, and earlier unless the first of them is kept, or the step starts
the process's next turn. So a process that runs all along a trail without
starting a turn is ended by none of them, and starts no turn in them, once the
first of each is taken. -/

/-- An event starting no turn picks no argument. -/
theorem marks_none (event : Event) : event.marks (fun _ => false) = false := by
  unfold Event.marks; split <;> rfl

/-- Forced steps pending from a configuration, the `index`-th of which ends a
process running until then, or starts its next turn with an argument `select`
does not pick: any, for the progress of clients (`fun _ => false`), or one
starting a turn with a state its law's `infinitely_often` predicate does not
reject (`lapsedArgument`). -/
def Stops (select : Term → Bool) (first : Config Term) (pends : List Pend) (processId : PID) (index : Nat) : Prop :=
  ∃ (before : List Pend) (pend : Pend) (after : List Pend) (middle next : Config Term),
    pends = before ++ pend :: after ∧ before.length = index ∧
    PendingChain first before middle ∧ middle.Runs processId ∧
    (pend.key, pend.event, next, true) ∈ middle.taggedSteps ∧
    (¬ next.Runs processId ∨ (pend.event.iterates processId = true ∧ pend.event.marks select = false))

theorem Stops.append {select : Term → Bool} {first : Config Term} {pends : List Pend} {processId : PID} {index : Nat}
    (stops : Stops select first pends processId index) (more : List Pend) :
    Stops select first (pends ++ more) processId index := by
  obtain ⟨before, pend, after, middle, next, rfl, length, chain, runs, mem, notRuns⟩ := stops
  exact ⟨before, pend, after ++ more, middle, next, by simp, length, chain, runs, mem, notRuns⟩

/-- How a step pushed through forced steps pending moves where they end a
process it leaves running, or start its next turn, unless it starts it: never
later, and earlier unless the first of them is kept. -/
def StopMoves (first : Config Term) (pends : List Pend) (key : Key) (event : Event) (next : Config Term)
    (pends' : List Pend) : Prop :=
  ∀ select processId index, Stops select first pends processId index → next.Runs processId →
    (event.iterates processId = true ∧ event.marks select = false) ∨
    ∃ index', Stops select next pends' processId index' ∧ index' ≤ index ∧
      (index' < index ∨ ∃ pend rest pend' rest', pends = pend :: rest ∧ pends' = pend' :: rest' ∧
        pend.key ≠ key ∧ pend'.key = pend.key)

/-- Forced steps pending from a configuration, the first one taken. -/
theorem Stops.tail {select : Term → Bool} {elapsed : PID → Nat → Nat} {config next : Config Term} {pend : Pend}
    {rest : List Pend}
    (reachable : config.Reachable elapsed) (memF : (pend.key, pend.event, next, true) ∈ config.taggedSteps)
    {processId : PID} {index : Nat} (stops : Stops select config (pend :: rest) processId index) :
    (index = 0 ∧ config.Runs processId ∧
      (¬ next.Runs processId ∨ (pend.event.iterates processId = true ∧ pend.event.marks select = false))) ∨
    ∃ index', index = index' + 1 ∧ Stops select next rest processId index' := by
  obtain ⟨before, pend', after, middle, next', same, length, chain, runs, mem, notRuns⟩ := stops
  cases before with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    cases chain
    have := (reachable.stepOf memF).symm.trans (reachable.stepOf mem)
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨-, rfl⟩ := this
    exact .inl ⟨length.symm, runs, notRuns⟩
  | cons first before =>
    simp only [List.cons_append, List.cons.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    cases chain with
    | forced _ mem' _ chain' =>
      have := (reachable.stepOf memF).symm.trans (reachable.stepOf mem')
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      obtain ⟨-, rfl⟩ := this
      exact .inr ⟨before.length, by simp at length; omega, before, pend', after, middle, next', rfl, rfl, chain',
        runs, mem, notRuns⟩

/-- A process's own step after another forced step starts its next turn only
if it does before: the other step keeps its task. -/
theorem iterates_back {elapsed : PID → Nat → Nat} {config next1 next next' : Config Term} {pend : Pend}
    (reachable : config.Reachable elapsed) (memF : (pend.key, pend.event, next1, true) ∈ config.taggedSteps)
    {key : Key} {event event' : Event} (step : config.stepOf key = some (event, next)) (differ : key ≠ pend.key)
    (step' : next1.stepOf key = some (event', next')) {processId : PID} (iterates : event'.iterates processId = true) :
    event.iterates processId = true := by
  obtain ⟨state, tasks, finished, rfl⟩ := Config.Reachable.running memF
  have reachable1 := reachable.step (Config.step_of_stepOf (reachable.stepOf memF))
  obtain ⟨state1, tasks1, finished1, rfl⟩ := Config.running_of_stepOf step'
  obtain ⟨forced', mem'⟩ := Config.tagged_of_stepOf step'
  obtain ⟨rfl, task1, inside1, iterating⟩ := tagged_iterates mem' iterates
  obtain ⟨forced, mem⟩ := Config.tagged_of_stepOf step
  obtain ⟨task, inside, owns⟩ := (tagged_task mem).1 processId rfl
  have notWaiting : task.wait = none := by
    obtain ⟨computation, finish, wait, loop⟩ := task
    cases wait with
    | none => rfl
    | some => simp [Task.own] at owns
  rcases task_kept reachable.2 (reachable.stepOf memF) (klookup_of_mem reachable.2.1 inside) notWaiting
      (fun same => differ same.symm) _ _ _ _ rfl with gone | kept
  · rw [klookup_of_mem reachable1.2.1 inside1] at gone; cases gone
  · rw [klookup_of_mem reachable1.2.1 inside1] at kept
    cases kept
    exact (tagged_own reachable.2.1 mem inside).1 iterating

/-- A process's own step that starts its next turn with an argument `select`
picks still does after another forced step: the other step keeps its task. -/
theorem marks_forth {select : Term → Bool} {elapsed : PID → Nat → Nat} {config next1 next next' : Config Term}
    {pend : Pend}
    (reachable : config.Reachable elapsed) (memF : (pend.key, pend.event, next1, true) ∈ config.taggedSteps)
    {key : Key} {event event' : Event} (step : config.stepOf key = some (event, next)) (differ : key ≠ pend.key)
    (step' : next1.stepOf key = some (event', next')) (marked : event.marks select = true) :
    event'.marks select = true := by
  obtain ⟨state, tasks, finished, rfl⟩ := Config.Reachable.running memF
  have reachable1 := reachable.step (Config.step_of_stepOf (reachable.stepOf memF))
  obtain ⟨state1, tasks1, finished1, rfl⟩ := Config.running_of_stepOf step'
  obtain ⟨forced, mem⟩ := Config.tagged_of_stepOf step
  obtain ⟨forced', mem'⟩ := Config.tagged_of_stepOf step'
  obtain ⟨processId, task, rfl, inside, unsettling⟩ := tagged_marks mem marked
  obtain ⟨task1, inside1, same1⟩ := tagged_own_task (select := select) mem'
  have notWaiting : task.wait = none := by
    obtain ⟨computation, finish, wait, loop⟩ := task
    cases wait with
    | none => rfl
    | some => simp [Task.starting] at unsettling
  rcases task_kept reachable.2 (reachable.stepOf memF) (klookup_of_mem reachable.2.1 inside) notWaiting
      (fun same => differ same.symm) _ _ _ _ rfl with gone | kept
  · rw [klookup_of_mem reachable1.2.1 inside1] at gone; cases gone
  · rw [klookup_of_mem reachable1.2.1 inside1] at kept
    cases kept
    rw [same1]
    exact unsettling

/-- `PendingChain.push`, with where the steps pending end a process. -/
theorem PendingChain.pushStop {elapsed : PID → Nat → Nat} {first last : Config Term} {pends : List Pend}
    (pending : PendingChain first pends last) :
    first.Ready elapsed → ∀ {key : Key} {event : Event} {next : Config Term},
      first.stepOf key = some (event, next) →
      (∃ pends', Pushed key true pends pends' ∧ PendingChain next pends' last ∧
        StopMoves first pends key event next pends' ∧
        (event.unsettled = true → ∃ pend ∈ pends, pend.key = key ∧ pend.event.unsettled = true)) ∨
      (∃ pends' event' last', Pushed key false pends pends' ∧ PendingChain next pends' last' ∧
        last.stepOf key = some (event', last') ∧ StopMoves first pends key event next pends' ∧
        (event.unsettled = true → event'.unsettled = true)) := by
  induction pending with
  | nil =>
    intro _ key event next step
    refine .inr ⟨[], event, next, .nil, .nil _, step, fun _ _ _ stops => ?_, id⟩
    obtain ⟨before, pend, after, -, -, same, -⟩ := stops
    simp at same
  | @forced config next1 last pend rest processId kind memF busy chain ih =>
    intro ready key event next step
    have stepF := ready.1.stepOf memF
    have ready1 := ready.step (Config.step_of_stepOf stepF)
    by_cases same : key = pend.key
    · subst same
      rw [stepF] at step
      simp only [Option.some.injEq, Prod.mk.injEq] at step
      obtain ⟨rfl, rfl⟩ := step
      refine .inl ⟨rest, .pop rfl, chain, fun select x index stops runs => ?_,
        fun unsettled => ⟨pend, List.mem_cons_self .., rfl, unsettled⟩⟩
      rcases Stops.tail ready.1 memF stops with ⟨-, -, notRuns | iterates⟩ | ⟨index', rfl, stops'⟩
      · exact absurd runs notRuns
      · exact .inl iterates
      · exact .inr ⟨index', stops', by omega, .inl (by omega)⟩
    rcases Config.forced_process_square ready.1 ready.2.1 kind memF step same with
      ⟨absorbed, stepped1⟩ | ⟨event'', middle, other, memLast, stepped1⟩
    · -- Absorbed: the pending step ends no process the step leaves running.
      have moves : ∀ {pends'}, StopMoves next1 rest key absorbed next pends' →
          StopMoves config (pend :: rest) key event next pends' := fun moves select x index stops runs => by
        rcases Stops.tail ready.1 memF stops with ⟨-, runsC, notRuns | iterates⟩ | ⟨index', rfl, stops'⟩
        · exact absurd runs (not_respawned ready.1 runsC stepF notRuns stepped1)
        · obtain ⟨state, tasks, finished, rfl⟩ := Config.Reachable.running memF
          have keyed := (tagged_iterates memF iterates.1).1
          have memF' := memF
          rw [keyed] at memF'
          exact absurd runs fun ⟨task, inside⟩ => absorbed_iterate_gone ready.1 memF' iterates.1 step
            (keyed ▸ same) stepped1 task inside
        · rcases moves select x index' stops' runs with iterates | ⟨index'', stops'', le, -⟩
          · refine .inl ⟨iterates_back ready.1 memF step same stepped1 iterates.1, ?_⟩
            cases marked : event.marks select
            · rfl
            · rw [marks_forth ready.1 memF step same stepped1 marked] at iterates; exact iterates.2
          · exact .inr ⟨index'', stops'', by omega, .inl (by omega)⟩
      rcases ih ready1 stepped1 with ⟨pends', pushed, chain', moves', unsettledP⟩ |
          ⟨pends', event', last', pushed, chain', atLast, moves', unsettledT⟩
      · refine .inl ⟨pends', .drop (Ne.symm same) pushed, chain', moves moves', fun unsettled => ?_⟩
        obtain ⟨found, mem, keyed, unsettled'⟩ := unsettledP (marks_forth ready.1 memF step same stepped1 unsettled)
        exact ⟨found, List.mem_cons_of_mem _ mem, keyed, unsettled'⟩
      · exact .inr ⟨pends', event', last', .drop (Ne.symm same) pushed, chain', atLast, moves moves',
          fun unsettled => unsettledT (marks_forth ready.1 memF step same stepped1 unsettled)⟩
    · -- The step and the pending one commute: the pending one stays forced after the step.
      have keeps : (∀ processId', pend.event.iterates processId' = true → event''.iterates processId' = true) ∧
          (pend.key = .own processId → ∀ state tasks finished, next = .running state tasks finished false →
            ∀ task, (processId, task) ∈ tasks → ¬ task.WaitsForever) := by
        by_cases own : pend.key = .own processId
        · have memF' := memF
          have memLast' := memLast
          rw [own] at memF' memLast'
          obtain ⟨task, inside, inside'⟩ := own_task_kept ready.1 memF' step (own ▸ same) memLast'
          obtain ⟨state, tasks, finished, rfl⟩ := Config.Reachable.running memF'
          have reachableN := ready.1.step (Config.step_of_stepOf step)
          obtain ⟨stateN, tasksN, finishedN, rfl⟩ := Config.Reachable.running memLast'
          refine ⟨fun processId' iterates => ?_, fun _ state' tasks' finished' sameN task' inside'' => ?_⟩
          · obtain ⟨keyed, task₀, inside₀, iterating⟩ := tagged_iterates memF' iterates
            cases keyed
            have := lookup_of_mem ready.1.2.1 inside₀
            rw [lookup_of_mem ready.1.2.1 inside] at this
            cases this
            exact (tagged_own reachableN.2.1 memLast' inside').1 iterating
          · simp only [Config.running.injEq, and_true] at sameN
            obtain ⟨rfl, rfl, rfl⟩ := sameN
            have := lookup_of_mem reachableN.2.1 inside''
            rw [lookup_of_mem reachableN.2.1 inside'] at this
            cases this
            exact busy own _ _ _ rfl task inside
        · refine ⟨fun processId' iterates => ?_, fun own' => absurd own' own⟩
          obtain ⟨state, tasks, finished, rfl⟩ := Config.Reachable.running memF
          exact absurd (tagged_iterates memF iterates).1 (by
            rcases kind with k | k <;> rw [k] at own ⊢
            · exact absurd rfl own
            · simp)
      have keepsM : ∀ select, event''.marks select = true → pend.event.marks select = true := by
        intro select unsettled
        obtain ⟨stateN, tasksN, finishedN, rfl⟩ := Config.Reachable.running memLast
        obtain ⟨processId', task', own', inside', unsettling⟩ := tagged_marks memLast unsettled
        have memF' := memF
        have memLast' := memLast
        rw [own'] at memF' memLast'
        obtain ⟨task, inside, insideN⟩ := own_task_kept ready.1 memF' step (own' ▸ same) memLast'
        have reachableN := ready.1.step (Config.step_of_stepOf step)
        obtain ⟨state, tasks, finished, rfl⟩ := Config.Reachable.running memF'
        have equal := (lookup_of_mem reachableN.2.1 insideN).symm.trans (lookup_of_mem reachableN.2.1 inside')
        simp only [Option.some.injEq] at equal
        rw [tagged_own_marks ready.1.2.1 memF' inside, equal]
        exact unsettling
      have moves : ∀ {pends'}, StopMoves next1 rest key other middle pends' →
          StopMoves config (pend :: rest) key event next (⟨pend.key, event'', pend.tag⟩ :: pends') := by
        intro pends' moves select x index stops runs
        have kept : ∃ pend₀ rest₀ pend' rest', pend :: rest = pend₀ :: rest₀ ∧
            (⟨pend.key, event'', pend.tag⟩ :: pends' : List Pend) = pend' :: rest' ∧ pend₀.key ≠ key ∧
              pend'.key = pend₀.key := ⟨pend, rest, _, pends', rfl, rfl, Ne.symm same, rfl⟩
        -- Where the kept step ends the process, if it does.
        have first : middle.Runs x ∨ Stops select next (⟨pend.key, event'', pend.tag⟩ :: pends') x 0 := by
          by_cases runsM : middle.Runs x
          · exact .inl runsM
          · exact .inr ⟨[], ⟨pend.key, event'', pend.tag⟩, pends', next, middle, rfl, rfl, .nil _, runs, memLast,
              .inl runsM⟩
        rcases Stops.tail ready.1 memF stops with ⟨rfl, runsC, notRuns | iterates⟩ | ⟨index', rfl, stops'⟩
        · rcases first with runsM | stops0
          · exact absurd runsM (not_respawned ready.1 runsC stepF notRuns stepped1)
          · exact .inr ⟨0, stops0, Nat.le_refl _, .inr kept⟩
        · refine .inr ⟨0, ⟨[], ⟨pend.key, event'', pend.tag⟩, pends', next, middle, rfl, rfl, .nil _, runs, memLast,
            .inr ⟨keeps.1 x iterates.1, ?_⟩⟩, Nat.le_refl _, .inr kept⟩
          cases marked : event''.marks select
          · rfl
          · rw [keepsM select marked] at iterates; exact iterates.2
        · rcases first with runsM | stops0
          · rcases moves select x index' stops' runsM with iterates | ⟨index'', stops'', le, -⟩
            · refine .inl ⟨iterates_back ready.1 memF step same stepped1 iterates.1, ?_⟩
              cases marked : event.marks select
              · rfl
              · rw [marks_forth ready.1 memF step same stepped1 marked] at iterates; exact iterates.2
            obtain ⟨before, pend', after, middle', next', same', length, chain', runs', mem', notRuns'⟩ := stops''
            refine .inr ⟨index'' + 1, ⟨⟨pend.key, event'', pend.tag⟩ :: before, pend', after, middle', next', by rw [same']; rfl,
              by simp [length], .forced kind memLast keeps.2 chain', runs', mem', notRuns'⟩, by omega, .inr kept⟩
          · exact .inr ⟨0, stops0, by omega, .inl (by omega)⟩
      rcases ih ready1 stepped1 with ⟨pends', pushed, chain', moves', unsettledP⟩ |
          ⟨pends', event', last', pushed, chain', atLast, moves', unsettledT⟩
      · refine .inl ⟨⟨pend.key, event'', pend.tag⟩ :: pends', .keep (Ne.symm same) rfl rfl keeps.1 (keepsM unsettledArgument) pushed,
          .forced kind memLast keeps.2 chain', moves moves', fun unsettled => ?_⟩
        obtain ⟨found, mem, keyed, unsettled'⟩ := unsettledP (marks_forth ready.1 memF step same stepped1 unsettled)
        exact ⟨found, List.mem_cons_of_mem _ mem, keyed, unsettled'⟩
      · exact .inr ⟨⟨pend.key, event'', pend.tag⟩ :: pends', event', last',
          .keep (Ne.symm same) rfl rfl keeps.1 (keepsM unsettledArgument) pushed, .forced kind memLast keeps.2 chain', atLast, moves moves',
          fun unsettled => unsettledT (marks_forth ready.1 memF step same stepped1 unsettled)⟩

theorem runs_shift (slack : Nat) (config : Config Term) (processId : PID) :
    (config.shift slack).Runs processId ↔ config.Runs processId := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩
  · exact Iff.rfl
  · simp only [Config.Runs, Config.shift, Config.tasks, shiftTasks, List.mem_map, Prod.exists, Prod.mk.injEq]
    exact ⟨fun ⟨_, _, _, inside, rfl, rfl⟩ => ⟨_, inside⟩, fun ⟨task, inside⟩ => ⟨_, _, _, inside, rfl, rfl⟩⟩

/-- Where forced steps pending end a process, with every loop shifted. -/
theorem Stops.shift {select : Term → Bool} {elapsed : PID → Nat → Nat} (slack : Nat) {first : Config Term}
    {pends : List Pend}
    (reachable : first.Reachable elapsed) (above : first.Above pends.length) {processId : PID} {index : Nat}
    (stops : Stops select first pends processId index) : Stops select (first.shift slack) pends processId index := by
  obtain ⟨before, pend, after, middle, next, rfl, length, chain, runs, mem, notRuns⟩ := stops
  have aboveMiddle : middle.Above (after.length + 1) :=
    chain.above reachable (by simpa [Nat.add_assoc, Nat.add_comm 1] using above)
  have mem' : (pend.key, pend.event, next.shift slack, true) ∈ (middle.shift slack).taggedSteps := by
    rw [taggedSteps_shift slack aboveMiddle.shiftable]
    exact List.mem_map_of_mem (f := shiftStep slack) mem
  exact ⟨before, pend, after, middle.shift slack, next.shift slack, rfl, length,
    chain.shift slack reachable (above.mono (by simp)), (runs_shift slack middle processId).mpr runs, mem',
    notRuns.imp (fun notRuns runs' => notRuns ((runs_shift slack next processId).mp runs')) id⟩

/-- Forced steps pending from a configuration running a process to one that
does not end it somewhere. -/
theorem Stops.of_gone {select : Term → Bool} {elapsed : PID → Nat → Nat} {first last : Config Term}
    {pends : List Pend}
    (pending : PendingChain first pends last) (reachable : first.Reachable elapsed) {processId : PID}
    (runs : first.Runs processId) (notRuns : ¬ last.Runs processId)
    (running : ∃ state tasks finished, last = .running state tasks finished false) :
    ∃ index, Stops select first pends processId index := by
  obtain ⟨before, pend, after, middle, next, same, chain, runsMiddle, mem, notRuns', -, -⟩ :=
    pending.gone reachable runs notRuns running
  exact ⟨before.length, before, pend, after, middle, next, same, rfl, chain, runsMiddle, mem, .inl notRuns'⟩

theorem PendingChain.split {first last : Config Term} {before rest : List Pend} :
    PendingChain first (before ++ rest) last → ∃ middle, PendingChain first before middle ∧ PendingChain middle rest last := by
  induction before generalizing first with
  | nil => exact fun chain => ⟨first, .nil _, chain⟩
  | cons pend before ih =>
    intro chain
    cases chain with
    | forced kind mem busy chain' =>
      obtain ⟨middle, one, two⟩ := ih chain'
      exact ⟨middle, .forced kind mem busy one, two⟩

/-- Forced steps pending from a configuration running a process, one of which
starts its next turn with an argument `select` does not pick: they end it, or
start its turn so, somewhere. -/
theorem Stops.of_iterates {select : Term → Bool} {elapsed : PID → Nat → Nat} {first last : Config Term}
    {before after : List Pend}
    {pend : Pend} (pending : PendingChain first (before ++ pend :: after) last) (reachable : first.Reachable elapsed)
    {processId : PID} (runs : first.Runs processId) (iterates : pend.event.iterates processId = true)
    (unmarked : pend.event.marks select = false) :
    ∃ index, Stops select first (before ++ pend :: after) processId index := by
  obtain ⟨middle, chain, rest⟩ := pending.split
  cases rest with
  | forced kind mem busy chain' =>
    by_cases runsM : middle.Runs processId
    · exact ⟨before.length, before, pend, after, middle, _, rfl, rfl, chain, runsM, mem, .inr ⟨iterates, unmarked⟩⟩
    · obtain ⟨index, stops⟩ := Stops.of_gone chain reachable runs runsM (by
        obtain ⟨state, tasks, finished, same⟩ := Config.Reachable.running mem
        exact ⟨state, tasks, finished, same⟩)
      exact ⟨index, stops.append _⟩

end Lynx.Concurrent.Kernel.Closure

/-! ## A trail's step against a stage

A trail's step against a stage: the shadow takes it alike, and it takes
the first forced step pending with its key, or goes through them to a step
with its key of the configuration the key covers. -/

namespace Lynx.Concurrent.Kernel.Closure

open Lynx

theorem Pushed.length {key : Key} {popped : Bool} {pends pends' : List Pend} (pushed : Pushed key popped pends pends') :
    pends'.length + (if popped then 1 else 0) ≤ pends.length := by
  induction pushed with
  | nil => simp
  | pop => simp
  | keep _ _ _ _ _ _ ih => simp only [List.length_cons]; omega
  | drop _ _ ih => simp only [List.length_cons]; omega

theorem Steps.run {elapsed : PID → Nat → Nat} {fresh : PID → List Input → PID → Bool}
    {first last : Config Term × Hist} (steps : Steps fresh first last) (ready : first.1.Ready elapsed) :
    ∃ events, Run first.1 events last.1 := by
  induction steps with
  | refl => exact ⟨[], .refl⟩
  | @step config hist key event next forced last mem _ ih =>
    obtain ⟨state, tasks, finished, rfl⟩ := Config.Reachable.running mem
    have step := Config.step_of_stepOf (ready.1.stepOf mem)
    obtain ⟨events, run⟩ := ih (ready.step step)
    exact ⟨event :: events, .step step run⟩

/-- A trail's step against a stage, with a turn and a step of slack to spare:
the shadow takes it alike, and it takes the first forced step pending with its
key, leaving a stage at the trail's next step, or goes through the steps
pending, which stay pending from the shadow's next configuration toward the
step with its key of the configuration the key covers. -/
theorem Stage.advance {elapsed : PID → Nat → Nat} {rootsR : Nat → List (PID × Task Term)} {fixed : Fixed}
    (ghosts : ∀ turns, GhostsFit elapsed (rootsR turns) fixed) {computation : Result Term} {base : Nat → Config Term × Hist}
    (baseRun : ∀ turns, ∃ events, Run (.start {} computation elapsed (some turns)) events (base turns).1)
    (readyBase : ∀ turns, (base turns).1.Ready elapsed)
    (explainedBase : ∀ turns, Explained elapsed (rootsR turns) (base turns).1.tasks (base turns).2)
    {trail : Trail} {n turns margin slack : Nat} {shadow covered : Config Term × Hist} {pends : List Pend}
    {key : Canonical.Key} {ρ : Renaming}
    (stage : Stage trail elapsed rootsR fixed base n turns (margin + 1) (slack + 1) shadow covered pends key ρ) :
    ∃ next forced, (trail.key n, trail.event n, next, forced) ∈ shadow.1.taggedSteps ∧
      let shadow' := (next, histStep shadow.1 shadow.2 (trail.key n) (trail.event n) fixed.fresh)
      ((∃ pends', Pushed (trail.key n) true pends pends' ∧
        StopMoves shadow.1 pends (trail.key n) (trail.event n) next pends' ∧
        Stage trail elapsed rootsR fixed base (n + 1) turns margin slack shadow' covered pends' key ρ ∧
        ((trail.event n).unsettled = true → ∃ pend ∈ pends, pend.key = trail.key n ∧ pend.event.unsettled = true)) ∨
      (∃ pends' event' last, Pushed (trail.key n) false pends pends' ∧
        StopMoves shadow.1 pends (trail.key n) (trail.event n) next pends' ∧
        covered.1.stepOf (trail.key n) = some (event', last) ∧
        ShiftSteps fixed.fresh (base turns) shadow' ∧ shadow'.1.Above (pends'.length + margin) ∧
        ConfigBelow (.above slack) (trail.config (n + 1)) shadow'.1 ∧
        HistErased shadow'.2 (trail.hist fixed.fresh (n + 1)) ∧ PendingChain shadow'.1 pends' last ∧
        ((trail.event n).unsettled = true → event'.unsettled = true))) := by
  have readyShadow := stage.shadowPath.steps.ready (readyBase turns)
  obtain ⟨eventsB, runB⟩ := baseRun turns
  obtain ⟨eventsS, runS⟩ := stage.shadowPath.steps.run (readyBase turns)
  have shadowed : Shadow trail fixed computation elapsed (rootsR turns) turns (slack + 1) n shadow.1 shadow.2 :=
    ⟨⟨_, runB.join runS⟩, Steps.explained (ghosts turns) stage.shadowPath.steps (readyBase turns) (explainedBase turns),
      stage.below, stage.erased⟩
  obtain ⟨forced, next, mem, shadowed'⟩ := shadowed.step (ghosts turns)
  refine ⟨next, forced, mem, ?_⟩
  have shadowPath' : ShiftSteps fixed.fresh (base turns)
      (next, histStep shadow.1 shadow.2 (trail.key n) (trail.event n) fixed.fresh) :=
    stage.shadowPath.trans (.step (stage.above.shiftable) mem (.refl _))
  have above' : next.Above (pends.length + margin) :=
    Config.Above.step (by simpa [Nat.add_assoc] using stage.above) readyShadow.1 mem
  rcases stage.pending.pushStop readyShadow (readyShadow.1.stepOf mem) with
    ⟨pends', pushed, chain, moves, unsettledP⟩ | ⟨pends', event', last, pushed, chain, atLast, moves, unsettledT⟩
  · have length := pushed.length
    simp only [↓reduceIte] at length
    exact .inl ⟨pends', pushed, moves, ⟨shadowPath', stage.coveredPath, above'.mono (by omega), shadowed'.below,
      shadowed'.erased, chain, stage.coveredAt⟩, unsettledP⟩
  · have length := pushed.length
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at length
    exact .inr ⟨pends', event', last, pushed, moves, atLast, shadowPath', above'.mono (by omega), shadowed'.below,
      shadowed'.erased, chain, unsettledT⟩

/-- A trail's step that goes through the forced steps pending, at a stage
whose key explores every successor, with turns enough for an edge's chain:
along an edge of the key, to a stage at the edge's end with the chain pending
after the others, or a process waiting forever starting to wait, at a stage
with the same key. -/
theorem Stage.through {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count)
    {roots : List (PID × Task Term)} {fixed : Fixed}
    (rootPids : ∀ entry ∈ fixed.counts, entry.1 = [])
    (rooted : ∀ ρ : Renaming, (∀ entry ∈ fixed.counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → RootSwaps fixed.groups ρ →
      ∀ origin root, roots.lookup origin = some root → ∃ root', roots.lookup (ρ.name origin) = some root' ∧
        TaskRenamed ρ origin (ResultRenamed.Same ρ) root root')
    {rootsR : Nat → List (PID × Task Term)} (rootsBelow : ∀ turns, RootsBelow (rootsR turns) roots)
    (ghosts : ∀ turns, GhostsFit elapsed (rootsR turns) fixed)
    (rootsChoose : ∀ turns origin rootR root, (rootsR turns).lookup origin = some rootR → roots.lookup origin = some root →
      rootR.choosesNone = true → root.choosesNone = true)
    {base : Nat → Config Term × Hist} (readyBase : ∀ turns, (base turns).1.Ready elapsed)
    {trail : Trail} {n turns margin slack slack' : Nat} {shadow covered shadow' : Config Term × Hist}
    {pends pends' : List Pend} {key : Canonical.Key} {ρ : Renaming}
    (stage : Stage trail elapsed rootsR fixed base n turns (fixed.chainFuel + margin + 1) slack shadow covered pends key ρ)
    {configK : Config Term} {histK : Hist} (rebuilt : configOf elapsed roots key = some (configK, histK))
    {seen : Std.HashMap Canonical.Key Nat} {edges : List Edge}
    (mapped : configK.taggedSteps.mapM (fun step => (edgeOf fixed seen configK histK step).map (·.1)) = some edges)
    {keyS : Key} {event : Event} {last : Config Term} (atCovered : covered.1.stepOf keyS = some (event, last))
    (shadowPath : ShiftSteps fixed.fresh (base turns) shadow')
    (above : shadow'.1.Above (pends'.length + (fixed.chainFuel + margin)))
    (below : ConfigBelow (.above slack') (trail.config (n + 1)) shadow'.1)
    (erased : HistErased shadow'.2 (trail.hist fixed.fresh (n + 1))) (chain : PendingChain shadow'.1 pends' last)
    (tag : Nat) :
    (∃ edge ∈ edges, ∃ endKey more ρ' eventD steps covered' margin', margin ≤ margin' ∧
      Stage trail elapsed rootsR fixed base (n + 1) turns margin' slack' shadow' covered' (pends' ++ more) endKey ρ' ∧
      ListRel (fun (pend : Pend) (step : Key × Event) => pend.key = renameKey ρ step.1 ∧ pend.tag = tag ∧
        (∀ processId, step.2.iterates processId = true → pend.event.iterates (ρ.name processId) = true) ∧
        (∀ select, Renaming.Keeps select → pend.event.marks select = true → step.2.marks select = true)) more steps ∧
      edge.actors = (eventD :: steps.map (·.2)).map Event.actor ∧ event.actor = eventD.actor.rename ρ ∧
      seen.get? endKey = some edge.target ∧
      (∀ processId processId', List.lookup processId edge.rename = some processId' →
        ρ'.name processId' = ρ.name processId) ∧
      (∀ actor actor', List.lookup actor edge.renamed = some actor' → actor'.rename ρ' = actor.rename ρ) ∧
      (∀ processId' ∈ endKey.tasks.map (·.1), ∃ processId, List.lookup processId edge.rename = some processId') ∧
      (∀ processId ∈ edge.iterates, eventD.iterates processId = true ∨ ∃ step ∈ steps, step.2.iterates processId = true) ∧ (∀ step ∈ steps, step.2.actor = step.1.actor) ∧
      (∀ processId, eventD.iterates processId = true → event.iterates (ρ.name processId) = true ∨ Idles covered.1 keyS) ∧
      (event.unsettled = true → edge.unsettled = true) ∧
      (∀ step ∈ steps, step.2.unsettled = true → edge.unsettled = true) ∧
      (∀ select, Renaming.Keeps select → event.marks select = true → eventD.marks select = true) ∧
      (∀ obligation, ∀ processId ∈ edge.recursAt obligation, eventD.recurs processId obligation = true ∨ ∃ step ∈ steps, step.2.recurs processId obligation = true)) ∨
    Idles covered.1 keyS ∧ (∃ covered', Stage trail elapsed rootsR fixed base (n + 1) turns (fixed.chainFuel + margin) slack' shadow' covered'
      pends' key ρ) := by
  have readyShadow' := shadowPath.steps.ready (readyBase turns)
  have readyCovered := stage.coveredPath.steps.ready (readyBase turns)
  have aboveCovered : covered.1.Above (fixed.chainFuel + margin + 1) :=
    stage.pending.above (stage.shadowPath.steps.ready (readyBase turns)).1 stage.above
  obtain ⟨state, tasks, finished, same, -⟩ := stage.coveredAt.keyed
  have atCovered' := atCovered
  rw [same] at atCovered'
  obtain ⟨forced, mem⟩ := Config.tagged_of_stepOf atCovered'
  rw [← same] at mem
  have aboveLast : last.Above (fixed.chainFuel + margin) := chain.above readyShadow'.1 above
  have readyLast := chain.ready readyShadow'
  have coveredPath' : ShiftSteps fixed.fresh (base turns)
      (last, histStep covered.1 covered.2 keyS event fixed.fresh) :=
    stage.coveredPath.trans (.step aboveCovered.shiftable mem (.refl _))
  rcases CoveredAt.through ignores rootPids rooted (rootsBelow turns) (ghosts turns) (rootsChoose turns) stage.coveredAt readyCovered rebuilt
      mapped mem tag with
    ⟨edge, edgeIn, endKey, more, ρ', eventD, steps, pending, related, actors, actor, bound, target, renames, renamedA, named,
      iteratesE, actorsE, iterates, unsettledD, unsettledS, marksD, recursE⟩ | ⟨idles, coveredAt⟩
  · have length : more.length ≤ fixed.chainFuel := by rw [ListRel.length related]; exact bound
    obtain ⟨last', lastHist, chain', coveredAt', path, -⟩ := pending.chain readyLast.1
      (m := fixed.chainFuel + margin - more.length) (by rwa [Nat.add_sub_cancel' (by omega)])
    refine .inl ⟨edge, edgeIn, endKey, more, ρ', eventD, steps, (last', lastHist),
      fixed.chainFuel + margin - more.length, by omega,
      ⟨shadowPath, coveredPath'.trans path, ?_, below, erased, chain.append chain', coveredAt'⟩,
      related, actors, actor, target, renames, renamedA, named, iteratesE, actorsE, iterates, unsettledD, unsettledS,
      marksD, recursE⟩
    simp only [List.length_append]
    rwa [Nat.add_assoc, Nat.add_sub_cancel' (by omega)]
  · exact .inr ⟨idles, _, shadowPath, coveredPath', above, below, erased, chain, coveredAt⟩

end Lynx.Concurrent.Kernel.Closure

/-! ## Steps through forced steps pending

A step that goes through the forced steps pending meets the process it
steps with the task it has where they start: none of them is its own step, so
it neither starts waiting forever nor starts its next turn unless the trail's
step does. -/

namespace Lynx.Concurrent.Kernel.Closure

attribute [local instance high] Kernel.pidBEq
open Lynx

/-- A step that takes none of the forced steps pending has a key none of them has. -/
theorem Pushed.differs {key : Key} {pends pends' : List Pend} (pushed : Pushed key false pends pends') :
    ∀ pend ∈ pends, pend.key ≠ key := by
  generalize unpopped : false = popped at pushed
  induction pushed with
  | nil => simp
  | pop => cases unpopped
  | keep differ _ _ _ _ _ ih =>
    intro pend mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact differ
    · exact ih unpopped pend mem
  | drop differ _ ih =>
    intro pend mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact differ
    · exact ih unpopped pend mem

/-- A step of a key not of a process leaves it as it is, or ends it. -/
theorem task_kept_other {elapsed : PID → Nat → Nat} {state : State} {tasks : List (PID × Task Term)}
    {finished : Option (Except Exception Term)} {key : Key} {event : Event} {next : Config Term}
    (reachable : (Config.running state tasks finished false).Reachable elapsed)
    (found : (Config.running state tasks finished false).stepOf key = some (event, next))
    {processId : PID} {task : Task Term} (lookup : Kernel.lookup processId tasks = some task)
    (notOwn : key ≠ .own processId) (notHandle : key ≠ .handle processId)
    (notChoose : ∀ index, key ≠ .choose processId index) :
    ∀ state' tasks' finished' exhausted', next = .running state' tasks' finished' exhausted' →
      Kernel.lookup processId tasks' = none ∨ Kernel.lookup processId tasks' = some task := by
  intro state' tasks' finished' exhausted' same
  have fresh := reachable.2
  -- Rewriting another process's task by entries that are not the process keeps it.
  have other : ∀ {other : PID} {entries : List (PID × Task Term)}, other ≠ processId →
      (∀ entry ∈ entries, entry.1 ≠ processId) →
      Kernel.lookup processId (rewriteTask other (fun _ => entries) tasks) = some task := by
    intro other entries differ missing
    rw [lookup_rewriteTask (Ne.symm differ) (fun _ entry mem => missing entry mem)]
    exact lookup
  cases key with
  | own other' =>
    have differ : other' ≠ processId := fun equal => notOwn (by rw [equal])
    obtain ⟨task', transition, lookup', head, rfl⟩ := Config.stepOf_own found
    split at same
    · simp only [Config.running.injEq] at same
      obtain ⟨-, rfl, -⟩ := same
      exact .inl (by simp [Kernel.lookup_eq])
    · simp only [Config.running.injEq] at same
      obtain ⟨-, rfl, -⟩ := same
      refine .inr (other differ fun entry mem equal => ?_)
      rcases Task.own_pids (List.mem_of_head? head) entry mem with own | ⟨child, -⟩
      · exact differ (own.symm.trans equal)
      · exact fresh.child lookup' lookup (child.symm.trans equal)
  | handle other' =>
    obtain ⟨task', transition, lookup', head, rfl⟩ := Config.stepOf_handle found
    have pids := (Task.handle_pids (List.mem_of_head? head)).1
    split at same
    · simp only [Config.running.injEq] at same
      obtain ⟨-, rfl, -⟩ := same
      exact .inl (by simp [Kernel.lookup_eq])
    simp only [Config.running.injEq] at same
    obtain ⟨-, rfl, -⟩ := same
    by_cases differ : other' = processId
    · exact absurd (by rw [differ]) notHandle
    · exact .inr (other differ fun entry mem equal => differ ((pids entry mem).symm.trans equal))
  | choose other' index =>
    obtain ⟨task', domain, resume, value, lookup', waiting, -, -, rfl⟩ := Config.stepOf_choose found
    simp only [Config.running.injEq] at same
    obtain ⟨-, rfl, -⟩ := same
    by_cases differ : other' = processId
    · exact absurd (by rw [differ]) (notChoose index)
    · exact .inr (other differ fun entry mem equal => by
        simp only [List.mem_singleton] at mem; subst mem; exact differ equal)
  | _ =>
    obtain ⟨state'', rfl⟩ := Config.stepOf_keeps rfl found
    simp only [Config.running.injEq] at same
    obtain ⟨-, rfl, -⟩ := same
    exact .inr lookup

/-- A process that does not wait keeps its task through forced steps pending,
none of them its own step. -/
theorem PendingChain.task_same {elapsed : PID → Nat → Nat} {first last : Config Term} {pends : List Pend}
    (pending : PendingChain first pends last) (reachable : first.Reachable elapsed) {processId : PID}
    (notOwn : ∀ pend ∈ pends, pend.key ≠ .own processId) {task : Task Term}
    (inside : (processId, task) ∈ first.tasks) (idle : task.wait = none) {task' : Task Term}
    (inside' : (processId, task') ∈ last.tasks) : task' = task := by
  induction pending with
  | nil config =>
    obtain ⟨state, tasks, finished, exhausted, rfl⟩ | ⟨env, computation, elapsed', turns, rfl⟩ :
        (∃ state tasks finished exhausted, config = .running state tasks finished exhausted) ∨
          ∃ env computation elapsed' turns, config = .start env computation elapsed' turns := by
      rcases config with _ | _ <;> simp
    · have := lookup_of_mem reachable.2.1 inside
      rw [lookup_of_mem reachable.2.1 inside'] at this
      exact Option.some.inj this
    · simp [Config.tasks] at inside
  | @forced config next last pend rest processF kind mem busy rest' ih =>
    have step := reachable.stepOf mem
    have reachable' := reachable.step (Config.step_of_stepOf step)
    obtain ⟨state, tasks, finished, rfl⟩ := Config.Reachable.running mem
    obtain ⟨stateN, tasksN, finishedN, exhaustedN, rfl⟩ := Config.successors_running _
      (Config.step_of_stepOf step)
    have lookup := klookup_of_mem reachable.2.1 inside
    rcases task_kept reachable.2 step lookup idle (notOwn pend (List.mem_cons_self ..)) _ _ _ _ rfl with gone | kept
    · exfalso
      cases rest' with
      | nil =>
        rw [klookup_of_mem reachable'.2.1 inside'] at gone
        cases gone
      | forced _ memR _ _ =>
        obtain ⟨_, _, _, same⟩ := Config.Reachable.running memR
        simp only [Config.running.injEq] at same
        obtain ⟨-, -, -, rfl⟩ := same
        by_cases handled : pend.key = .handle processId
        · obtain ⟨_, _, _, _, -, -, -, -, same, -⟩ := Config.alone_forced_next reachable mem (.inr handled)
          simp only [Config.running.injEq] at same
          obtain ⟨-, rfl, -⟩ := same
          rw [lookup_rewriteTask_self lookup] at gone
          cases gone
        · obtain ⟨task'', found⟩ := present_kept reachable step lookup
            (notOwn pend (List.mem_cons_self ..)) handled rfl
          rw [found] at gone
          cases gone
    · exact ih reachable' (fun pend' mem' => notOwn pend' (List.mem_cons_of_mem _ mem'))
        (mem_of_klookup kept) inside'

/-- A step that goes through the forced steps pending, and does not start
waiting forever, meets at their end a process that does not start waiting
forever, and starts no process's next turn there unless it starts it. -/
theorem PendingChain.through {elapsed : PID → Nat → Nat} {first last : Config Term} {pends pends' : List Pend}
    (pending : PendingChain first pends last) (reachable : first.Reachable elapsed) {key : Key}
    (pushed : Pushed key false pends pends') {event : Event} {next : Config Term} {forced : Bool}
    (mem : (key, event, next, forced) ∈ first.taggedSteps)
    (busy : ∀ processId, event ≠ .request processId (.choose []) none)
    {event' : Event} {last' : Config Term} (atLast : last.stepOf key = some (event', last')) :
    ¬ Idles last key ∧ (∀ processId, event'.iterates processId = true → event.iterates processId = true) ∧
      (∀ select, event.marks select = true → event'.marks select = true) := by
  obtain ⟨state, tasks, finished, rfl⟩ := Config.Reachable.running mem
  obtain ⟨stateL, tasksL, finishedL, rfl⟩ := Config.running_of_stepOf atLast
  obtain ⟨forcedL, memL⟩ := Config.tagged_of_stepOf atLast
  -- The process stepping has, where the steps pending end, the task it has where they start.
  have same : ∀ processId, key = .own processId → ∀ task, (processId, task) ∈ tasksL →
      (processId, task) ∈ tasks := by
    intro processId own task inside
    subst own
    obtain ⟨taskS, insideS, owns⟩ := (tagged_task mem).1 processId rfl
    have idle : taskS.wait = none := by
      obtain ⟨computation, finish, wait, loop⟩ := taskS
      cases wait with
      | none => rfl
      | some => simp [Task.own] at owns
    rw [pending.task_same reachable (pushed.differs) insideS idle inside]
    exact insideS
  refine ⟨fun ⟨processId, task, own, inside, forever⟩ => ?_, fun processId iterates => ?_, fun select marked => ?_⟩
  · exact busy processId ((tagged_own reachable.2.1 (own ▸ mem) (same processId own task inside)).2 forever)
  · obtain ⟨own, task, inside, iterating⟩ := tagged_iterates memL iterates
    exact (tagged_own reachable.2.1 (own ▸ mem) (same processId own task inside)).1 iterating
  · obtain ⟨processId, task, own, inside, starting⟩ := tagged_marks mem marked
    subst own
    obtain ⟨taskL, insideL, sameL⟩ := tagged_own_task (select := select) memL
    have equal := (lookup_of_mem reachable.2.1 (same processId rfl taskL insideL)).symm.trans
      (lookup_of_mem reachable.2.1 inside)
    simp only [Option.some.injEq] at equal
    rw [sameL, equal]
    exact starting

/-- A process keeps its task through forced steps pending, none of them its
own step or its handling of a signal. -/
theorem PendingChain.task_other {elapsed : PID → Nat → Nat} {first last : Config Term} {pends : List Pend}
    (pending : PendingChain first pends last) (reachable : first.Reachable elapsed) {processId : PID}
    (notOwn : ∀ pend ∈ pends, pend.key ≠ .own processId ∧ pend.key ≠ .handle processId) {task : Task Term}
    (inside : (processId, task) ∈ first.tasks) {task' : Task Term}
    (inside' : (processId, task') ∈ last.tasks) : task' = task := by
  induction pending with
  | nil config =>
    obtain ⟨state, tasks, finished, exhausted, rfl⟩ | ⟨env, computation, elapsed', turns, rfl⟩ :
        (∃ state tasks finished exhausted, config = .running state tasks finished exhausted) ∨
          ∃ env computation elapsed' turns, config = .start env computation elapsed' turns := by
      rcases config with _ | _ <;> simp
    · have := lookup_of_mem reachable.2.1 inside
      rw [lookup_of_mem reachable.2.1 inside'] at this
      exact Option.some.inj this
    · simp [Config.tasks] at inside
  | @forced config next last pend rest processF kind mem busy rest' ih =>
    have step := reachable.stepOf mem
    have reachable' := reachable.step (Config.step_of_stepOf step)
    obtain ⟨state, tasks, finished, rfl⟩ := Config.Reachable.running mem
    obtain ⟨stateN, tasksN, finishedN, exhaustedN, rfl⟩ := Config.successors_running _
      (Config.step_of_stepOf step)
    have lookup := klookup_of_mem reachable.2.1 inside
    obtain ⟨notOwnP, notHandleP⟩ := notOwn pend (List.mem_cons_self ..)
    have notChoose : ∀ index, pend.key ≠ .choose processId index := by
      intro index same
      rcases kind with key | key <;> rw [key] at same <;> cases same
    rcases task_kept_other reachable step lookup notOwnP notHandleP notChoose _ _ _ _ rfl with gone | kept
    · exfalso
      cases rest' with
      | nil =>
        rw [klookup_of_mem reachable'.2.1 inside'] at gone
        cases gone
      | forced _ memR _ _ =>
        obtain ⟨_, _, _, same⟩ := Config.Reachable.running memR
        simp only [Config.running.injEq] at same
        obtain ⟨-, -, -, rfl⟩ := same
        obtain ⟨task'', found⟩ := present_kept reachable step lookup notOwnP notHandleP rfl
        rw [found] at gone
        cases gone
    · exact ih reachable' (fun pend' mem' => notOwn pend' (List.mem_cons_of_mem _ mem'))
        (mem_of_klookup kept) inside'

end Lynx.Concurrent.Kernel.Closure

/-! ## Moves

A trail against the reduced search, one move at a time: each move hops
along the forced step a key takes alone, or takes the trail's step, which
takes a forced step pending, or goes along an edge of the key. -/

namespace Lynx.Concurrent.Kernel.Closure

-- Keys compare and hash terms as written.
attribute [local instance] Lynx.Term.decEqWritten Lynx.Term.hashableWritten
open Lynx

/-- A stage, at a key the search numbered. -/
def Micro.Valid (trail : Trail) (elapsed : PID → Nat → Nat) (rootsR : Nat → List (PID × Task Term)) (fixed : Fixed)
    (base : Nat → Config Term × Hist) (seen : Std.HashMap Canonical.Key Nat) (s : Micro) : Prop :=
  Stage trail elapsed rootsR fixed base s.n s.turns s.margin s.slack s.shadow s.covered s.pends s.key s.ρ ∧
    seen.get? s.key = some s.index

/-- Whether the search explores every step of a micro's key. -/
def Micro.AllEdges (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (fixed : Fixed)
    (seen : Std.HashMap Canonical.Key Nat) (keys : List (Config Term × List Actor × List Edge)) (s : Micro) : Prop :=
  ∃ configK histK edges, configOf elapsed roots s.key = some (configK, histK) ∧
    keys[s.index]? = some (configK, able configK.taggedSteps, edges) ∧
    configK.taggedSteps.mapM (fun step => (edgeOf fixed seen configK histK step).map (·.1)) = some edges

/-- An edge of a micro's key toward another's. -/
def Micro.Link (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term))
    (keys : List (Config Term × List Actor × List Edge)) (s s' : Micro) (edge : Edge) : Prop :=
  ∃ configK edges, (∃ histK, configOf elapsed roots s.key = some (configK, histK)) ∧
    keys[s.index]? = some (configK, able configK.taggedSteps, edges) ∧ edge ∈ edges ∧ edge.target = s'.index ∧
    (∀ processId processId', List.lookup processId edge.rename = some processId' →
      s'.ρ.name processId' = s.ρ.name processId) ∧
    (∀ actor actor', List.lookup actor edge.renamed = some actor' → actor'.rename s'.ρ = actor.rename s.ρ) ∧
    (∀ processId' ∈ s'.key.tasks.map (·.1), ∃ processId, List.lookup processId edge.rename = some processId')

/-- The forced steps an edge adds as pending, tagged with the move. -/
def NewPends (tag : Nat) (ρ : Renaming) (edge : Edge) (more : List Pend) : Prop :=
  ∀ pend ∈ more, pend.tag = tag ∧ (pend.event.unsettled = true → edge.unsettled = true) ∧
    ∃ actor ∈ edge.actors, pend.key.actor = actor.rename ρ

/-- The first forced step pending is kept, with its key, which the trail's
step, if the move takes one, does not have. -/
def HeadKept (trail : Trail) (s s' : Micro) : Prop :=
  ∃ pend rest pend' rest', s.pends = pend :: rest ∧ s'.pends = pend' :: rest' ∧ pend'.key = pend.key ∧
    (s'.n = s.n + 1 → pend.key ≠ trail.key s.n)

/-- How a move moves where the forced steps pending end a process, or start
its next turn. -/
def StopsMove (trail : Trail) (s s' : Micro) : Prop :=
  ∀ select processId index, Stops select s.shadow.1 s.pends processId index → s'.shadow.1.Runs processId →
    (s'.n = s.n + 1 ∧ (trail.event s.n).iterates processId = true ∧ (trail.event s.n).marks select = false) ∨
    ∃ index', index' ≤ index ∧ Stops select s'.shadow.1 s'.pends processId index' ∧
      (index' < index ∨ HeadKept trail s s')

/-- A move: a hop along the forced step a key takes alone, or the trail's
step, taking a forced step pending, or along an edge of the key. -/
def Moves (trail : Trail) (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (fixed : Fixed)
    (seen : Std.HashMap Canonical.Key Nat) (keys : List (Config Term × List Actor × List Edge)) (tag : Nat)
    (s s' : Micro) : Prop :=
  StopsMove trail s s' ∧
  ((s'.n = s.n ∧ ¬ s.AllEdges elapsed roots fixed seen keys ∧
      (s.index < s'.index ∨ unforced elapsed roots s'.key = true) ∧
      ∃ edge more, Micro.Link elapsed roots keys s s' edge ∧ s'.pends = s.pends ++ more ∧ NewPends tag s.ρ edge more ∧
        (∀ processId ∈ edge.iterates, ∃ pend ∈ more, pend.event.iterates (s.ρ.name processId) = true) ∧
        ∀ obligation, ∀ processId ∈ edge.recursAt obligation, ∃ pend ∈ more, pend.event.recurs (s.ρ.name processId) obligation = true) ∨
    (s'.n = s.n + 1 ∧ s'.key = s.key ∧ s'.ρ = s.ρ ∧ s'.index = s.index ∧
      Pushed (trail.key s.n) true s.pends s'.pends ∧
      ((trail.event s.n).unsettled = true → ∃ pend ∈ s.pends, pend.key = trail.key s.n ∧ pend.event.unsettled = true)) ∨
    (s'.n = s.n + 1 ∧ ∃ edge pends' more, Micro.Link elapsed roots keys s s' edge ∧
      Pushed (trail.key s.n) false s.pends pends' ∧ s'.pends = pends' ++ more ∧ NewPends tag s.ρ edge more ∧
      (∃ actor ∈ edge.actors, (trail.event s.n).actor = actor.rename s.ρ) ∧
      (∀ processId ∈ edge.iterates, (trail.event s.n).iterates (s.ρ.name processId) = true ∨
        ∃ pend ∈ more, pend.event.iterates (s.ρ.name processId) = true) ∧
      ((trail.event s.n).unsettled = true → edge.unsettled = true) ∧
      (∀ obligation, ∀ processId ∈ edge.recursAt obligation, (trail.event s.n).recurs (s.ρ.name processId) obligation = true ∨
        ∃ pend ∈ more, pend.event.recurs (s.ρ.name processId) obligation = true)))

/-- The steps an edge adds as pending, related to its steps. -/
theorem newPends_of_rel {tag : Nat} {ρ : Renaming} {edge : Edge} {more : List Pend} {steps : List (Key × Event)}
    (related : ListRel (fun (pend : Pend) (step : Key × Event) => pend.key = renameKey ρ step.1 ∧ pend.tag = tag ∧
      (∀ processId, step.2.iterates processId = true → pend.event.iterates (ρ.name processId) = true) ∧
      (∀ select, Renaming.Keeps select → pend.event.marks select = true → step.2.marks select = true)) more steps)
    (actorsE : ∀ step ∈ steps, step.2.actor = step.1.actor)
    (actors : ∀ step ∈ steps, step.2.actor ∈ edge.actors)
    (unsettledE : ∀ step ∈ steps, step.2.unsettled = true → edge.unsettled = true) :
    NewPends tag ρ edge more ∧ (∀ processId, (∃ step ∈ steps, step.2.iterates processId = true) →
      ∃ pend ∈ more, pend.event.iterates (ρ.name processId) = true) ∧
    ∀ obligation processId, (∃ step ∈ steps, step.2.recurs processId obligation = true) →
      ∃ pend ∈ more, pend.event.recurs (ρ.name processId) obligation = true := by
  refine ⟨fun pend inside => ?_, fun processId ⟨step, inside, iterates⟩ => ?_,
    fun obligation processId ⟨step, inside, recurs⟩ => ?_⟩
  · obtain ⟨step, inside', key, tagged, -, unsettledR⟩ := ListRel.mem related pend inside
    refine ⟨tagged, fun unsettled => unsettledE step inside' (unsettledR _ unsettledArgument_rename unsettled),
      step.2.actor, actors step inside', ?_⟩
    rw [key, renameKey_actor, actorsE step inside']
  · obtain ⟨pend, inside', -, -, iterates', -⟩ := ListRel.mem' related step inside
    exact ⟨pend, inside', iterates' processId iterates⟩
  · obtain ⟨pend, inside', -, -, iterates', marks⟩ := ListRel.mem' related step inside
    simp only [Event.recurs, Bool.and_eq_true, Bool.not_eq_true'] at recurs ⊢
    refine ⟨pend, inside', iterates' processId recurs.1, ?_⟩
    cases marked : pend.event.marks (lapsedArgument obligation)
    · rfl
    · rw [marks _ (lapsedArgument_rename obligation) marked] at recurs; exact recurs.2

/-- Every stage moves: hopping when its key takes a forced step alone, else
taking the trail's step, which never starts waiting forever. -/
theorem Micro.move {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)}
    {rootsR : Nat → List (PID × Task Term)} {fixed : Fixed} {computation : Result Term}
    {base : Nat → Config Term × Hist} {seen : Std.HashMap Canonical.Key Nat}
    {keys : List (Config Term × List Actor × List Edge)}
    (setting : Setting elapsed roots rootsR fixed computation base seen keys) {trail : Trail}
    {s : Micro} (valid : s.Valid trail elapsed rootsR fixed base seen) (tag : Nat) :
    ∃ s', s'.Valid trail elapsed rootsR fixed base seen ∧ Moves trail elapsed roots fixed seen keys tag s s' := by
  obtain ⟨stage, indexed⟩ := valid
  have readyShadow := stage.shadowPath.steps.ready (setting.readyBase s.turns)
  obtain ⟨shadowHist, coveredHist, shifted⟩ := stage.shift setting.ghosts setting.shifted setting.erasedBase
    setting.readyBase setting.explainedBase (fixed.chainFuel + 2)
  have stopsShift : ∀ select processId index, Stops select s.shadow.1 s.pends processId index →
      Stops select (s.shadow.1.shift (fixed.chainFuel + 2)) s.pends processId index := fun _ _ _ stops =>
    Stops.shift _ readyShadow.1 (stage.above.mono (by omega)) stops
  by_cases allEdges : s.AllEdges elapsed roots fixed seen keys
  · -- The key explores every step: the trail's step.
    obtain ⟨configK, histK, edges, rebuilt, foundK, all⟩ := allEdges
    have marginEq : s.margin + (fixed.chainFuel + 2) = s.margin + fixed.chainFuel + 1 + 1 := by omega
    have slackEq : s.slack + (fixed.chainFuel + 2) = s.slack + fixed.chainFuel + 1 + 1 := by omega
    rw [marginEq, slackEq] at shifted
    have readyShifted := shifted.shadowPath.steps.ready (setting.readyBase _)
    obtain ⟨next, forced, mem, popped | through⟩ := Stage.advance setting.ghosts setting.baseRun setting.readyBase
      setting.explainedBase shifted
    · obtain ⟨pends', pushed, moves, stage', unsettledP⟩ := popped
      refine ⟨⟨s.n + 1, _, _, _, _, _, pends', s.key, s.ρ, s.index⟩, ⟨stage', indexed⟩, ?_,
        .inr (.inl ⟨rfl, rfl, rfl, rfl, pushed, unsettledP⟩)⟩
      intro select processId index stops runs
      rcases moves select processId index (stopsShift _ _ _ stops) runs with iterates | ⟨index', stops', le, less | kept⟩
      · exact .inl ⟨rfl, iterates⟩
      · exact .inr ⟨index', le, stops', .inl less⟩
      · obtain ⟨pend, rest, pend', rest', same, same', differ, key⟩ := kept
        exact .inr ⟨index', le, stops', .inr ⟨pend, rest, pend', rest', same, same', key, fun _ => differ⟩⟩
    · obtain ⟨pends', event', last, pushed, moves, atCovered, shadowPath, above, below, erased, chain,
        unsettledT⟩ := through
      obtain ⟨notIdle, iteratesBack, unsettledBack⟩ := shifted.pending.through readyShifted.1 pushed mem
        (fun processId => trail.never_idles s.n processId) atCovered
      have marginT : s.margin + fixed.chainFuel + 1 + 1 = fixed.chainFuel + (s.margin + 1) + 1 := by omega
      rw [marginT] at shifted
      have above' : next.Above (pends'.length + (fixed.chainFuel + (s.margin + 1))) := by
        have same : s.margin + fixed.chainFuel + 1 = fixed.chainFuel + (s.margin + 1) := by omega
        rw [← same]; exact above
      rcases Stage.through setting.ignores setting.rootPids setting.rooted setting.rootsBelow setting.ghosts
          setting.rootsChoose setting.readyBase shifted rebuilt all atCovered shadowPath above' below erased chain
          tag with
        ⟨edge, edgeIn, endKey, more, ρ', eventD, steps, covered', margin', -, stage', related, actors, actor, target,
          renames, renamedA, named, iteratesE, actorsE, iterates, unsettledD, unsettledS, marksD, recursE⟩ | ⟨idles, -⟩
      · obtain ⟨newPends, newIterates, newRecurs⟩ := newPends_of_rel related actorsE (fun step inside => by
          rw [actors]; exact List.mem_map.mpr ⟨step.2, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨step, inside, rfl⟩),
            rfl⟩) unsettledS
        refine ⟨⟨s.n + 1, _, margin', _, _, covered', pends' ++ more, endKey, ρ', edge.target⟩, ⟨stage', target⟩,
          ?_, .inr (.inr ⟨rfl, edge, pends', more, ⟨configK, edges, ⟨histK, rebuilt⟩, foundK, edgeIn, rfl, renames,
            renamedA, named⟩, pushed, rfl, newPends, ⟨eventD.actor, by rw [actors]; exact List.mem_cons_self .., ?_⟩,
            fun processId inside => ?_, fun unsettled => unsettledD (unsettledT unsettled), fun obligation processId inside => ?_⟩)⟩
        · intro select processId index stops runs
          rcases moves select processId index (stopsShift _ _ _ stops) runs with iterates | ⟨index', stops', le, less | kept⟩
          · exact .inl ⟨rfl, iterates⟩
          · exact .inr ⟨index', le, stops'.append more, .inl less⟩
          · obtain ⟨pend, rest, pend', rest', same, same', differ, key⟩ := kept
            refine .inr ⟨index', le, stops'.append more, .inr ⟨pend, rest, pend', rest' ++ more, same, ?_, key,
              fun _ => differ⟩⟩
            show pends' ++ more = _
            rw [same']; rfl
        · obtain ⟨stateC, tasksC, finishedC, sameC⟩ := Config.running_of_stepOf atCovered
          rw [sameC] at atCovered
          obtain ⟨forcedC, memC⟩ := Config.tagged_of_stepOf atCovered
          rw [tagged_actor mem, ← tagged_actor memC, actor]
        · rcases iteratesE processId inside with first | later
          · rcases iterates processId first with iterates' | idles
            · exact .inl (iteratesBack _ iterates')
            · exact absurd idles notIdle
          · exact .inr (newIterates processId later)
        · rcases recursE obligation processId inside with first | later
          · simp only [Event.recurs, Bool.and_eq_true, Bool.not_eq_true'] at first ⊢
            refine .inl ⟨?_, ?_⟩
            · rcases iterates processId first.1 with iterates' | idles
              · exact iteratesBack _ iterates'
              · exact absurd idles notIdle
            · cases marked : (trail.event s.n).marks (lapsedArgument obligation)
              · rfl
              · rw [marksD _ (lapsedArgument_rename obligation) (unsettledBack _ marked)] at first; exact first.2
          · exact .inr (newRecurs obligation processId later)
      · exact absurd idles notIdle
  · -- The key takes a forced step alone: a hop.
    obtain ⟨configK, histK, edges, rebuilt, foundK, all | single⟩ := setting.data s.key s.index indexed
    · exact absurd ⟨configK, histK, edges, rebuilt, foundK, all⟩ allEdges
    obtain ⟨step, edge, endKey, picked, foundE, rfl, later⟩ := single
    have marginEq : s.margin + (fixed.chainFuel + 2) = fixed.chainFuel + 1 + (s.margin + 1) := by omega
    rw [marginEq] at shifted
    obtain ⟨more, ρ', steps, covered', margin', -, stage', related, actors, target, renames, renamedA, named, iteratesE,
      actorsE, unsettledE, recursE⟩ := Stage.hop setting.ignores setting.rootPids setting.rooted setting.rootsBelow
        setting.ghosts setting.rootsChoose setting.readyBase shifted rebuilt picked foundE tag
    obtain ⟨newPends, newIterates, newRecurs⟩ := newPends_of_rel related actorsE (fun step inside => by
      rw [actors]; exact List.mem_map.mpr ⟨step, inside, rfl⟩) unsettledE
    refine ⟨⟨s.n, _, margin', _, _, covered', s.pends ++ more, endKey, ρ', edge.target⟩, ⟨stage', target⟩, ?_,
      .inl ⟨rfl, allEdges, ?_, edge, more, ⟨configK, [edge], ⟨histK, rebuilt⟩, foundK, List.mem_singleton_self _, rfl,
        renames, renamedA, named⟩, rfl, newPends, fun processId inside => newIterates processId (iteratesE processId inside),
        fun obligation processId inside => newRecurs obligation processId (recursE obligation processId inside)⟩⟩
    · intro select processId index stops _
      obtain ⟨before, pend, after, middle, nextS, same, -⟩ := id stops
      refine .inr ⟨index, Nat.le_refl _, (stopsShift _ _ _ stops).append more, .inr ?_⟩
      cases before with
      | nil =>
        exact ⟨pend, after, pend, after ++ more, same, by show s.pends ++ more = _; rw [same]; rfl, rfl,
          fun same => by simp at same⟩
      | cons first others =>
        exact ⟨first, others ++ pend :: after, first, others ++ pend :: after ++ more, by rw [same]; rfl,
          by show s.pends ++ more = _; rw [same]; simp, rfl,
          fun same => by simp at same⟩
    · exact later

/-! ## Sequences of moves

The moves of a trail against the reduced search, one after another: the
trail's steps are all taken, edges are taken again and again, and each forced
step pending was added by an edge taken before. -/

/-- A move that takes a forced step pending, at the same key. -/
def Micro.Pop (trail : Trail) (s s' : Micro) : Prop :=
  s'.n = s.n + 1 ∧ s'.key = s.key ∧ s'.ρ = s.ρ ∧ s'.index = s.index ∧ Pushed (trail.key s.n) true s.pends s'.pends ∧
    ((trail.event s.n).unsettled = true → ∃ pend ∈ s.pends, pend.key = trail.key s.n ∧ pend.event.unsettled = true)

/-- A move along an edge of the key: the edge has the actor of the trail's
step, when the move takes one, each process that starts its next turn along it
starts it in the trail's step or in a forced step pending after the move, and
the edge adds the forced steps pending after those kept. -/
def Micro.Along (trail : Trail) (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term))
    (keys : List (Config Term × List Actor × List Edge)) (tag : Nat) (s s' : Micro) (edge : Edge) : Prop :=
  Micro.Link elapsed roots keys s s' edge ∧
    (s'.n = s.n + 1 → ∃ actor ∈ edge.actors, (trail.event s.n).actor = actor.rename s.ρ) ∧
    (∀ processId ∈ edge.iterates, (s'.n = s.n + 1 ∧ (trail.event s.n).iterates (s.ρ.name processId) = true) ∨
      ∃ pend ∈ s'.pends, pend.event.iterates (s.ρ.name processId) = true) ∧
    (∀ obligation, ∀ processId ∈ edge.recursAt obligation, (s'.n = s.n + 1 ∧ (trail.event s.n).recurs (s.ρ.name processId) obligation = true) ∨
      ∃ pend ∈ s'.pends, pend.event.recurs (s.ρ.name processId) obligation = true) ∧
    (s'.n = s.n + 1 → (trail.event s.n).unsettled = true → edge.unsettled = true) ∧
    ∃ pends' more, (pends' = s.pends ∨ Pushed (trail.key s.n) false s.pends pends') ∧ s'.pends = pends' ++ more ∧
      NewPends tag s.ρ edge more

/-- A move, with the edge it takes, if any. -/
def Micro.Taken (trail : Trail) (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term))
    (keys : List (Config Term × List Actor × List Edge)) (tag : Nat) (s s' : Micro) : Option Edge → Prop
  | none => Micro.Pop trail s s'
  | some edge => Micro.Along trail elapsed roots keys tag s s' edge

theorem Moves.taken {trail : Trail} {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : Fixed}
    {seen : Std.HashMap Canonical.Key Nat} {keys : List (Config Term × List Actor × List Edge)} {tag : Nat}
    {s s' : Micro} (moves : Moves trail elapsed roots fixed seen keys tag s s') :
    ∃ choice, Micro.Taken trail elapsed roots keys tag s s' choice := by
  obtain ⟨-, ⟨same, -, -, edge, more, link, sameP, newPends, iterates, recurs⟩ | pop |
    ⟨same, edge, pends', more, link, pushed, sameP, newPends, actor, iterates, unsettled, recurs⟩⟩ := moves
  · refine ⟨some edge, link, fun next => by omega, fun processId inside => .inr ?_,
      fun obligation processId inside => .inr ?_,
      fun next => absurd next (by omega), s.pends, more, .inl rfl, sameP, newPends⟩
    · obtain ⟨pend, mem, iterates'⟩ := iterates processId inside
      exact ⟨pend, by rw [sameP]; exact List.mem_append_right _ mem, iterates'⟩
    · obtain ⟨pend, mem, recurs'⟩ := recurs obligation processId inside
      exact ⟨pend, by rw [sameP]; exact List.mem_append_right _ mem, recurs'⟩
  · exact ⟨none, pop⟩
  · refine ⟨some edge, link, fun _ => actor, fun processId inside => ?_, fun obligation processId inside => ?_,
      fun _ => unsettled,
      pends', more, .inr pushed, sameP, newPends⟩
    · rcases iterates processId inside with first | ⟨pend, mem, iterates'⟩
      · exact .inl ⟨same, first⟩
      · exact .inr ⟨pend, by rw [sameP]; exact List.mem_append_right _ mem, iterates'⟩
    · rcases recurs obligation processId inside with first | ⟨pend, mem, recurs'⟩
      · exact .inl ⟨same, first⟩
      · exact .inr ⟨pend, by rw [sameP]; exact List.mem_append_right _ mem, recurs'⟩

/-- A stage moves forever, each move with the edge it takes, if any. -/
theorem Micro.moves {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)}
    {rootsR : Nat → List (PID × Task Term)} {fixed : Fixed} {computation : Result Term}
    {base : Nat → Config Term × Hist} {seen : Std.HashMap Canonical.Key Nat}
    {keys : List (Config Term × List Actor × List Edge)}
    (setting : Setting elapsed roots rootsR fixed computation base seen keys) {trail : Trail}
    {first : Micro} (valid : first.Valid trail elapsed rootsR fixed base seen) :
    ∃ micro : Nat → Micro, ∃ edgeAt : Nat → Option Edge, micro 0 = first ∧
      (∀ i, (micro i).Valid trail elapsed rootsR fixed base seen) ∧
      (∀ i, Moves trail elapsed roots fixed seen keys i (micro i) (micro (i + 1))) ∧
      ∀ i, Micro.Taken trail elapsed roots keys i (micro i) (micro (i + 1)) (edgeAt i) := by
  have move : ∀ i (s : {s : Micro // s.Valid trail elapsed rootsR fixed base seen}),
      ∃ s' : {s : Micro // s.Valid trail elapsed rootsR fixed base seen},
        Moves trail elapsed roots fixed seen keys i s.1 s'.1 := fun i s => by
    obtain ⟨s', valid', moves⟩ := Micro.move setting s.2 i
    exact ⟨⟨s', valid'⟩, moves⟩
  let micro : Nat → {s : Micro // s.Valid trail elapsed rootsR fixed base seen} := fun i =>
    Nat.rec ⟨first, valid⟩ (fun i s => Classical.choose (move i s)) i
  have moves : ∀ i, Moves trail elapsed roots fixed seen keys i (micro i).1 (micro (i + 1)).1 := fun i =>
    Classical.choose_spec (move i (micro i))
  exact ⟨fun i => (micro i).1, fun i => Classical.choose (moves i).taken, rfl, fun i => (micro i).2, moves,
    fun i => Classical.choose_spec (moves i).taken⟩

/-- The forced steps pending after a step pushed through them were pending
before it, with their keys and tags. -/
theorem Pushed.kept {key : Key} {popped : Bool} {pends pends' : List Pend} (pushed : Pushed key popped pends pends') :
    ∀ pend' ∈ pends', ∃ pend ∈ pends, pend.key = pend'.key ∧ pend.tag = pend'.tag ∧
      (pend'.event.unsettled = true → pend.event.unsettled = true) := by
  induction pushed with
  | nil => simp
  | pop => exact fun pend' inside => ⟨pend', List.mem_cons_of_mem _ inside, rfl, rfl, id⟩
  | keep _ key tag _ unsettled _ ih =>
    intro pend' inside
    rcases List.mem_cons.mp inside with rfl | inside
    · exact ⟨_, List.mem_cons_self .., key.symm, tag.symm, unsettled⟩
    · obtain ⟨pend, inside', same⟩ := ih pend' inside
      exact ⟨pend, List.mem_cons_of_mem _ inside', same⟩
  | drop _ _ ih =>
    intro pend' inside
    obtain ⟨pend, inside', same⟩ := ih pend' inside
    exact ⟨pend, List.mem_cons_of_mem _ inside', same⟩

section Moves

variable {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)}
    {rootsR : Nat → List (PID × Task Term)} {fixed : Fixed} {computation : Result Term}
    {base : Nat → Config Term × Hist} {seen : Std.HashMap Canonical.Key Nat}
    {keys : List (Config Term × List Actor × List Edge)} {trail : Trail} {micro : Nat → Micro}

/-- Each forced step pending was added by an edge taken earlier, which has an
actor that the step's key has, renamed. -/
theorem Micro.tags {edgeAt : Nat → Option Edge}
    (taken : ∀ i, Micro.Taken trail elapsed roots keys i (micro i) (micro (i + 1)) (edgeAt i))
    (empty : (micro 0).pends = []) :
    ∀ i, ∀ pend ∈ (micro i).pends, pend.tag < i ∧ ∃ edge, edgeAt pend.tag = some edge ∧
      (pend.event.unsettled = true → edge.unsettled = true) ∧
      ∃ actor ∈ edge.actors, pend.key.actor = actor.rename (micro pend.tag).ρ := by
  intro i
  induction i with
  | zero => simp [empty]
  | succ i ih =>
    intro pend inside
    have older : ∀ pends', (pends' = (micro i).pends ∨ ∃ popped, Pushed (trail.key (micro i).n) popped
        (micro i).pends pends') → pend ∈ pends' → pend.tag < i + 1 ∧ ∃ edge, edgeAt pend.tag = some edge ∧
          (pend.event.unsettled = true → edge.unsettled = true) ∧
          ∃ actor ∈ edge.actors, pend.key.actor = actor.rename (micro pend.tag).ρ := by
      intro pends' kept mem
      obtain ⟨pend', inside', key, tag, unsettledK⟩ : ∃ pend' ∈ (micro i).pends, pend'.key = pend.key ∧
          pend'.tag = pend.tag ∧ (pend.event.unsettled = true → pend'.event.unsettled = true) := by
        rcases kept with rfl | ⟨popped, pushed⟩
        · exact ⟨pend, mem, rfl, rfl, id⟩
        · exact pushed.kept pend mem
      obtain ⟨less, edge, chosenE, unsettledE, rest⟩ := ih pend' inside'
      rw [key, tag] at rest
      rw [tag] at chosenE
      exact ⟨by omega, edge, chosenE, fun unsettled => unsettledE (unsettledK unsettled), rest⟩
    have taken' := taken i
    revert taken'
    cases chosen : edgeAt i with
    | none =>
      intro pop
      exact older _ (.inr ⟨true, pop.2.2.2.2.1⟩) inside
    | some edge =>
      rintro ⟨-, -, -, -, -, pends', more, kept, same, newPends⟩
      rw [same] at inside
      rcases List.mem_append.mp inside with old | new
      · exact older pends' (kept.imp_right fun pushed => ⟨false, pushed⟩) old
      · obtain ⟨tagged, unsettledN, actor, inside', named⟩ := newPends pend new
        rw [tagged]
        exact ⟨by omega, edge, chosen, unsettledN, actor, inside', named⟩

/-- Each move takes the trail one step at most. -/
theorem Micro.n_succ (moves : ∀ i, Moves trail elapsed roots fixed seen keys i (micro i) (micro (i + 1))) (i : Nat) :
    (micro (i + 1)).n = (micro i).n ∨ (micro (i + 1)).n = (micro i).n + 1 := by
  obtain ⟨-, ⟨same, -⟩ | ⟨same, -⟩ | ⟨same, -⟩⟩ := moves i
  · exact .inl same
  · exact .inr same
  · exact .inr same

theorem Micro.n_mono (moves : ∀ i, Moves trail elapsed roots fixed seen keys i (micro i) (micro (i + 1)))
    {i j : Nat} (le : i ≤ j) : (micro i).n ≤ (micro j).n := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    show (micro i).n ≤ (micro (m + 1)).n
    rcases Micro.n_succ moves m with same | same <;> omega

/-- A key whose configuration takes no forced step alone explores every step. -/
theorem Micro.allEdges_of_unforced (setting : Setting elapsed roots rootsR fixed computation base seen keys)
    {s : Micro} (valid : s.Valid trail elapsed rootsR fixed base seen) (natural : unforced elapsed roots s.key = true) :
    s.AllEdges elapsed roots fixed seen keys := by
  obtain ⟨configK, histK, edges, rebuilt, foundK, all | ⟨step, edge, endKey, picked, -⟩⟩ :=
    setting.data s.key s.index valid.2
  · exact ⟨configK, histK, edges, rebuilt, foundK, all⟩
  · simp only [unforced, rebuilt, picked, Option.isNone_some] at natural
    cases natural

/-- Moves take every step of the trail. -/
theorem Micro.n_unbounded (setting : Setting elapsed roots rootsR fixed computation base seen keys)
    (valid : ∀ i, (micro i).Valid trail elapsed rootsR fixed base seen)
    (moves : ∀ i, Moves trail elapsed roots fixed seen keys i (micro i) (micro (i + 1))) (bound : Nat) :
    ∃ i, bound ≤ (micro i).n := by
  apply Classical.byContradiction
  intro bounded
  simp only [not_exists, Nat.not_le] at bounded
  -- The trail's position stops moving.
  obtain ⟨start, constant⟩ := Nat.eventually_constant (f := fun i => bound - (micro i).n) fun i => by
    have := Micro.n_mono moves (Nat.le_add_right i 1)
    show bound - (micro (i + 1)).n ≤ bound - (micro i).n
    omega
  have still : ∀ i, start ≤ i → (micro (i + 1)).n = (micro i).n := fun i le => by
    have a := constant i le
    have b := constant (i + 1) (by omega)
    have c := bounded i
    have d := bounded (i + 1)
    omega
  -- From then on, every move hops to a key found later.
  have hop : ∀ i, start ≤ i → (micro i).index < (micro (i + 1)).index := by
    intro i le
    obtain ⟨-, ⟨-, -, later, -⟩ | ⟨moved, -⟩ | ⟨moved, -⟩⟩ := moves i
    · rcases later with later | natural
      · exact later
      · obtain ⟨-, ⟨-, notAll, -⟩ | ⟨moved, -⟩ | ⟨moved, -⟩⟩ := moves (i + 1)
        · exact absurd (Micro.allEdges_of_unforced setting (valid (i + 1)) natural) notAll
        · have := still (i + 1) (by omega); omega
        · have := still (i + 1) (by omega); omega
    · have := still i le; omega
    · have := still i le; omega
  have descends : ∀ k, laterKeys seen (micro (start + k)).index + k ≤ laterKeys seen (micro start).index := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := laterKeys_lt (valid (start + k + 1)).2 (hop (start + k) (by omega))
      show laterKeys seen (micro (start + k + 1)).index + (k + 1) ≤ _
      omega
  have := descends (laterKeys seen (micro start).index + 1)
  omega

/-- Edges are taken again and again. -/
theorem Micro.links {edgeAt : Nat → Option Edge}
    (taken : ∀ i, Micro.Taken trail elapsed roots keys i (micro i) (micro (i + 1)) (edgeAt i)) (start : Nat) :
    ∃ i, start ≤ i ∧ (edgeAt i).isSome := by
  apply Classical.byContradiction
  intro never
  have popped : ∀ i, start ≤ i → edgeAt i = none := fun i le =>
    Option.not_isSome_iff_eq_none.mp fun some => never ⟨i, le, some⟩
  have pops : ∀ i, start ≤ i → (micro (i + 1)).pends.length + 1 ≤ (micro i).pends.length := by
    intro i le
    have pop := taken i
    rw [popped i le] at pop
    simpa using pop.2.2.2.2.1.length
  have descends : ∀ k, (micro (start + k)).pends.length + k ≤ (micro start).pends.length := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := pops (start + k) (by omega)
      show (micro (start + k + 1)).pends.length + (k + 1) ≤ _
      omega
  have := descends ((micro start).pends.length + 1)
  omega

end Moves

/-- Marks that move toward the front, unless the front is kept, and the front
is not kept forever, are each eventually all gone. -/
theorem marks_vanish (marked : Nat → Nat → Prop) (kept : Nat → Prop) (notForever : ∀ start, ¬ ∀ i, start ≤ i → kept i)
    (start : Nat) (step : ∀ i, start ≤ i → ∀ j, marked i j → (∀ j', ¬ marked (i + 1) j') ∨
      ∃ j', j' ≤ j ∧ marked (i + 1) j' ∧ (j' < j ∨ kept i)) :
    ∀ i, start ≤ i → ∀ j, marked i j → ∃ k, i ≤ k ∧ ∀ j', ¬ marked k j' := by
  intro i le j mark
  apply Classical.byContradiction
  intro stays
  have exists' : ∀ k, ∃ j', marked (i + k) j' := fun k => Classical.byContradiction fun none =>
    stays ⟨i + k, by omega, fun j' mark' => none ⟨j', mark'⟩⟩
  have advance : ∀ k j, marked (i + k) j → ∃ j', j' ≤ j ∧ marked (i + k + 1) j' ∧ (j' < j ∨ kept (i + k)) := by
    intro k j mark'
    rcases step (i + k) (by omega) j mark' with gone | moved
    · obtain ⟨j', mark''⟩ := exists' (k + 1)
      exact absurd mark'' (gone j')
    · exact moved
  let seq : (k : Nat) → {j // marked (i + k) j} := fun k =>
    Nat.rec ⟨j, mark⟩ (fun k prev => ⟨Classical.choose (advance k prev.1 prev.2),
      (Classical.choose_spec (advance k prev.1 prev.2)).2.1⟩) k
  have moved : ∀ k, (seq (k + 1)).1 ≤ (seq k).1 ∧ ((seq (k + 1)).1 = (seq k).1 → kept (i + k)) := by
    intro k
    obtain ⟨le', -, less | kept'⟩ := Classical.choose_spec (advance k (seq k).1 (seq k).2)
    · exact ⟨le', fun same => by
        have : (seq (k + 1)).1 = Classical.choose (advance k (seq k).1 (seq k).2) := rfl
        omega⟩
    · exact ⟨le', fun _ => kept'⟩
  obtain ⟨settled, constant⟩ := Nat.eventually_constant (f := fun k => (seq k).1) fun k => (moved k).1
  refine notForever (i + settled) fun i' le' => ?_
  obtain ⟨k, rfl⟩ : ∃ k, i' = i + k := ⟨i' - i, by omega⟩
  exact (moved k).2 ((constant (k + 1) (by omega)).trans (constant k (by omega)).symm)

/-! ## Forced steps pending are taken

A forced step pending is not kept first forever: it stays able in the
trail, which fairness then takes, and the trail takes it with its key. -/

/-- A process's own step or its handling of a signal is able where it is a step. -/
theorem able_of_tagged {config next : Config Term} {key : Key} {event : Event} {forced : Bool} {processId : PID}
    (mem : (key, event, next, forced) ∈ config.taggedSteps) (kind : key = .own processId ∨ key = .handle processId) :
    Able config key.actor := by
  obtain ⟨state, tasks, finished, rfl⟩ := Config.Reachable.running mem
  rcases kind with rfl | rfl
  · obtain ⟨task, inside, own⟩ := (tagged_task mem).1 processId rfl
    exact ⟨task, inside, .inl own⟩
  · obtain ⟨task, inside, queued⟩ := (tagged_task mem).2.2 processId rfl
    exact ⟨task, inside, queued⟩

/-- Freshness reads only the state and the processes' pids. -/
theorem tasksFresh_of_pids {state : State} {tasks tasks' : List (PID × Task Term)}
    (pids : tasks.map (·.1) = tasks'.map (·.1)) (fresh : TasksFresh state tasks') : TasksFresh state tasks := by
  have back : ∀ entry ∈ tasks, ∃ entry' ∈ tasks', entry'.1 = entry.1 := fun entry inside => by
    have : entry.1 ∈ tasks'.map (·.1) := by rw [← pids]; exact List.mem_map_of_mem inside
    exact List.mem_map.mp this
  obtain ⟨distinct, alive, children, dead⟩ := fresh
  refine ⟨?_, fun entry inside => ?_, fun entry inside entry' inside' index fewer => ?_, fun entry inside => ?_⟩
  · have : (tasks'.map (·.1)).Pairwise (· ≠ ·) := List.pairwise_map.mpr distinct
    rw [← pids] at this
    exact List.pairwise_map.mp this
  · obtain ⟨other, insideO, same⟩ := back entry inside
    rw [← same]
    exact alive other insideO
  · obtain ⟨other, insideO, same⟩ := back entry inside
    obtain ⟨other', insideO', same'⟩ := back entry' inside'
    rw [← same, ← same']
    exact children other insideO other' insideO' index (by rw [same]; exact fewer)
  · obtain ⟨other, insideO, same⟩ := back entry inside
    rw [← same]
    exact dead other insideO

/-- A configuration below a fresh one is fresh. -/
theorem fresh_of_below {counts : Counts} {config config' : Config Term} (below : ConfigBelow counts config config')
    (fresh : config'.Fresh) : config.Fresh := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩
  · exact absurd below id
  rcases config' with _ | ⟨state', tasks', finished', exhausted'⟩
  · exact absurd below id
  obtain ⟨rfl, tasksBelow, -, -⟩ := below
  exact tasksFresh_of_pids (pids_of_rel (first := fun entry : PID × Task Term => entry.1)
    (second := fun entry : PID × Task Term => entry.1) tasksBelow) fresh

/-- No process of a configuration with turns left waits forever yet. -/
theorem busy_of_unspent {config : Config Term} (unspent : config.unspent = true) :
    ∀ entry ∈ config.tasks, entry.2.idle = false := by
  intro entry inside
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩
  · simp [Config.tasks] at inside
  simp only [Config.unspent, Kernel.all_eq, List.all_eq_true] at unspent
  have := unspent _ inside
  simp only [Task.unspent, Bool.and_eq_true, Bool.not_eq_true'] at this
  exact this.1

/-- No process of a trail's configuration waits forever yet. -/
theorem Trail.busy (trail : Trail) (n : Nat) : ∀ entry ∈ (trail.config n).tasks, entry.2.idle = false :=
  busy_of_unspent (trail.unspent n)

/-- A process waiting forever, but not yet, has its own step, and no choice. -/
theorem _root_.Lynx.Concurrent.Kernel.Task.WaitsForever.own_ne_nil {state : State} {processId : PID} {task : Task Term}
    (forever : task.WaitsForever) (busy : task.idle = false) :
    task.own state processId ≠ [] ∧ task.choices state processId = [] := by
  refine ⟨?_, forever.choices⟩
  rcases forever with @⟨β, finish, loop, next, wait, waits⟩
  rcases waits with rfl | rfl
  · simp [Task.own, State.request]
  · simp [Task.idle] at busy

/-- An actor able in a configuration above a trail's is enabled in the trail's. -/
theorem enables_of_below {elapsed : PID → Nat → Nat} {slack : Nat} {config shadow : Config Term}
    (below : ConfigBelow (.above slack) config shadow) (reachable : shadow.Reachable elapsed) (unspent : config.unspent = true) {actor : Actor}
    (able : Able shadow actor) : config.Enables actor := by
  have busy := busy_of_unspent unspent
  have fresh := fresh_of_below below reachable.2
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩
  · exact absurd below id
  rcases shadow with _ | ⟨state', tasks', finished', exhausted'⟩
  · exact absurd below id
  obtain ⟨rfl, tasksBelow, rfl, rfl⟩ := below
  have distinctT : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1 := fresh.1
  cases exhausted' with
  | true => cases actor <;> simp [Able] at able
  | false =>
    exact (able_below tasksBelow busy able).enables fun s t f same => by
      simp only [Config.running.injEq] at same
      obtain ⟨-, rfl, -⟩ := same
      exact distinctT

/-- A step of a trail's configuration with the actor of a forced step of a
process, or of its handling of a signal, of one above it, has the same key. -/
theorem key_of_actor {elapsed : PID → Nat → Nat} {slack : Nat} {config shadow : Config Term}
    (below : ConfigBelow (.above slack) config shadow) (reachable : shadow.Reachable elapsed) {key keyT : Key} {event eventT : Event} {next nextT : Config Term} {forcedT : Bool}
    {processId : PID} (mem : (key, event, next, true) ∈ shadow.taggedSteps)
    (kind : key = .own processId ∨ key = .handle processId)
    (memT : (keyT, eventT, nextT, forcedT) ∈ config.taggedSteps) (same : keyT.actor = key.actor) : keyT = key := by
  rcases kind with rfl | rfl
  · cases keyT with
    | own other => simp only [Key.actor, Actor.own.injEq] at same; rw [same]
    | choose other index =>
      simp only [Key.actor, Actor.own.injEq] at same
      subst same
      exfalso
      obtain ⟨state, tasks, finished, rfl⟩ := Config.Reachable.running memT
      obtain ⟨state', tasks', finished', rfl⟩ := Config.Reachable.running mem
      obtain ⟨rfl, tasksBelow, rfl, -⟩ := below
      obtain ⟨taskT, insideT, choices⟩ := (tagged_task memT).2.1 _ _ rfl
      obtain ⟨taskS, insideS, own⟩ := (tagged_task mem).1 _ rfl
      obtain ⟨⟨other, taskS'⟩, insideS', rfl, belowT⟩ := ListRel.mem tasksBelow _ insideT
      have := lookup_of_mem reachable.2.1 insideS'
      rw [lookup_of_mem reachable.2.1 insideS] at this
      cases this
      cases belowT with
      | @same β computation finish wait loop loop' loops =>
        cases wait with
        | none => simp [Task.choices] at choices
        | some w => simp [Task.own] at own
      | idle waits =>
        rcases waits with rfl | rfl <;> simp_all [Task.choices, Kernel.map_eq]
    | _ => simp [Key.actor] at same
  · cases keyT <;> simp_all [Key.actor]

section Moves

variable {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)}
    {rootsR : Nat → List (PID × Task Term)} {fixed : Fixed} {computation : Result Term}
    {base : Nat → Config Term × Hist} {seen : Std.HashMap Canonical.Key Nat}
    {keys : List (Config Term × List Actor × List Edge)} {trail : Trail} {micro : Nat → Micro}

/-- Moves take each step of the trail from where they stand. -/
theorem Micro.hits (setting : Setting elapsed roots rootsR fixed computation base seen keys)
    (valid : ∀ i, (micro i).Valid trail elapsed rootsR fixed base seen)
    (moves : ∀ i, Moves trail elapsed roots fixed seen keys i (micro i) (micro (i + 1)))
    {start step : Nat} (le : (micro start).n ≤ step) :
    ∃ i, start ≤ i ∧ (micro i).n = step ∧ (micro (i + 1)).n = step + 1 := by
  obtain ⟨j, big⟩ := Micro.n_unbounded setting valid moves (step + 1)
  have claim : ∀ d, step < (micro (start + d)).n →
      ∃ i, start ≤ i ∧ (micro i).n = step ∧ (micro (i + 1)).n = step + 1 := by
    intro d
    induction d with
    | zero => intro more; simp only [Nat.add_zero] at more; omega
    | succ d ih =>
      intro more
      have more' : step < (micro (start + d + 1)).n := more
      by_cases earlier : step < (micro (start + d)).n
      · exact ih earlier
      · refine ⟨start + d, by omega, ?_, ?_⟩ <;> rcases Micro.n_succ moves (start + d) with same | same <;> omega
  by_cases after : start ≤ j
  · obtain ⟨d, rfl⟩ : ∃ d, j = start + d := ⟨j - start, by omega⟩
    exact claim d (by omega)
  · have := Micro.n_mono moves (show j ≤ start by omega)
    omega

/-- The first forced step pending is not kept forever: fairness takes its
actor, which only its key has. -/
theorem Micro.not_kept_forever (setting : Setting elapsed roots rootsR fixed computation base seen keys)
    (valid : ∀ i, (micro i).Valid trail elapsed rootsR fixed base seen)
    (moves : ∀ i, Moves trail elapsed roots fixed seen keys i (micro i) (micro (i + 1)))
    (fair : ∀ actor start, (∀ k, start ≤ k → (trail.config k).Enables actor) →
      ∃ k, start ≤ k ∧ (trail.event k).actor = actor) (start : Nat) :
    ¬ ∀ i, start ≤ i → HeadKept trail (micro i) (micro (i + 1)) := by
  intro kept
  obtain ⟨first, rest₀, -, -, same₀, -⟩ := kept start (Nat.le_refl _)
  have headed : ∀ i, start ≤ i → ∃ pend rest, (micro i).pends = pend :: rest ∧ pend.key = first.key := by
    intro i le
    induction le with
    | refl => exact ⟨first, rest₀, same₀, rfl⟩
    | @step m le ih =>
      obtain ⟨pend, rest, same, key⟩ := ih
      obtain ⟨pend₁, rest₁, pend', rest', same₁, same', key', -⟩ := kept m le
      rw [same] at same₁
      obtain ⟨rfl, rfl⟩ := List.cons.inj same₁
      exact ⟨pend', rest', same', key'.trans key⟩
  have reachableAt : ∀ i, (micro i).shadow.1.Reachable elapsed := fun i =>
    ((valid i).1.shadowPath.steps.ready (setting.readyBase _)).1
  have forcedAt : ∀ i, start ≤ i → ∃ event next processId,
      (first.key, event, next, true) ∈ (micro i).shadow.1.taggedSteps ∧
        (first.key = .own processId ∨ first.key = .handle processId) := by
    intro i le
    obtain ⟨pend, rest, same, key⟩ := headed i le
    have chain := (valid i).1.pending
    rw [same] at chain
    cases chain with
    | forced kind mem _ _ => exact ⟨_, _, _, key ▸ mem, key ▸ kind⟩
  have enabled : ∀ k, (micro start).n ≤ k → (trail.config k).Enables first.key.actor := by
    intro k le
    obtain ⟨i, le', rfl, -⟩ := Micro.hits setting valid moves le
    obtain ⟨event, next, processId, mem, kind⟩ := forcedAt i le'
    exact enables_of_below (valid i).1.below (reachableAt i) (trail.unspent _) (able_of_tagged mem kind)
  obtain ⟨k, le, taken⟩ := fair _ _ enabled
  obtain ⟨i, le', atK, nextK⟩ := Micro.hits setting valid moves le
  obtain ⟨pend₁, rest₁, -, -, same₁, -, -, differ⟩ := kept i le'
  obtain ⟨pend, rest, same, key⟩ := headed i le'
  rw [same] at same₁
  obtain ⟨rfl, rfl⟩ := List.cons.inj same₁
  apply differ (by omega)
  obtain ⟨event, next, processId, mem, kind⟩ := forcedAt i le'
  obtain ⟨forcedT, memT⟩ := trail.tagged (micro i).n
  have below := (valid i).1.below
  rw [key]
  exact (key_of_actor below (reachableAt i) mem kind memT (by rw [← tagged_actor memT, atK, taken])).symm

end Moves

end Lynx.Concurrent.Kernel.Closure

/-! ## What forced steps pending become

What the forced steps pending eventually are: none ends a client that
runs without starting its next turn, or starts that turn, and each was added
after any given move. -/

namespace Lynx.Concurrent.Kernel.Closure

open Lynx

/-- The last forced step pending added before move `tag`, at `index`. -/
def LastOld (tag : Nat) (pends : List Pend) (index : Nat) : Prop :=
  ∃ (before : List Pend) (pend : Pend) (after : List Pend), pends = before ++ pend :: after ∧ before.length = index ∧
    pend.tag < tag ∧ ∀ pend' ∈ after, tag ≤ pend'.tag

theorem LastOld.of_mem {tag : Nat} : ∀ {pends : List Pend}, (∃ pend ∈ pends, pend.tag < tag) →
    ∃ index, LastOld tag pends index
  | [], ⟨_, inside, _⟩ => by cases inside
  | pend :: rest, ⟨pend', inside, old⟩ => by
    by_cases later : ∃ pend'' ∈ rest, pend''.tag < tag
    · obtain ⟨index, before, last, after, same, length, old', newer⟩ := LastOld.of_mem later
      exact ⟨index + 1, pend :: before, last, after, by rw [same]; rfl, by simp [length], old', newer⟩
    · simp only [not_exists, not_and, Nat.not_lt] at later
      rcases List.mem_cons.mp inside with rfl | inside
      · exact ⟨0, [], pend', rest, rfl, rfl, old, later⟩
      · exact absurd old (Nat.not_lt.mpr (later _ inside))

/-- How a step pushed through forced steps pending moves the last one added
before a move: it is gone with all those before it, or it moves no later, and
earlier unless the first is kept. -/
theorem Pushed.lastOld {key : Key} {popped : Bool} {pends pends' : List Pend} (pushed : Pushed key popped pends pends')
    {tag index : Nat} (old : LastOld tag pends index) :
    (∀ pend ∈ pends', tag ≤ pend.tag) ∨ ∃ index', index' ≤ index ∧ LastOld tag pends' index' ∧
      (index' < index ∨ ∃ pend rest pend' rest', pends = pend :: rest ∧ pends' = pend' :: rest' ∧ pend.key ≠ key ∧
        pend'.key = pend.key) := by
  induction pushed generalizing index with
  | nil =>
    obtain ⟨before, pend, after, same, -⟩ := old
    simp at same
  | @pop pend rest key' =>
    obtain ⟨before, last, after, same, length, older, newer⟩ := old
    cases before with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      exact .inl newer
    | cons first others =>
      simp only [List.cons_append, List.cons.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      simp only [List.length_cons] at length
      exact .inr ⟨others.length, by omega, ⟨others, last, after, rfl, rfl, older, newer⟩, .inl (by omega)⟩
  | @keep pend pend' rest rest' popped' differ key' tag' _ _ pushed' ih =>
    obtain ⟨before, last, after, same, length, older, newer⟩ := old
    cases before with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      refine .inr ⟨0, by omega, ⟨[], pend', rest', rfl, rfl, by rw [tag']; exact older, fun q inside => ?_⟩,
        .inr ⟨pend, rest, pend', rest', rfl, rfl, differ, key'⟩⟩
      obtain ⟨q', inside', -, same, -⟩ := pushed'.kept q inside
      rw [← same]; exact newer q' inside'
    | cons first others =>
      simp only [List.cons_append, List.cons.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      rcases ih ⟨others, last, after, rfl, rfl, older, newer⟩ with fresh | ⟨index', le, old', -⟩
      · by_cases oldHead : pend'.tag < tag
        · exact .inr ⟨0, by simp at length; omega, ⟨[], pend', rest', rfl, rfl, oldHead, fresh⟩,
            .inl (by simp at length; omega)⟩
        · refine .inl fun q inside => ?_
          rcases List.mem_cons.mp inside with rfl | inside
          · omega
          · exact fresh q inside
      · obtain ⟨before', last', after', same', length', older', newer'⟩ := old'
        refine .inr ⟨index' + 1, by simp at length; omega,
          ⟨pend' :: before', last', after', by rw [same']; rfl, by simp [length'], older', newer'⟩,
          .inr ⟨pend, others ++ last :: after, pend', rest', rfl, rfl, differ, key'⟩⟩
  | @drop pend rest rest' popped' differ pushed' ih =>
    obtain ⟨before, last, after, same, length, older, newer⟩ := old
    cases before with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      refine .inl fun q inside => ?_
      obtain ⟨q', inside', -, same, -⟩ := pushed'.kept q inside
      rw [← same]; exact newer q' inside'
    | cons first others =>
      simp only [List.cons_append, List.cons.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      rcases ih ⟨others, last, after, rfl, rfl, older, newer⟩ with fresh | ⟨index', le, old', -⟩
      · exact .inl fresh
      · exact .inr ⟨index', by simp at length; omega, old', .inl (by simp at length; omega)⟩

theorem LastOld.append {tag index : Nat} {pends : List Pend} (old : LastOld tag pends index) {more : List Pend}
    (newer : ∀ pend ∈ more, tag ≤ pend.tag) : LastOld tag (pends ++ more) index := by
  obtain ⟨before, last, after, rfl, length, older, newer'⟩ := old
  refine ⟨before, last, after ++ more, by simp, length, older, fun q inside => ?_⟩
  rcases List.mem_append.mp inside with inside | inside
  · exact newer' q inside
  · exact newer q inside

section Moves

variable {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)}
    {rootsR : Nat → List (PID × Task Term)} {fixed : Fixed} {computation : Result Term}
    {base : Nat → Config Term × Hist} {seen : Std.HashMap Canonical.Key Nat}
    {keys : List (Config Term × List Actor × List Edge)} {trail : Trail} {micro : Nat → Micro}

/-- After the move `tag`, every forced step pending was eventually added by a
later one. -/
theorem Micro.flush (setting : Setting elapsed roots rootsR fixed computation base seen keys)
    (valid : ∀ i, (micro i).Valid trail elapsed rootsR fixed base seen)
    (moves : ∀ i, Moves trail elapsed roots fixed seen keys i (micro i) (micro (i + 1)))
    (fair : ∀ actor start, (∀ k, start ≤ k → (trail.config k).Enables actor) →
      ∃ k, start ≤ k ∧ (trail.event k).actor = actor) (tag : Nat) :
    ∃ settled, ∀ i, settled ≤ i → ∀ pend ∈ (micro i).pends, tag ≤ pend.tag := by
  -- Each forced step pending after a move was pending before it, or added by it.
  have origin : ∀ i, ∀ pend' ∈ (micro (i + 1)).pends,
      (∃ pend ∈ (micro i).pends, pend.tag = pend'.tag) ∨ pend'.tag = i := by
    intro i pend' inside
    obtain ⟨-, ⟨-, -, -, edge, more, -, same, newPends, -⟩ | ⟨-, -, -, -, pushed, -⟩ |
      ⟨-, edge, pends', more, -, pushed, same, newPends, -⟩⟩ := moves i
    · rw [same] at inside
      rcases List.mem_append.mp inside with old | new
      · exact .inl ⟨pend', old, rfl⟩
      · exact .inr (newPends pend' new).1
    · obtain ⟨pend, inside', -, tagged, -⟩ := pushed.kept pend' inside
      exact .inl ⟨pend, inside', tagged⟩
    · rw [same] at inside
      rcases List.mem_append.mp inside with old | new
      · obtain ⟨pend, inside', -, tagged, -⟩ := pushed.kept pend' old
        exact .inl ⟨pend, inside', tagged⟩
      · exact .inr (newPends pend' new).1
  have stays : ∀ i, tag ≤ i → (∀ pend ∈ (micro i).pends, tag ≤ pend.tag) →
      ∀ pend ∈ (micro (i + 1)).pends, tag ≤ pend.tag := by
    intro i le newer pend inside
    rcases origin i pend inside with ⟨pend', inside', same⟩ | same
    · rw [← same]; exact newer pend' inside'
    · omega
  have vanish := marks_vanish (fun i index => LastOld tag (micro i).pends index)
    (fun i => HeadKept trail (micro i) (micro (i + 1)))
    (Micro.not_kept_forever setting valid moves fair) tag (by
      intro i le index old
      have newer : ∀ edge more, NewPends i (micro i).ρ edge more → ∀ pend ∈ more, tag ≤ pend.tag :=
        fun edge more newPends pend inside => by rw [(newPends pend inside).1]; exact le
      obtain ⟨-, ⟨same, -, -, edge, more, -, sameP, newPends, -⟩ | ⟨same, -, -, -, pushed, -⟩ |
        ⟨same, edge, pends', more, -, pushed, sameP, newPends, -⟩⟩ := moves i
      · refine .inr ⟨index, Nat.le_refl _, by rw [sameP]; exact old.append (newer edge more newPends), .inr ?_⟩
        obtain ⟨before, last, after, sameO, -⟩ := old
        cases before with
        | nil =>
          exact ⟨last, after, last, after ++ more, sameO, by rw [sameP, sameO]; rfl, rfl, fun next => by omega⟩
        | cons first others =>
          exact ⟨first, others ++ last :: after, first, others ++ last :: after ++ more, sameO,
            by rw [sameP, sameO]; simp, rfl, fun next => by omega⟩
      · rcases pushed.lastOld old with fresh | ⟨index', le', old', less | ⟨pend, rest, pend', rest', a, b, c, d⟩⟩
        · refine .inl fun index' old'' => ?_
          obtain ⟨before, last, after, sameO, -, older, -⟩ := old''
          · have := fresh last (by rw [sameO]; simp)
            omega
        · exact .inr ⟨index', le', old', .inl less⟩
        · exact .inr ⟨index', le', old', .inr ⟨pend, rest, pend', rest', a, b, d.symm ▸ rfl, fun _ => c⟩⟩
      · rcases pushed.lastOld old with fresh | ⟨index', le', old', less | ⟨pend, rest, pend', rest', a, b, c, d⟩⟩
        · refine .inl fun index' old'' => ?_
          obtain ⟨before, last, after, sameO, -, older, -⟩ := old''
          rw [sameP] at sameO
          have inside : last ∈ pends' ++ more := by rw [sameO]; simp
          rcases List.mem_append.mp inside with inside | inside
          · have := fresh last inside; omega
          · have := newer edge more newPends last inside; omega
        · exact .inr ⟨index', le', by rw [sameP]; exact old'.append (newer edge more newPends), .inl less⟩
        · refine .inr ⟨index', le', by rw [sameP]; exact old'.append (newer edge more newPends),
            .inr ⟨pend, rest, pend', rest' ++ more, a, by rw [sameP, b]; rfl, d, fun _ => c⟩⟩)
  by_cases marked : ∃ index, LastOld tag (micro tag).pends index
  · obtain ⟨index, old⟩ := marked
    obtain ⟨k, le, gone⟩ := vanish tag (Nat.le_refl _) index old
    refine ⟨k, fun i le' => ?_⟩
    induction le' with
    | refl =>
      intro pend inside
      apply Classical.byContradiction
      intro older
      obtain ⟨index', old'⟩ := LastOld.of_mem ⟨pend, inside, Nat.lt_of_not_le older⟩
      exact gone index' old'
    | @step m le' ih => exact stays m (Nat.le_trans le le') ih
  · refine ⟨tag, fun i le' => ?_⟩
    induction le' with
    | refl =>
      intro pend inside
      apply Classical.byContradiction
      intro older
      exact marked (LastOld.of_mem ⟨pend, inside, Nat.lt_of_not_le older⟩)
    | @step m le' ih => exact stays m le' ih

/-- No forced step pending ends a process that runs along the moves, nor
starts its next turn with an argument `select` does not pick, when the trail
does not start it so. -/
theorem Micro.no_stops (setting : Setting elapsed roots rootsR fixed computation base seen keys)
    (valid : ∀ i, (micro i).Valid trail elapsed rootsR fixed base seen)
    (moves : ∀ i, Moves trail elapsed roots fixed seen keys i (micro i) (micro (i + 1)))
    (fair : ∀ actor start, (∀ k, start ≤ k → (trail.config k).Enables actor) →
      ∃ k, start ≤ k ∧ (trail.event k).actor = actor) {select : Term → Bool} {processId : PID} {start : Nat}
    (runs : ∀ i, start ≤ i → (micro i).shadow.1.Runs processId)
    (waits : ∀ i, start ≤ i → (trail.event (micro i).n).iterates processId = true →
      (trail.event (micro i).n).marks select = true) :
    ∀ i, start ≤ i → ∀ index, ¬ Stops select (micro i).shadow.1 (micro i).pends processId index := by
  have step : ∀ i, start ≤ i → ∀ index, Stops select (micro i).shadow.1 (micro i).pends processId index →
      ∃ index', index' ≤ index ∧ Stops select (micro (i + 1)).shadow.1 (micro (i + 1)).pends processId index' ∧
        (index' < index ∨ HeadKept trail (micro i) (micro (i + 1))) := by
    intro i le index stops
    rcases (moves i).1 select processId index stops (runs (i + 1) (by omega)) with ⟨-, iterates, unmarked⟩ | moved
    · rw [waits i le iterates] at unmarked; cases unmarked
    · exact moved
  intro i le index stops
  obtain ⟨k, le', gone⟩ := marks_vanish (fun i index => Stops select (micro i).shadow.1 (micro i).pends processId index)
    (fun i => HeadKept trail (micro i) (micro (i + 1))) (Micro.not_kept_forever setting valid moves fair) start
    (fun i le index stops => .inr (step i le index stops)) i le index stops
  have persists : ∀ k, i ≤ k → ∃ index, Stops select (micro k).shadow.1 (micro k).pends processId index := by
    intro k le''
    induction le'' with
    | refl => exact ⟨index, stops⟩
    | @step m le'' ih =>
      obtain ⟨index', stops'⟩ := ih
      obtain ⟨index'', -, stops'', -⟩ := step m (Nat.le_trans le le'') index' stops'
      exact ⟨index'', stops''⟩
  obtain ⟨index', stops'⟩ := persists k le'
  exact gone index' stops'

end Moves

end Lynx.Concurrent.Kernel.Closure

/-! ## Enabled actors

An actor able at a key, renamed, is enabled in the trail where a stage
covers it, unless a forced step pending is its process's. -/

namespace Lynx.Concurrent.Kernel.Closure

-- Keys compare and hash terms as written.
attribute [local instance] Lynx.Term.decEqWritten Lynx.Term.hashableWritten
attribute [local instance high] Kernel.pidBEq
open Lynx

/-- Forced steps start no process. -/
theorem PendingChain.runs_back {elapsed : PID → Nat → Nat} {first last : Config Term} {pends : List Pend}
    (pending : PendingChain first pends last) (reachable : first.Reachable elapsed) {processId : PID}
    (runs : last.Runs processId) : first.Runs processId := by
  induction pending with
  | nil => exact runs
  | @forced config next last pend rest processF kind mem busy rest' ih =>
    have reachable' := reachable.step (Config.step_of_stepOf (reachable.stepOf mem))
    obtain ⟨task', inside'⟩ := ih reachable' runs
    obtain ⟨state, tasks, finished, rfl⟩ := Config.Reachable.running mem
    obtain ⟨_, _, task, _, -, -, lookup, -, rfl, -⟩ := Config.alone_forced_next reachable mem kind
    by_cases differ : processId = processF
    · subst differ
      exact ⟨task, mem_of_klookup lookup⟩
    · have found := klookup_of_mem reachable'.2.1 inside'
      rw [lookup_rewriteTask differ (fun _ entry mem => by
        simp only [List.mem_singleton] at mem; subst mem; exact Ne.symm differ)] at found
      exact ⟨task', mem_of_klookup found⟩

/-- An actor able after forced steps pending, none of them its, is able before them. -/
theorem PendingChain.able_back {elapsed : PID → Nat → Nat} {first last : Config Term} {pends : List Pend}
    (pending : PendingChain first pends last) (reachable : first.Reachable elapsed) {actor : Actor}
    (others : ∀ pend ∈ pends, ∀ processId, (actor = .own processId → pend.key ≠ .own processId ∧
      pend.key ≠ .handle processId) ∧ (actor = .handle processId → pend.key ≠ .handle processId))
    (able : Able last actor) : Able first actor := by
  induction pending with
  | nil => exact able
  | @forced config next last pend rest processF kind mem busy rest' ih =>
    have reachable' := reachable.step (Config.step_of_stepOf (reachable.stepOf mem))
    have able' := ih reachable' (fun pend' inside => others pend' (List.mem_cons_of_mem _ inside)) able
    refine Lynx.Concurrent.Kernel.Closure.able_back reachable mem kind able' fun processId =>
      ⟨fun own same => ?_, fun handle => ?_⟩
    · subst same
      obtain ⟨notOwn, notHandle⟩ := (others pend (List.mem_cons_self ..) processId).1 own
      rcases kind with key | key
      · exact notOwn key
      · exact notHandle key
    · exact (others pend (List.mem_cons_self ..) processId).2 handle

/-- A process of a configuration below another waits forever where it does. -/
theorem forever_of_below {counts : Counts} {config shadow : Config Term} (below : ConfigBelow counts config shadow)
    {processId : PID} {task : Task Term} (inside : (processId, task) ∈ shadow.tasks) (forever : task.WaitsForever) :
    ∃ task', (processId, task') ∈ config.tasks ∧ task'.WaitsForever := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩
  · exact absurd below id
  rcases shadow with _ | ⟨state', tasks', finished', exhausted'⟩
  · exact absurd below id
  obtain ⟨-, tasksBelow, -, -⟩ := below
  obtain ⟨⟨other, taskT⟩, insideT, rfl, belowT⟩ := ListRel.mem' tasksBelow _ inside
  refine ⟨taskT, insideT, ?_⟩
  cases belowT with
  | same => cases forever with | mk waits => exact .mk waits
  | idle waits => exact .mk waits

/-- A process of a trail's configuration that waits forever starts to. -/
theorem enables_of_forever {elapsed : PID → Nat → Nat} {slack : Nat} {config shadow : Config Term}
    (below : ConfigBelow (.above slack) config shadow) (unspent : config.unspent = true)
    (running : ∃ state tasks finished, config = .running state tasks finished false)
    (reachable : shadow.Reachable elapsed)
    {processId : PID} {task : Task Term} (inside : (processId, task) ∈ shadow.tasks) (forever : task.WaitsForever) :
    config.Enables (.own processId) := by
  have busy := busy_of_unspent unspent
  have fresh := fresh_of_below below reachable.2
  obtain ⟨taskT, insideT, foreverT⟩ := forever_of_below below inside forever
  obtain ⟨state, tasks, finished, rfl⟩ := running
  exact (enables_of_task fresh.1 insideT).1 (foreverT.own_ne_nil (busy _ insideT)).1

/-- An actor able at a stage's key, renamed, is enabled in the trail, unless a
forced step pending is its process's. -/
theorem Micro.enables {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)}
    {rootsR : Nat → List (PID × Task Term)} {fixed : Fixed} {computation : Result Term}
    {base : Nat → Config Term × Hist} {seen : Std.HashMap Canonical.Key Nat}
    {keys : List (Config Term × List Actor × List Edge)}
    (setting : Setting elapsed roots rootsR fixed computation base seen keys) {trail : Trail}
    {s : Micro} (valid : s.Valid trail elapsed rootsR fixed base seen) {configK : Config Term} {histK : Hist}
    (rebuilt : configOf elapsed roots s.key = some (configK, histK)) {actor : Actor}
    (member : actor ∈ able configK.taggedSteps)
    (others : ∀ pend ∈ s.pends, ∀ processId, (actor.rename s.ρ = .own processId → pend.key ≠ .own processId ∧
      pend.key ≠ .handle processId) ∧ (actor.rename s.ρ = .handle processId → pend.key ≠ .handle processId)) :
    (trail.config s.n).Enables (actor.rename s.ρ) := by
  obtain ⟨stage, -⟩ := valid
  have readyS := stage.shadowPath.steps.ready (setting.readyBase _)
  obtain ⟨ableC, -⟩ := able_of_covered setting.ignores setting.rooted (setting.rootsBelow s.turns)
    (setting.rootsChoose s.turns) stage.coveredAt rebuilt
  have runningT : ∃ state tasks finished, trail.config s.n = .running state tasks finished false := by
    obtain ⟨forced, mem⟩ := trail.tagged s.n
    exact Config.Reachable.running mem
  by_cases forever : ∃ processId task, actor.rename s.ρ = .own processId ∧ (processId, task) ∈ s.covered.1.tasks ∧
      task.WaitsForever
  · obtain ⟨processId, task, own, inside, forever⟩ := forever
    obtain ⟨task₀, inside₀⟩ := stage.pending.runs_back readyS.1 ⟨task, inside⟩
    have same := stage.pending.task_other readyS.1 (fun pend mem => (others pend mem processId).1 own) inside₀ inside
    rw [own]
    exact enables_of_forever stage.below (trail.unspent _) runningT readyS.1 inside₀ (same ▸ forever)
  have able := ableC actor member fun processId own state tasks finished task same inside forever' =>
    forever ⟨s.ρ.name processId, task, by rw [own]; rfl, by rw [same]; exact inside, forever'⟩
  exact enables_of_below stage.below readyS.1 (trail.unspent _) (stage.pending.able_back readyS.1 others able)

end Lynx.Concurrent.Kernel.Closure
