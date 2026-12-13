module

public import Lynx.Concurrent.Closure.Core
import Lynx.Concurrent.Turns
import Std.Data.HashSet
import all Lynx.Concurrent.Memo
import all Lynx.Concurrent.Canonical
import all Lynx.Concurrent.Rename
import all Lynx.Concurrent.Turns
import all Lynx.Concurrent.Sleep
import all Lynx.Concurrent.Diamond
import all Lynx.Concurrent.Elapsed
import all Lynx.Concurrent.Forced
import all Lynx.Concurrent.TaskPerm
import Lynx.Concurrent.Equivariant
import all Lynx.Concurrent.Closure.Core

/-! What a closed set of keys proves of every run (`closed_sound`,
`closed_sound_uncanceled`), from the search and the relations of
`Lynx.Concurrent.Closure.Core`: the steps the search takes alone are forced
steps, which every other step commutes with or absorbs
(`Lynx/Concurrent/Forced.lean`). -/

namespace Lynx.Concurrent.Closure

universe u v

-- Keys compare and hash terms as written.
attribute [local instance] Lynx.Term.decEqWritten Lynx.Term.hashableWritten

open Lynx

theorem Config.Ready.perm {elapsed : PID → Nat → Nat} {state : State} {tasks tasks' : List (PID × Task Term)}
    {finished : Option (Except Exception Term)} {exhausted : Bool}
    (ready : (Config.running state tasks finished exhausted).Ready elapsed) (perm : tasks.Perm tasks') :
    (Config.running state tasks' finished exhausted).Ready elapsed :=
  ⟨Config.Reachable.perm ready.1 perm, ready.2.1, ready.2.2⟩

/-- What every configuration a run reaches satisfies holds at its end. -/
theorem Config.Ready.run' {elapsed : PID → Nat → Nat} {config last : Config α} {events : List Event}
    (ready : config.Ready elapsed) (run : Run config events last) : last.Ready elapsed := by
  induction run with
  | refl => exact ready
  | step step _ ih => exact ih (ready.step step)

/-- A step of a configuration that tracks another: the step the other takes
alike, tracked with one less turn of slack, or a process waiting forever
starting to wait, which the other need not take. -/
theorem Tracks.step {elapsed : PID → Nat → Nat} {rootsR : List (PID × Task Term)} {fixed : Fixed}
    (ghosts : GhostsFit elapsed rootsR fixed) {ρ : Renaming} {slack : Nat} {state : State}
    {tasks : List (PID × Task Term)} {finished : Option (Except Exception Term)} {hist : Hist}
    {tasksX : List (PID × Task Term)} {stateD : State} {tasksD : List (PID × Task Term)}
    {finishedD : Option (Except Exception Term)} {histD : Hist}
    (tracks : Tracks elapsed rootsR fixed ρ (slack + 1) state tasks finished hist tasksX stateD tasksD finishedD histD)
    (timersD : stateD.RefsSorted)
    {key : Key} {event : Event} {next : Config Term} {forced : Bool}
    (mem : (key, event, next, forced) ∈ (Config.running state tasks finished false).taggedSteps)
    (runs : ∀ keyD eventD nextD forcedD, (keyD, eventD, nextD, forcedD) ∈
      (Config.running stateD tasksD finishedD false).taggedSteps → key = renameKey ρ keyD →
        ∃ state' tasks' finished', nextD = .running state' tasks' finished' false) :
    (∃ keyD eventD nextD forcedD, (keyD, eventD, nextD, forcedD) ∈
        (Config.running stateD tasksD finishedD false).taggedSteps ∧ key = renameKey ρ keyD ∧
      ∃ state' tasks' finished' tasksX' stateD' tasksD' finishedD', next = .running state' tasks' finished' false ∧
        nextD = .running stateD' tasksD' finishedD' false ∧
        Tracks elapsed rootsR fixed ρ slack state' tasks' finished' (hist.step state tasks key event fixed.fresh)
          tasksX' stateD' tasksD' finishedD' (histD.step stateD tasksD keyD eventD fixed.fresh)) ∨
    (∃ processId task, key = .own processId ∧ (processId, task) ∈ tasks ∧ task.WaitsForever ∧
      ∃ tasks', next = .running state tasks' finished false ∧
        Tracks elapsed rootsR fixed ρ slack state tasks' finished (hist.step state tasks key event fixed.fresh)
          tasksX stateD tasksD finishedD histD) := by
  have reachable := tracks.reachable
  have step := Config.step_of_stepOf (reachable.stepOf mem)
  have reachable' := reachable.step step
  have within : state.elapsed = elapsed := reachable.1.1.2.1
  have distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1 := reachable.2.1
  obtain ⟨state', tasks', finished', exhausted', rfl⟩ : ∃ state' tasks' finished' exhausted',
      next = .running state' tasks' finished' exhausted' := Config.successors_running (event, next) step
  have distinctNext : (Config.running state' tasks' finished' exhausted').distinctTasks = true :=
    distinctTasks_of_pairwise reachable'.2.1
  have explained' := Explained.step tracks.explained within ghosts.templates distinct mem distinctNext
  have pidsX := pids_of_rel (first := fun entry : PID × Task Term => entry.1)
    (second := fun entry : PID × Task Term => entry.1) tracks.below
  have distinctX : tasksX.Pairwise fun entry entry' => entry.1 ≠ entry'.1 := by
    have mapped := List.pairwise_map.mpr distinct
    rw [pidsX] at mapped
    exact List.pairwise_map.mp mapped
  have distinctD := distinct_of_renamed tracks.renamed distinctX
  rcases taggedStep_below tracks.below (Counts.Steps.slack slack) reachable.1.2.1 mem with
    ⟨nextX, forcedX, memX, belowNext, ownsX⟩ | ⟨processId, task, rfl, inside, forever, rfl, belowNext⟩
  · -- The step above, and the step of the configuration tracked it renames.
    have related := taggedSteps_rename ρ stateD tracks.fitsD timersD tracks.aliveD tracks.renamed tracks.finishes
    rw [← tracks.stateRenamed] at related
    obtain ⟨⟨keyD, eventD, nextD, forcedD⟩, memD, sameKey, renamedNext, -⟩ := PermRel.mem' related _ memX
    simp only at sameKey renamedNext
    subst sameKey
    have stepD := Config.step_of_stepOf (Config.stepOf_of_tagged distinctD memD)
    obtain ⟨stateD', tasksD', finishedD', rfl⟩ := runs _ _ _ _ memD rfl
    rcases nextX with _ | ⟨stateX', tasksX', finishedX', exhaustedX'⟩
    · exact absurd renamedNext id
    obtain ⟨stateX'_eq, tasksRenamed', finishes', exhaustedX'_eq⟩ := renamedNext
    subst exhaustedX'_eq
    obtain ⟨stateN_eq, tasksBelowN, finishedN_eq, exhaustedN_eq⟩ := belowNext
    subst stateN_eq finishedN_eq exhaustedN_eq
    have fitsD' : ρ.Fits stateD' := fits_step tracks.fitsD tracks.aliveD stepD
    -- The processes after D's step: those before, or a child spawned.
    have grown : ∀ processId ∈ tasksD'.map (·.1), processId ∈ tasksD.map (·.1) ∨
        ∃ owner task, keyD = .own owner ∧ tasksD.lookup owner = some task ∧
          task.ownInput stateD owner = .spawn processId := by
      intro processId inside
      obtain ⟨entry, inside', rfl⟩ := List.mem_map.mp inside
      rcases step_pids memD entry inside' with old | ⟨owner, task, keyed, member, spawned⟩
      · exact .inl old
      · exact .inr ⟨owner, task, keyed, lookup_of_mem distinctD member, spawned⟩
    have pidsX' := pids_of_rel (first := fun entry : PID × Task Term => entry.1)
      (second := fun entry : PID × Task Term => entry.1) tasksBelowN
    have aliveX' : ∀ entry ∈ tasksX', (ρ.state stateD').alive entry.1 := by
      intro entry inside
      have : entry.1 ∈ tasks'.map (·.1) := by rw [pidsX']; exact List.mem_map_of_mem inside
      obtain ⟨entry', inside', same⟩ := List.mem_map.mp this
      rw [← stateX'_eq, ← same]
      exact reachable'.2.2.1 entry' inside'
    have histFits' := histFits_step tracks.fitsD tracks.aliveD tracks.histFits keyD eventD fixed.fresh
    have histFitsN : HistFits ρ (fun processId => processId ∈ tasksD'.map (·.1))
        (histD.step stateD tasksD keyD eventD fixed.fresh) :=
      fun processId inside => histFits' processId (grown processId inside)
    have hists := histRel_step tracks.fitsD timersD tracks.aliveD tracks.renamed tracks.below distinctX distinct
      tracks.related tracks.tracked (by rw [← tracks.stateRenamed]; exact ownsX) (fresh := fixed.fresh)
      (fresh' := fixed.fresh)
      (fun owner task origin inputs digest origin' inputs' digest' child foundT spawned foundD foundC => by
        have inside : owner ∈ tasksD.map (·.1) := List.mem_map.mpr ⟨_, mem_of_lookup foundT, rfl⟩
        obtain ⟨origin₀, inputs₀, digest₀, found₀, fitting⟩ := tracks.histFits owner inside
        rw [foundD] at found₀
        simp only [Option.some.injEq, Prod.mk.injEq] at found₀
        obtain ⟨rfl, rfl, rfl⟩ := found₀
        have rel := tracks.related owner inside
        rw [foundD, foundC] at rel
        simp only [Option.map_some, Option.some.injEq, renameHistory, eraseHistory, Prod.mk.injEq] at rel
        refine fresh_agree ghosts tracks.fixes tracks.rootSwaps fitting rel.1 rel.2 fun root => ?_
        subst root
        rw [ownInput_spawn_child spawned]
        show [ρ.number [] _] = _
        rw [next_root_fixed tracks.rootSwaps
          (ρ.number_shift_of_alive tracks.fitsD (tracks.aliveD _ (mem_of_lookup foundT)))]
        rfl) eventD event
    rw [← tracks.stateRenamed] at hists
    refine .inl ⟨keyD, eventD, _, forcedD, memD, rfl, _, tasks', _, tasksX', stateD', tasksD',
      finishedD', rfl, rfl, reachable', explained', tracks.fixes, tracks.rootSwaps, fitsD',
      ρ.alive_of_renamed tasksRenamed' aliveX', stateX'_eq, finishes', tasksRenamed', tasksBelowN,
      hists.mono fun processId inside => grown processId inside, histFitsN, ?_⟩
    exact idle_step (Counts.Steps.slack slack).positive reachable.2 tracks.below tracks.fitsD timersD tracks.aliveD
        tracks.renamed tracks.stateRenamed tracks.tracked tracks.idle mem memX ownsX rfl fixed.fresh
  · -- A process waiting forever starts waiting: the configuration tracked stays.
    obtain ⟨sameState, tasksBelow, sameFinished, sameExhausted⟩ := belowNext
    subst sameState sameFinished sameExhausted
    have found : tasks.lookup processId = some task := lookup_of_mem distinct inside
    have stepped : hist.step state tasks (.own processId) (.request processId (.choose []) none) fixed.fresh =
        hist.extend processId (.wait (.choose [])) := by
      simp only [Hist.step, found, ownInput_waitsForever forever]
    have explained' := Explained.step tracks.explained within ghosts.templates distinct mem
      (distinctTasks_of_pairwise reachable'.2.1)
    refine .inr ⟨processId, task, rfl, inside, forever, tasks', rfl, reachable', explained', tracks.fixes,
      tracks.rootSwaps, tracks.fitsD, tracks.aliveD, tracks.stateRenamed, tracks.finishes, tracks.renamed,
      TasksBelow.mono (Counts.Steps.slack slack).weaker tasksBelow, ?_, tracks.histFits, ?_⟩
    · rw [stepped]; exact tracks.related.extend_wait processId
    · intro other task' taskX inside' insideX forever'
      rcases step_entries distinct mem (other, task') inside' with ⟨-, old⟩ |
        ⟨owner, taskO, keyed, -, insideO, spawned, -⟩ | ⟨-, taskC, insideC, kind⟩
      · exact tracks.idle other task' taskX old insideX forever'
      · simp only [Key.own.injEq] at keyed
        subst keyed
        have same := (lookup_of_mem distinct insideO).symm.trans found
        simp only [Option.some.injEq] at same
        subst same
        rw [ownInput_waitsForever forever] at spawned
        cases spawned
      · have same := (lookup_of_mem distinct insideC).symm
        rcases kind with ⟨keyOwn, -⟩ | ⟨keyHandle, -⟩ | ⟨_, _, _, _, keyChoose, -⟩
        · simp only [Key.own.injEq] at keyOwn
          subst keyOwn
          rw [found] at same
          simp only [Option.some.injEq] at same
          subst same
          exact tracks.idle _ _ taskX insideC insideX forever
        · cases keyHandle
        · cases keyChoose

theorem spentRel_refl : ∀ tasks : List (PID × Task Term),
    ListRel (fun entry entry' => entry.1 = entry'.1 ∧ (entry.2.loop.spent = true → entry'.2.loop.spent = true))
      tasks tasks
  | [] => .nil
  | _ :: rest => .cons ⟨rfl, id⟩ (spentRel_refl rest)

attribute [local instance high] Kernel.pidBEq in
/-- Replacing a process's task by one whose loop is spent if its was keeps
every process. -/
theorem rewriteTask_spent {processId : PID} {task task' : Task Term}
    (spent : task.loop.spent = true → task'.loop.spent = true) :
    ∀ {tasks : List (PID × Task Term)}, Kernel.lookup processId tasks = some task →
      ListRel (fun entry entry' => entry.1 = entry'.1 ∧ (entry.2.loop.spent = true → entry'.2.loop.spent = true))
        tasks (rewriteTask processId (fun _ => [(processId, task')]) tasks)
  | [], found => by simp [Kernel.lookup_eq] at found
  | (other, current) :: rest, found => by
    simp only [rewriteTask]
    split
    · rename_i same
      subst same
      simp only [Kernel.lookup_eq, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at found
      subst found
      exact .cons ⟨rfl, spent⟩ (spentRel_refl rest)
    · rename_i differ
      have found' : Kernel.lookup processId rest = some task := by
        simp only [Kernel.lookup_eq, List.lookup_cons] at found ⊢
        split at found
        · rename_i same; exact absurd (beq_iff_eq.mp same).symm differ
        · exact found
      exact .cons ⟨rfl, id⟩ (rewriteTask_spent spent found')

attribute [local instance high] Kernel.pidBEq in
/-- A process's own forced step or forced handling of a signal leaves the
published states, the root's children, and the finished outcome, and keeps every
process, with its loop spent if it was. -/
theorem forced_keeps {elapsed : PID → Nat → Nat} {state : State} {tasks : List (PID × Task Term)}
    {finished : Option (Except Exception Term)} {key : Key} {event : Event} {next : Config Term}
    (reachable : (Config.running state tasks finished false).Reachable elapsed) (alone : key.takenAlone = true)
    (forced : (key, event, next, true) ∈ (Config.running state tasks finished false).taggedSteps) :
    ∃ state' tasks', next = .running state' tasks' finished false ∧ state'.published = state.published ∧
      (state'.process []).children = (state.process []).children ∧
      ListRel (fun entry entry' => entry.1 = entry'.1 ∧ (entry.2.loop.spent = true → entry'.2.loop.spent = true))
        tasks tasks' := by
  obtain ⟨processId, kind⟩ := Key.kind_of_takenAlone alone
  obtain ⟨process, process', task, task', found, children, lookup, spent, rfl⟩ :
      ∃ process process' task task', state.record processId = some process ∧ process'.children = process.children ∧
        Kernel.lookup processId tasks = some task ∧ (task.loop.spent = true → task'.loop.spent = true) ∧
        next = .running (state.set processId process') (rewriteTask processId (fun _ => [(processId, task')]) tasks)
          finished false := by
    rcases kind with rfl | rfl
    · exact Config.own_forced_next reachable forced
    · exact Config.handle_forced_next reachable forced
  refine ⟨_, _, rfl, rfl, ?_, rewriteTask_spent spent lookup⟩
  simp only [State.process, State.record_set]
  split
  · rename_i same; subst same; rw [found]; exact children
  · rfl

/-- How many keys were found after a key, at `index`. -/
def laterKeys (keys : Std.HashMap Canonical.Key Nat) (index : Nat) : Nat :=
  (keys.toList.filter fun entry => index < entry.2).length

theorem length_filter_le_of_imp {γ : Type} {p q : γ → Bool} (sub : ∀ x, q x = true → p x = true) :
    ∀ l : List γ, (l.filter q).length ≤ (l.filter p).length
  | [] => by simp
  | y :: ys => by
    have := length_filter_le_of_imp sub ys
    simp only [List.filter_cons]
    by_cases qy : q y = true
    · simp [qy, sub y qy]; omega
    · simp only [Bool.not_eq_true] at qy
      by_cases py : p y = true <;> simp [qy, py] <;> omega

theorem length_filter_lt_of_imp {γ : Type} {p q : γ → Bool} (sub : ∀ x, q x = true → p x = true) {x : γ}
    (px : p x = true) (qx : q x = false) : ∀ {l : List γ}, x ∈ l → (l.filter q).length < (l.filter p).length
  | [], mem => by cases mem
  | y :: ys, mem => by
    have le := length_filter_le_of_imp sub ys
    simp only [List.filter_cons]
    rcases List.mem_cons.mp mem with rfl | mem'
    · simp [px, qx]; omega
    · have lt := length_filter_lt_of_imp sub px qx mem'
      by_cases qy : q y = true
      · simp [qy, sub y qy]; omega
      · simp only [Bool.not_eq_true] at qy
        by_cases py : p y = true <;> simp [qy, py] <;> omega

theorem laterKeys_lt {keys : Std.HashMap Canonical.Key Nat} {index : Nat} {key : Canonical.Key} {index' : Nat}
    (found : keys.get? key = some index') (less : index < index') : laterKeys keys index' < laterKeys keys index := by
  unfold laterKeys
  have mem : (key, index') ∈ keys.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr found
  exact length_filter_lt_of_imp (fun entry later => by simp only [decide_eq_true_eq] at later ⊢; omega)
    (by simpa using less) (by simp) mem

theorem stepped_mem_successors {config : Config Term} {hist : Hist} {step : Key × Event × Config Term × Bool}
    {fresh : PID → List Input → PID → Bool} (mem : step ∈ config.taggedSteps) :
    stepped config hist step fresh ∈ successors config hist fresh := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩
  · simp [Config.taggedSteps] at mem
  · exact List.mem_map.mpr ⟨step, mem, rfl⟩

theorem Pending.running {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : Fixed}
    {keys : Std.HashMap Canonical.Key Nat} {config : Config Term} (pending : Pending elapsed roots fixed keys config) :
    ∃ state tasks finished, config = .running state tasks finished false := by
  cases pending with
  | covered covered =>
    obtain ⟨-, -, -, -, -, -, state, tasks, finished, same, -⟩ := covered
    exact ⟨state, tasks, finished, same⟩
  | forced _ mem _ => exact Config.Reachable.running mem

theorem PendingAt.pending {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : Fixed}
    {keys : Std.HashMap Canonical.Key Nat} {endKey : Canonical.Key} {config : Config Term}
    (pending : PendingAt elapsed roots fixed keys endKey config) : Pending elapsed roots fixed keys config := by
  induction pending with
  | covered member covered => exact .covered (Covered.of_at member covered)
  | forced alone mem _ ih => exact .forced alone mem ih

theorem PendingAt.running {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : Fixed}
    {keys : Std.HashMap Canonical.Key Nat} {endKey : Canonical.Key} {config : Config Term}
    (pending : PendingAt elapsed roots fixed keys endKey config) :
    ∃ state tasks finished, config = .running state tasks finished false := pending.pending.running

theorem Chain.head {fixed : Fixed} {n : Nat} {pair : Config Term × Hist} {endKey : Canonical.Key}
    (chained : Chain fixed n pair endKey) : ∃ state tasks finished, pair.1 = .running state tasks finished false := by
  cases chained with
  | stop running _ => exact running
  | step running => exact ⟨_, _, _, running⟩

/-- A configuration a key covers is covered with its tasks in any order. -/
theorem CoveredAt.perm {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : Fixed}
    {key : Canonical.Key} {ρ : Renaming} {state : State} {tasks tasks' : List (PID × Task Term)}
    {finished : Option (Except Exception Term)} {hist : Hist}
    (covered : CoveredAt elapsed roots fixed key ρ (.running state tasks finished false) hist) (perm : tasks.Perm tasks') :
    CoveredAt elapsed roots fixed key ρ (.running state tasks' finished false) hist := by
  obtain ⟨reachable, explained, fits, state₀, tasks₀, finished₀, same, tasksV, permV, renamed⟩ := covered
  simp only [Config.running.injEq, and_true] at same
  obtain ⟨rfl, rfl, rfl⟩ := same
  exact ⟨Config.Reachable.perm reachable perm, Explained.perm explained perm, fits, _, _, _, rfl, tasksV,
    perm.symm.trans permV, renamed⟩

/-- Forced steps that lead to a configuration covered at a key lead so from one
alike but for the order of its tasks. -/
theorem PendingAt.perm {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : Fixed}
    {keys : Std.HashMap Canonical.Key Nat} {endKey : Canonical.Key} {config : Config Term}
    (pending : PendingAt elapsed roots fixed keys endKey config) :
    config.Reachable elapsed → ∀ {config'}, TaskPerm.ConfigPerm config config' →
      PendingAt elapsed roots fixed keys endKey config' := by
  induction pending with
  | covered member covered =>
    intro _ config' perm
    obtain ⟨state, tasks, finished, rfl, -⟩ := covered.keyed
    rcases config' with _ | ⟨state', tasks', finished', exhausted'⟩
    · cases perm
    obtain ⟨rfl, perm, rfl, rfl⟩ := perm
    exact .covered member (covered.perm perm)
  | forced alone mem _ ih =>
    intro reachable config' perm
    obtain ⟨state, tasks, finished, rfl⟩ := Config.Reachable.running mem
    rcases config' with _ | ⟨state', tasks', finished', exhausted'⟩
    · cases perm
    obtain ⟨rfl, permTasks, rfl, rfl⟩ := perm
    obtain ⟨⟨key', event', next', forced'⟩, mem', sameKey, sameEvent, permNext, sameForced⟩ :=
      PermRel.mem (TaskPerm.taggedSteps_perm (state := _) (finished := _) reachable.2.1 permTasks) _ mem
    simp only at sameKey sameEvent permNext sameForced
    rw [sameKey, sameEvent, sameForced] at mem'
    exact .forced alone mem' (ih (reachable.step (Config.step_of_stepOf (reachable.stepOf mem))) permNext)

/-- A configuration a run reaches that tracks one from which forced steps go on
as `Chain` says, with as much slack as they take, leads by forced steps to one
covered at the key they stop at. -/
theorem Chain.pending {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count)
    {fixed : Fixed} (rootPids : ∀ entry ∈ fixed.counts, entry.1 = [])
    {rootsR : List (PID × Task Term)} (ghosts : GhostsFit elapsed rootsR fixed)
    {keys : Std.HashMap Canonical.Key Nat} :
    ∀ {n : Nat} {pair : Config Term × Hist} {endKey : Canonical.Key}, Chain fixed n pair endKey →
      endKey ∈ keys → ∀ {ρ : Renaming} {slack : Nat} {state : State} {tasks : List (PID × Task Term)}
        {finished : Option (Except Exception Term)} {hist : Hist} {tasksX : List (PID × Task Term)} {stateD : State}
        {tasksD : List (PID × Task Term)} {finishedD : Option (Except Exception Term)}, n ≤ slack →
        pair.1 = .running stateD tasksD finishedD false →
        Tracks elapsed rootsR fixed ρ slack state tasks finished hist tasksX stateD tasksD finishedD pair.2 →
        (Config.running state tasks finished false).Ready elapsed →
        PendingAt elapsed rootsR fixed keys endKey (.running state tasks finished false) := by
  intro n pair endKey chained
  induction chained with
  | stop running keyed =>
    intro member ρ slack state tasks finished hist tasksX stateD tasksD finishedD _ same tracks _
    rw [same] at keyed
    obtain ⟨ρ', covered, -⟩ := tracks.covered ignores rootPids keyed
    exact .covered member covered
  | @step n pair endKey stateD' tasksD' finishedD' picked running sorted picked' rest ih =>
    intro member ρ slack state tasks finished hist tasksX stateD tasksD finishedD bound same tracks ready
    rw [same] at running
    simp only [Config.running.injEq, and_true] at running
    obtain ⟨rfl, rfl, rfl⟩ := running
    obtain ⟨slack, rfl⟩ : ∃ slack', slack = slack' + 1 := ⟨slack - 1, by omega⟩
    rw [same] at picked'
    obtain ⟨processId, eventF, nextF, kind, memF, notForever, unique⟩ := tracks.forced sorted picked'
    obtain ⟨stateN, tasksN, finishedN, headRunning⟩ := rest.head
    rw [same] at headRunning
    simp only [stepped] at headRunning
    rcases tracks.step ghosts sorted memF (fun keyD eventD nextD forcedD memD renamed => by
        obtain ⟨rfl, rfl, rfl⟩ := unique keyD eventD nextD forcedD memD renamed.symm
        exact ⟨_, _, _, headRunning⟩) with
      ⟨keyD, eventD, nextD, forcedD, memD, renamed, state', tasks', finished', tasksX', stateD'', tasksD'',
        finishedD'', sameNext, sameNextD, tracks'⟩ | ⟨other, task, sameOther, inside, forever, -⟩
    · obtain ⟨rfl, rfl, rfl⟩ := unique keyD eventD nextD forcedD memD renamed.symm
      subst sameNext
      have alone : (renameKey ρ picked.1).takenAlone = true := by rcases kind with same | same <;> rw [same] <;> rfl
      have ready' := ready.step (Config.step_of_stepOf (ready.1.stepOf memF))
      have runningNext : (stepped pair.1 pair.2 picked fixed.fresh).1 =
          .running stateD'' tasksD'' finishedD'' false := by
        rw [same]; exact sameNextD
      have tracksNext : Tracks elapsed rootsR fixed ρ slack state' tasks' finished'
          (hist.step state tasks (renameKey ρ picked.1) picked.2.1 fixed.fresh) tasksX' stateD'' tasksD'' finishedD''
          (stepped pair.1 pair.2 picked fixed.fresh).2 := by
        rw [same]; exact tracks'
      exact .forced alone memF (ih member (show n ≤ slack by omega) runningNext tracksNext ready')
    · exfalso
      rcases kind with same | same <;> rw [same] at sameOther
      · simp only [Key.own.injEq] at sameOther
        subst sameOther
        exact notForever task inside forever
      · cases sameOther

/-- A configuration a key covers takes, as the configuration the key stands for
does, its forced step, toward one from which forced steps lead to one covered at
the key that step's chain stops at. -/
theorem CoveredAt.forced_pending {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count)
    {roots : List (PID × Task Term)} {fixed : Fixed}
    (rootPids : ∀ entry ∈ fixed.counts, entry.1 = [])
    (rooted : ∀ ρ : Renaming, (∀ entry ∈ fixed.counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → RootSwaps fixed.groups ρ →
      ∀ origin root, roots.lookup origin = some root → ∃ root', roots.lookup (ρ.name origin) = some root' ∧
        TaskRenamed ρ origin (ResultRenamed.Same ρ) root root')
    {rootsR : List (PID × Task Term)} (rootsBelow : RootsBelow rootsR roots)
    (ghosts : GhostsFit elapsed rootsR fixed)
    (rootsChoose : ∀ origin rootR root, rootsR.lookup origin = some rootR → roots.lookup origin = some root →
      rootR.choosesNone = true → root.choosesNone = true) {keys : Std.HashMap Canonical.Key Nat}
    {key : Canonical.Key} {ρ : Renaming} {config : Config Term} {hist : Hist}
    (covered : CoveredAt elapsed rootsR fixed key ρ config hist) (ready : config.Ready elapsed)
    {configD : Config Term} {histD : Hist} (rebuiltD : configOf elapsed roots key = some (configD, histD))
    {step : Key × Event × Config Term × Bool} (picked : forcedPick configD histD = some step)
    {endKey : Canonical.Key} {n : Nat} (bound : n ≤ chainSteps)
    (chained : Chain fixed n (stepped configD histD step fixed.fresh) endKey) (member : endKey ∈ keys) :
    PendingAt elapsed rootsR fixed keys endKey config := by
  obtain ⟨reachable, explained, fitsK, state, tasks, finished, rfl, tasksV, permV, renamedK⟩ := covered
  have readyV := Config.Ready.perm ready permV
  obtain ⟨tasksX, stateD, tasksD, finishedD, rfl, timersD, tracks⟩ := Tracks.of_covered ignores rooted rootsBelow
    rootsChoose readyV.1 (Explained.perm explained permV) fitsK renamedK rebuiltD
  have enough : chainSteps + 1 ≤ rebuiltSlack := by decide
  have pending := Chain.pending ignores rootPids ghosts
    (Chain.step (pair := (Config.running stateD tasksD finishedD false, histD)) rfl timersD picked chained) member
    (show n + 1 ≤ rebuiltSlack by omega) rfl tracks readyV
  exact PendingAt.perm pending readyV.1 ⟨rfl, permV.symm, rfl, rfl⟩

/-- A step of a configuration from which forced steps lead to one covered at a
key leads to one from which forced steps lead to a covered one, when every step
of a configuration covered at that key does: a forced step stays forced, and
every other step commutes with it or absorbs it (`Config.forced_process_square`). -/
theorem PendingAt.step {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : Fixed}
    {keys : Std.HashMap Canonical.Key Nat} {endKey : Canonical.Key}
    (atEnd : ∀ {ρ : Renaming} {config : Config Term} {hist : Hist},
      CoveredAt elapsed roots fixed endKey ρ config hist → config.Ready elapsed →
      ∀ {key : Key} {event : Event} {next : Config Term} {forced : Bool},
        (key, event, next, forced) ∈ config.taggedSteps → Pending elapsed roots fixed keys next)
    {config : Config Term} (pending : PendingAt elapsed roots fixed keys endKey config) :
    config.Ready elapsed → ∀ {key : Key} {event : Event} {next : Config Term} {forced : Bool},
      (key, event, next, forced) ∈ config.taggedSteps → Pending elapsed roots fixed keys next := by
  induction pending with
  | covered _ covered => exact atEnd covered
  | @forced config next1 keyF eventF alone memF pending1 ih =>
    intro ready key event next forced mem
    have ready1 := ready.step (Config.step_of_stepOf (ready.1.stepOf memF))
    obtain ⟨processF, kind⟩ := Key.kind_of_takenAlone alone
    by_cases same : key = keyF
    · subst same
      have one := ready.1.stepOf mem
      rw [ready.1.stepOf memF] at one
      simp only [Option.some.injEq, Prod.mk.injEq] at one
      obtain ⟨-, rfl⟩ := one
      exact pending1.pending
    · obtain ⟨state1, tasks1, finished1, rfl⟩ := pending1.running
      rcases Config.forced_process_square ready.1 ready.2.1 kind memF (ready.1.stepOf mem) same with
        ⟨absorbed, stepped1⟩ | ⟨event'', last, other, memLast, stepped1⟩
      · obtain ⟨key1, forced1, mem1⟩ := Config.tagged_of_step (Config.step_of_stepOf stepped1)
        exact ih ready1 mem1
      · obtain ⟨key1, forced1, mem1⟩ := Config.tagged_of_step (Config.step_of_stepOf stepped1)
        exact .forced alone memLast (ih ready1 mem1)

/-- A step of a configuration covered at a key whose configuration explores
every successor leads to one from which forced steps lead to a covered one. -/
theorem CoveredAt.pending_full {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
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
    {keys : Std.HashMap Canonical.Key Nat} {keyK : Canonical.Key} (memberK : keyK ∈ keys)
    {configD : Config Term} {histD : Hist} (rebuiltD : configOf elapsed roots keyK = some (configD, histD))
    (full : ∀ child ∈ successors configD histD fixed.fresh, ChildOk fixed keys child)
    {ρ : Renaming} {config : Config Term} {hist : Hist}
    (covered : CoveredAt elapsed rootsR fixed keyK ρ config hist) (ready : config.Ready elapsed)
    {key : Key} {event : Event} {next : Config Term} {forced : Bool}
    (mem : (key, event, next, forced) ∈ config.taggedSteps) : Pending elapsed rootsR fixed keys next := by
  obtain ⟨reachable, explained, fitsK, state, tasks, finished, rfl, tasksV, permV, renamedK⟩ := covered
  have distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1 := reachable.2.1
  -- The step as the configuration with its tasks in the key's order takes it.
  obtain ⟨⟨keyV, eventV, nextV, forcedV⟩, memV, sameKey, sameEvent, permNext, -⟩ :=
    PermRel.mem (TaskPerm.taggedSteps_perm (state := state) (finished := finished) distinct permV) _ mem
  simp only at sameKey sameEvent permNext
  rw [sameKey, sameEvent] at memV
  have histSame := step_perm hist state distinct permV key event fixed.fresh
  have readyV := Config.Ready.perm ready permV
  have readyNextV := readyV.step (Config.step_of_stepOf (readyV.1.stepOf memV))
  obtain ⟨tasksX, stateD, tasksD, finishedD, rfl, timersD, tracks⟩ := Tracks.of_covered ignores rooted rootsBelow
    rootsChoose readyV.1 (Explained.perm explained permV) fitsK renamedK rebuiltD
  have pidsV := pids_of_rel (first := fun entry : PID × Task Term => entry.1)
    (second := fun entry : PID × Task Term => entry.1) tracks.below
  obtain ⟨slack, slackEq, enough⟩ : ∃ slack, rebuiltSlack = slack + 1 ∧ chainSteps ≤ slack :=
    ⟨rebuiltSlack - 1, by decide, by decide⟩
  rw [slackEq] at tracks
  rcases tracks.step ghosts timersD memV (fun keyD eventD nextD forcedD memD _ => by
      obtain ⟨endKey, n, -, chained, -⟩ := full _ (stepped_mem_successors (hist := histD) (fresh := fixed.fresh) memD)
      obtain ⟨s, t, f, running⟩ := chained.head
      exact ⟨s, t, f, running⟩) with
    ⟨keyD, eventD, nextD, forcedD, memD, -, state', tasks', finished', tasksX', stateD', tasksD', finishedD', rfl, rfl,
      tracks'⟩ | ⟨processId, task, rfl, inside, forever, tasks', rfl, tracks'⟩
  · obtain ⟨endKey, n, bound, chained, member⟩ :=
      full _ (stepped_mem_successors (hist := histD) (fresh := fixed.fresh) memD)
    have pending := Chain.pending ignores rootPids ghosts chained member (show n ≤ slack by omega) rfl tracks'
      readyNextV
    exact (PendingAt.perm pending readyNextV.1 (TaskPerm.configPerm_symm permNext)).pending
  · -- A process waiting forever starts waiting: the key covers the configuration reached.
    have found : tasksV.lookup processId = some task := lookup_of_mem readyV.1.2.1 inside
    have stepped : hist.step state tasksV (.own processId) event fixed.fresh =
        hist.extend processId (.wait (.choose [])) := by
      simp only [Hist.step, found, ownInput_waitsForever forever]
    have pids : tasks'.map (·.1) = tasksV.map (·.1) := by
      rw [pids_of_rel (first := fun entry : PID × Task Term => entry.1)
        (second := fun entry : PID × Task Term => entry.1) tracks'.below, ← pidsV]
    rcases next with _ | ⟨stateN, tasksN, finishedN, exhaustedN⟩
    · cases permNext
    obtain ⟨rfl, permN, rfl, rfl⟩ := permNext
    refine .covered (hist := hist.step state tasks (.own processId) event fixed.fresh) (Covered.of_at memberK
      ⟨(ready.step (Config.step_of_stepOf (ready.1.stepOf mem))).1, ?_, fitsK, _, _, _, rfl, tasks', permN, ?_⟩)
    · rw [histSame]; exact Explained.perm tracks'.explained permN.symm
    · rw [histSame, stepped, renamedK]
      exact (erase_ofMemo_wait pids).symm

/-- A step of a configuration a key covers leads to one from which forced steps
lead to a covered one: by induction on the keys found after the key, as the key
explores its forced step alone only toward a key found after it, or toward one
whose configuration explores every successor. -/
theorem CoveredAt.pending {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count)
    {roots : List (PID × Task Term)} {fixed : Fixed}
    (rootPids : ∀ entry ∈ fixed.counts, entry.1 = [])
    (rooted : ∀ ρ : Renaming, (∀ entry ∈ fixed.counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → RootSwaps fixed.groups ρ →
      ∀ origin root, roots.lookup origin = some root → ∃ root', roots.lookup (ρ.name origin) = some root' ∧
        TaskRenamed ρ origin (ResultRenamed.Same ρ) root root')
    {rootsR : List (PID × Task Term)} (rootsBelow : RootsBelow rootsR roots)
    (ghosts : GhostsFit elapsed rootsR fixed)
    (rootsChoose : ∀ origin rootR root, rootsR.lookup origin = some rootR → roots.lookup origin = some root →
      rootR.choosesNone = true → root.choosesNone = true) {accept stuck : Config Term → Bool}
    {keys : Std.HashMap Canonical.Key Nat} (closes : ∀ key ∈ keys, KeyChecked elapsed roots fixed accept stuck keys key) :
    ∀ (n : Nat) {keyK : Canonical.Key} {index : Nat} {ρ : Renaming} {config : Config Term} {hist : Hist},
      keys.get? keyK = some index → laterKeys keys index ≤ n →
      CoveredAt elapsed rootsR fixed keyK ρ config hist → config.Ready elapsed →
      ∀ {key : Key} {event : Event} {next : Config Term} {forced : Bool},
        (key, event, next, forced) ∈ config.taggedSteps → Pending elapsed rootsR fixed keys next := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro keyK index ρ config hist found bound covered ready key event next forcedA mem
  have member : keyK ∈ keys := mem_of_get? found
  obtain ⟨⟨configD, histD, index', found', rebuiltD, -, -, -, explored⟩⟩ := closes keyK member
  rw [found] at found'
  simp only [Option.some.injEq] at found'
  subst found'
  rcases explored with full | ⟨step, picked, endKey, steps, chainBound, chained, memberE, later⟩
  · exact CoveredAt.pending_full ignores rootPids rooted rootsBelow ghosts rootsChoose member rebuiltD full covered ready mem
  · -- The key explores its forced step alone, toward a key found after it, or toward one exploring every
    -- successor.
    have pendingF := CoveredAt.forced_pending ignores rootPids rooted rootsBelow ghosts rootsChoose covered ready rebuiltD
      picked chainBound chained memberE
    -- Every step of a configuration covered where the chain stops leads on.
    have atEnd : ∀ {ρ : Renaming} {config : Config Term} {hist : Hist},
        CoveredAt elapsed rootsR fixed endKey ρ config hist → config.Ready elapsed →
        ∀ {key : Key} {event : Event} {next : Config Term} {forced : Bool},
          (key, event, next, forced) ∈ config.taggedSteps → Pending elapsed rootsR fixed keys next := by
      intro ρE configE histE coveredE readyE keyE eventE nextE forcedE memE
      rcases later with ⟨indexE, foundE, less⟩ | ⟨configE', histE', rebuiltE, unforced⟩
      · exact ih _ (Nat.lt_of_lt_of_le (laterKeys_lt foundE less) bound) foundE (Nat.le_refl _) coveredE readyE memE
      · obtain ⟨⟨configE'', histE'', indexE, -, rebuiltE', -, -, -, exploredE⟩⟩ := closes endKey memberE
        rw [rebuiltE] at rebuiltE'
        simp only [Option.some.injEq, Prod.mk.injEq] at rebuiltE'
        obtain ⟨rfl, rfl⟩ := rebuiltE'
        rcases exploredE with fullE | ⟨stepE, pickedE, -⟩
        · exact CoveredAt.pending_full ignores rootPids rooted rootsBelow ghosts rootsChoose memberE rebuiltE fullE coveredE
            readyE memE
        · rw [unforced] at pickedE; cases pickedE
    exact PendingAt.step atEnd pendingF ready mem

/-- A step of a configuration from which forced steps lead to a covered one
leads to such a configuration: a forced step stays forced, and every other step
commutes with it or absorbs it (`Config.forced_process_square`). -/
theorem Pending.step {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count)
    {roots : List (PID × Task Term)} {fixed : Fixed} {accept stuck : Config Term → Bool}
    {keys : Std.HashMap Canonical.Key Nat} (closes : ∀ key ∈ keys, KeyChecked elapsed roots fixed accept stuck keys key)
    (rootPids : ∀ entry ∈ fixed.counts, entry.1 = [])
    (rooted : ∀ ρ : Renaming, (∀ entry ∈ fixed.counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → RootSwaps fixed.groups ρ →
      ∀ origin root, roots.lookup origin = some root → ∃ root', roots.lookup (ρ.name origin) = some root' ∧
        TaskRenamed ρ origin (ResultRenamed.Same ρ) root root')
    {rootsR : List (PID × Task Term)} (rootsBelow : RootsBelow rootsR roots)
    (ghosts : GhostsFit elapsed rootsR fixed)
    (rootsChoose : ∀ origin rootR root, rootsR.lookup origin = some rootR → roots.lookup origin = some root →
      rootR.choosesNone = true → root.choosesNone = true)
    {config : Config Term} (pending : Pending elapsed rootsR fixed keys config) :
    config.Ready elapsed → ∀ {key : Key} {event : Event} {next : Config Term} {forced : Bool},
      (key, event, next, forced) ∈ config.taggedSteps → Pending elapsed rootsR fixed keys next := by
  induction pending with
  | covered covered =>
    intro ready key event next forced mem
    obtain ⟨keyK, member, ρ, covered⟩ := covered.at
    obtain ⟨index, found⟩ : ∃ index, keys.get? keyK = some index :=
      Option.isSome_iff_exists.mp (Std.HashMap.isSome_getElem?_iff_mem.mpr member)
    exact CoveredAt.pending ignores rootPids rooted rootsBelow ghosts rootsChoose closes _ found (Nat.le_refl _) covered ready mem
  | @forced config next1 keyF eventF alone memF pending1 ih =>
    intro ready key event next forced mem
    have stepF := Config.step_of_stepOf (ready.1.stepOf memF)
    have ready1 := ready.step stepF
    obtain ⟨processF, kind⟩ := Key.kind_of_takenAlone alone
    by_cases same : key = keyF
    · subst same
      have one := ready.1.stepOf mem
      rw [ready.1.stepOf memF] at one
      simp only [Option.some.injEq, Prod.mk.injEq] at one
      obtain ⟨-, rfl⟩ := one
      assumption
    · obtain ⟨state1, tasks1, finished1, rfl⟩ := pending1.running
      rcases Config.forced_process_square ready.1 ready.2.1 kind memF (ready.1.stepOf mem) same with
        ⟨absorbed, stepped1⟩ | ⟨event'', last, other, memLast, stepped1⟩
      · obtain ⟨key1, forced1, mem1⟩ := Config.tagged_of_step (Config.step_of_stepOf stepped1)
        exact ih ready1 mem1
      · obtain ⟨key1, forced1, mem1⟩ := Config.tagged_of_step (Config.step_of_stepOf stepped1)
        exact .forced alone memLast (ih ready1 mem1)

/-- A covered configuration is accepted, when renaming and taking a loop's
turns keep accepting. -/
theorem Covered.accepted {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count)
    {roots : List (PID × Task Term)} {fixed : Fixed} {accept stuck : Config Term → Bool}
    {keys : Std.HashMap Canonical.Key Nat} (closes : ∀ key ∈ keys, KeyChecked elapsed roots fixed accept stuck keys key)
    (rooted : ∀ ρ : Renaming, (∀ entry ∈ fixed.counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → RootSwaps fixed.groups ρ →
      ∀ origin root, roots.lookup origin = some root → ∃ root', roots.lookup (ρ.name origin) = some root' ∧
        TaskRenamed ρ origin (ResultRenamed.Same ρ) root root')
    (acceptRenamed : ∀ ρ state tasks finished exhausted config', ρ.Fits state → RootSwaps fixed.groups ρ →
      (∀ entry ∈ tasks, state.alive entry.1 = true) →
      ConfigRenamed ρ (ResultRenamed.Same ρ) (.running state tasks finished exhausted) config' →
      accept (.running state tasks finished exhausted) = true → accept config' = true)
    (acceptBelow : ∀ config config', ConfigBelow .positive config config' → accept config' = true →
      accept config = true)
    (acceptPerm : ∀ state tasks tasks' finished exhausted, tasks.Perm tasks' →
      accept (.running state tasks' finished exhausted) = true → accept (.running state tasks finished exhausted) = true)
    {rootsR : List (PID × Task Term)} (rootsBelow : RootsBelow rootsR roots)
    {config : Config Term} {hist : Hist} (covered : Covered elapsed rootsR fixed keys config hist) :
    accept config = true := by
  obtain ⟨reachable, explained, keyK, member, ρ, fitsK, state, tasksC, finished, rfl, tasks, permV, renamedK⟩ :=
    covered
  refine acceptPerm _ _ _ _ _ permV ?_
  have within : state.elapsed = elapsed := reachable.1.1.2.1
  replace explained : Explained elapsed rootsR tasks hist := Explained.perm explained permV
  obtain ⟨tasksX, histX, rebuiltX, rebuiltTasks⟩ := configOf_erase (roots := roots) (finished := finished)
    (exhausted := false) elapsed rootsBelow explained within
  obtain ⟨⟨configD, histD, -, -, rebuiltD, -, acceptedD, -, -⟩⟩ := closes keyK member
  obtain ⟨configX', histX', rebuiltX', renamedD⟩ := configOf_rename elapsed ignores ρ
    (rooted ρ fitsK.fixes fitsK.rootSwaps) rebuiltD (historiesFit rootsBelow fitsK explained renamedK)
  rw [renamedK, rebuiltX] at rebuiltX'
  simp only [Option.some.injEq, Prod.mk.injEq] at rebuiltX'
  obtain ⟨rfl, rfl⟩ := rebuiltX'
  -- The configuration the key stands for has the key's state, which the renaming fits.
  have fitsD : ρ.Fits (keyK.state.state elapsed) := fitsK.state
  simp only [configOf, Option.map_eq_some_iff, Prod.mk.injEq] at rebuiltD
  obtain ⟨entries, -, rfl, -⟩ := rebuiltD
  -- Its processes are alive, as the reached configuration's are.
  have aliveD : ∀ entry ∈ entries.map (·.1), (keyK.state.state elapsed).alive entry.1 = true := by
    obtain ⟨stateRenamed, tasksRenamed, -, -⟩ := renamedD
    have pidsX := pids_of_rel (first := fun entry : PID × Task Term => entry.1)
      (second := fun entry : PID × Task Term => entry.1) rebuiltTasks
    refine ρ.alive_of_renamed tasksRenamed fun entry inside => ?_
    have : entry.1 ∈ tasks.map (·.1) := by rw [pidsX]; exact List.mem_map_of_mem inside
    obtain ⟨entry', inside', same⟩ := List.mem_map.mp this
    rw [← stateRenamed, ← same]
    exact (Config.Reachable.perm reachable permV).2.2.1 entry' inside'
  exact acceptBelow _ (.running state tasksX finished false)
    ⟨rfl, tasksBelow_of_rebuilt rebuiltTasks, rfl, rfl⟩
    (acceptRenamed ρ _ _ _ _ _ fitsD fitsK.rootSwaps aliveD renamedD acceptedD)

/-- A covered configuration without steps, none of whose processes waits
forever, meets `stuck`, when renaming and taking a loop's turns keep it: the
configuration its key stands for has no steps either, as the closure checks. -/
theorem Covered.stuck {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count)
    {roots : List (PID × Task Term)} {fixed : Fixed} {accept stuck : Config Term → Bool}
    {keys : Std.HashMap Canonical.Key Nat} (closes : ∀ key ∈ keys, KeyChecked elapsed roots fixed accept stuck keys key)
    (rooted : ∀ ρ : Renaming, (∀ entry ∈ fixed.counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → RootSwaps fixed.groups ρ →
      ∀ origin root, roots.lookup origin = some root → ∃ root', roots.lookup (ρ.name origin) = some root' ∧
        TaskRenamed ρ origin (ResultRenamed.Same ρ) root root')
    (stuckRenamed : ∀ ρ state tasks finished exhausted config', ρ.Fits state → RootSwaps fixed.groups ρ →
      (∀ entry ∈ tasks, state.alive entry.1 = true) →
      ConfigRenamed ρ (ResultRenamed.Same ρ) (.running state tasks finished exhausted) config' →
      stuck (.running state tasks finished exhausted) = true → stuck config' = true)
    (stuckBelow : ∀ config config', ConfigBelow .positive config config' → stuck config' = true →
      stuck config = true)
    (stuckPerm : ∀ state tasks tasks' finished exhausted, tasks.Perm tasks' →
      stuck (.running state tasks' finished exhausted) = true → stuck (.running state tasks finished exhausted) = true)
    {rootsR : List (PID × Task Term)} (rootsBelow : RootsBelow rootsR roots)
    {state : State} {tasksC : List (PID × Task Term)} {finished : Option (Except Exception Term)} {hist : Hist}
    (covered : Covered elapsed rootsR fixed keys (.running state tasksC finished false) hist)
    (busyC : ∀ entry ∈ tasksC, entry.2.idle = false)
    (stillC : ∀ event next, ¬ Step (.running state tasksC finished false) event next) :
    stuck (.running state tasksC finished false) = true := by
  obtain ⟨reachableC, explainedC, keyK, member, ρ, fitsK, state₀, tasks₀, finished₀, same, tasks, permV, renamedK⟩ :=
    covered
  simp only [Config.running.injEq, and_true] at same
  obtain ⟨rfl, rfl, rfl⟩ := same
  refine stuckPerm _ _ _ _ _ permV ?_
  have reachable := Config.Reachable.perm reachableC permV
  have within : state.elapsed = elapsed := reachable.1.1.2.1
  have distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1 := reachable.2.1
  have explained : Explained elapsed rootsR tasks hist := Explained.perm explainedC permV
  have busy : ∀ entry ∈ tasks, entry.2.idle = false := fun entry inside => busyC entry (permV.mem_iff.mpr inside)
  have still : ∀ event next, ¬ Step (.running state tasks finished false) event next := by
    intro event next step
    obtain ⟨key, forced, mem⟩ := Config.tagged_of_step step
    obtain ⟨⟨keyR, eventR, nextR, forcedR⟩, memR, -, sameEvent, -, -⟩ :=
      PermRel.mem' (TaskPerm.taggedSteps_perm (state := state) (finished := finished) reachableC.2.1 permV) _ mem
    simp only at sameEvent
    rw [← sameEvent] at memR
    exact stillC _ _ (Config.step_of_stepOf (Config.stepOf_of_tagged reachableC.2.1 memR))
  obtain ⟨tasksX, histX, rebuiltX, rebuiltTasks⟩ := configOf_erase (roots := roots) (finished := finished)
    (exhausted := false) elapsed rootsBelow explained within
  obtain ⟨⟨configD, histD, -, -, rebuiltD, -, -, stops, -⟩⟩ := closes keyK member
  obtain ⟨configX', histX', rebuiltX', renamedD⟩ := configOf_rename elapsed ignores ρ
    (rooted ρ fitsK.fixes fitsK.rootSwaps) rebuiltD (historiesFit rootsBelow fitsK explained renamedK)
  rw [renamedK, rebuiltX] at rebuiltX'
  simp only [Option.some.injEq, Prod.mk.injEq] at rebuiltX'
  obtain ⟨rfl, rfl⟩ := rebuiltX'
  have belowX : ConfigBelow .positive (.running state tasks finished false) (.running state tasksX finished false) :=
    ⟨rfl, tasksBelow_of_rebuilt rebuiltTasks, rfl, rfl⟩
  -- The configuration above has no steps, as the one below would take them.
  have stillX : ∀ event next, ¬ Step (.running state tasksX finished false) event next := by
    intro event next step
    obtain ⟨event', next', step'⟩ := ConfigBelow.has_step belowX (fun _ _ _ same => by
      simp only [Config.running.injEq] at same; obtain ⟨-, rfl, -⟩ := same; exact busy) step
    exact still _ _ step'
  -- Nor has the configuration the key stands for, which renames to it.
  rcases configD with _ | ⟨stateD, tasksD, finishedD, exhaustedD⟩
  · exact absurd renamedD id
  have renamedD' := renamedD
  obtain ⟨stateRenamed, tasksRenamed, finishes, exhaustedSame⟩ := renamedD
  subst exhaustedSame
  simp only [configOf, Option.map_eq_some_iff] at rebuiltD
  obtain ⟨entries, foundEntries, sameD⟩ := rebuiltD
  simp only [Prod.mk.injEq, Config.running.injEq] at sameD
  obtain ⟨⟨stateD_eq, tasksD_eq, -⟩, histD_eq⟩ := sameD
  subst tasksD_eq histD_eq
  obtain ⟨pidsD, -⟩ := entries_spec elapsed roots foundEntries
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
  have related := taggedSteps_rename ρ stateD fitsD timersD aliveD tasksRenamed finishes
  rw [← stateRenamed] at related
  have none : (Config.running stateD (entries.map (·.1)) finishedD false).taggedSteps = [] := by
    cases taggedD : (Config.running stateD (entries.map (·.1)) finishedD false).taggedSteps with
    | nil => rfl
    | cons stepD rest =>
      rw [taggedD] at related
      obtain ⟨⟨key, event, next, forced⟩, memX, -⟩ := PermRel.mem related stepD List.mem_cons_self
      exact absurd (Config.step_of_stepOf (Config.stepOf_of_tagged distinctX memX)) (stillX _ _)
  have stuckD := stops (by simp [successors, none])
  exact stuckBelow _ _ belowX (stuckRenamed ρ _ _ _ _ _ fitsD fitsK.rootSwaps aliveD renamedD' stuckD)

/-- Every configuration a run reaches from one from which forced steps lead to
a covered one is such a configuration. -/
theorem Pending.run {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count)
    {roots : List (PID × Task Term)} {fixed : Fixed} {accept stuck : Config Term → Bool}
    {keys : Std.HashMap Canonical.Key Nat} (closes : ∀ key ∈ keys, KeyChecked elapsed roots fixed accept stuck keys key)
    (rootPids : ∀ entry ∈ fixed.counts, entry.1 = [])
    (rooted : ∀ ρ : Renaming, (∀ entry ∈ fixed.counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → RootSwaps fixed.groups ρ →
      ∀ origin root, roots.lookup origin = some root → ∃ root', roots.lookup (ρ.name origin) = some root' ∧
        TaskRenamed ρ origin (ResultRenamed.Same ρ) root root')
    {rootsR : List (PID × Task Term)} (rootsBelow : RootsBelow rootsR roots)
    (ghosts : GhostsFit elapsed rootsR fixed)
    (rootsChoose : ∀ origin rootR root, rootsR.lookup origin = some rootR → roots.lookup origin = some root →
      rootR.choosesNone = true → root.choosesNone = true)
    {config last : Config Term} {events : List Event} (run : Run config events last) :
    config.Ready elapsed → Pending elapsed rootsR fixed keys config →
      last.Ready elapsed ∧ Pending elapsed rootsR fixed keys last := by
  induction run with
  | refl => exact fun ready pending => ⟨ready, pending⟩
  | step step _ ih =>
    intro ready pending
    obtain ⟨state, tasks, finished, rfl⟩ := pending.running
    obtain ⟨key, forced, mem⟩ := Config.tagged_of_step step
    exact ih (ready.step step) (Pending.step ignores closes rootPids rooted rootsBelow ghosts rootsChoose pending ready mem)

/-- A configuration from which forced steps lead to a covered one is accepted,
when accepting a configuration after a forced step accepts it before. -/
theorem Pending.accepted {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count)
    {roots : List (PID × Task Term)} {fixed : Fixed} {accept stuck : Config Term → Bool}
    {keys : Std.HashMap Canonical.Key Nat} (closes : ∀ key ∈ keys, KeyChecked elapsed roots fixed accept stuck keys key)
    (rooted : ∀ ρ : Renaming, (∀ entry ∈ fixed.counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → RootSwaps fixed.groups ρ →
      ∀ origin root, roots.lookup origin = some root → ∃ root', roots.lookup (ρ.name origin) = some root' ∧
        TaskRenamed ρ origin (ResultRenamed.Same ρ) root root')
    (acceptRenamed : ∀ ρ state tasks finished exhausted config', ρ.Fits state → RootSwaps fixed.groups ρ →
      (∀ entry ∈ tasks, state.alive entry.1 = true) →
      ConfigRenamed ρ (ResultRenamed.Same ρ) (.running state tasks finished exhausted) config' →
      accept (.running state tasks finished exhausted) = true → accept config' = true)
    (acceptBelow : ∀ config config', ConfigBelow .positive config config' → accept config' = true →
      accept config = true)
    (acceptForced : ∀ state tasks finished key event next,
      (Config.running state tasks finished false).Reachable elapsed → key.takenAlone = true →
      (key, event, next, true) ∈ (Config.running state tasks finished false).taggedSteps →
      accept next = true → accept (.running state tasks finished false) = true)
    (acceptPerm : ∀ state tasks tasks' finished exhausted, tasks.Perm tasks' →
      accept (.running state tasks' finished exhausted) = true → accept (.running state tasks finished exhausted) = true)
    {rootsR : List (PID × Task Term)} (rootsBelow : RootsBelow rootsR roots)
    {config : Config Term} (pending : Pending elapsed rootsR fixed keys config) :
    config.Ready elapsed → accept config = true := by
  induction pending with
  | covered covered => exact fun _ => Covered.accepted ignores closes rooted acceptRenamed acceptBelow acceptPerm rootsBelow covered
  | forced alone mem _ ih =>
    intro ready
    obtain ⟨state, tasks, finished, rfl⟩ := Config.Reachable.running mem
    exact acceptForced _ _ _ _ _ _ ready.1 alone mem (ih (ready.step (Config.step_of_stepOf (ready.1.stepOf mem))))

/-- A configuration from which forced steps lead to a covered one, without
steps, is covered. -/
theorem Pending.covered_of_stuck {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)}
    {fixed : Fixed} {keys : Std.HashMap Canonical.Key Nat} {config : Config Term}
    (pending : Pending elapsed roots fixed keys config) (reachable : config.Reachable elapsed)
    (still : ∀ event next, ¬ Step config event next) :
    ∃ hist, Covered elapsed roots fixed keys config hist := by
  cases pending with
  | covered covered => exact ⟨_, covered⟩
  | forced _ mem _ =>
    exact absurd (Config.step_of_stepOf (reachable.stepOf mem)) (still _ _)

/-- A step from a configuration starting stays starting, with the same time
elapsed, or begins running. -/
theorem start_successors {env : Environment} {computation : Result Term} {elapsed : PID → Nat → Nat}
    {turns : Option Nat} :
    ∀ step ∈ (Config.start env computation elapsed turns).successors,
      (∃ env' computation', step.2 = .start env' computation' elapsed turns) ∨
      ∃ state tasks finished, step.2 = .running state tasks finished false := by
  intro step mem
  simp only [Config.successors] at mem
  split at mem
  · simp only [List.mem_singleton] at mem; subst mem; exact .inl ⟨_, _, rfl⟩
  · simp only [List.mem_singleton] at mem; subst mem; exact .inl ⟨_, _, rfl⟩
  · split at mem
    · simp only [List.mem_singleton] at mem; subst mem; exact .inr ⟨_, _, _, rfl⟩
    · cases mem

/-- The start phase `started` follows is the only way runs from its first
configuration go: they stay in it or go through where it ends. -/
theorem started_go {elapsed : PID → Nat → Nat} {turns : Option Nat} {result : Config Term} :
    ∀ (fuel : Nat) (env : Environment) (computation : Result Term),
      started.go (.start env computation elapsed turns) fuel = some result →
      (∃ events, Run (.start env computation elapsed turns) events result) ∧
      ∀ events last, Run (.start env computation elapsed turns) events last →
        (∃ env' computation', last = .start env' computation' elapsed turns) ∨ ∃ events', Run result events' last
  | 0, _, _, found => by simp [started.go] at found
  | fuel + 1, env, computation, found => by
    simp only [started.go] at found
    have kinds := start_successors (env := env) (computation := computation) (elapsed := elapsed) (turns := turns)
    revert found kinds
    generalize stepped : (Config.start env computation elapsed turns).successors = steps
    intro found kinds
    match steps, found, kinds with
    | [(event, next)], found, kinds =>
      have only : ∀ event' next', Step (.start env computation elapsed turns) event' next' → next' = next := by
        intro event' next' step
        simp only [Step, stepped, List.mem_singleton, Prod.mk.injEq] at step
        exact step.2
      have first : Step (.start env computation elapsed turns) event next := by
        simp only [Step, stepped, List.mem_singleton]
      simp only at found
      rcases kinds _ List.mem_cons_self with ⟨env', computation', same⟩ | ⟨state, tasks, finished, same⟩
      · simp only at same
        subst same
        obtain ⟨runs, through⟩ := started_go fuel env' computation' found
        obtain ⟨events, run⟩ := runs
        refine ⟨⟨_, .step first run⟩, fun events last run' => ?_⟩
        cases run' with
        | refl => exact .inl ⟨_, _, rfl⟩
        | step step rest =>
          have := only _ _ step
          subst this
          exact through _ _ rest
      · simp only at same
        subst same
        cases fuel with
        | zero => simp [started.go] at found
        | succ fuel =>
          simp only [started.go, Option.some.injEq] at found
          subst found
          refine ⟨⟨_, .step first .refl⟩, fun events last run' => ?_⟩
          cases run' with
          | refl => exact .inl ⟨_, _, rfl⟩
          | step step rest =>
            have := only _ _ step
            subst this
            exact .inr ⟨_, rest⟩
    | [], found, _ => simp at found
    | _ :: _ :: _, found, _ => simp at found

/-- The start phase goes alike whatever turns the run's loops take, ending
with a root task that takes them. -/
theorem started_go_turns {elapsed : PID → Nat → Nat} {chosen turns : Option Nat} :
    ∀ (fuel : Nat) (env : Environment) (computation : Result Term) (result : Config Term),
      started.go (.start env computation elapsed chosen) fuel = some result →
      ∃ state processId computation', result = .running state [(processId, Task.root computation' chosen)] none false ∧
        started.go (.start env computation elapsed turns) fuel =
          some (.running state [(processId, Task.root computation' turns)] none false)
  | 0, _, _, _, found => by simp [started.go] at found
  | fuel + 1, env, computation, result, found => by
    cases computation with
    | get next =>
      simp only [started.go, Config.successors] at found ⊢
      exact started_go_turns fuel env (next env) result found
    | set updated next =>
      simp only [started.go, Config.successors] at found ⊢
      exact started_go_turns fuel updated next result found
    | ok value => simp [started.go, Config.successors, isRequest] at found
    | error exception => simp [started.go, Config.successors, isRequest] at found
    | _ =>
      simp only [started.go, Config.successors, isRequest, ite_true] at found ⊢
      cases fuel with
      | zero => simp [started.go] at found
      | succ fuel =>
        simp only [started.go, Option.some.injEq] at found ⊢
        exact ⟨_, _, _, found.symm, rfl⟩

/-- A configuration without steps, none of whose processes waits forever,
meets `stuck`. -/
def StuckMeets (stuck : Config Term → Bool) (config : Config Term) : Prop :=
  ∀ state tasks finished, config = .running state tasks finished false → (∀ entry ∈ tasks, entry.2.idle = false) →
    (∀ event next, ¬ Step config event next) → stuck config = true

/-! #### Ghosts the search checked

`closed` checks the ghosts it finds (`ghostsChecked`), and a law proves them
alike (`GhostsAlike`). These give what the soundness argument needs of the
roots of the children they start. -/

theorem eraseTurns_of_turnless {input : Input} (turnless : input.turnless = true) : input.eraseTurns = input := by
  cases input <;> simp_all [Input.turnless, Input.eraseTurns]

theorem turnless_of_eraseTurns {input : Input} (turnless : input.eraseTurns.turnless = true) : input.turnless = true := by
  cases input <;> simp_all [Input.turnless, Input.eraseTurns]

/-- A process about to spawn never waited forever since it started. -/
theorem noWait_of_spawning {α : Type} {elapsed : PID → Nat → Nat} {root : Task α} {inputs : List Input}
    (settles : Settles elapsed root inputs) (spawning : (replayAll elapsed root inputs).Spawning) :
    .wait (.choose []) ∉ inputs := by
  intro inside
  obtain ⟨earlier, suffix, rfl⟩ := List.append_of_mem inside
  have settlesSuffix := Settles.of_append settles
  obtain ⟨_, -, -, forever, -⟩ := settlesSuffix
  have waiting := (forever rfl).replay_wait elapsed
  rw [← replayAll_cons] at waiting
  have whole := Settles.idle_append waiting settles
  have apart : ∀ task : Task α, task.WaitsForever → task.Spawning → False := by
    intro task forever spawning
    cases spawning; cases forever
  exact apart _ whole spawning

/-- Inputs without waiting for no choice whose erasures are turnless inputs are
those inputs. -/
theorem eq_of_erased : ∀ {inputs ghost : List Input}, .wait (.choose []) ∉ inputs →
    (∀ input ∈ ghost, input.turnless = true) → inputs.filterMap eraseStep = ghost → inputs = ghost
  | [], _, _, _, same => by simpa using same
  | input :: rest, ghost, noWait, turnless, same => by
    have notWait : input ≠ .wait (.choose []) := fun same => noWait (same ▸ List.mem_cons_self)
    simp only [List.filterMap_cons, eraseStep, notWait, ↓reduceIte] at same
    subst same
    have erased : input.eraseTurns = input :=
      eraseTurns_of_turnless (turnless_of_eraseTurns (turnless _ List.mem_cons_self))
    have rest' := eq_of_erased (fun inside => noWait (List.mem_cons_of_mem _ inside))
      (fun x inside => turnless x (List.mem_cons_of_mem _ inside)) rfl
    rw [erased]
    exact congrArg (input :: ·) rest'

/-- Inputs that start no child start every child as their process spawned it. -/
theorem childrenSpawned_of_noChild {elapsed : PID → Nat → Nat} {root : Task Term} :
    ∀ {inputs : List Input}, (∀ input ∈ inputs, input ≠ .child) → ChildrenSpawned elapsed root inputs
  | [], _ => trivial
  | input :: rest, noChild => by
    have rest' := childrenSpawned_of_noChild (elapsed := elapsed) (root := root)
      fun x inside => noChild x (List.mem_cons_of_mem _ inside)
    have notChild := noChild input List.mem_cons_self
    cases input <;> first | exact absurd rfl notChild | exact rest'

/-- A process about to spawn, below one rebuilt, is about to spawn the same
child alike. -/
theorem rebuilt_spawning {α : Type} {task task' : Task α} (rebuilt : Rebuilt task task') (spawning : task.Spawning) :
    ∃ (β : Type) (options : SpawnOptions) (child : Result Term) (next : PID → Result β)
      (finish : Except Exception β → Option (Except Exception α)) (loop loop' : Loop β),
      task = ⟨.schedule options child next, finish, none, loop⟩ ∧
        task' = ⟨.schedule options child next, finish, none, loop'⟩ := by
  have below := rebuilt
  cases spawning with
  | mk =>
    cases below with
    | same loops => exact ⟨_, _, _, _, _, _, _, rfl, rfl⟩

/-- Histories explained by roots are explained by more roots. -/
theorem Explained.mono {elapsed : PID → Nat → Nat} {roots roots' : List (PID × Task Term)}
    {tasks : List (PID × Task Term)} {hist : Hist} (explained : Explained elapsed roots tasks hist)
    (more : ∀ origin root, roots.lookup origin = some root → roots'.lookup origin = some root) :
    Explained elapsed roots' tasks hist := fun entry inside => by
  obtain ⟨origin, inputs, digest, root, found, rooted, replayed, anchored⟩ := explained entry inside
  exact ⟨origin, inputs, digest, root, found, more _ _ rooted, replayed, anchored⟩

theorem find?_congr' {α : Type _} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | x :: rest, same => by
    have rest' := find?_congr' (p := p) (q := q) fun y inside => same y (List.mem_cons_of_mem _ inside)
    rw [List.find?_cons, List.find?_cons, same x List.mem_cons_self, rest']

/-- Ghosts with the same groups' first group have the same representative. -/
theorem representative_eq {groups : List (List Nat)} {ghosts : List (PID × List Input)}
    {ghost ghost' : PID × List Input} (inside : ghost ∈ ghosts) {n m : Nat} (named : ghost.1 = [n])
    (named' : ghost'.1 = [m])
    (grouped : ∃ group ∈ groups, n ∈ group) (same : ∀ group ∈ groups, n ∈ group ↔ m ∈ group) :
    representative groups ghosts ghost = representative groups ghosts ghost' := by
  have found : groups.find? (·.contains n) = groups.find? (·.contains m) := by
    refine find?_congr' fun group inside => ?_
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
    exact same group inside
  obtain ⟨group₀, inside₀, member₀⟩ := grouped
  cases first : groups.find? (·.contains n) with
  | none =>
    have := List.find?_eq_none.mp first group₀ inside₀
    simp [member₀] at this
  | some group =>
    have member : n ∈ group := by
      have := List.find?_some first
      simpa using this
    have member' : m ∈ group := by
      have := List.find?_some (found ▸ first)
      simpa using this
    unfold representative
    rw [named, named']
    simp only [first, ← found]
    -- The first ghost of that group, which both find.
    cases inner : ghosts.find? (inGroup group) with
    | none =>
      -- The ghost itself has its child in the group.
      have := List.find?_eq_none.mp inner ghost inside
      simp [inGroup, named, member] at this
    | some chosen => rfl

theorem spawning_of_spawning {α : Type} {task : Task α} (spawning : task.spawning = true) : task.Spawning := by
  cases task with
  | mk computation finish wait loop =>
    cases computation <;> cases wait <;> first | exact .mk | simp [Task.spawning] at spawning

/-- What `closed` checks of the ghosts it finds. -/
theorem ghostsChecked_spec {groups : List (List Nat)} {bound : Nat} {elapsed : PID → Nat → Nat} {rootTL : Task Term}
    {ghosts : List (PID × List Input)} (checked : ghostsChecked groups bound elapsed [([], rootTL)] ghosts = true) :
    (ghosts.map (·.1)).Nodup ∧ ∀ ghost ∈ ghosts,
      (∃ n, ghost.1 = [n] ∧ ∀ group ∈ groups, n ∈ group → ∀ m ∈ group, ∃ other ∈ ghosts, other.1 = [m]) ∧
      (∀ input ∈ ghost.2, input.turnless = true ∧ input ≠ .child ∧ input ≠ .wait (.choose []) ∧
        ∃ input', Canonical.input (keptNames groups bound) input = some input') ∧
      (replayAll elapsed rootTL ghost.2).Spawning := by
  cases ghosts with
  | nil => exact ⟨.nil, fun _ inside => by cases inside⟩
  | cons first rest =>
  simp only [ghostsChecked, List.isEmpty_cons, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at checked
  obtain ⟨distinct, each⟩ := checked
  refine ⟨distinct, fun ghost inside => ?_⟩
  obtain ⟨⟨named, plain⟩, spawning⟩ := each ghost inside
  refine ⟨?_, fun input member => ?_, spawning_of_spawning spawning⟩
  · revert named
    match ghost with
    | ([n], inputs) =>
      intro named
      refine ⟨n, rfl, fun group grouped member m inside' => ?_⟩
      simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq] at named
      rcases named group grouped with outside | all
      · simp [member] at outside
      · simpa using all m inside'
    | ([], _) => intro named; simp at named
    | (_ :: _ :: _, _) => intro named; simp at named
  · have := plain input member
    simp only [bne_iff_ne, ne_eq, Option.isSome_iff_exists] at this
    obtain ⟨⟨⟨turnless, notChild⟩, notWait⟩, kept⟩ := this
    exact ⟨turnless, notChild, notWait, kept⟩

/-- The inputs of a ghost name nothing a renaming the search uses changes. -/
theorem ghost_kept {groups : List (List Nat)} {bound : Nat} {ρ : Renaming}
    (fixes : ∀ n ≤ bound, ρ.count [] n = n) (swaps : RootSwaps groups ρ) {inputs : List Input}
    (kept : ∀ input ∈ inputs, input.turnless = true ∧
      ∃ input', Canonical.input (keptNames groups bound) input = some input') :
    inputs.map (renameInput ρ) = inputs := by
  conv => rhs; rw [← List.map_id inputs]
  refine List.map_congr_left fun input member => ?_
  obtain ⟨turnless, input', found⟩ := kept input member
  exact (input_keeps (keptNames_keeps fixes swaps) input input' turnless found).2

/-- The root's inputs that start no child, as its own, fit renamings that keep
its counts up to `bound`. -/
theorem inputsFit_root {ρ : Renaming} : ∀ {inputs : List Input},
    (∀ input ∈ inputs, input ≠ .child ∧ InputFits ρ [] input) → InputsFit ρ [] [] inputs
  | [], _ => rfl
  | input :: rest, each => by
    have rest' := inputsFit_root fun x inside => each x (List.mem_cons_of_mem _ inside)
    obtain ⟨notChild, fits⟩ := each input List.mem_cons_self
    cases input <;> first | exact absurd rfl notChild | exact ⟨fits, rest'⟩

theorem eraseInputs_of_plain : ∀ {inputs : List Input},
    (∀ input ∈ inputs, input.turnless = true ∧ input ≠ .wait (.choose [])) → eraseInputs inputs = inputs
  | [], _ => rfl
  | input :: rest, each => by
    obtain ⟨turnless, notWait⟩ := each input List.mem_cons_self
    have rest' := eraseInputs_of_plain fun x inside => each x (List.mem_cons_of_mem _ inside)
    simp only [eraseInputs, List.filter_cons, bne_iff_ne, ne_eq, notWait, not_false_eq_true,
      ↓reduceIte, List.map_cons] at rest' ⊢
    rw [eraseTurns_of_turnless turnless, rest']

open Classical in
/-- The run's roots of the ghosts' children: of each ghost the root settles
over and spawns at, its root replayed, starting the child. -/
noncomputable def ghostRootsR (elapsed : PID → Nat → Nat) (root : Task Term) (ghosts : List (PID × List Input)) :
    List (PID × Task Term) :=
  (ghosts.filter fun ghost => decide (Settles elapsed root ghost.2 ∧ (replayAll elapsed root ghost.2).Spawning)).map
    fun ghost => (ghost.1, replayAll elapsed root (.child :: ghost.2))

/-- A process about to spawn settles over starting the child. -/
theorem settles_child {α : Type} {elapsed : PID → Nat → Nat} {root : Task α} {inputs : List Input}
    (settles : Settles elapsed root inputs) (spawning : (replayAll elapsed root inputs).Spawning) :
    Settles elapsed root (.child :: inputs) := by
  refine ⟨settles, fun forever => ?_, ?_, (fun same => by cases same), fun _ => spawning⟩
  · exfalso
    have apart : ∀ task : Task α, task.WaitsForever → task.Spawning → False := by
      intro task forever spawning
      cases spawning; cases forever
    exact apart _ forever spawning
  · revert spawning
    generalize replayAll elapsed root inputs = task
    intro spawning
    cases spawning
    trivial

/-- The ghosts `closed` checked, alike as a law proves them, give the roots of
their children what the soundness argument needs: renamings that keep the
root's counts and permute the groups relate each to the one of the child it
renames to, the run's are rebuilt into the search's, and each starts every
child it should fresh. -/
theorem ghosts_sound {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count)
    {groups : List (List Nat)} {counts : List (PID × Nat)} {bound : Nat} {ghosts : List (PID × List Input)}
    {reduce : Bool} {rootR rootTL : Task Term} (rebuiltRoot : Rebuilt rootR rootTL)
    (choosesRoot : rootR.choosesNone = true → rootTL.choosesNone = true)
    (rootRenamed : ∀ ρ : Renaming, (∀ entry ∈ counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → RootSwaps groups ρ →
      TaskRenamed ρ [] (ResultRenamed.Same ρ) rootTL rootTL)
    (boundFixed : ∀ ρ : Renaming, (∀ entry ∈ counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n) →
      ∀ n ≤ bound, ρ.count [] n = n)
    (checked : ghostsChecked groups bound elapsed [([], rootTL)] ghosts = true)
    (alike : ∀ ghost ∈ ghosts, (∀ pid, (replayAll elapsed rootTL ghost.2).replay elapsed (.spawn pid) =
        (replayAll elapsed rootTL ghost.2).replay elapsed (.spawn [0])) ∧
      replayAll elapsed rootTL (.child :: ghost.2) =
        replayAll elapsed rootTL (.child :: (representative groups ghosts ghost).2)) :
    (∀ ρ : Renaming, (∀ entry ∈ counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → RootSwaps groups ρ →
      ∀ origin root, (([], rootTL) :: ghostRoots elapsed [([], rootTL)] ghosts).lookup origin = some root →
        ∃ root', (([], rootTL) :: ghostRoots elapsed [([], rootTL)] ghosts).lookup (ρ.name origin) = some root' ∧
          TaskRenamed ρ origin (ResultRenamed.Same ρ) root root') ∧
    RootsBelow (([], rootR) :: ghostRootsR elapsed rootR ghosts) (([], rootTL) :: ghostRoots elapsed [([], rootTL)] ghosts) ∧
    GhostsFit elapsed (([], rootR) :: ghostRootsR elapsed rootR ghosts) ⟨counts, groups, ghosts, reduce⟩ ∧
    (∀ origin root root', (([], rootR) :: ghostRootsR elapsed rootR ghosts).lookup origin = some root →
      (([], rootTL) :: ghostRoots elapsed [([], rootTL)] ghosts).lookup origin = some root' →
      root.choosesNone = true → root'.choosesNone = true) := by
  obtain ⟨distinct, each⟩ := ghostsChecked_spec checked
  have ghostRootsEq : ghostRoots elapsed [([], rootTL)] ghosts =
      ghosts.map fun ghost => (ghost.1, replayAll elapsed rootTL (.child :: ghost.2)) := by
    simp [ghostRoots]
  rw [ghostRootsEq]
  -- Each ghost's child is a child of the root.
  have named : ∀ ghost ∈ ghosts, ∃ n, ghost.1 = [n] := fun ghost inside =>
    let ⟨n, same, _⟩ := (each ghost inside).1; ⟨n, same⟩
  have notRoot : ∀ ghost ∈ ghosts, ghost.1 ≠ [] := fun ghost inside same => by
    obtain ⟨n, named⟩ := named ghost inside
    rw [named] at same; cases same
  -- The roots of the search and of the run, by distinct pids.
  have distinctTL : (([], rootTL) :: ghosts.map fun ghost => (ghost.1, replayAll elapsed rootTL (.child :: ghost.2))).Pairwise
      fun entry entry' => entry.1 ≠ entry'.1 := by
    refine List.pairwise_cons.mpr ⟨fun entry inside => ?_, ?_⟩
    · obtain ⟨ghost, member, rfl⟩ := List.mem_map.mp inside
      exact fun same => notRoot ghost member same.symm
    · rw [List.pairwise_map]
      exact List.pairwise_map.mp distinct
  have distinctR : (([], rootR) :: ghostRootsR elapsed rootR ghosts).Pairwise fun entry entry' => entry.1 ≠ entry'.1 := by
    refine List.pairwise_cons.mpr ⟨fun entry inside => ?_, ?_⟩
    · simp only [ghostRootsR, List.mem_map, List.mem_filter] at inside
      obtain ⟨ghost, ⟨member, -⟩, rfl⟩ := inside
      exact fun same => notRoot ghost member same.symm
    · simp only [ghostRootsR, List.pairwise_map]
      exact (List.pairwise_map.mp distinct).filter _
  have plain := fun ghost inside => (each ghost inside).2.1
  have keptAll : ∀ ρ : Renaming, (∀ entry ∈ counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → RootSwaps groups ρ →
      ∀ ghost ∈ ghosts, ghost.2.map (renameInput ρ) = ghost.2 := fun ρ fixes swaps ghost inside =>
    ghost_kept (boundFixed ρ fixes) swaps fun input member =>
      ⟨(plain ghost inside input member).1, (plain ghost inside input member).2.2.2⟩
  have childPlain : ∀ ghost ∈ ghosts, ∀ input ∈ Input.child :: ghost.2,
      input.turnless = true ∧ input ≠ .wait (.choose []) := by
    intro ghost inside input member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨rfl, fun same => by cases same⟩
    · exact ⟨(plain ghost inside input member).1, (plain ghost inside input member).2.2.1⟩
  have erasedAll : ∀ ghost ∈ ghosts, eraseInputs ghost.2 = ghost.2 := fun ghost inside =>
    eraseInputs_of_plain fun input member =>
      ⟨(plain ghost inside input member).1, (plain ghost inside input member).2.2.1⟩
  have lookupTL : ∀ ghost ∈ ghosts, (([], rootTL) :: ghosts.map fun ghost =>
      (ghost.1, replayAll elapsed rootTL (.child :: ghost.2))).lookup ghost.1 =
        some (replayAll elapsed rootTL (.child :: ghost.2)) := fun ghost inside =>
    lookup_of_mem distinctTL (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨ghost, inside, rfl⟩))
  have shape : ∀ task : Task Term, task.Spawning → ∃ (β : Type) (options : SpawnOptions) (child : Result Term)
      (next : PID → Result β) (finish : Except Exception β → Option (Except Exception Term)) (loop : Loop β),
      task = ⟨.schedule options child next, finish, none, loop⟩ := by
    intro task spawning
    cases spawning
    exact ⟨_, _, _, _, _, _, rfl⟩
  -- A ghost's child is related to itself by every renaming the search uses.
  have renamedGhost : ∀ ρ : Renaming, (∀ entry ∈ counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → RootSwaps groups ρ →
      ∀ ghost ∈ ghosts, TaskRenamed ρ ghost.1 (ResultRenamed.Same ρ) (replayAll elapsed rootTL (.child :: ghost.2))
        (replayAll elapsed rootTL (.child :: ghost.2)) := by
    intro ρ fixes swaps ghost inside
    obtain ⟨n, named⟩ := named ghost inside
    have kept := keptAll ρ fixes swaps ghost inside
    have fits : InputsFit ρ [] ghost.1 (.child :: ghost.2) := by
      show InputsFit ρ [] ghost.1.dropLast ghost.2
      rw [named]
      refine inputsFit_root fun input member => ⟨(plain ghost inside input member).2.1, ?_⟩
      obtain ⟨input', found⟩ := (plain ghost inside input member).2.2.2
      exact inputFits_of_kept (boundFixed ρ fixes) found
    have spawned : ChildrenSpawned elapsed rootTL ((Input.child :: ghost.2).map (renameInput ρ)) := by
      rw [List.map_cons, show renameInput ρ .child = .child from rfl, kept]
      refine ⟨childrenSpawned_of_noChild fun input member => (plain ghost inside input member).2.1, ?_⟩
      obtain ⟨β, options, child, next, finish, loop, same⟩ := shape _ (each ghost inside).2.2
      exact ⟨β, options, child, next, finish, loop, same⟩
    have related := replayAll_rename elapsed ignores ρ (rootRenamed ρ fixes swaps) fits
      (fun input member => eraseTurns_of_turnless (childPlain ghost inside input member).1) spawned
    rwa [List.map_cons, show renameInput ρ .child = .child from rfl, kept] at related
  refine ⟨fun ρ fixes swaps origin root found => ?_, fun origin root found => ?_, ⟨?_, ?_, ?_⟩,
    fun origin root root' foundR found chooses => ?_⟩
  · -- Renamings relate each root to the one of the process it renames to.
    rcases List.mem_cons.mp (mem_of_lookup found) with same | inside
    · simp only [Prod.mk.injEq] at same
      obtain ⟨sameOrigin, sameRoot⟩ := same
      refine ⟨rootTL, by rw [sameOrigin]; simp [Renaming.name_nil], ?_⟩
      rw [sameOrigin, sameRoot]
      exact rootRenamed ρ fixes swaps
    · obtain ⟨ghost, member, same⟩ := List.mem_map.mp inside
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      obtain ⟨n, named, closedGroups⟩ := (each ghost member).1
      have nameN : ρ.name ghost.1 = [ρ.number [] n] := by rw [named]; rfl
      by_cases grouped : ∃ group ∈ groups, n ∈ group
      · obtain ⟨group, groupInside, memberN⟩ := grouped
        have sameGroups : ∀ group ∈ groups, n ∈ group ↔ ρ.number [] n ∈ group :=
          fun group inside => (swaps.1 group inside n).symm
        obtain ⟨other, otherInside, otherNamed⟩ :=
          closedGroups group groupInside memberN _ ((sameGroups group groupInside).mp memberN)
        refine ⟨replayAll elapsed rootTL (.child :: other.2), by rw [nameN, ← otherNamed]; exact lookupTL other otherInside,
          ?_⟩
        have equal : replayAll elapsed rootTL (.child :: ghost.2) = replayAll elapsed rootTL (.child :: other.2) := by
          rw [(alike ghost member).2, (alike other otherInside).2,
            representative_eq member named otherNamed ⟨group, groupInside, memberN⟩ sameGroups]
        rw [← equal]
        exact renamedGhost ρ fixes swaps ghost member
      · have fixedN : ρ.number [] n = n := swaps.2 n fun group inside memberN => grouped ⟨group, inside, memberN⟩
        exact ⟨_, by rw [nameN, fixedN, ← named]; exact lookupTL ghost member, renamedGhost ρ fixes swaps ghost member⟩
  · -- The run's roots are rebuilt into the search's.
    rcases List.mem_cons.mp (mem_of_lookup found) with same | inside
    · simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      exact ⟨rootTL, by simp, rebuiltRoot⟩
    · simp only [ghostRootsR, List.mem_map, List.mem_filter, decide_eq_true_eq] at inside
      obtain ⟨ghost, ⟨member, settles, spawningR⟩, same⟩ := inside
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      refine ⟨_, lookupTL ghost member, ?_⟩
      have rebuilt := replayAll_below elapsed rebuiltRoot (settles_child settles spawningR)
      rwa [eraseInputs_of_plain (childPlain ghost member)] at rebuilt
  · -- The root starts each ghost's child as its root.
    intro origin root inputs child found settles spawning fresh
    simp only [Fixed.fresh, Bool.and_eq_true, List.isEmpty_iff, List.any_eq_true, beq_iff_eq] at fresh
    obtain ⟨rfl, ghost, member, rfl, sameInputs⟩ := fresh
    have rootIs : root = rootR := by simp at found; exact found.symm
    subst rootIs
    have inputsEq := eq_of_erased (noWait_of_spawning settles spawning)
      (fun input inside => (plain ghost member input inside).1) sameInputs
    subst inputsEq
    refine ⟨lookup_of_mem distinctR (List.mem_cons_of_mem _ ?_), fun pid => ?_⟩
    · simp only [ghostRootsR, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨ghost, ⟨member, settles, spawning⟩, rfl⟩
    · have rebuilt := replayAll_below elapsed rebuiltRoot settles
      rw [erasedAll ghost member] at rebuilt
      obtain ⟨β, options, child', next, finish, loop, loop', shapeR, shapeTL⟩ := rebuilt_spawning rebuilt spawning
      have ignored := (alike ghost member).1 pid
      rw [shapeTL] at ignored
      rw [shapeR]
      simp only [Task.replay, Task.mk.injEq, heq_eq_eq, true_and] at ignored ⊢
      exact ⟨by rw [ignored.1], trivial⟩
  · exact fun ρ fixes swaps ghost inside => keptAll ρ fixes swaps ghost inside
  · exact fun ghost inside input member =>
      ⟨eraseTurns_of_turnless (plain ghost inside input member).1, (plain ghost inside input member).2.1⟩
  · -- A ghost's child, as the run starts it, chooses from no values only if the search's does.
    rcases List.mem_cons.mp (mem_of_lookup foundR) with same | inside
    · simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      have rootIs : root' = rootTL := by simp at found; exact found.symm
      subst rootIs
      exact choosesRoot chooses
    · simp only [ghostRootsR, List.mem_map, List.mem_filter, decide_eq_true_eq] at inside
      obtain ⟨ghost, ⟨member, settles, spawningR⟩, same⟩ := inside
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      rw [lookupTL ghost member] at found
      cases found
      have rebuilt := replayAll_below elapsed rebuiltRoot settles
      rw [erasedAll ghost member] at rebuilt
      obtain ⟨β, options, child', next, finish, loop, loop', shapeR, shapeTL⟩ := rebuilt_spawning rebuilt spawningR
      rw [replayAll_cons, shapeR] at chooses
      rw [replayAll_cons, shapeTL]
      simp only [Task.replay, Task.child] at chooses ⊢
      rwa [choosesNone_loop] at chooses

/-- Without groups there are no ghosts, which are alike. -/
public theorem ghostsAlike_nil (computation : Result Term) (time : Nat → Nat) : GhostsAlike computation time [] := by
  simp [GhostsAlike, ghostsFor]

/-- A closed program accepts every configuration its runs reach, whatever
turns its loops take, when its first processes are their own renamings for any
renaming that fixes what they allocated before starting to run and permutes
each group of `groups` of the root's children among itself, keeping its other
children, and accepting is kept by such renamings that fit the state, by taking
turns of loops, and by a process's own forced step or forced handling of a
signal, taken backwards (`acceptForced`), and holds while the program starts.
A configuration without steps, none of whose processes waits forever, also
meets `stuck`, when renaming and taking a loop's turns keep it (`StuckMeets`).
Neither may depend on the order of the tasks (`acceptPerm`, `stuckPerm`), and
the program's ghosts must be alike (`GhostsAlike`).

Configurations are accepted when one above them is, with more turns left in
its loops, or with a task in place of one waiting for a choice from no values.
So `accept` can state what holds at every point of a run, such as of the
states servers recorded, but not what holds once a run ends, as a run that
ends may be below one that does not. -/
theorem closed_sound {groups : List (List Nat)} {computation : Result Term} {accept stuck : Config Term → Bool}
    {budget : Nat} {time : Nat → Nat} {reduce : Bool}
    (closes : closed computation accept budget time stuck groups reduce = true)
    (equivariant : ∀ ρ : Renaming, RootSwaps groups ρ → Equivariant.Rel ρ [] computation computation)
    (alike : GhostsAlike computation time groups)
    (startAccepted : ∀ env computation' turns, accept (.start env computation' (fun _ count => time count) turns) = true)
    (acceptRenamed : ∀ ρ state tasks finished exhausted config', ρ.Fits state → RootSwaps groups ρ →
      (∀ entry ∈ tasks, state.alive entry.1 = true) →
      ConfigRenamed ρ (ResultRenamed.Same ρ) (.running state tasks finished exhausted) config' →
      accept (.running state tasks finished exhausted) = true → accept config' = true)
    (acceptBelow : ∀ config config', ConfigBelow .positive config config' → accept config' = true →
      accept config = true)
    (stuckRenamed : ∀ ρ state tasks finished exhausted config', ρ.Fits state → RootSwaps groups ρ →
      (∀ entry ∈ tasks, state.alive entry.1 = true) →
      ConfigRenamed ρ (ResultRenamed.Same ρ) (.running state tasks finished exhausted) config' →
      stuck (.running state tasks finished exhausted) = true → stuck config' = true)
    (stuckBelow : ∀ config config', ConfigBelow .positive config config' → stuck config' = true →
      stuck config = true)
    (acceptPerm : ∀ state tasks tasks' finished exhausted, tasks.Perm tasks' →
      accept (.running state tasks' finished exhausted) = true → accept (.running state tasks finished exhausted) = true)
    (stuckPerm : ∀ state tasks tasks' finished exhausted, tasks.Perm tasks' →
      stuck (.running state tasks' finished exhausted) = true → stuck (.running state tasks finished exhausted) = true)
    (acceptForced : ∀ state tasks finished key event next,
      (Config.running state tasks finished false).Reachable (fun _ count => time count) → key.takenAlone = true →
      (key, event, next, true) ∈ (Config.running state tasks finished false).taggedSteps →
      accept next = true → accept (.running state tasks finished false) = true) :
    ∀ turns events config, Run (.start {} computation (fun _ count => time count) turns) events config →
      accept config = true ∧ StuckMeets stuck config := by
  intro turns events config run
  have ignores : ∀ processId processId' count,
      (fun (_ : PID) count => time count) processId count = (fun (_ : PID) count => time count) processId' count :=
    fun _ _ _ => rfl
  unfold closed withStart at closes
  simp only at closes
  unfold GhostsAlike at alike
  simp only at alike
  generalize (fun (_ : PID) count => time count) = elapsed at closes startAccepted run ignores acceptForced alike
  cases found : started computation elapsed with
  | none => rw [found] at closes; cases closes
  | some first =>
  rw [found] at closes
  -- The run's start phase ends alike, with a root taking the run's turns.
  obtain ⟨state, processId, computation₀, rfl, foundR⟩ := started_go_turns (turns := turns) 1000 {} computation _ found
  simp only at closes
  generalize ghostsFor computation elapsed groups = ghosts at closes alike
  generalize countsEq : keepRoot (fixedOf state) (ghostBound ghosts) = counts at closes
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at closes
  obtain ⟨⟨⟨rootPids, starts⟩, checkedGhosts⟩, closes⟩ := closes
  -- The root is the run's first process.
  let identity : Renaming := ⟨fun _ n => n, fun _ _ _ same => same, fun _ => rfl, fun _ n => n,
    fun _ _ _ less => less, fun _ => rfl⟩
  have identitySwaps : RootSwaps groups identity := ⟨fun _ _ _ => Iff.rfl, fun _ _ => rfl⟩
  have rooted₀ := rooted_of_equivariant found starts equivariant
  obtain ⟨env', computation', same, owned, -⟩ := start_phase (ρ := identity) (fun _ _ => rfl) 1000 {} computation _
    found starts (equivariant identity identitySwaps) (envOf_empty identity)
  simp only [Config.running.injEq, List.cons.injEq, Prod.mk.injEq, and_true] at same
  obtain ⟨-, samePid, -⟩ := same
  rw [owned] at samePid
  subst samePid
  have rootRenamed : ∀ ρ : Renaming, (∀ entry ∈ counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → RootSwaps groups ρ →
      TaskRenamed ρ [] (ResultRenamed.Same ρ) (Task.root computation₀ (some Canonical.turnsLeft))
        (Task.root computation₀ (some Canonical.turnsLeft)) := fun ρ fixes swaps =>
    (rooted₀ ρ fixes swaps [] _ (by simp)).2
  have boundFixed : ∀ ρ : Renaming, (∀ entry ∈ counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n) →
      ∀ n ≤ (counts.lookup []).getD 0, ρ.count [] n = n := by
    intro ρ fixes n le
    cases bound : counts.lookup [] with
    | none => rw [bound] at le; simp only [Option.getD_none, Nat.le_zero] at le; subst le; exact ρ.countZero []
    | some upTo => rw [bound] at le; exact fixes ([], upTo) (mem_of_lookup bound) n le
  have positive : ∀ fuel, Counts.slack rebuiltSlack (turns.getD fuel) ((some Canonical.turnsLeft).getD fuel) := by
    intro fuel
    rw [Option.getD_some]
    exact slack_turnsLeft _
  have rebuiltRoot : Rebuilt (Task.root computation₀ turns) (Task.root computation₀ (some Canonical.turnsLeft)) :=
    .same (.top _ _ positive)
  have choosesRoot : (Task.root computation₀ turns).choosesNone = true →
      (Task.root computation₀ (some Canonical.turnsLeft)).choosesNone = true := fun chooses => by
    rw [show (Task.root computation₀ (some Canonical.turnsLeft)).choosesNone =
        (Task.root computation₀ turns).choosesNone from (choosesNone_loop _ _ _ _ _).symm]
    exact chooses
  -- What the law proves of the ghosts, each.
  have ghostRootIs : ghostRoot computation elapsed = some (Task.root computation₀ (some Canonical.turnsLeft)) := by
    unfold ghostRoot
    rw [found]
  rw [ghostRootIs] at alike
  simp only [Option.map_some, Option.some.injEq, List.map_inj_left, Prod.mk.injEq] at alike
  have alike' : ∀ ghost ∈ ghosts, (∀ pid, (replayAll elapsed (Task.root computation₀ (some Canonical.turnsLeft))
        ghost.2).replay elapsed (.spawn pid) =
      (replayAll elapsed (Task.root computation₀ (some Canonical.turnsLeft)) ghost.2).replay elapsed (.spawn [0])) ∧
      replayAll elapsed (Task.root computation₀ (some Canonical.turnsLeft)) (.child :: ghost.2) =
        replayAll elapsed (Task.root computation₀ (some Canonical.turnsLeft))
          (.child :: (representative groups ghosts ghost).2) := fun ghost inside =>
    ⟨fun pid => congrFun (alike ghost inside).1 pid, (alike ghost inside).2⟩
  obtain ⟨rooted, rootsBelow, ghostsFit, rootsChoose⟩ := ghosts_sound (reduce := reduce) ignores rebuiltRoot
    choosesRoot rootRenamed boundFixed checkedGhosts alike'
  revert closes
  cases keyed : keyOf ⟨counts, groups, ghosts, reduce⟩ (.running state [([], Task.root computation₀ (some Canonical.turnsLeft))]
    none false) (Hist.initial [([], Task.root computation₀ (some Canonical.turnsLeft))]) with
  | none => intro closes; cases closes
  | some start =>
  intro closes
  simp only at closes
  revert closes
  cases searched : explore elapsed ([([], Task.root computation₀ (some Canonical.turnsLeft))] ++
      ghostRoots elapsed [([], Task.root computation₀ (some Canonical.turnsLeft))] ghosts)
    ⟨counts, groups, ghosts, reduce⟩
    (fun config => accept config) stuck budget (budget + 1) [start]
    (({} : Std.HashMap Canonical.Key Nat).insert start 0) with
  | none => intro closes; cases closes
  | some keys =>
  intro _
  obtain ⟨startMember, checked⟩ := explore_start searched
  -- The start phase, and the run from where it ends.
  obtain ⟨⟨eventsS, runS⟩, through⟩ := started_go 1000 {} computation foundR
  rcases through events config run with ⟨env, computation', rfl⟩ | ⟨events', run'⟩
  · exact ⟨startAccepted env computation' turns, fun _ _ _ same => by cases same⟩
  -- The first running configuration is covered by the start key.
  have reachableS := Config.Reachable.run' (⟨⟨rfl, trivial, trivial⟩, trivial⟩ :
    (Config.start {} computation elapsed turns : Config Term).Reachable elapsed) runS
  obtain ⟨τ, tasksStart, permStart, renamedStart, fitsStart, -⟩ := keyOf_fits keyed ignores
  rw [List.singleton_perm] at permStart
  subst permStart
  -- Keys see only the processes' pids, which the run's roots share.
  have sameKey : MemoKey.of state [([], Task.root computation₀ turns)]
      (Hist.initial [([], Task.root computation₀ turns)]) none false =
      MemoKey.of state [([], Task.root computation₀ (some Canonical.turnsLeft))]
        (Hist.initial [([], Task.root computation₀ (some Canonical.turnsLeft))]) none false := by
    simp only [MemoKey.of, Hist.initial, List.map_cons, List.map_nil]
  have covered : Covered elapsed (([], Task.root computation₀ turns) ::
        ghostRootsR elapsed (Task.root computation₀ turns) ghosts) ⟨counts, groups, ghosts, reduce⟩ keys
      (.running state [([], Task.root computation₀ turns)] none false)
      (Hist.initial [([], Task.root computation₀ turns)]) :=
    ⟨reachableS, Explained.mono (roots := [([], Task.root computation₀ turns)]) (Explained.initial reachableS.2.1)
      (fun origin root found => by
        simp only [List.lookup_cons, List.lookup_nil] at found ⊢
        split at found
        · exact found
        · cases found),
      start, startMember, _, fitsStart, state, _, none, rfl, _, .refl _, by
        rw [sameKey]; exact renamedStart⟩
  have readyS : (Config.running state [([], Task.root computation₀ turns)] none false).Ready elapsed :=
    Config.Ready.run' (⟨⟨⟨rfl, trivial, trivial⟩, trivial⟩, trivial, trivial⟩ :
      (Config.start {} computation elapsed turns : Config Term).Ready elapsed) runS
  obtain ⟨readyL, pendingL⟩ := Pending.run ignores checked (fun entry inside => rootPids entry inside)
    rooted rootsBelow ghostsFit rootsChoose run' readyS (.covered covered)
  refine ⟨Pending.accepted ignores checked rooted acceptRenamed acceptBelow acceptForced acceptPerm rootsBelow pendingL readyL, ?_⟩
  intro state tasks finished same busy still
  subst same
  obtain ⟨hist', covered'⟩ := pendingL.covered_of_stuck readyL.1 still
  exact Covered.stuck ignores checked rooted stuckRenamed stuckBelow stuckPerm rootsBelow covered' busy still

/-- A closed program, accepting only configurations that never canceled a
timer yet to fire, accepts every configuration its runs reach for every time
elapsed: each step but canceling a timer yet to fire, reading the time it had
left, is the same step for another time. No step forgets a timer it canceled,
so a process's own forced step or forced handling of a signal keeps that part
of acceptance, taken backwards. -/
theorem closed_sound_uncanceled {groups : List (List Nat)} {computation : Result Term}
    {accept stuck : Config Term → Bool} {budget : Nat} {time : Nat → Nat} {reduce : Bool}
    (closes : closed computation (fun config => accept config && config.uncanceled) budget time stuck groups reduce =
      true)
    (equivariant : ∀ ρ : Renaming, RootSwaps groups ρ → Equivariant.Rel ρ [] computation computation)
    (alike : GhostsAlike computation time groups)
    (startAccepted : ∀ env computation' turns,
      accept (.start env computation' (fun _ count => time count) turns) = true)
    (acceptRenamed : ∀ ρ state tasks finished exhausted config', ρ.Fits state → RootSwaps groups ρ →
      (∀ entry ∈ tasks, state.alive entry.1 = true) →
      ConfigRenamed ρ (ResultRenamed.Same ρ) (.running state tasks finished exhausted) config' →
      accept (.running state tasks finished exhausted) = true → accept config' = true)
    (acceptBelow : ∀ config config', ConfigBelow .positive config config' → accept config' = true →
      accept config = true)
    (ignores : ∀ config : Config Term, accept (config.withElapsed fun _ count => time count) = accept config)
    (stuckRenamed : ∀ ρ state tasks finished exhausted config', ρ.Fits state → RootSwaps groups ρ →
      (∀ entry ∈ tasks, state.alive entry.1 = true) →
      ConfigRenamed ρ (ResultRenamed.Same ρ) (.running state tasks finished exhausted) config' →
      stuck (.running state tasks finished exhausted) = true → stuck config' = true)
    (stuckBelow : ∀ config config', ConfigBelow .positive config config' → stuck config' = true →
      stuck config = true)
    (stuckRetimed : ∀ config : Config Term, stuck (config.withElapsed fun _ count => time count) = stuck config)
    (acceptPerm : ∀ state tasks tasks' finished exhausted, tasks.Perm tasks' →
      accept (.running state tasks' finished exhausted) = true → accept (.running state tasks finished exhausted) = true)
    (stuckPerm : ∀ state tasks tasks' finished exhausted, tasks.Perm tasks' →
      stuck (.running state tasks' finished exhausted) = true → stuck (.running state tasks finished exhausted) = true)
    (acceptForced : ∀ state tasks finished key event next,
      (Config.running state tasks finished false).Reachable (fun _ count => time count) → key.takenAlone = true →
      (key, event, next, true) ∈ (Config.running state tasks finished false).taggedSteps →
      accept next = true → accept (.running state tasks finished false) = true) :
    ∀ turns elapsed events config, Run (.start {} computation elapsed turns) events config →
      accept config = true ∧ config.uncanceled = true ∧ StuckMeets stuck config := by
  have sound := closed_sound closes equivariant alike
    (fun env computation' turns => by simp [startAccepted, Config.uncanceled])
    (fun ρ state tasks finished exhausted config' fits children alive renamed accepted => by
      simp only [Bool.and_eq_true] at accepted ⊢
      refine ⟨acceptRenamed ρ state tasks finished exhausted _ fits children alive renamed accepted.1, ?_⟩
      rcases config' with _ | ⟨state', tasks', finished', exhausted'⟩
      · exact absurd renamed id
      obtain ⟨sameState, -, -, sameExhausted⟩ := renamed
      subst sameState sameExhausted
      have := accepted.2
      cases exhausted'
      · simpa [Config.uncanceled, Renaming.state] using this
      · simp [Config.uncanceled] at this)
    (fun config config' below accepted => by
      rcases config with _ | ⟨state, tasks, finished, exhausted⟩ <;>
        rcases config' with _ | ⟨state', tasks', finished', exhausted'⟩
      all_goals try exact absurd below id
      simp only [Bool.and_eq_true] at accepted ⊢
      refine ⟨acceptBelow _ _ below accepted.1, ?_⟩
      obtain ⟨sameState, -, -, sameExhausted⟩ := below
      subst sameState sameExhausted
      have := accepted.2
      cases exhausted'
      · simpa [Config.uncanceled] using this
      · simp [Config.uncanceled] at this) stuckRenamed stuckBelow
    (fun state tasks tasks' finished exhausted perm accepted => by
      simp only [Bool.and_eq_true] at accepted ⊢
      exact ⟨acceptPerm state tasks tasks' finished exhausted perm accepted.1, by
        cases exhausted <;> simpa [Config.uncanceled] using accepted.2⟩) stuckPerm
    (fun state tasks finished key event next reachable alone mem accepted => by
      simp only [Bool.and_eq_true] at accepted ⊢
      refine ⟨acceptForced state tasks finished key event next reachable alone mem accepted.1, ?_⟩
      -- A step never clears a canceled timer, so the configuration before canceled none.
      simp only [Config.uncanceled, Bool.not_eq_true']
      cases canceled : state.timerCanceled
      · rfl
      · have later := Config.TimerCanceled.step (config := .running state tasks finished false) canceled
          (Config.step_of_stepOf (reachable.stepOf mem))
        have uncanceled := accepted.2
        rcases next with _ | ⟨state', tasks', finished', exhausted'⟩
        · exact later.elim
        · cases exhausted'
          · simp only [Config.TimerCanceled] at later
            simp [Config.uncanceled, later] at uncanceled
          · simp [Config.uncanceled] at uncanceled)
  intro turns elapsed events config run
  suffices mirrored : ∀ {first events last}, Run first events last →
      (∃ events₀, Run (.start {} computation (fun _ count => time count) turns) events₀
        (first.withElapsed fun _ count => time count)) →
      accept last = true ∧ last.uncanceled = true ∧ StuckMeets stuck last from
    mirrored run ⟨[], .refl⟩
  intro first events last run reached
  induction run with
  | @refl current =>
    obtain ⟨events₀, run₀⟩ := reached
    obtain ⟨accepted, stops⟩ := sound _ _ _ run₀
    rw [Bool.and_eq_true] at accepted
    refine ⟨by rw [← ignores]; exact accepted.1, ?_, ?_⟩
    · rcases current with _ | ⟨state, tasks, finished, exhausted⟩
      · rfl
      · cases exhausted <;> simpa [Config.uncanceled, Config.withElapsed] using accepted.2
    intro state tasks finished same busy still
    subst same
    -- Without steps, it cancels no timer, so it has none for the other time either.
    have quiet : (Config.running state tasks finished false).cancelsTimer = false := by
      cases cancels : (Config.running state tasks finished false).cancelsTimer with
      | false => rfl
      | true =>
        obtain ⟨event, next, step, -⟩ := Config.timerCanceled_of_cancelsTimer cancels
        exact absurd step (still _ _)
    have still' : ∀ event next, ¬ Step ((Config.running state tasks finished false).withElapsed
        fun _ count => time count) event next := by
      intro event next step
      unfold Step at step
      rw [Config.retime_successors _ _ quiet] at step
      obtain ⟨⟨event', next'⟩, step', -⟩ := List.mem_map.mp step
      exact still _ _ step'
    rw [← stuckRetimed]
    exact stops _ _ _ rfl busy still'
  | @step first event next events' last' step rest ih =>
    obtain ⟨events₀, run₀⟩ := reached
    cases cancelsTimer : first.cancelsTimer
    · have step₀ : Step (first.withElapsed fun _ count => time count) event
          (next.withElapsed fun _ count => time count) := by
        unfold Step
        rw [Config.retime_successors _ _ cancelsTimer]
        exact List.mem_map.mpr ⟨(event, next), step, rfl⟩
      exact ih ⟨_, run₀.join (.single step₀)⟩
    · have cancels₀ : (first.withElapsed fun _ count => time count).cancelsTimer = true := by
        rw [Config.cancelsTimer_retime]; exact cancelsTimer
      obtain ⟨event₀, canceledNext, cancelingStep, timerCanceled⟩ :=
        Config.timerCanceled_of_cancelsTimer cancels₀
      have accepted := sound _ _ _ (run₀.join (.single cancelingStep))
      rw [Bool.and_eq_true] at accepted
      exfalso
      rcases canceledNext with _ | ⟨state, tasks, finished, exhausted⟩
      · exact timerCanceled
      · cases exhausted
        · have : state.timerCanceled = true := timerCanceled
          simp [Config.uncanceled, this] at accepted
        · simp [Config.uncanceled] at accepted

end Lynx.Concurrent.Closure
