module

public import Lynx.Concurrent
import all Lynx.Concurrent.Commute
import all Lynx.Concurrent.Rename

/-! Configurations alike but for the order of their tasks take the same steps,
up to their order, to configurations again alike but for the order of their
tasks: a step depends on a process's task and the state, and puts the tasks it
gives where the process's was. Keys list tasks by pid, so that configurations
that differ by the order of their tasks share one. -/

namespace Lynx.Concurrent.Kernel.TaskPerm

open Lynx

/-- Configurations alike but for the order of their tasks. -/
def ConfigPerm {α : Type} : Config α → Config α → Prop
  | .running state tasks finished exhausted, .running state' tasks' finished' exhausted' =>
      state' = state ∧ tasks.Perm tasks' ∧ finished' = finished ∧ exhausted' = exhausted
  | config, config' => config = config'

/-- Steps alike but for the order of the tasks of the configurations they reach. -/
def StepPerm {α : Type} (step step' : Key × Event × Config α × Bool) : Prop :=
  step'.1 = step.1 ∧ step'.2.1 = step.2.1 ∧ ConfigPerm step.2.2.1 step'.2.2.1 ∧ step'.2.2.2 = step.2.2.2

theorem configPerm_refl {α : Type} : ∀ config : Config α, ConfigPerm config config
  | .running .. => ⟨rfl, .refl _, rfl, rfl⟩
  | .start .. => rfl

theorem configPerm_symm {α : Type} : ∀ {config config' : Config α}, TaskPerm.ConfigPerm config config' →
    TaskPerm.ConfigPerm config' config
  | .running .., .running .., ⟨state, perm, finished, exhausted⟩ => ⟨state.symm, perm.symm, finished.symm, exhausted.symm⟩
  | .start .., .start .., same => same.symm
  | .start .., .running .., same => same.symm
  | .running .., .start .., same => same.symm

/-- Where a task is among others with distinct pids. -/
def around {α : Type} (tasks : List (PID × Task α)) (entry : PID × Task α) :
    List (PID × Task α) × (PID × Task α) × List (PID × Task α) :=
  match splitAt entry.1 tasks with
  | some (before, task, after) => (before, (entry.1, task), after)
  | none => ([], entry, [])

theorem splitAt_cons_ne {α : Type} {other processId : PID} {task : Task α} {rest : List (PID × Task α)}
    (differ : other ≠ processId) :
    splitAt processId ((other, task) :: rest) =
      (splitAt processId rest).map fun (before, found, after) => ((other, task) :: before, found, after) := by
  simp [splitAt, differ]

/-- A task among others with distinct pids is found at its pid. -/
theorem splitAt_mem {α : Type} {tasks : List (PID × Task α)}
    (distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1) {entry : PID × Task α}
    (inside : entry ∈ tasks) :
    ∃ before after, splitAt entry.1 tasks = some (before, entry.2, after) ∧ tasks = before ++ entry :: after := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem inside
  have found : ∀ before : List (PID × Task α), (before ++ entry :: after).Pairwise
      (fun entry entry' => entry.1 ≠ entry'.1) → splitAt entry.1 (before ++ entry :: after) = some (before, entry.2, after) := by
    intro before
    induction before with
    | nil => intro _; simp [splitAt]
    | cons head rest ih =>
      intro distinct
      have apart : head.1 ≠ entry.1 := (List.pairwise_cons.mp distinct).1 entry (by simp)
      obtain ⟨other, task⟩ := head
      simp only [List.cons_append]
      rw [splitAt_cons_ne apart, ih (List.pairwise_cons.mp distinct).2]
      rfl
  exact ⟨before, after, found before distinct, rfl⟩

/-- Where a task is, its own task and the others around it. -/
theorem around_spec {α : Type} {tasks : List (PID × Task α)}
    (distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1) {entry : PID × Task α}
    (inside : entry ∈ tasks) :
    ∃ before after, around tasks entry = (before, entry, after) ∧ tasks = before ++ entry :: after := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem inside
  have found : ∀ before : List (PID × Task α), (before ++ entry :: after).Pairwise
      (fun entry entry' => entry.1 ≠ entry'.1) → splitAt entry.1 (before ++ entry :: after) = some (before, entry.2, after) := by
    intro before
    induction before with
    | nil => intro _; simp [splitAt]
    | cons head rest ih =>
      intro distinct
      have apart : head.1 ≠ entry.1 := (List.pairwise_cons.mp distinct).1 entry (by simp)
      obtain ⟨other, task⟩ := head
      simp only [List.cons_append]
      rw [splitAt_cons_ne apart, ih (List.pairwise_cons.mp distinct).2]
      rfl
  have found := found before distinct
  exact ⟨before, after, by simp [around, found], rfl⟩

/-- With distinct pids, the splits of tasks are each task's place. -/
theorem splits_eq_around {α : Type} :
    ∀ {tasks : List (PID × Task α)}, tasks.Pairwise (fun entry entry' => entry.1 ≠ entry'.1) →
      splits tasks = tasks.map (around tasks)
  | [], _ => rfl
  | (processId, task) :: rest, distinct => by
    have restDistinct := (List.pairwise_cons.mp distinct).2
    have apart := (List.pairwise_cons.mp distinct).1
    simp only [splits, List.map_cons, Kernel.map_eq, splits_eq_around restDistinct, List.map_map]
    have head : around ((processId, task) :: rest) (processId, task) = ([], (processId, task), rest) := by
      simp [around, splitAt]
    rw [head]
    congr 1
    refine List.map_congr_left fun entry inside => ?_
    have differ : processId ≠ entry.1 := apart entry inside
    obtain ⟨before, after, found, -⟩ := splitAt_mem restDistinct inside
    simp only [Function.comp_apply, around, splitAt_cons_ne differ, found, Option.map_some]


theorem perm_around {α : Type} {before after before' after' middle : List (PID × Task α)} {entry : PID × Task α}
    (perm : (before ++ entry :: after).Perm (before' ++ entry :: after')) :
    (before ++ middle ++ after).Perm (before' ++ middle ++ after') := by
  have rest : (before ++ after).Perm (before' ++ after') := by
    have one := List.perm_middle.symm.trans perm |>.trans List.perm_middle
    exact (List.perm_cons entry).mp one
  have one : (before ++ middle ++ after).Perm (middle ++ (before ++ after)) := by
    rw [List.append_assoc]; exact List.perm_append_comm_assoc _ _ _
  have two : (middle ++ (before' ++ after')).Perm (before' ++ middle ++ after') := by
    rw [List.append_assoc]; exact (List.perm_append_comm_assoc _ _ _).symm
  exact one.trans ((List.Perm.append_left middle rest).trans two)

theorem apply_perm {α : Type} (transition : Transition α) {before after before' after' : List (PID × Task α)}
    {entry : PID × Task α} (perm : (before ++ entry :: after).Perm (before' ++ entry :: after'))
    (finished : Option (Except Exception α)) (exhausted : Bool) :
    ConfigPerm (transition.apply before after finished exhausted) (transition.apply before' after' finished exhausted) := by
  unfold Transition.apply
  split
  · exact configPerm_refl _
  · exact ⟨rfl, by simpa only [Kernel.append_eq] using perm_around perm, rfl, rfl⟩

/-- A process's own steps and its handling, wherever it is among the others. -/
theorem processSteps_perm {α : Type} (state : State) (processId : PID) (task : Task α)
    {before after before' after' : List (PID × Task α)}
    (perm : (before ++ (processId, task) :: after).Perm (before' ++ (processId, task) :: after'))
    (finished : Option (Except Exception α)) (forcedHandle : Bool) :
    ListRel StepPerm
      (Task.ownTagged state processId before after finished task ++
        (task.handle state processId).map fun transition => (Key.handle processId, transition.event,
          transition.apply before after finished false, forcedHandle))
      (Task.ownTagged state processId before' after' finished task ++
        (task.handle state processId).map fun transition => (Key.handle processId, transition.event,
          transition.apply before' after' finished false, forcedHandle)) := by
  simp only [Task.ownTagged_eq, Kernel.append_eq, Kernel.map_eq]
  refine ListRel.append (ListRel.append ?_ ?_) ?_
  · exact ListRel.map_self fun transition _ => ⟨rfl, rfl, apply_perm transition perm finished false, rfl⟩
  · exact ListRel.map_self fun transition _ => ⟨rfl, rfl, apply_perm transition.1 perm finished false, rfl⟩
  · exact ListRel.map_self fun transition _ => ⟨rfl, rfl, apply_perm transition perm finished false, rfl⟩

/-- Configurations alike but for the order of their tasks, with distinct pids,
take the same steps, up to their order, to configurations again alike. -/
theorem taggedSteps_perm {α : Type} {state : State} {tasks tasks' : List (PID × Task α)}
    {finished : Option (Except Exception α)} (distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1)
    (perm : tasks.Perm tasks') :
    PermRel StepPerm (Config.running state tasks finished false).taggedSteps
      (Config.running state tasks' finished false).taggedSteps := by
  have distinct' : tasks'.Pairwise fun entry entry' => entry.1 ≠ entry'.1 :=
    (perm.pairwise_iff fun differ => Ne.symm differ).mp distinct
  have same : ConfigPerm (.running (α := α) state tasks finished false) (.running state tasks' finished false) :=
    ⟨rfl, perm, rfl, rfl⟩
  simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq]
  refine PermRel.append (PermRel.append (PermRel.append (PermRel.append ?own ?phases) ?unpark) ?fire) ?commit
  case own =>
    rw [splits_eq_around distinct, splits_eq_around distinct', List.flatMap_map, List.flatMap_map]
    refine ⟨_, ListRel.flatMap_self fun entry inside => ?_, List.Perm.flatMap_right _ perm⟩
    obtain ⟨before, after, placed, whole⟩ := around_spec distinct inside
    obtain ⟨before', after', placed', whole'⟩ := around_spec distinct' (perm.mem_iff.mp inside)
    simp only [placed, placed']
    obtain ⟨processId, task⟩ := entry
    exact processSteps_perm state processId task (whole ▸ whole' ▸ perm) finished _
  case phases =>
    refine PermRel.of (ListRel.flatMap_self fun entry _ => ListRel.append (ListRel.append ?_ ?_) ?_)
    · refine ListRel.filterMap (ListRel.self (related := Eq) fun _ _ => rfl) fun target target' _ same' => ?_
      subst same'
      cases state.linkPhase entry.1 target with
      | none => exact .none
      | some next => exact .some ⟨rfl, rfl, ⟨rfl, perm, rfl, rfl⟩, rfl⟩
    · cases state.phase entry.1 with
      | none => exact .nil
      | some next => exact .cons ⟨rfl, rfl, ⟨rfl, perm, rfl, rfl⟩, rfl⟩ .nil
    · refine ListRel.filterMap (ListRel.self (related := Eq) fun _ _ => rfl) fun reference reference' _ same' => ?_
      subst same'
      cases state.releasePhase entry.1 reference with
      | none => exact .none
      | some next => exact .some ⟨rfl, rfl, ⟨rfl, perm, rfl, rfl⟩, rfl⟩
  case unpark =>
    refine ⟨_, ListRel.filterMap (ListRel.self (related := Eq) fun _ _ => rfl) fun entry entry' _ same' => ?_,
      List.Perm.filterMap _ perm⟩
    subst same'
    cases (state.process entry.1).parked with
    | none => exact .none
    | some _ => exact .some ⟨rfl, rfl, ⟨rfl, perm, rfl, rfl⟩, rfl⟩
  case fire => exact PermRel.of (ListRel.map_self fun _ _ => ⟨rfl, rfl, ⟨rfl, perm, rfl, rfl⟩, rfl⟩)
  case commit => exact PermRel.of (ListRel.map_self fun _ _ => ⟨rfl, rfl, ⟨rfl, perm, rfl, rfl⟩, rfl⟩)

end Lynx.Concurrent.Kernel.TaskPerm
