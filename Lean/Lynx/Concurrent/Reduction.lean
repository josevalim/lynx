module

public import Lynx.Concurrent
public import Lynx.Concurrent.Kernel
public import Lynx.Concurrent.Commute
public import Lynx.Concurrent.Diamond
public import Lynx.Concurrent.Frames

/-! Checking every run of a closed program. `checkFrom` follows every step of
every configuration, up to a depth. `check` follows one run of those that
differ only in the order of steps that commute (`checkSleep`), and
`check_sound` (in `Lynx.Concurrent.Elapsed`) shows that every run of a program
it accepts ends in an accepted configuration, one without steps. Accepting a configuration by its outcome,
as `accept ·.outcome`, checks the outcome of every run. -/

public section

namespace Lynx.Concurrent.Kernel

open Lynx

/-- Whether every run ends in an accepted outcome, following at most `depth`
steps along each run. -/
@[expose] def checkFrom (accept : Outcome α → Bool) : Nat → Config α → Bool
  | 0, _ => false
  | depth + 1, config =>
      match config.successors with
      | [] => accept config.outcome
      | successors => Kernel.all successors fun (_, next) => checkFrom accept depth next

/-- Whether every run of a program ends in an accepted configuration, one
without steps. Of the runs that differ only in the order of steps that commute
it follows one, taking at most `depth` steps along it (`check_sound`, in
`Lynx.Concurrent.Elapsed`). -/
@[expose] def check (accept : Config α → Bool) (depth : Nat) (config : Config α) : Bool :=
  checkSleep accept depth [] config

/-- How a run that `check` rejects fails. -/
inductive Failure (α : Type) where
  /-- The run ends in a configuration that is not accepted. -/
  | rejected : Config α → Failure α
  /-- The run takes more steps than the depth allows. -/
  | unfinished : Failure α

/-- The first run that `checkFrom` rejects. It mirrors `checkFrom` step by
step, following every run; keep them in sync. -/
@[expose] def counterexampleFrom (accept : Outcome α → Bool) :
    Nat → Config α → Option (List Event × Failure α)
  | 0, _ => some ([], .unfinished)
  | depth + 1, config =>
      match config.successors with
      | [] => if accept config.outcome then none else some ([], .rejected config)
      | successors => successors.findSome? fun (event, next) =>
          (counterexampleFrom accept depth next).map fun (events, failure) => (event :: events, failure)

/-- The first failure that a visit of the steps not asleep finds, as `explore`
follows them, with the event of the step that leads to it. -/
@[expose] def exploreFailure (visit : List Key → Config α → Option (List Event × Failure α))
    (stays : Key → Config α → Key → Bool) (sleep : List Key) :
    List Key → List (Key × Event × Config α) → Option (List Event × Failure α)
  | _, [] => none
  | done, (key, event, next) :: rest =>
      if Kernel.contains sleep key then exploreFailure visit stays sleep done rest
      else match visit (Kernel.filter (stays key next) (Kernel.append sleep done)) next with
        | some (events, failure) => some (event :: events, failure)
        | none => exploreFailure visit stays sleep (Kernel.append done [key]) rest

/-- The first run that `checkSleep` rejects. It mirrors `checkSleep` step by
step; keep them in sync. -/
@[expose] def counterexampleSleep (accept : Config α → Bool) :
    Nat → List Key → Config α → Option (List Event × Failure α)
  | 0, _, _ => some ([], .unfinished)
  | depth + 1, sleep, config =>
      -- A configuration a run reaches always names each process's steps by one key.
      if !config.distinctTasks then some ([], .unfinished) else
      match config.taggedSteps with
      | [] =>
          match config.successors with
          | [] => if accept config then none else some ([], .rejected config)
          | successors => successors.findSome? fun (event, next) =>
              (counterexampleSleep accept depth [] next).map fun (events, failure) => (event :: events, failure)
      | tagged =>
          match Kernel.find? (·.2.2.2) tagged with
          | some (_, event, next, _) =>
              (counterexampleSleep accept depth sleep next).map fun (events, failure) => (event :: events, failure)
          | none =>
              match Kernel.find? (·.1.chooser.isSome) tagged with
              | some (key, _, _, _) =>
                  tagged.findSome? fun (key', event, next, _) =>
                    if key'.chooser != key.chooser then none
                    else (counterexampleSleep accept depth sleep next).map fun (events, failure) =>
                      (event :: events, failure)
              | none =>
                  let steps := Kernel.map (fun (key, event, next, _) => (key, event, next)) tagged
                  exploreFailure (counterexampleSleep accept depth) (config.staysAfter steps) sleep [] steps

/-- The first run that `check` rejects, as the events of its steps and how it
fails. Evaluating it is a fast way to find why a check fails. -/
@[expose] def counterexample (accept : Config α → Bool) (depth : Nat) (config : Config α) :
    Option (List Event × Failure α) :=
  counterexampleSleep accept depth [] config

theorem checkFrom_sound {accept : Outcome α → Bool} {depth : Nat} {config last : Config α}
    {events : List Event} {outcome : Outcome α} (checked : checkFrom accept depth config = true)
    (run : Run config events last) (terminal : Terminal last outcome) : accept outcome = true := by
  induction run generalizing depth with
  | refl =>
    cases depth with
    | zero => simp [checkFrom] at checked
    | succ depth =>
      simp only [checkFrom, terminal.successors_eq_nil] at checked
      rw [← terminal.outcome_eq]; exact checked
  | step step _ ih =>
    cases depth with
    | zero => simp [checkFrom] at checked
    | succ depth =>
      simp only [checkFrom] at checked
      split at checked
      · rename_i none; simp [Step, none] at step
      · simp only [Kernel.all_eq, List.all_eq_true] at checked
        exact ih (checked _ step) terminal

/-- The configuration a schedule reaches, taking for each index the successor
at that position. -/
@[expose] def Config.follow : List Nat → Config α → Option (Config α)
  | [], config => some config
  | index :: rest, config =>
      match config.successors[index]? with
      | some (_, next) => next.follow rest
      | none => none

/-- Whether following a schedule ends without steps, in an accepted
configuration. -/
@[expose] def Config.reaches (accept : Config α → Bool) (schedule : List Nat) (config : Config α) :
    Bool :=
  match config.follow schedule with
  | some last => last.successors.isEmpty && accept last
  | none => false

/-- The position among a configuration's successors of the first own or
handle step that every run can take first (`Config.taggedSteps`): successors
list each process's own steps, then its handle steps, then its choices. -/
@[expose] def forcedIndex (state : State) (finished : Option (Except Exception α)) :
    Nat → List (List (PID × Task α) × (PID × Task α) × List (PID × Task α)) → Option Nat
  | _, [] => none
  | offset, (before, (processId, task), after) :: rest =>
    match (Task.ownTagged state processId before after finished task).findIdx? (·.2.2.2) with
    | some index => some (offset + index)
    | none =>
      let forcedHandle := match (state.process processId).queue with
        | entry :: _ => task.forcedHead state processId entry
        | [] => false
      if forcedHandle && !(task.handle state processId).isEmpty then
        some (offset + (task.own state processId).length)
      else forcedIndex state finished (offset + (task.transitions state processId).length) rest

/-- A schedule of a run that ends in an accepted configuration, searching
runs until it has made `budget` visits to configurations, and taking alone a
step every run can take first, with the visits left. The search is not
trusted: `Config.reaches` checks what it finds (`reachable_of_schedule`). -/
@[expose] def witness (accept : Config α → Bool) (budget : Nat) (config : Config α) : Option (List Nat) × Nat :=
  search budget config |>.run budget
where
  /-- The search from a configuration, with the configurations it may still
  visit as its state. Runs are no longer than the budget, which bounds the
  recursion. -/
  search : Nat → Config α → StateM Nat (Option (List Nat))
    | 0, _ => pure none
    | depth + 1, config => do
      let left ← get
      if left = 0 then return none
      set (left - 1)
      match config.successors with
      | [] => return if accept config then some [] else none
      | successors =>
        let forced := match config with
          | .running state tasks finished false => forcedIndex state finished 0 (splits tasks)
          | _ => none
        match forced.bind fun index => successors[index]?.map (index, ·.2) with
        | some (index, next) => return (← search depth next).map (index :: ·)
        | none => searchFrom (search depth) 0 successors
  /-- The first successor, by position, from which `search` finds a schedule. -/
  searchFrom (search : Config α → StateM Nat (Option (List Nat))) :
      Nat → List (Event × Config α) → StateM Nat (Option (List Nat))
    | _, [] => pure none
    | index, (_, next) :: rest => do
        match ← search next with
        | some schedule => return some (index :: schedule)
        | none => searchFrom search (index + 1) rest

/-- Following a schedule is a run. -/
theorem Config.run_of_follow {config last : Config α} :
    ∀ {schedule : List Nat}, config.follow schedule = some last → ∃ events, Run config events last
  | [], followed => by
    simp only [Config.follow, Option.some.injEq] at followed
    subst followed; exact ⟨[], .refl⟩
  | index :: rest, followed => by
    simp only [Config.follow] at followed
    split at followed
    · rename_i event next found
      obtain ⟨events, run⟩ := Config.run_of_follow followed
      exact ⟨event :: events, .step (List.mem_of_getElem? found) run⟩
    · cases followed

end Lynx.Concurrent.Kernel
