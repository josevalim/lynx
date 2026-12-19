module

public import Lynx.Concurrent
public import Lynx.Concurrent.Kernel
public import Lynx.Concurrent.Commute
public import Lynx.Concurrent.Diamond
public import Lynx.Concurrent.Frames

/-! Checking every run of a closed program. `check` follows one run of those
that differ only in the order of steps that commute (`checkSleep`), and
`check_sound` (in `Lynx.Concurrent.Elapsed`) shows that every run of a program
it accepts ends in an accepted configuration, one without steps. Accepting a configuration by its outcome,
as `accept ·.outcome`, checks the outcome of every run. -/

public section

namespace Lynx.Concurrent.Kernel

open Lynx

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
