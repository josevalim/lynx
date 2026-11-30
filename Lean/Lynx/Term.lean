module

public import Lynx.Term.DataTypes
public import Lynx.Term.Except
public import Lynx.Term.Result
public import Lynx.Term.Compare
public import Lynx.Term.Maps
public import Lynx.Term.Runner
public import Lynx.Term.Induction
public import Lynx.Term.Order
public import Lynx.Concurrent.Trace
public import Lynx.Concurrent.Termination
public import Lynx.Concurrent.Reduction
public import Lynx.Concurrent.Elapsed
public import Lynx.Concurrent.Confluence

namespace Lynx

/-- Call a definition that is not pure with the dispatcher of a program's
function table, up to the given call depth. -/
@[expose] public def apply (definition : Dispatcher → α) (table : Term.FunTable) (depth : Nat) : α :=
  definition (Dispatcher.ofTable table depth)

@[simp] public theorem apply_eq (definition : Dispatcher → α) (table : Term.FunTable) (depth : Nat) :
    apply definition table depth = definition (Dispatcher.ofTable table depth) := rfl

/-- Run a computation from a fresh runtime. Computations that make no process
requests have a single run; use `concurrent` to state what every run of the
others ends with. An `ok` or `error` outcome means every spawned process has
finished, except that an `Exception.exhausted` error means some process did not
return, such as a dynamic call exceeding its dispatcher's depth; it is not an
Erlang exception. -/
public def sequential (computation : Result α) : Outcome α :=
  (computation.run {} []).1

end Lynx

namespace Lynx.Term

@[simp, expose] public def «true» : Term := .atom "true"

@[simp, expose] public def «false» : Term := .atom "false"

end Lynx.Term

namespace Lynx

/-- Every run of a computation from a fresh runtime ends with the outcome,
whatever time elapses before timers are canceled. Runs end once no step
remains, and no run goes on forever (`Lynx.Concurrent.Config.terminates`).
Concurrent laws are stated this way: over every interleaving of the processes
and every step of their timers. -/
public def concurrent (computation : Result α) (outcome : Outcome α) : Prop :=
  ∀ elapsed events last result,
    Concurrent.Run (.start {} computation elapsed) events last →
      Concurrent.Terminal last result → result = outcome

/-- Whether an outcome is `ok true`, the outcome laws expect. -/
@[expose] public def Outcome.isTrue : Outcome Term → Bool
  | .ok (.atom "true") => true
  | _ => false

public theorem Outcome.eq_of_isTrue {outcome : Outcome Term} (accepted : outcome.isTrue = true) :
    outcome = .ok Term.true := by
  unfold Outcome.isTrue at accepted
  split at accepted
  · rfl
  · contradiction

/-- An outcome of every terminal configuration satisfying an invariant is the
outcome of every run. -/
public theorem concurrent_of_invariant (computation : Result α)
    (invariant : Concurrent.Config α → Prop) {outcome : Outcome α}
    (initial : ∀ elapsed, invariant (.start {} computation elapsed))
    (preserved : ∀ first event next, invariant first → Concurrent.Step first event next →
      invariant next)
    (terminal : ∀ config result, invariant config → Concurrent.Terminal config result →
      result = outcome) :
    concurrent computation outcome :=
  fun elapsed _ last result run final =>
    terminal last result (run.invariant preserved (initial elapsed)) final

/-- Exploring every run of a closed program establishes its outcome. Prove
`checked` by evaluation for an unknown elapsed time, with a depth bounding the
steps of each run, and an `accept` that only accepts the outcome, such as
`Lynx.Outcome.isTrue`. -/
public theorem concurrent_of_check (computation : Result α) (accept : Outcome α → Bool)
    (depth : Nat)
    (checked : ∀ elapsed,
      Concurrent.check (accept ·.outcome) depth (.start {} computation elapsed) = true)
    {outcome : Outcome α} (accepted : ∀ result, accept result = true → result = outcome) :
    concurrent computation outcome :=
  fun elapsed _ _ result run final => accepted result (by
    rw [← final.outcome_eq]
    exact Concurrent.check_sound (checked elapsed) run final.successors_eq_nil)

/-- Exploring the runs of a closed program for one elapsed time establishes
its outcome when no run cancels a timer yet to fire, whose reply depends on the
time elapsed (`Concurrent.check_sound_uncanceled`). Unlike `concurrent_of_check`,
`checked` is closed, so `lynx_native` can evaluate it. -/
public theorem concurrent_of_uncanceled_check (computation : Result α) (accept : Outcome α → Bool)
    (depth : Nat)
    (checked : Concurrent.check (fun last => accept last.outcome && last.uncanceled) depth
      (.start {} computation fun _ _ => 0) = true)
    {outcome : Outcome α} (accepted : ∀ result, accept result = true → result = outcome) :
    concurrent computation outcome :=
  fun _ _ _ result run final => accepted result (by
    rw [← final.outcome_eq]
    exact Concurrent.check_sound_uncanceled (accept := (accept ·.outcome))
      (fun config => by rw [Concurrent.Config.outcome_withElapsed]) checked run final.successors_eq_nil)

/-- Some run of a computation from a fresh runtime ends with the outcome, for
some time elapsed before timers are canceled. Laws with `reaches:` are stated
this way, so that a law can show an outcome is possible, such as each branch of
a race. -/
public def reachable (computation : Result α) (outcome : Outcome α) : Prop :=
  ∃ elapsed events last, Concurrent.Run (.start {} computation elapsed) events last ∧
    Concurrent.Terminal last outcome

/-- A run that follows a schedule reaches its outcome. Prove `found` with
`lynx_witness`, which finds the schedule in Lean's interpreter, so that the
kernel only follows it. -/
public theorem reachable_of_schedule (computation : Result α) (accept : Outcome α → Bool)
    (elapsed : PID → Nat → Nat) {schedule : List Nat}
    (found : (Concurrent.Config.start {} computation elapsed).reaches (accept ·.outcome) schedule = true)
    {outcome : Outcome α} (accepted : ∀ result, accept result = true → result = outcome) :
    reachable computation outcome := by
  unfold Concurrent.Config.reaches at found
  split at found
  · rename_i last followed
    obtain ⟨events, run⟩ := Concurrent.Config.run_of_follow followed
    simp only [Bool.and_eq_true, List.isEmpty_iff] at found
    refine ⟨elapsed, events, last, run, ?_⟩
    rw [← accepted _ found.2]
    exact .stuck found.1
  · cases found

/-- Without races, one run to a terminal configuration determines the outcome of
every run: different steps meet again, so all runs end alike. -/
public theorem concurrent_of_raceFree (computation : Result α) {outcome : Outcome α}
    (raceFree : ∀ elapsed, Concurrent.RaceFree (.start {} computation elapsed))
    (run : ∀ elapsed, ∃ events last, Concurrent.Run (.start {} computation elapsed) events last ∧
      Concurrent.Terminal last outcome) : concurrent computation outcome :=
  fun elapsed _ _ _ run' terminal' =>
    let ⟨_, _, run, terminal⟩ := run elapsed
    (raceFree elapsed).outcome_eq run terminal run' terminal'

/-- Without races, taking the first step until none remain evaluates the
outcome of every run. -/
public theorem concurrent_of_advance (computation : Result α) (steps : Nat) {outcome : Outcome α}
    (raceFree : ∀ elapsed, Concurrent.RaceFree (.start {} computation elapsed))
    (advanced : ∀ elapsed,
      ((Concurrent.Config.start {} computation elapsed).advance steps).successors.isEmpty ∧
        ((Concurrent.Config.start {} computation elapsed).advance steps).outcome = outcome) :
    concurrent computation outcome := by
  refine concurrent_of_raceFree computation raceFree fun elapsed => ?_
  obtain ⟨stuck, reached⟩ := advanced elapsed
  obtain ⟨_, run⟩ := Concurrent.Config.run_advance steps (.start {} computation elapsed)
  exact ⟨_, _, run, reached ▸ .stuck (List.isEmpty_iff.mp stuck)⟩

@[simp] public theorem sequential_ok (value : α) : sequential (.ok value) = .ok value := by
  simp [sequential]

@[simp] public theorem sequential_error (exception : Exception) :
    sequential (.error exception : Result α) = .error exception := by
  simp [sequential]

/-- A pure computation runs to `ok` exactly when it returns that value. -/
@[simp] public theorem IsPure.sequential_eq_ok_iff {computation : Result α}
    (pure : computation.IsPure) {value : α} :
    sequential computation = .ok value ↔ computation = .ok value := by
  cases computation <;> simp_all [Result.IsPure, sequential]

end Lynx
