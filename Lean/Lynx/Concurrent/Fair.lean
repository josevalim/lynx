module

public import Lynx.Concurrent.Turns

/-! Infinite runs of loops that never run out of turns, and which of them are
fair, for laws that every client keeps taking turns.

A run of the model ends: every loop counts its turns down (`Loop.continue`),
and one out of turns waits forever (`Loop.idle`). A run of a program whose
loops take any number of turns is instead a `Path`, an infinite sequence of
steps whose loops may be given more turns after any of them
(`Config.Refilled`), as a run with more turns takes the same steps (`Loop.top`).
A path is `Unspent` when no loop runs out of turns along it.

A path is fair (`Path.Fair`) when every actor that is able to step from some
point on steps again from there. An actor is what the scheduler weighs: a
process's own steps, its choices among them, its handling of its signals, the
phases of a process that ended, the sending of the monitor signals it parked,
a timer, or the persistent term update staged (`Event.actor`). A process's own
steps and its handling of signals are separate actors, as OTP runs a process's
code however many signals reach it, and a process taking its own steps still
handles its signals. Fairness per process would not do for a closure search that
takes forced steps alone (`Lynx.Concurrent.Closure.Fixed.reduce`): a process
handling signals forever could then never take its own step, which the search
takes alone, first, when every run can take it first
(`Lynx.Concurrent.Config.taggedSteps`). The proof of the progress check, which
takes forced steps alone, needs these actors. -/

public section

namespace Lynx.Concurrent

open Lynx

attribute [local instance high] Kernel.pidBEq

/-- Who takes a step, as fairness weighs them: a process's own steps, choices
included, its handling of the oldest signal it queued, the phases of a process
that ended, the parked monitor signals it sends, a timer firing, or the staged
persistent term update becoming visible. -/
inductive Actor where
  | own (processId : PID)
  | handle (processId : PID)
  | ended (processId : PID)
  | unpark (processId : PID)
  | timer (reference : List Nat)
  | commit
deriving Repr

/-- Compare actors in evaluation. -/
@[expose] def Actor.beq : Actor → Actor → Bool
  | .own processId, .own processId' | .handle processId, .handle processId'
  | .ended processId, .ended processId' | .unpark processId, .unpark processId' => processId == processId'
  | .timer reference, .timer reference' => reference == reference'
  | .commit, .commit => true
  | _, _ => false

instance : BEq Actor := ⟨Actor.beq⟩

/-- Who takes a step with an event. -/
@[expose] def Event.actor : Event → Actor
  | .internal processId | .spawn processId _ | .send processId _ _ | .receive processId _ _
  | .timeout processId | .exit processId _ | .request processId _ _ | .monitorSend processId .. =>
      .own processId
  | .handle processId _ => .handle processId
  | .phase processId => .ended processId
  | .unpark processId => .unpark processId
  | .fire reference => .timer reference
  | .commit _ => .commit

/-- Whether an event is a process starting the next turn of its loop. -/
@[expose] def Event.iterates (processId : PID) : Event → Bool
  | .request other (.iterate ..) (some _) => other == processId
  | _ => false

/-- Whether a configuration has a step of an actor. -/
def Config.Enables (config : Config α) (actor : Actor) : Prop :=
  ∃ event next, Step config event next ∧ event.actor = actor

/-- A process alike another, but whose loop has at least as many turns left. -/
inductive Task.Refilled {α : Type} : Task α → Task α → Prop
  | refill {β : Type} {computation : Result β} {finish : Except Exception β → Option (Except Exception α)}
      {wait : Option (Wait × (Term → Result β))} {loop loop' : Loop β}
      (loops : LoopBelow (fun remaining remaining' => remaining ≤ remaining') loop loop') :
      Task.Refilled ⟨computation, finish, wait, loop⟩ ⟨computation, finish, wait, loop'⟩

/-- The second configuration is the first, but for loops given more turns. -/
def Config.Refilled : Config α → Config α → Prop
  | .running state tasks finished exhausted, .running state' tasks' finished' exhausted' =>
      state' = state ∧ ListRel (fun entry entry' => entry.1 = entry'.1 ∧ entry.2.Refilled entry'.2) tasks tasks' ∧
        finished' = finished ∧ exhausted' = exhausted
  | first, second => first = second

/-- An infinite run from a configuration, whose loops may be given more turns
after each step. -/
structure Path (first : Config α) : Type 1 where
  config : Nat → Config α
  event : Nat → Event
  starts : config 0 = first
  steps : ∀ index, ∃ next, Step (config index) (event index) next ∧ next.Refilled (config (index + 1))

-- After the structures and inductives, which wait for every proof before them.
instance : LawfulBEq Actor where
  eq_of_beq {first second} equal := by
    change Actor.beq first second = true at equal
    cases first <;> cases second <;> simp_all [Actor.beq]
  rfl {actor} := by
    change Actor.beq actor actor = true
    cases actor <;> simp [Actor.beq]

instance : DecidableEq Actor := fun first second => decidable_of_iff (first == second) beq_iff_eq

/-- A configuration refills itself. -/
theorem Config.Refilled.refl : (config : Config α) → config.Refilled config
  | .running state tasks finished exhausted => by
    refine ⟨rfl, ?_, rfl, rfl⟩
    induction tasks with
    | nil => exact .nil
    | cons entry rest ih =>
      obtain ⟨processId, ⟨computation, finish, wait, loop⟩⟩ := entry
      exact .cons ⟨rfl, .refill (LoopBelow.le_refl loop)⟩ ih
  | .start .. => rfl

/-- Whether a process has a live task in a configuration. -/
@[expose] def Config.runs (processId : PID) : Config α → Bool
  | .running _ tasks _ _ => Kernel.any tasks (·.1 == processId)
  | .start .. => false

/-- Whether a process has turns left: its loop is not about to run out of them,
nor does it wait forever, as a loop out of turns does (`Loop.idle`). -/
@[expose] def Task.unspent (task : Task α) : Bool :=
  !task.idle && match task.loop with
    | .turns 0 _ => false
    | _ => true

/-- Whether every process of a configuration has turns left. -/
@[expose] def Config.unspent : Config α → Bool
  | .running _ tasks _ _ => Kernel.all tasks (·.2.unspent)
  | .start .. => true

/-- A path along which no loop runs out of turns. -/
def Path.Unspent {first : Config α} (path : Path first) : Prop :=
  ∀ index, (path.config index).unspent = true

/-- A path along which every actor able to step from some point on steps again
from there: weak fairness, per actor. -/
def Path.Fair {first : Config α} (path : Path first) : Prop :=
  ∀ actor index, (∀ later, index ≤ later → (path.config later).Enables actor) →
    ∃ later, index ≤ later ∧ (path.event later).actor = actor

end Lynx.Concurrent
