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
takes forced steps alone (`Lynx.Concurrent.Kernel.Closure.Fixed.reduce`): a process
handling signals forever could then never take its own step, which the search
takes alone, first, when every run can take it first
(`Lynx.Concurrent.Kernel.Config.taggedSteps`). The proof of the progress check, which
takes forced steps alone, needs these actors.

Servers of a law that states what their states settle into start each turn
of their loop with what the law's predicate returned of their state, which
the turn keeps (`Loop.argument`), so a configuration shows whether a server's
state has settled (`Config.settled`), and a step whether it starts a turn with
a state that has not (`Event.unsettled`). Servers of a law that states what
their states return to again and again (`infinitely_often`) start each turn
with what each of that law's predicates for them returned too, so a
configuration shows whether a server is in a state one of them rejects
(`Config.lapsed`), and a step whether it starts a turn with one it accepts
(`Event.recurs`). -/

public section

namespace Lynx.Concurrent.Kernel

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

end Lynx.Concurrent.Kernel

namespace Lynx.Concurrent.Event
export Lynx.Concurrent.Kernel.Event (actor)
end Lynx.Concurrent.Event

namespace Lynx.Concurrent.Kernel
open Lynx
attribute [local instance high] Kernel.pidBEq

/-- Whether an event is a process starting the next turn of its loop. -/
@[expose] def Event.iterates (processId : PID) : Event → Bool
  | .request other (.iterate ..) (some _) => other == processId
  | _ => false

end Lynx.Concurrent.Kernel

namespace Lynx.Concurrent.Event
export Lynx.Concurrent.Kernel.Event (iterates)
end Lynx.Concurrent.Event

namespace Lynx.Concurrent.Kernel
open Lynx
attribute [local instance high] Kernel.pidBEq

/-- Whether a verdict a law's predicate returned rejects a state: anything
but `true`. -/
@[expose] def rejects : Term → Bool
  | .atom "true" => false
  | _ => true

/-- Whether the argument a loop starts a turn with says its state has not
settled: `{State, Action, Verdict, ...}`, with a verdict other than `true`, as a
server of a law with `eventually_always` starts each turn with what the law's
predicate returned of its state and history (`Lynx.Servers.GenServer.turn`).
Only those servers, and those of a law with `infinitely_often`
(`lapsedArgument`), start turns with three or more elements. -/
@[expose] def unsettledArgument : Term → Bool
  | .tuple ⟨_ :: _ :: verdict :: _⟩ => rejects verdict
  | _ => false

/-- Whether the verdict at a position of a list of verdicts rejects a state,
or `false` when the list has none there. -/
@[expose] def rejectsAt : Nat → List Term → Bool
  | _, [] => false
  | 0, verdict :: _ => rejects verdict
  | obligation + 1, _ :: verdicts => rejectsAt obligation verdicts

/-- Whether the argument a loop starts a turn with says its state is not one
the `obligation`-th of its law's `infinitely_often` predicates, from zero,
accepts: `{State, Action, Settles, Verdict, ...}`, with a verdict at that
position other than `true`, as a server of a law with `infinitely_often` starts
each turn with what each of the law's predicates for it returned of its state
and history, in order (`Lynx.Servers.GenServer.turn`). Only those servers start
turns with four or more elements. -/
@[expose] def lapsedArgument (obligation : Nat) : Term → Bool
  | .tuple ⟨_ :: _ :: _ :: verdicts⟩ => rejectsAt obligation verdicts
  | _ => false

/-- Whether the argument a loop starts a turn with says its state is not one
some of its law's `infinitely_often` predicates accepts (`lapsedArgument`). -/
@[expose] def lapsingArgument : Term → Bool
  | .tuple ⟨_ :: _ :: _ :: verdicts⟩ => Kernel.any verdicts rejects
  | _ => false

/-- Whether a loop is in a turn it started with an argument that `select`
picks, as `unsettledArgument` and `lapsedArgument` do. -/
@[expose] def Loop.marks {β : Type} (select : Term → Bool) (loop : Loop β) : Bool :=
  match loop.argument with
  | some argument => select argument
  | none => false

/-- Whether a loop is in a turn it started with a state that has not settled
(`unsettledArgument`). -/
abbrev Loop.unsettled {β : Type} (loop : Loop β) : Bool := loop.marks unsettledArgument

/-- Whether a loop is in a turn it started with a state the `obligation`-th of
its law's `infinitely_often` predicates rejects (`lapsedArgument`). -/
abbrev Loop.lapsed {β : Type} (obligation : Nat) (loop : Loop β) : Bool := loop.marks (lapsedArgument obligation)

/-- Whether a loop is in a turn it started with a state some of its law's
`infinitely_often` predicates rejects (`lapsingArgument`). -/
abbrev Loop.lapsing {β : Type} (loop : Loop β) : Bool := loop.marks lapsingArgument

/-- Whether every process of a configuration in a turn of its loop started it
with a state that has settled (`Loop.unsettled`). -/
@[expose] def Config.settled : Config α → Bool
  | .running _ tasks _ _ => Kernel.all tasks fun entry => !entry.2.loop.unsettled
  | .start .. => true

/-- Whether a process of a configuration is in a turn of its loop it started
with a state the `obligation`-th of its law's `infinitely_often` predicates
rejects (`Loop.lapsed`). -/
@[expose] def Config.lapsed (processId : PID) (obligation : Nat) : Config α → Bool
  | .running _ tasks _ _ => Kernel.any tasks fun entry => entry.1 == processId && entry.2.loop.lapsed obligation
  | .start .. => false

/-- Whether an event is a process starting the next turn of its loop with an
argument that `select` picks. -/
@[expose] def Event.marks (select : Term → Bool) : Event → Bool
  | .request _ (.iterate _ argument) (some _) => select argument
  | _ => false

end Lynx.Concurrent.Kernel

namespace Lynx.Concurrent.Event
export Lynx.Concurrent.Kernel.Event (marks)
end Lynx.Concurrent.Event

namespace Lynx.Concurrent.Kernel
open Lynx
attribute [local instance high] Kernel.pidBEq

/-- Whether an event is a process starting the next turn of its loop with a
state that has not settled (`unsettledArgument`). -/
abbrev Event.unsettled (event : Event) : Bool := event.marks unsettledArgument

end Lynx.Concurrent.Kernel

namespace Lynx.Concurrent.Event
export Lynx.Concurrent.Kernel.Event (unsettled)
end Lynx.Concurrent.Event

namespace Lynx.Concurrent.Kernel
open Lynx
attribute [local instance high] Kernel.pidBEq

/-- Whether an event is a process starting the next turn of its loop with a
state the `obligation`-th of its law's `infinitely_often` predicates does not
reject (`lapsedArgument`). -/
@[expose] def Event.recurs (processId : PID) (obligation : Nat) (event : Event) : Bool :=
  event.iterates processId && !event.marks (lapsedArgument obligation)

end Lynx.Concurrent.Kernel

namespace Lynx.Concurrent.Event
export Lynx.Concurrent.Kernel.Event (recurs)
end Lynx.Concurrent.Event

namespace Lynx.Concurrent.Kernel
open Lynx
attribute [local instance high] Kernel.pidBEq

/-- A selection of loop arguments that renaming pids and references keeps. -/
def Renaming.Keeps (select : Term → Bool) : Prop := ∀ (ρ : Renaming) (argument : Term),
  select (argument.rename ρ) = select argument

theorem rejects_rename (ρ : Renaming) (verdict : Term) : rejects (verdict.rename ρ) = rejects verdict := by
  cases verdict <;> simp [rejects]

/-- Renaming pids and references keeps whether a state has settled. -/
theorem unsettledArgument_rename : Renaming.Keeps unsettledArgument := by
  intro ρ argument
  cases argument with
  | tuple elements =>
    obtain ⟨elements⟩ := elements
    simp only [Term.rename_tuple, Term.renameList_eq]
    match elements with
    | [] | [_] | [_, _] => rfl
    | _ :: _ :: _ :: _ => simp [unsettledArgument, rejects_rename]
  | _ => rfl

theorem rejectsAt_rename (ρ : Renaming) : ∀ (obligation : Nat) (verdicts : List Term),
    rejectsAt obligation (verdicts.map (Term.rename ρ)) = rejectsAt obligation verdicts
  | _, [] => rfl
  | 0, verdict :: _ => rejects_rename ρ verdict
  | obligation + 1, _ :: verdicts => rejectsAt_rename ρ obligation verdicts

/-- Renaming pids and references keeps whether a state is one the
`obligation`-th of a law's `infinitely_often` predicates rejects. -/
theorem lapsedArgument_rename (obligation : Nat) : Renaming.Keeps (lapsedArgument obligation) := by
  intro ρ argument
  cases argument with
  | tuple elements =>
    obtain ⟨elements⟩ := elements
    simp only [Term.rename_tuple, Term.renameList_eq]
    match elements with
    | [] | [_] | [_, _] => rfl
    | _ :: _ :: _ :: verdicts => simp [lapsedArgument, rejectsAt_rename]
  | _ => rfl

/-- Renaming pids and references keeps whether a state is one some of a law's
`infinitely_often` predicates rejects. -/
theorem lapsingArgument_rename : Renaming.Keeps lapsingArgument := by
  intro ρ argument
  cases argument with
  | tuple elements =>
    obtain ⟨elements⟩ := elements
    simp only [Term.rename_tuple, Term.renameList_eq]
    match elements with
    | [] | [_] | [_, _] => rfl
    | _ :: _ :: _ :: verdicts =>
      simp only [lapsingArgument, Kernel.any_eq, List.map_cons, List.any_map]
      exact congrArg verdicts.any (funext (rejects_rename ρ))
  | _ => rfl

/-- A loop renamed is in a turn it started with an argument a selection that
renaming keeps picks exactly when the loop is. -/
theorem LoopRenamed.marks {ρ : Renaming} {owner : PID} {β β' : Type} {related : β → β' → Prop}
    {select : Term → Bool} (keeps : Renaming.Keeps select)
    {loop : Loop β} {loop' : Loop β'} (loops : LoopRenamed ρ owner related loop loop') :
    loop'.marks select = loop.marks select := by
  cases loops with
  | turns remaining argument => exact keeps ρ argument
  | _ => rfl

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
    | .turns 0 .. => false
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

end Lynx.Concurrent.Kernel
