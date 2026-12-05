module

public import Lynx.Servers
public import Lynx.Runner.Equivariant.Builtins

public section

/-! The library a law's root runs, related to itself by every renaming
(`Lynx.Concurrent.Equivariant.Rel`) when the callbacks it is given are: the
closure search needs it of the root (`Lynx.Servers.safely_of_closed`). -/

namespace Lynx.Servers

open Lynx Lynx.Concurrent Lynx.Concurrent.Equivariant

namespace Client

/-- Callbacks of a client related to themselves by a renaming. -/
def Callbacks.Equivariant (ρ : Renaming) (callbacks : Callbacks) : Prop :=
  (∀ init, callbacks.«init/2» = some init → ∀ owner servers argument,
    Rel ρ owner (init servers argument) (init (servers.rename ρ) (argument.rename ρ))) ∧
  (∀ step, callbacks.«step/1» = some step → ∀ owner state, Rel ρ owner (step state) (step (state.rename ρ)))

theorem domainOf.elements.equivariant (ρ : Renaming) (list : Term) :
    XRel ρ (domainOf.elements list) (domainOf.elements (list.rename ρ)) := by
  lynx_equivariant

theorem domainOf.integers.equivariant (ρ : Renaming) (first : Int) :
    ∀ count, domainOf.integers first count = Term.renameList ρ (domainOf.integers first count)
  | 0 => rfl
  | count + 1 => by
    simp only [domainOf.integers, Term.renameList_cons, Term.rename_integer]
    rw [← domainOf.integers.equivariant ρ (first + 1) count]

theorem domainOf.equivariant (ρ : Renaming) (enumerable : Term) :
    XRel ρ (domainOf enumerable) (domainOf (enumerable.rename ρ)) := by
  lynx_equivariant

theorem choose.equivariant (ρ : Renaming) (owner : PID) (enumerable : Term) :
    Rel ρ owner (choose enumerable) (choose (enumerable.rename ρ)) := by
  lynx_equivariant

theorem choices.available.equivariant (ρ : Renaming) (clauses : Term) :
    XRel ρ (choices.available clauses) (choices.available (clauses.rename ρ)) := by
  lynx_equivariant

theorem choices.equivariant (ρ : Renaming) (owner : PID) (clauses : Term) :
    Rel ρ owner (choices clauses) (choices (clauses.rename ρ)) := by
  lynx_equivariant

theorem exit.equivariant (ρ : Renaming) (owner : PID) (state reason : Term) :
    Rel ρ owner (exit state reason) (exit (state.rename ρ) (reason.rename ρ)) := by
  lynx_equivariant

theorem publishChanged.equivariant (ρ : Renaming) (owner : PID) (published : Term)
    {next next' : Result} (rest : Rel ρ owner next next') :
    Rel ρ owner (publishChanged published next) (publishChanged (published.rename ρ) next') := by
  unfold publishChanged
  refine rel_get fun env _ => ?_
  have fresh : Rel ρ owner (.set { env with recorded := some published } (.request (.publish published none) fun _ => next))
      (.set { ρ.envOf owner env with recorded := some (published.rename ρ) }
        (.request (.publish (published.rename ρ) none) fun _ => next')) :=
    ResultRenamed.set (ρ := ρ) (owner := owner) { env with recorded := some published }
      (rel_request (ρ.requestRenamed_publish published) (k := fun _ => next) (k' := fun _ => next') fun _ => rest)
  simp only [Renaming.envOf]
  cases env.recorded with
  | none => exact fresh
  | some last =>
    simp only [Option.map_some, Term.fuel_rename, Term.equalExact_rename]
    split
    · exact rest
    · exact fresh

theorem update.equivariant (ρ : Renaming) (owner : PID) (state : Term) :
    Rel ρ owner (update state) (update (state.rename ρ)) := by
  lynx_equivariant

theorem publish.equivariant (ρ : Renaming) (owner : PID) (publishing : Publishing) (state : Term)
    {next next' : Result} (rest : Rel ρ owner next next') :
    Rel ρ owner (publish publishing state next) (publish publishing (state.rename ρ) next') := by
  lynx_equivariant

theorem step.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (state : Term) :
    Rel ρ owner (step callbacks state) (step callbacks (state.rename ρ)) := by
  unfold step
  cases found : callbacks.«step/1» with
  | none => exact rel_error rfl
  | some step => exact equivariant.2 step found owner state

theorem init.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (servers argument : Term) :
    Rel ρ owner (init callbacks servers argument) (init callbacks (servers.rename ρ) (argument.rename ρ)) := by
  unfold init
  cases found : callbacks.«init/2» with
  | none => exact rel_error rfl
  | some init => exact equivariant.1 init found owner servers argument

theorem turn.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (publishing : Publishing) :
    ∀ bound argument, Rel ρ owner (turn callbacks publishing bound argument)
      (turn callbacks publishing bound (argument.rename ρ))
  | bound, argument => by
    lynx_equivariant

theorem loop.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (publishing : Publishing) (state : Term) (moves : Nat) :
    Rel ρ owner (loop callbacks publishing state moves) (loop callbacks publishing (state.rename ρ) moves) := by
  lynx_equivariant

theorem loopForever.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (publishing : Publishing) (state : Term) (fuel : Nat) :
    Rel ρ owner (loopForever callbacks publishing state fuel)
      (loopForever callbacks publishing (state.rename ρ) fuel) := by
  lynx_equivariant

theorem run.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (servers argument : Term) (moves : Nat) (publishing : Publishing) (unlimited : Bool) :
    Rel ρ owner (run callbacks servers argument moves publishing unlimited)
      (run callbacks (servers.rename ρ) (argument.rename ρ) moves publishing unlimited) := by
  lynx_equivariant

end Client

end Lynx.Servers

end
