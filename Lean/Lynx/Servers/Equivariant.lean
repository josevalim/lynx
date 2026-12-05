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

namespace GenServer

/-- A server renamed: its module, the processes it knows, and its state. -/
@[expose, reducible] def Server.rename (ρ : Renaming) (server : Server) : Server :=
  ⟨server.module.rename ρ, server.callbacks, ρ.name server.parent, ρ.name server.self, server.state.rename ρ⟩

/-- An action renamed: the terms it holds. -/
@[expose, reducible] def Action.rename (ρ : Renaming) : Action → Action
  | .infinity => .infinity
  | .timeout duration => .timeout (duration.rename ρ)
  | .continue continuation => .continue (continuation.rename ρ)
  | .message received => .message (received.rename ρ)

@[reducible] instance : Renames Action := ⟨Action.rename⟩

/-- Callbacks of a server related to themselves by a renaming. A law's
`always` property is checked of the published states as they are, so it must
give the renamed verdict for renamed states. -/
def Callbacks.Equivariant (ρ : Renaming) (callbacks : Callbacks) : Prop :=
  (∀ init, callbacks.«init/1» = some init → ∀ owner argument,
    Rel ρ owner (init argument) (init (argument.rename ρ))) ∧
  (∀ handle, callbacks.«handle_call/3» = some handle → ∀ owner request caller state,
    Rel ρ owner (handle request caller state) (handle (request.rename ρ) (caller.rename ρ) (state.rename ρ))) ∧
  (∀ handle, callbacks.«handle_cast/2» = some handle → ∀ owner request state,
    Rel ρ owner (handle request state) (handle (request.rename ρ) (state.rename ρ))) ∧
  (∀ handle, callbacks.«handle_info/2» = some handle → ∀ owner message state,
    Rel ρ owner (handle message state) (handle (message.rename ρ) (state.rename ρ))) ∧
  (∀ handle, callbacks.«handle_continue/2» = some handle → ∀ owner continuation state,
    Rel ρ owner (handle continuation state) (handle (continuation.rename ρ) (state.rename ρ))) ∧
  (∀ terminate, callbacks.«terminate/2» = some terminate → ∀ owner reason state,
    Rel ρ owner (terminate reason state) (terminate (reason.rename ρ) (state.rename ρ))) ∧
  (∀ invariant, callbacks.invariant = some invariant → ∀ owner state,
    Rel ρ owner (invariant state) (invariant (state.rename ρ))) ∧
  (∀ always, callbacks.always = some always → ρ.CheckRenamed ⟨always⟩ ⟨always⟩)

theorem observed.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (state : Term) {next next' : Result} (rest : Rel ρ owner next next') :
    Rel ρ owner (observed callbacks state next) (observed callbacks (state.rename ρ) next') := by
  unfold observed
  cases found : callbacks.always with
  | none =>
    simp only
    split
    · exact rel_request (ρ.requestRenamed_record state) fun _ => rest
    · exact rest
  | some always =>
    simp only
    refine rel_request (ρ.requestRenamed_publish_check state (.some (equivariant.2.2.2.2.2.2.2 always found)))
      fun value => ?_
    cases value with
    | atom name =>
      simp only [Term.rename_atom]
      by_cases verdict : name = "true"
      · subst verdict; exact rest
      by_cases exhausted : name = "lynx_exhausted"
      · subst exhausted; exact rel_error rfl
      split <;> rename_i same
      · cases same; exact absurd rfl verdict
      · cases same; exact absurd rfl exhausted
      · exact rel_error (by simp [Renaming.exception])
    | _ => exact rel_error (by simp [Renaming.exception, Term.rename_tuple, Term.renameList_cons])

theorem holds.equivariant {ρ : Renaming} {callbacks : Callbacks} (equivariant : callbacks.Equivariant ρ)
    (owner : PID) (state : Term) {next next' : Result} (rest : Rel ρ owner next next') :
    Rel ρ owner (holds callbacks state next) (holds callbacks (state.rename ρ) next') := by
  unfold holds
  cases found : callbacks.invariant with
  | none => exact observed.equivariant equivariant owner state rest
  | some invariant =>
    refine rel_bind (equivariant.2.2.2.2.2.2.1 invariant found owner state) fun value => ?_
    simp only [rename_term]
    cases value with
    | atom name =>
      simp only [Term.rename_atom]
      by_cases verdict : name = "true"
      · subst verdict; exact observed.equivariant equivariant owner state rest
      split <;> rename_i same
      · cases same; exact absurd rfl verdict
      · exact rel_error (by simp [Renaming.exception])
    | _ => exact rel_error (by simp [Renaming.exception, Term.rename_tuple, Term.renameList_cons])

theorem timer.equivariant (ρ : Renaming) (time message : Term) (absolute : Bool) :
    TRel ρ (timer time message absolute) (timer (time.rename ρ) (message.rename ρ) absolute) := by
  lynx_equivariant

end GenServer

end Lynx.Servers

end
