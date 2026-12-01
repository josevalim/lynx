module

public import Lynx.Term

public section

/-! Clients of the servers a law runs, modules of the `Lynx.Client` behaviour.
The translator passes the callbacks the module defines as Lean functions,
which the client calls directly instead of through the program table.

A client calls `init/2` once, then `step/1` up to its budget of moves, and
exits with reason `normal` once they are used. In a law whose property reads
the states, it publishes each state `init/2` and `step/1` return, for the
property to read, and it can publish one in the middle of a step with
`Lynx.Client.update/1` (`update`), in every law. -/

namespace Lynx.Servers.Client

open Lynx

/-- The callbacks of a client's module the model uses, or `none` when the
module does not define them. The translator passes those the module defines,
and fills the fields this structure has. -/
structure Callbacks where
  «init/2» : Option (Term → Term → Result) := none
  «step/1» : Option (Term → Result) := none

/-- Publish the client's state in the middle of a step, and return it, as
`Lynx.Client.update/1` does. A client module is translated once for every law
that runs it, so it publishes even in laws whose properties do not read the
states, which adds a step, compared with others by evaluating them. -/
@[expose] def update (state : Term) : Result :=
  .request (.publish state false) fun _ => .ok state

/-- Publish a state, when `publishes`, then continue. -/
@[expose] def publish (publishes : Bool) (state : Term) (next : Result) : Result :=
  if publishes then .request (.publish state false) fun _ => next else next

/-- Take up to `moves` steps from `state`. A step returning `{stop, Reason, State}`
publishes its state and exits with its reason, and any other return than
`{ok, State}` exits with `{bad_return_value, Return}`. -/
@[expose] def loop (callbacks : Callbacks) (publishes : Bool) (state : Term) : Nat → Result
  | 0 => .error (.exit (.atom "normal"))
  | moves + 1 => do
    let some step := callbacks.«step/1» | .error (.error (.atom "undef"))
    match ← step state with
    | .tuple ⟨[.atom "ok", state]⟩ => publish publishes state (loop callbacks publishes state moves)
    | .tuple ⟨[.atom "stop", reason, state]⟩ => publish publishes state (.error (.exit reason))
    | returned => .error (.exit (.tuple #[.atom "bad_return_value", returned]))

/-- Run a client in the calling process, from the servers' map, its argument
and its budget of moves, publishing its states when `publishes`. A module that
does not define a callback raises `undef` once it is called. -/
@[expose] def run (callbacks : Callbacks) (servers argument : Term) (moves : Nat)
    (publishes : Bool := false) : Result := do
  let some init := callbacks.«init/2» | .error (.error (.atom "undef"))
  let state ← init servers argument
  publish publishes state (loop callbacks publishes state moves)

end Lynx.Servers.Client
