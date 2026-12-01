module

public import Lynx.Term

public section

/-! Clients of the servers a law runs, modules of the `Lynx.Client` behaviour.
The translator passes the callbacks the module defines as Lean functions,
which the client calls directly instead of through the program table.

A client calls `init/2` once, then `step/1` up to its budget of moves, and
exits with reason `normal` once they are used. In a law whose checks read the
states, it publishes them for the checks to read (`Publishing`), and it can
publish one in the middle of a step with `Lynx.Client.update/1` (`update`), in
every law. -/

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
states, which adds a step. -/
@[expose] def update (state : Term) : Result :=
  .request (.publish state none) fun _ => .ok state

/-- Which states a client publishes: none, in a law whose checks do not read
them; only the last, as it exits, in a law whose checks read them only at the
end of a run; or each state `init/2` and `step/1` return, in a law with an
`always` property, which reads them as the run goes. -/
inductive Publishing where
  | none
  | last
  | each

/-- Publish a state when the client publishes each one, then continue. -/
@[expose] def publish (publishing : Publishing) (state : Term) (next : Result) : Result :=
  match publishing with
  | .each => .request (.publish state none) fun _ => next
  | _ => next

/-- Record the state a client exits with when it publishes its last one, then
exit with `reason`. Recording is a step of the client alone, and a process
publishes the state it recorded as it ends (`Concurrent.Task.returned`), so
the client's last state takes no step that interleaves with others. A client
that exits in the middle of a step, as `exit(normal)` does, records no state,
so a law whose checks read the states does not settle in that run, unless it
published one earlier with `update`. -/
@[expose] def exit (publishing : Publishing) (state reason : Term) : Result :=
  match publishing with
  | .last => .get fun env => .set { env with recorded := some state } (.error (.exit reason))
  | _ => .error (.exit reason)

/-- Take up to `moves` steps from `state`, then exit with reason `normal`. A
step returning `{stop, Reason, State}` exits with its reason, and any other
return than `{ok, State}` exits with `{bad_return_value, Return}`. The client
publishes as `publishing` says: each state a step returns, or the state it
exits with. -/
@[expose] def loop (callbacks : Callbacks) (publishing : Publishing) (state : Term) : Nat → Result
  | 0 => exit publishing state (.atom "normal")
  | moves + 1 => do
    let some step := callbacks.«step/1» | .error (.error (.atom "undef"))
    match ← step state with
    | .tuple ⟨[.atom "ok", state]⟩ => publish publishing state (loop callbacks publishing state moves)
    | .tuple ⟨[.atom "stop", reason, state]⟩ =>
      publish publishing state (exit publishing state reason)
    | returned => .error (.exit (.tuple #[.atom "bad_return_value", returned]))

/-- Run a client in the calling process, from the servers' map, its argument
and its budget of moves, publishing its states as `publishing` says. A module
that does not define a callback raises `undef` once it is called. -/
@[expose] def run (callbacks : Callbacks) (servers argument : Term) (moves : Nat)
    (publishing : Publishing := .none) : Result := do
  let some init := callbacks.«init/2» | .error (.error (.atom "undef"))
  let state ← init servers argument
  publish publishing state (loop callbacks publishing state moves)

end Lynx.Servers.Client
