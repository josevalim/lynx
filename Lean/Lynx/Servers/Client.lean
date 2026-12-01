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

/-- The values `Lynx.Client.choose/1` chooses from: a list's elements, or the
integers of a range of step 1 that is not empty. Other terms fail its guard,
raising `function_clause`; an improper list raises `badarg`, as `length/1`
does in `Enum.random/1`. A range whose fields are not integers passes the
guard by term order, and is not modeled. -/
@[expose] def domainOf : Term → Except Exception (List Term)
  | .nil => .ok []
  | .cons head tail => (elements tail).map (head :: ·)
  | .map entries =>
      match Term.mapLookup entries (.atom "__struct__"), Term.mapLookup entries (.atom "first"),
        Term.mapLookup entries (.atom "last"), Term.mapLookup entries (.atom "step") with
      | some (.atom "Elixir.Range"), some (.integer first), some (.integer last), some (.integer 1) =>
          if first ≤ last then
            .ok (@Nat.rec (fun _ => Int → List Term) (fun _ => [])
              (fun _ rest value => .integer value :: rest (value + 1)) (last - first + 1).toNat first)
          else .error (.error (.atom "function_clause"))
      | some (.atom "Elixir.Range"), some _, some _, some (.integer 1) => .error .exhausted
      | _, _, _, _ => .error (.error (.atom "function_clause"))
  | _ => .error (.error (.atom "function_clause"))
where
  elements : Term → Except Exception (List Term)
    | .nil => .ok []
    | .cons head tail => (elements tail).map (head :: ·)
    | _ => .error (.error (.atom "badarg"))

/-- The exception `Enum.random/1` raises for an empty enumerable, `Enum.EmptyError`. -/
@[expose] def emptyError : Term :=
  .map [(.atom "__exception__", .atom "true"), (.atom "__struct__", .atom "Elixir.Enum.EmptyError"),
    (.atom "message", .bitstring "empty error".toUTF8 0 (Term.Bitstring.valid_aligned _))]

/-- Continue with any value of a list or range, as `Lynx.Client.choose/1` does:
exploration follows every value (`Request.choose`), and an empty list raises
`Enum.EmptyError`, as `Enum.random/1` does on the BEAM. -/
@[expose] def choose (enumerable : Term) : Result :=
  match domainOf enumerable with
  | .ok [] => .error (.error emptyError)
  | .ok domain => .request (.choose domain) .ok
  | .error exception => .error exception

/-- Continue with the index of any clause of `Lynx.Client.choices/1` whose
condition holds, as `false` and `nil` do not, as `Lynx.Client.__choices__/1`
does: the macro cases on the index, so the bodies of the clauses stay inline.
Only the lists of `{Name, Index, Condition}` tuples the macro builds are
modeled. -/
@[expose] def choices (clauses : Term) : Result := do
  match ← choose (← Result.ofExcept (available clauses)) with
  | .tuple ⟨[_, index]⟩ => pure index
  | _ => .error (.error (.atom "badarg"))
where
  /-- The clauses whose condition holds, as `{Name, Index}` pairs. -/
  available : Term → Except Exception Term
    | .nil => .ok .nil
    | .cons (.tuple ⟨[name, index, condition]⟩) rest =>
        (available rest).map fun more => match condition with
          | .atom "false" | .atom "nil" => more
          | _ => .cons (.tuple #[name, index]) more
    | _ => .error .exhausted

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
  | .last => .request (.record state) fun _ => .error (.exit reason)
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
