module

public import Lynx.Term

public section

/-! Clients of the servers a law runs, modules of the `Lynx.Client` behaviour.
The translator passes the callbacks the module defines as Lean functions,
which the client calls directly instead of through the program table.

A client calls `init/2` once, then `turn/1` for each of its turns, up to
its budget of turns, and exits with reason `normal` once they are used. A
client with any number of turns may also exit with reason `normal` before any
of them. It
records the state it ends with, marked as the state of a client that ended
without failing (`exit`). -/

namespace Lynx.Servers.Client

open Lynx

/-- The callbacks of a client's module the model uses, or `none` when the
module does not define them. The translator passes those the module defines,
and fills the fields this structure has. -/
structure Callbacks where
  «init/2» : Option (Term → Term → Result) := none
  «turn/1» : Option (Term → Result) := none

/-- The values `Lynx.Client.choose/1` chooses from: a list's elements, or the
integers of a range of step 1 that is not empty. Other terms fail its guard,
raising `function_clause`; an improper list raises `badarg`, as `length/1`
does in `Enum.random/1`. -/
@[expose] def domainOf : Term → Except Exception (List Term)
  | .nil => .ok []
  | .cons head tail => do
    let rest ← elements tail
    pure (head :: rest)
  | .map entries =>
      match Term.mapLookup entries (.atom "__struct__"), Term.mapLookup entries (.atom "first"),
        Term.mapLookup entries (.atom "last"), Term.mapLookup entries (.atom "step") with
      | some (.atom "Elixir.Range"), some (.integer first), some (.integer last), some (.integer 1) =>
          if first ≤ last then .ok (integers first (last - first + 1).toNat)
          else .error (.error (.atom "function_clause"))
      | some (.atom "Elixir.Range"), some _, some _, some (.integer 1) => .error .exhausted
      | _, _, _, _ => .error (.error (.atom "function_clause"))
  | _ => .error (.error (.atom "function_clause"))
where
  elements : Term → Except Exception (List Term)
    | .nil => .ok []
    | .cons head tail => do
      let rest ← elements tail
      pure (head :: rest)
    | _ => .error (.error (.atom "badarg"))
  /-- `count` integers from `first`. -/
  integers (first : Int) : Nat → List Term
    | 0 => []
    | count + 1 => .integer first :: integers (first + 1) count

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
    | .cons (.tuple ⟨[name, index, condition]⟩) rest => do
        let more ← available rest
        match condition with
          | .atom "false" | .atom "nil" => pure more
          | _ => pure (.cons (.tuple #[name, index]) more)
    | _ => .error .exhausted

/-- What a client records as it ends without failing: its state, marked as
the state of a client that ended so. -/
@[expose] def done (state : Term) : Term := .tuple #[.atom "lynx_done", state]

/-- End without failing, as a client does once its turns are used, or a turn
returns `{stop, Reason, State}`, whatever the reason: record the state the
client exits with, marked (`done`), then exit with `reason`, which the
processes linked to it or monitoring it see. Recording is a step of the client
alone, and a process publishes the state it recorded as it ends
(`Concurrent.Kernel.Task.returned`), so it takes no step that interleaves with
others. A client that raises, returns something else from a turn, or exits in
the middle of one, records no `done` state, so its run does not settle. -/
@[expose] def exit (state reason : Term) : Result :=
  .request (.record (done state)) fun _ => .error (.exit reason)

/-- Record the state a client is in, in the middle of a turn, as
`Lynx.Client.update/1` does, returning it: what a law states of every point
of a run (`Lynx.Servers.always`) reads it from then on, as it reads the state
each turn starts with. -/
@[expose] def update (state : Term) : Result :=
  .request (.record state) fun _ => .ok state

/-- Take a turn with `turn/1`, which raises `undef` when the module does not
define it. Each turn of the client's loop (`turn`) takes one. -/
@[expose] def takeTurn (callbacks : Callbacks) (state : Term) : Result :=
  match callbacks.«turn/1» with
  | some callback => callback state
  | none => .error (.error (.atom "undef"))

/-- Start with `init/2`, which raises `undef` when the module does not define
it. -/
@[expose] def init (callbacks : Callbacks) (servers argument : Term) : Result :=
  match callbacks.«init/2» with
  | some init => init servers argument
  | none => .error (.error (.atom "undef"))

/-- One turn of a client's loop, given `{Remaining, State}`, the turns the
client has left, which it counts itself: with none remaining, exit with reason
`normal`, and otherwise take a turn (`takeTurn`), and start the next turn of
the loop with one fewer left and the state it returns. A turn returning
`{stop, Reason, State}` exits with its reason, and any other return than
`{ok, State}` exits with `{bad_return_value, Return}`. Each turn of the loop
starts with `Request.iterate`, so that a check compares clients between turns
by their states. The loop is bounded by `bound` turns, which `loop` makes one
more than the client's, as the last only exits.

Given `{infinity, State}`, the client chooses (`Request.choose`) on each turn
of its loop, as many as it has, to take a turn or to stop, exiting with reason
`normal` as when a turn returns `{stop, normal, State}`. The choice comes
before every turn, the first included. So a client waiting forever, as for a
lock that forgot it, makes the run where the other clients stop end without
being done (`Lynx.Servers.done`), unless another process keeps taking steps.
Laws over any
number of turns state only what holds at every point of every run, and that a
run with no steps left is done, which more runs only strengthen. -/
@[expose] def turn (callbacks : Callbacks) : Nat → Term → Result
  | 0, _ => .error .exhausted
  | bound + 1, .tuple ⟨[.integer remaining, state]⟩ =>
    if remaining = 0 then exit state (.atom "normal") else do
    match ← takeTurn callbacks state with
    | .tuple ⟨[.atom "ok", state]⟩ =>
      .request (.iterate 0 (.tuple #[.integer (remaining - 1), state])) (turn callbacks bound)
    | .tuple ⟨[.atom "stop", reason, state]⟩ => exit state reason
    | returned => .error (.exit (.tuple #[.atom "bad_return_value", returned]))
  | bound + 1, .tuple ⟨[.atom "infinity", state]⟩ =>
    .request (.choose [.atom "continue", .atom "stop"]) fun
      | .atom "stop" => exit state (.atom "normal")
      | _ => do
        match ← takeTurn callbacks state with
        | .tuple ⟨[.atom "ok", state]⟩ =>
          .request (.iterate 0 (.tuple #[.atom "infinity", state])) (turn callbacks bound)
        | .tuple ⟨[.atom "stop", reason, state]⟩ => exit state reason
        | returned => .error (.exit (.tuple #[.atom "bad_return_value", returned]))
  | _ + 1, _ => .error .exhausted

/-- Take up to `turns` turns from `state`, each on a turn of a loop (`turn`),
then exit with reason `normal`. -/
@[expose] def loop (callbacks : Callbacks) (state : Term) (turns : Nat) : Result :=
  .request (.iterate turns (.tuple #[.integer turns, state])) (turn callbacks (turns + 1))

/-- Take any number of turns from `state`, as many as `fuel` turns of a loop,
or as the run sets (`Lynx.Concurrent.Kernel.Loop.top`), stopping before any of them
by choice (`turn`). -/
@[expose] def loopForever (callbacks : Callbacks) (state : Term) (fuel : Nat) : Result :=
  .request (.iterate fuel (.tuple #[.atom "infinity", state])) (turn callbacks (fuel + 1))

/-- Run a client in the calling process, from the servers' map, its argument
and its budget of turns. With `unlimited`, it takes any number of turns,
`turns` or as many as the run sets (`Lynx.Concurrent.Kernel.Loop.top`). A module that
does not define a callback raises `undef` once it is called. -/
@[expose] def run (callbacks : Callbacks) (servers argument : Term) (turns : Nat)
    (unlimited : Bool := false) : Result := do
  let state ← init callbacks servers argument
  if unlimited then loopForever callbacks state turns else loop callbacks state turns

end Lynx.Servers.Client
