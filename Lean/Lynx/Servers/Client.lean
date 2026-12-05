module

public import Lynx.Term

public section

/-! Clients of the servers a law runs, modules of the `Lynx.Client` behaviour.
The translator passes the callbacks the module defines as Lean functions,
which the client calls directly instead of through the program table.

A client calls `init/2` once, then `step/1` up to its budget of moves, and
exits with reason `normal` once they are used. It records the state it ends
with, marked as the state of a client that ended without failing (`exit`). In
a law with an `always` property, it also publishes each of its states as it
runs (`Publishing`), and it can publish one in the middle of a step with
`Lynx.Client.update/1` (`update`), in every law. -/

namespace Lynx.Servers.Client

open Lynx

/-- The callbacks of a client's module the model uses, or `none` when the
module does not define them. The translator passes those the module defines,
and fills the fields this structure has. -/
structure Callbacks where
  «init/2» : Option (Term → Term → Result) := none
  «step/1» : Option (Term → Result) := none

/-- What a client publishes as it runs: its state, marked as the state of a
client still running, so that no state a client publishes is taken for one it
ended with (`done`). -/
@[expose] def running (state : Term) : Term := .tuple #[.atom "lynx_running", state]

/-- Publish a state, then continue, unless it is exactly the state the client
published last. A client keeps what it published last as its recorded state
(`Environment.recorded`), which it replaces with the state it ends with
(`exit`), and which is published as it ends anyway. Publishing the same state
again would change nothing other processes see, yet add a step that
interleaves with theirs, while reading and replacing the environment are steps
every run takes alone. -/
@[expose] def publishChanged (published : Term) (next : Result) : Result :=
  .get fun env =>
    let fresh := .set { env with recorded := some published }
      (.request (.publish published none) fun _ => next)
    match env.recorded with
    | some last => if Term.equalExact (Term.fuel last published) last published then next else fresh
    | none => fresh

/-- Publish the client's state in the middle of a step (`running`), unless it
published it last, and return it, as `Lynx.Client.update/1` does. A client
module is translated once for every law that runs it, so it publishes even in
laws whose properties do not read the states, which adds a step. -/
@[expose] def update (state : Term) : Result :=
  publishChanged (running state) (.ok state)

/-- The values `Lynx.Client.choose/1` chooses from: a list's elements, or the
integers of a range of step 1 that is not empty. Other terms fail its guard,
raising `function_clause`; an improper list raises `badarg`, as `length/1`
does in `Enum.random/1`. A range whose fields are not integers passes the
guard by term order, and is not modeled. -/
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

/-- Which states a client publishes as it runs, besides the one it ends with,
which it always records (`exit`): none, or each state `init/2` and `step/1`
return, in a law with an `always` property, which reads them as the run goes. -/
inductive Publishing where
  | none
  | each

/-- Publish a state when the client publishes each one, unless it published it
last, then continue. -/
@[expose] def publish (publishing : Publishing) (state : Term) (next : Result) : Result :=
  match publishing with
  | .each => publishChanged (running state) next
  | _ => next

/-- What a client records as it ends without failing: its state, marked as
the state of a client that ended so, unlike those it publishes as it runs
(`running`). -/
@[expose] def done (state : Term) : Term := .tuple #[.atom "lynx_done", state]

/-- End without failing, as a client does once its moves are used, or a step
returns `{stop, Reason, State}`, whatever the reason: record the state the
client exits with, marked (`done`), then exit with `reason`, which the
processes linked to it or monitoring it see. Recording is a step of the client
alone, and a process publishes the state it recorded as it ends
(`Concurrent.Task.returned`), so it takes no step that interleaves with
others. A client that raises, returns something else from a step, or exits in
the middle of one, records no `done` state, so its run does not settle. -/
@[expose] def exit (state reason : Term) : Result :=
  .request (.record (done state)) fun _ => .error (.exit reason)

/-- Take a step with `step/1`, which raises `undef` when the module does not
define it. -/
@[expose] def step (callbacks : Callbacks) (state : Term) : Result :=
  match callbacks.«step/1» with
  | some step => step state
  | none => .error (.error (.atom "undef"))

/-- Start with `init/2`, which raises `undef` when the module does not define
it. -/
@[expose] def init (callbacks : Callbacks) (servers argument : Term) : Result :=
  match callbacks.«init/2» with
  | some init => init servers argument
  | none => .error (.error (.atom "undef"))

/-- One turn of a client's loop, given `{Remaining, State}`, the moves it has
left, which the client counts itself: with none remaining, exit with reason
`normal`; otherwise take a step, and start the next turn with one move fewer
and the state it returns. A step returning `{stop, Reason, State}` exits
with its reason, and any other return than `{ok, State}` exits with
`{bad_return_value, Return}`. The client also publishes each state a step
returns when `publishing` says so. Each turn starts with `Request.iterate`, so
that a check compares clients between moves by their states. The loop is
bounded by `bound` turns, which `loop` makes enough for its moves. Given
`{infinity, State}`, the client takes any number of moves, as many as its loop
has turns. -/
@[expose] def turn (callbacks : Callbacks) (publishing : Publishing) : Nat → Term → Result
  | 0, _ => .error .exhausted
  | bound + 1, .tuple ⟨[.integer remaining, state]⟩ =>
    if remaining = 0 then exit state (.atom "normal") else do
    match ← step callbacks state with
    | .tuple ⟨[.atom "ok", state]⟩ =>
      publish publishing state
        (.request (.iterate 0 (.tuple #[.integer (remaining - 1), state])) (turn callbacks publishing bound))
    | .tuple ⟨[.atom "stop", reason, state]⟩ =>
      publish publishing state (exit state reason)
    | returned => .error (.exit (.tuple #[.atom "bad_return_value", returned]))
  | bound + 1, .tuple ⟨[.atom "infinity", state]⟩ => do
    match ← step callbacks state with
    | .tuple ⟨[.atom "ok", state]⟩ =>
      publish publishing state
        (.request (.iterate 0 (.tuple #[.atom "infinity", state])) (turn callbacks publishing bound))
    | .tuple ⟨[.atom "stop", reason, state]⟩ =>
      publish publishing state (exit state reason)
    | returned => .error (.exit (.tuple #[.atom "bad_return_value", returned]))
  | _ + 1, _ => .error .exhausted

/-- Take up to `moves` steps from `state`, then exit with reason `normal`, as
turns of a loop (`turn`). -/
@[expose] def loop (callbacks : Callbacks) (publishing : Publishing) (state : Term) (moves : Nat) : Result :=
  .request (.iterate moves (.tuple #[.integer moves, state])) (turn callbacks publishing (moves + 1))

/-- Take any number of steps from `state`, as many as `fuel` turns of a loop,
or as the run sets (`Lynx.Concurrent.Loop.top`). -/
@[expose] def loopForever (callbacks : Callbacks) (publishing : Publishing) (state : Term) (fuel : Nat) : Result :=
  .request (.iterate fuel (.tuple #[.atom "infinity", state])) (turn callbacks publishing (fuel + 1))

/-- Run a client in the calling process, from the servers' map, its argument
and its budget of moves, also publishing its states as `publishing` says. A
client with `unlimited` moves takes as many as its loop has turns, `moves` or as
many as the run sets (`Lynx.Concurrent.Loop.top`). A
module that does not define a callback raises `undef` once it is called. -/
@[expose] def run (callbacks : Callbacks) (servers argument : Term) (moves : Nat)
    (publishing : Publishing := .none) (unlimited : Bool := false) : Result := do
  let state ← init callbacks servers argument
  publish publishing state
    (if unlimited then loopForever callbacks publishing state moves else loop callbacks publishing state moves)

end Lynx.Servers.Client
