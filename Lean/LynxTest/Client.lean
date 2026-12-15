module

import Lynx.Modules.Erlang.erlang
import Lynx.Servers.Client
import Lynx
import LynxTest.Decide
import all Lynx.Term
import all Lynx.Term.DataTypes
import all Lynx.Term.Compare
import all Lynx.Term.Dispatch
import all Lynx.Term.Runner
import all Std
import all Init.Data.List.Basic
import all Init.Data.List.Control
import all Init.Data.Ord.String

/-! Clients of the `Lynx.Client` behaviour: `init/2` once, then `turn/1` up to
the budget of turns, exiting `normal` once it is used. -/

namespace LynxTest.Client
open Lynx Lynx.Servers Erlang.erlang Lynx.Concurrent.Always

/-- Accept exactly one outcome, for proofs over every schedule. -/
private def only (expected : Outcome Term) (actual : Outcome Term) : Bool :=
  match expected, actual with
  | .ok expected, .ok actual => Term.equalExact (Term.fuel expected actual) expected actual
  | .error (.exit expected), .error (.exit actual) => Term.equalExact (Term.fuel expected actual) expected actual
  | .error (.error expected), .error (.error actual) => Term.equalExact (Term.fuel expected actual) expected actual
  | .error .exhausted, .error .exhausted => true
  | .deadlock, .deadlock => true
  | _, _ => false

private def ok (value : Term) : Term := .tuple #[.atom "ok", value]
private def pair (first second : Term) : Term := .tuple #[first, second]
private def servers : Term := .map [(.atom "lock", .pid [7])]

/-- Run a client in the root process. -/
private def runs (expected : Outcome Term) (callbacks : Client.Callbacks) (turns : Nat)
    (argument : Term := .nil) : Bool :=
  Concurrent.Kernel.check (only expected ·.outcome) 32 (.start {} (Client.run callbacks servers argument turns))

/-- A client starting at `0`, which counts its turns and stops with `done` on
its third. -/
private def counter : Client.Callbacks :=
  { «init/2» := some fun _ _ => pure (.integer 0)
    «turn/1» := some fun
      | .integer 2 => pure (.tuple #[.atom "stop", .atom "done", .integer 2])
      | .integer n => pure (ok (.integer (n + 1)))
      | state => pure state }

/-- A client exits `normal` once its turns are used. -/
theorem budget_exits_normal :
    runs (.error (.exit (.atom "normal"))) counter 2 = true := by decide_check

/-- A turn returning `{stop, Reason, State}` exits with its reason. -/
theorem stop_exits_with_reason :
    runs (.error (.exit (.atom "done"))) counter 3 = true := by decide_check

/-- `init/2` receives the servers and the argument, and its return is the
first turn's state. -/
theorem init_receives_servers_and_argument :
    runs (.error (.exit (pair servers (.atom "arg"))))
      { «init/2» := some fun servers argument => pure (pair servers argument)
        «turn/1» := some fun state => pure (.tuple #[.atom "stop", state, state]) }
      1 (.atom "arg") = true := by decide_check

/-- With no turns, `turn/1` is never called. -/
theorem no_turns_never_call_turn :
    runs (.error (.exit (.atom "normal"))) { «init/2» := some fun _ _ => pure .nil }
      0 = true := by decide_check

/-- A module that does not define a callback raises `undef` once it is called. -/
theorem undefined_init_is_undef :
    runs (.error (.error (.atom "undef"))) {} 0 = true := by decide_check

theorem undefined_step_is_undef :
    runs (.error (.error (.atom "undef"))) { «init/2» := some fun _ _ => pure .nil }
      1 = true := by decide_check

/-- Any other return exits with `{bad_return_value, Return}`. -/
theorem bad_return_exits :
    runs (.error (.exit (pair (.atom "bad_return_value") (.atom "ok"))))
      { «init/2» := some fun _ _ => pure .nil, «turn/1» := some fun _ => pure (.atom "ok") }
      1 = true := by decide_check

/-- Returns close to a valid one exit with `{bad_return_value, Return}`, too. -/
theorem extra_element_exits :
    runs (.error (.exit (pair (.atom "bad_return_value")
        (.tuple #[.atom "ok", .nil, .nil]))))
      { «init/2» := some fun _ _ => pure .nil
        «turn/1» := some fun state => pure (.tuple #[.atom "ok", state, state]) }
      1 = true := by decide_check

theorem stop_without_state_exits :
    runs (.error (.exit (pair (.atom "bad_return_value") (pair (.atom "stop") (.atom "done")))))
      { «init/2» := some fun _ _ => pure .nil
        «turn/1» := some fun _ => pure (pair (.atom "stop") (.atom "done")) }
      1 = true := by decide_check

/-- An exception in a callback ends the client with it. -/
theorem turn_exception_propagates :
    runs (.error (.error (.atom "badarg")))
      { «init/2» := some fun _ _ => pure .nil, «turn/1» := some fun _ => .error (.error (.atom "badarg")) }
      1 = true := by decide_check

/-- A client spawned in its own process sends to the root on each turn, and
its monitor reports `normal` once its turns are used. -/
private def table : Term.FunTable := [
  { module := "test", name := "client", arity := 0, entry := .effectful fun _ _ _ =>
      Client.run
        { «init/2» := some fun _ _ => pure (.integer 0)
          «turn/1» := some fun state => do
            let _ ← «send/2» (Dispatcher.ofTable [] 1) (.pid []) state
            match state with
            | .integer n => pure (ok (.integer (n + 1)))
            | _ => pure state }
        servers .nil 2 }]

private def receiveAny : Result :=
  .receive .infinity (fun _ _ message => some message) fun
    | some message => .ok message
    | none => .ok .nil

theorem spawned_client_takes_turns_then_exits :
    Concurrent.Kernel.check (only (.ok (.tuple #[.integer 0, .integer 1,
        .tuple #[.atom "DOWN", .reference [1], .atom "process", .pid [1], .atom "normal"]])) ·.outcome)
      64 (.start {} (do
        let _ ← «spawn_monitor/1» (Dispatcher.ofTable table 1)
          (.function false "test" "client" 0 #[])
        let first ← receiveAny
        let second ← receiveAny
        let down ← receiveAny
        pure (.tuple #[first, second, down]))) = true := by decide_check

/-! ### Choosing values -/

private def range (first last step : Int) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.Range"), (.atom "first", .integer first), (.atom "last", .integer last),
    (.atom "step", .integer step)]

/-- Accept the runs that return one of these values. -/
private def oneOf (values : List Term) (outcome : Outcome Term) : Bool :=
  match outcome with
  | .ok value => values.any fun expected => Term.equalExact (Term.fuel expected value) expected value
  | _ => false

/-- A range's values are explored. -/
theorem choose_range :
    Concurrent.Kernel.check (oneOf [.integer 1, .integer 2, .integer 3] ·.outcome) 8
      (.start {} (Client.choose (range 1 3 1))) = true := by decide_check

theorem choose_range_reaches_every_value :
    Concurrent.Kernel.check (oneOf [.integer 1, .integer 2] ·.outcome) 8
      (.start {} (Client.choose (range 1 3 1))) = false := by decide_check

/-- A range is found by its fields, in any order, as a struct updated by key is. -/
theorem choose_range_fields_in_any_order :
    Concurrent.Kernel.check (oneOf [.integer 1, .integer 2] ·.outcome) 8
      (.start {} (Client.choose (.map [(.atom "__struct__", .atom "Elixir.Range"), (.atom "step", .integer 1),
        (.atom "last", .integer 2), (.atom "first", .integer 1)]))) = true := by decide_check

/-- Lists, of any terms, are chosen from. -/
theorem choose_list :
    Concurrent.Kernel.check (oneOf [.atom "a", .integer 1] ·.outcome) 8
      (.start {} (Client.choose (.cons (.atom "a") (.cons (.integer 1) .nil)))) = true := by decide_check

/-- Ranges of other steps, empty ranges, and other terms fail the guard. -/
theorem choose_guard :
    [range 3 1 (-1), range 1 5 2, range 1 0 1, .map [(.atom "a", .integer 1)], .integer 1].all
      (fun term => Concurrent.Kernel.check (only (.error (.error (.atom "function_clause"))) ·.outcome) 8
        (.start {} (Client.choose term))) = true := by decide_check

/-- An empty list raises `Enum.EmptyError`, as `Enum.random/1` does. -/
theorem choose_empty_list :
    Concurrent.Kernel.check (only (.error (.error Client.emptyError)) ·.outcome) 8
      (.start {} (Client.choose .nil)) = true := by decide_check

/-- An improper list raises `badarg`, as `length/1` does in `Enum.random/1`. -/
theorem choose_improper_list :
    Concurrent.Kernel.check (only (.error (.error (.atom "badarg"))) ·.outcome) 8
      (.start {} (Client.choose (.cons (.integer 1) (.integer 2)))) = true := by decide_check

private def clause (name : String) (index : Int) (condition : Term) : Term :=
  .tuple #[.atom name, .integer index, condition]

private def clauses : Term :=
  .cons (clause "skip" 0 (.atom "true")) (.cons (clause "lock" 1 (.integer 1))
    (.cons (clause "never" 2 (.atom "false")) (.cons (clause "nothing" 3 (.atom "nil")) .nil)))

/-- `choices` continues with the index of any clause whose condition holds, as
`false` and `nil` do not, and raises `Enum.EmptyError` without one. -/
theorem choices_index :
    Concurrent.Kernel.check (oneOf [.integer 0, .integer 1] ·.outcome) 8 (.start {} (Client.choices clauses)) = true := by
  decide_check

theorem choices_reaches_every_index :
    Concurrent.Kernel.check (oneOf [.integer 0] ·.outcome) 8 (.start {} (Client.choices clauses)) = false := by
  decide_check

theorem choices_reaches_first_index :
    Concurrent.Kernel.check (oneOf [.integer 1] ·.outcome) 8 (.start {} (Client.choices clauses)) = false := by
  decide_check

theorem choices_none_available :
    Concurrent.Kernel.check (only (.error (.error Client.emptyError)) ·.outcome) 8
      (.start {} (Client.choices (.cons (clause "never" 0 (.atom "false")) .nil))) = true := by decide_check

end LynxTest.Client
