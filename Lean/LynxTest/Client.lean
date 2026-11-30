module

import Lynx.Modules.Erlang.erlang
import Lynx.Servers.Client
import Lynx
import all Lynx.Term
import all Lynx.Term.DataTypes
import all Lynx.Term.Compare
import all Lynx.Term.Dispatch
import all Lynx.Term.Runner
import all Std
import all Init.Data.List.Basic
import all Init.Data.List.Control
import all Init.Data.Ord.String

/-! Clients of the `Lynx.Client` behaviour: `init/2` once, then `step/1` up to
the budget of moves, exiting `normal` once it is used. -/

namespace LynxTest.Client
open Lynx Lynx.Servers Erlang.erlang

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
private def runs (expected : Outcome Term) (callbacks : Client.Callbacks) (moves : Nat)
    (argument : Term := .nil) : Bool :=
  Concurrent.check (only expected ·.outcome) 32 (.start {} (Client.run callbacks servers argument moves))

/-- A client starting at `0`, which counts its moves and stops with `done` on
its third. -/
private def counter : Client.Callbacks :=
  { «init/2» := some fun _ _ => pure (.integer 0)
    «step/1» := some fun
      | .integer 2 => pure (.tuple #[.atom "stop", .atom "done", .integer 2])
      | .integer n => pure (ok (.integer (n + 1)))
      | state => pure state }

/-- A client exits `normal` once its moves are used. -/
theorem budget_exits_normal :
    runs (.error (.exit (.atom "normal"))) counter 2 = true := by decide +kernel

/-- A step returning `{stop, Reason, State}` exits with its reason. -/
theorem stop_exits_with_reason :
    runs (.error (.exit (.atom "done"))) counter 3 = true := by decide +kernel

/-- `init/2` receives the servers and the argument, and its return is the
first step's state. -/
theorem init_receives_servers_and_argument :
    runs (.error (.exit (pair servers (.atom "arg"))))
      { «init/2» := some fun servers argument => pure (pair servers argument)
        «step/1» := some fun state => pure (.tuple #[.atom "stop", state, state]) }
      1 (.atom "arg") = true := by decide +kernel

/-- With no moves, `step/1` is never called. -/
theorem no_moves_never_steps :
    runs (.error (.exit (.atom "normal"))) { «init/2» := some fun _ _ => pure .nil }
      0 = true := by decide +kernel

/-- A module that does not define a callback raises `undef` once it is called. -/
theorem undefined_init_is_undef :
    runs (.error (.error (.atom "undef"))) {} 0 = true := by decide +kernel

theorem undefined_step_is_undef :
    runs (.error (.error (.atom "undef"))) { «init/2» := some fun _ _ => pure .nil }
      1 = true := by decide +kernel

/-- Any other return exits with `{bad_return_value, Return}`. -/
theorem bad_return_exits :
    runs (.error (.exit (pair (.atom "bad_return_value") (.atom "ok"))))
      { «init/2» := some fun _ _ => pure .nil, «step/1» := some fun _ => pure (.atom "ok") }
      1 = true := by decide +kernel

/-- Returns close to a valid one exit with `{bad_return_value, Return}`, too. -/
theorem extra_element_exits :
    runs (.error (.exit (pair (.atom "bad_return_value")
        (.tuple #[.atom "ok", .nil, .nil]))))
      { «init/2» := some fun _ _ => pure .nil
        «step/1» := some fun state => pure (.tuple #[.atom "ok", state, state]) }
      1 = true := by decide +kernel

theorem stop_without_state_exits :
    runs (.error (.exit (pair (.atom "bad_return_value") (pair (.atom "stop") (.atom "done")))))
      { «init/2» := some fun _ _ => pure .nil
        «step/1» := some fun _ => pure (pair (.atom "stop") (.atom "done")) }
      1 = true := by decide +kernel

/-- An exception in a callback ends the client with it. -/
theorem step_exception_propagates :
    runs (.error (.error (.atom "badarg")))
      { «init/2» := some fun _ _ => pure .nil, «step/1» := some fun _ => .error (.error (.atom "badarg")) }
      1 = true := by decide +kernel

/-- A client spawned in its own process sends to the root on each move, and
its monitor reports `normal` once its moves are used. -/
private def table : Term.FunTable := [
  { module := "test", name := "client", arity := 0, entry := .effectful fun _ _ _ =>
      Client.run
        { «init/2» := some fun _ _ => pure (.integer 0)
          «step/1» := some fun state => do
            let _ ← «send/2» (Dispatcher.ofTable [] 1) (.pid []) state
            match state with
            | .integer n => pure (ok (.integer (n + 1)))
            | _ => pure state }
        servers .nil 2 }]

private def receiveAny : Result :=
  .receive .infinity (fun _ message => some message) fun
    | some message => .ok message
    | none => .ok .nil

theorem spawned_client_moves_then_exits :
    Concurrent.check (only (.ok (.tuple #[.integer 0, .integer 1,
        .tuple #[.atom "DOWN", .reference [1], .atom "process", .pid [1], .atom "normal"]])) ·.outcome)
      64 (.start {} (do
        let _ ← «spawn_monitor/1» (Dispatcher.ofTable table 1)
          (.function false "test" "client" 0 #[])
        let first ← receiveAny
        let second ← receiveAny
        let down ← receiveAny
        pure (.tuple #[first, second, down]))) = true := by decide +kernel

end LynxTest.Client
