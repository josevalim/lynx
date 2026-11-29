module

import Lynx.Modules.Erlang.erlang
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

/-! Starting generic servers, as `GenServer.start_link/2` does in OTP 30. Each
`init/1` outcome is checked over every run, with and without the starter
trapping exits. -/

namespace LynxTest.GenServer
open Lynx Erlang.erlang

private def dispatcher : Dispatcher := Dispatcher.ofTable [] 1

private def module : Term := .atom "server"

/-- Start a server whose `init/1` is `init`. -/
private def launch (init : Term → Result) : Result :=
  GenServer.start dispatcher module { «init/1» := some init } .nil

private def trap : Result := «process_flag/2» dispatcher (.atom "trap_exit") (.atom "true")

/-- Receive a queued message, or `timeout` when there is none. -/
private def poll : Result :=
  .receive .immediate (fun _ message => some message) fun
    | some message => .ok message
    | none => .ok (.atom "timeout")

private def receiveAny : Result :=
  .receive .infinity (fun _ message => some message) fun
    | some message => .ok message
    | none => .ok .nil

/-- Unlink and kill a started server, so that the run ends. -/
private def shutdown (started : Term) : Result :=
  match started with
  | .tuple ⟨[_, server]⟩ => do
    let _ ← «unlink/1» dispatcher server
    «exit/2» dispatcher server (.atom "kill")
  | _ => pure .nil

/-- Accept exactly one outcome, for proofs over every schedule. -/
private def only (expected : Outcome Term) (actual : Outcome Term) : Bool :=
  match expected, actual with
  | .ok expected, .ok actual => Term.equalExact (Term.fuel expected actual) expected actual
  | .error (.exit expected), .error (.exit actual) => Term.equalExact (Term.fuel expected actual) expected actual
  | .error .exhausted, .error .exhausted => true
  | .deadlock, .deadlock => true
  | _, _ => false

private def ok (value : Term) : Term := .tuple #[.atom "ok", value]
private def error (reason : Term) : Term := .tuple #[.atom "error", reason]
private def pair (first second : Term) : Term := .tuple #[first, second]

/-- A started server replies `{ok, Pid}`, and the starter's mailbox is left
as it was. A server left running keeps the run from ending. -/
theorem ok_starts :
    Concurrent.check (only (.ok (pair (ok (.pid [1])) (.atom "timeout")))) 64 (.start {} (do
      let started ← launch fun _ => pure (ok .nil)
      let left ← poll
      let _ ← shutdown started
      pure (pair started left))) = true := by decide +kernel

theorem ok_keeps_running :
    Concurrent.check (only .deadlock) 64 (.start {} (do
      launch fun _ => pure (ok .nil))) = true := by decide +kernel

/-- A valid action starts the server, too. -/
theorem ok_hibernate_starts :
    Concurrent.check (only (.ok (ok (.pid [1])))) 64 (.start {} (do
      let started ← launch fun _ => pure (.tuple #[.atom "ok", .nil, .atom "hibernate"])
      let _ ← shutdown started
      pure started)) = true := by
  decide +kernel

/-- Timeout actions with options start the server unless they start a timer,
and invalid times or options end it with `bad_return_value`. -/
theorem timeout_options_start :
    Concurrent.check (only (.ok (pair (ok (.pid [1])) (ok (.pid [2]))))) 64 (.start {} (do
      let first ← launch fun _ =>
        pure (.tuple #[.atom "ok", .nil, .tuple #[.atom "timeout", .atom "infinity", .nil, .nil]])
      let _ ← shutdown first
      let second ← launch fun _ =>
        pure (.tuple #[.atom "ok", .nil, .tuple #[.atom "hibernate", .atom "infinity", .nil,
          .tuple #[.atom "abs", .atom "true"]]])
      let _ ← shutdown second
      pure (pair first second))) = true := by decide +kernel

theorem timeout_options_trapping_are_checked :
    Concurrent.check (only (.ok (pair
        (error (pair (.atom "bad_return_value")
          (.tuple #[.atom "ok", .nil, .tuple #[.atom "timeout", .atom "bad", .nil, .nil]])))
        (error (pair (.atom "bad_return_value")
          (.tuple #[.atom "ok", .nil, .tuple #[.atom "timeout", .integer 10, .nil,
            .cons (.atom "bad") .nil]])))))) 64
      (.start {} (do
        let _ ← trap
        let first ← launch fun _ =>
          pure (.tuple #[.atom "ok", .nil, .tuple #[.atom "timeout", .atom "bad", .nil, .nil]])
        let second ← launch fun _ =>
          pure (.tuple #[.atom "ok", .nil, .tuple #[.atom "timeout", .integer 10, .nil,
            .cons (.atom "bad") .nil]])
        pure (pair first second))) = true := by decide +kernel

/-- A throw from `init/1` is its return value. -/
theorem throw_is_returned :
    Concurrent.check (only (.ok (ok (.pid [1])))) 64 (.start {} (do
      let started ← launch fun _ => .error (.throw (ok .nil))
      let _ ← shutdown started
      pure started)) = true := by decide +kernel

/-- `ignore` and `{error, Reason}` end the server normally, so the link
spares the starter, and leave no `EXIT` or `DOWN` message, even when the
starter traps exits. -/
theorem ignore_is_returned :
    Concurrent.check (only (.ok (pair (.atom "ignore") (.atom "timeout")))) 64 (.start {} (do
      let started ← launch fun _ => pure (.atom "ignore")
      let left ← poll
      pure (pair started left))) = true := by decide +kernel

theorem ignore_trapping_leaves_no_message :
    Concurrent.check (only (.ok (pair (.atom "ignore") (.atom "timeout")))) 64 (.start {} (do
      let _ ← trap
      let started ← launch fun _ => pure (.atom "ignore")
      let left ← poll
      pure (pair started left))) = true := by decide +kernel

theorem error_trapping_is_returned :
    Concurrent.check (only (.ok (pair (error (.atom "no")) (.atom "timeout")))) 64 (.start {} (do
      let _ ← trap
      let started ← launch fun _ => pure (error (.atom "no"))
      let left ← poll
      pure (pair started left))) = true := by decide +kernel

/-- `{stop, Reason}` ends the server with that reason, and the link takes the
starter down with it. -/
theorem stop_kills_starter :
    Concurrent.check (only (.error (.exit (.atom "no")))) 64 (.start {} (do
      launch fun _ => pure (.tuple #[.atom "stop", .atom "no"]))) = true := by decide +kernel

/-- A starter trapping exits gets `{error, Reason}`, and its `EXIT` and `DOWN`
messages are consumed. -/
theorem stop_trapping_is_returned :
    Concurrent.check (only (.ok (pair (error (.atom "no")) (.atom "timeout")))) 64 (.start {} (do
      let _ ← trap
      let started ← launch fun _ => pure (.tuple #[.atom "stop", .atom "no"])
      let left ← poll
      pure (pair started left))) = true := by decide +kernel

/-- An error raised by `init/1` ends the server as an uncaught one would. -/
theorem raise_trapping_is_returned :
    Concurrent.check (only (.ok (pair (error (pair (.atom "boom") .nil)) (.atom "timeout")))) 64
      (.start {} (do
        let _ ← trap
        let started ← launch fun _ => .error (.error (.atom "boom"))
        let left ← poll
        pure (pair started left))) = true := by decide +kernel

/-- A module without `init/1` fails to start with `undef`. -/
theorem undefined_init_trapping_is_returned :
    Concurrent.check (only (.ok (pair (error (pair (.atom "undef") .nil)) (.atom "timeout")))) 64
      (.start {} (do
        let _ ← trap
        let started ← GenServer.start dispatcher module {} .nil
        let left ← poll
        pure (pair started left))) = true := by decide +kernel

/-- Other returns end the server with `bad_return_value`, as do invalid
actions. -/
theorem bad_return_trapping_is_returned :
    Concurrent.check (only (.ok (error (pair (.atom "bad_return_value") (.atom "nope"))))) 64
      (.start {} (do
        let _ ← trap
        launch fun _ => pure (.atom "nope"))) = true := by decide +kernel

theorem bad_action_trapping_is_returned :
    Concurrent.check (only (.ok (error (pair (.atom "bad_return_value")
        (.tuple #[.atom "ok", .nil, .integer (-1)]))))) 64
      (.start {} (do
        let _ ← trap
        launch fun _ => pure (.tuple #[.atom "ok", .nil, .integer (-1)]))) = true := by
  decide +kernel

/-- `init/1` runs with its initial call and the starter as its only ancestor
in its process dictionary. -/
theorem init_sees_process_dictionary :
    Concurrent.check (only (.ok (.cons (pair (.atom "$initial_call")
        (.tuple #[module, .atom "init", .integer 1])) (.cons (pair (.atom "$ancestors")
        (.cons (.pid []) .nil)) .nil))))
      64 (.start {} (do
        let _ ← launch fun _ => do
          let dictionary ← «get/0» dispatcher
          let _ ← «send/2» dispatcher (.pid []) dictionary
          pure (ok .nil)
        let started ← receiveAny
        let _ ← shutdown (pair .nil (.pid [1]))
        pure started)) = true := by decide +kernel

/-- A message the server receives is not modeled yet. -/
theorem message_is_exhausted :
    Concurrent.check (only (.error .exhausted)) 64 (.start {} (do
      let started ← launch fun _ => pure (ok .nil)
      match started with
      | .tuple ⟨[_, server]⟩ => «send/2» dispatcher server (.atom "hello")
      | _ => pure .nil)) = true := by decide +kernel

end LynxTest.GenServer
