module

import Lynx.Modules.Erlang.erlang
import Lynx.Servers.GenStatem
import Lynx
import LynxTest.Decide
meta import LynxTest.ProofAudit

/-! Generic state machines (`gen_statem`) in `handle_event_function` mode, as
OTP 28 implements them. Every scenario is checked over all interleavings by
Lean's kernel. -/

namespace LynxTest.GenStatem
open Lynx Lynx.Servers Erlang.erlang

private def statemExports : Term.FunTable := [
  { module := "statem", name := "module_info", arity := 0,
    entry := .pure fun _ _ => .error .exhausted, exported := true }
]
private def dispatcher : Dispatcher := Dispatcher.ofTable statemExports 1
private def deep : Dispatcher := Dispatcher.ofTable statemExports 8
private def module : Term := .atom "statem"
private def root : Term := .pid []

private def handleEventMode : Result := pure (.atom "handle_event_function")
private def stateEnterMode : Result :=
  pure (.cons (.atom "handle_event_function") (.cons (.atom "state_enter") .nil))

private def ok2 (state data : Term) : Term := .tuple #[.atom "ok", state, data]
private def ok3 (state data actions : Term) : Term := .tuple #[.atom "ok", state, data, actions]
private def okPid (pid : PID) : Term := .tuple #[.atom "ok", .pid pid]
private def err (reason : Term) : Term := .tuple #[.atom "error", reason]
private def pair (first second : Term) : Term := .tuple #[first, second]
private def triple (a b c : Term) : Term := .tuple #[a, b, c]
private def quad (a b c d : Term) : Term := .tuple #[a, b, c, d]
private def tlist (terms : List Term) : Term := terms.foldr .cons .nil

private def trap : Result := «process_flag/2» dispatcher (.atom "trap_exit") (.atom "true")

private def poll : Result :=
  .receive .immediate (fun _ _ message => some message) fun
    | some message => .ok message
    | none => .ok (.atom "timeout")

private def receiveAny : Result :=
  .receive .infinity (fun _ _ message => some message) fun
    | some message => .ok message
    | none => .ok .nil

private def shutdown (started : Term) : Result :=
  match started with
  | .tuple ⟨[_, server]⟩ => do
    let _ ← «unlink/1» dispatcher server
    «exit/2» dispatcher server (.atom "kill")
  | _ => pure .nil

private def sendTo (started message : Term) : Result :=
  match started with
  | .tuple ⟨[_, server]⟩ => «send/2» deep server message
  | _ => pure .nil

private def tell (message value : Term) : Result := do
  let _ ← «send/2» deep root message
  pure value

private def only (expected : Outcome Term) (actual : Outcome Term) : Bool :=
  match expected, actual with
  | .ok expected, .ok actual => Term.equalExact (Term.fuel expected actual) expected actual
  | .error (.error expected), .error (.error actual) => Term.equalExact (Term.fuel expected actual) expected actual
  | .error (.exit expected), .error (.exit actual) => Term.equalExact (Term.fuel expected actual) expected actual
  | .error .exhausted, .error .exhausted => true
  | .deadlock, .deadlock => true
  | _, _ => false

private def launch (init : Term → Result) (mode : Result := handleEventMode) : Result :=
  GenStatem.start dispatcher module
    { «callback_mode/0» := some mode, «init/1» := some init } .nil

private def serve (callbacks : GenStatem.Callbacks) (argument : Term := .nil) : Result :=
  GenStatem.start deep module callbacks argument

private def reportTerminate (reason state data : Term) : Result :=
  tell (quad (.atom "terminate") reason state data) (.atom "ok")

/-! ### Startup (`init/1` and `callback_mode/0`) -/

theorem start_non_atom_module_raises_badarg :
    Concurrent.check (only (.error (.error (.atom "badarg"))) ·.outcome) 64 (.start {} (do
      GenStatem.start dispatcher (.integer 123)
        { «callback_mode/0» := some handleEventMode
          «init/1» := some fun _ => pure (ok2 (.atom "s0") .nil) } .nil)) = true := by decide_check

theorem init_ok_starts :
    Concurrent.check (only (.ok (pair (okPid [1]) (.atom "timeout"))) ·.outcome) 64 (.start {} (do
      let started ← launch fun _ => pure (ok2 (.atom "s0") (.integer 0))
      let left ← poll
      let _ ← shutdown started
      pure (pair started left))) = true := by decide_check

theorem init_ok_keeps_running :
    Concurrent.check (only .deadlock ·.outcome) 64 (.start {} (do
      launch fun _ => pure (ok2 (.atom "s0") .nil))) = true := by decide_check

theorem init_ignore_and_error :
    Concurrent.check (only (.ok (triple (.atom "ignore") (err (.atom "no")) (.atom "timeout"))) ·.outcome) 64
      (.start {} (do
        let _ ← trap
        let first ← launch fun _ => pure (.atom "ignore")
        let second ← launch fun _ => pure (err (.atom "no"))
        let left ← poll
        pure (triple first second left))) = true := by decide_check

theorem init_stop_kills_starter :
    Concurrent.check (only (.error (.exit (.atom "bye"))) ·.outcome) 64 (.start {} (do
      launch fun _ => pure (pair (.atom "stop") (.atom "bye")))) = true := by decide_check

theorem init_stop_trapping_returns_error :
    Concurrent.check (only (.ok (pair (err (.atom "bye")) (.atom "timeout"))) ·.outcome) 64 (.start {} (do
      let _ ← trap
      let started ← launch fun _ => pure (pair (.atom "stop") (.atom "bye"))
      let left ← poll
      pure (pair started left))) = true := by decide_check

theorem init_throw_is_returned :
    Concurrent.check (only (.ok (okPid [1])) ·.outcome) 64 (.start {} (do
      let started ← launch fun _ => .error (.throw (ok2 (.atom "s0") .nil))
      let _ ← shutdown started
      pure started)) = true := by decide_check

/-- Unlike `gen_server`, `gen_statem:init_it` calls `proc_lib:init_fail` with
`{error, Reason}`, so a trapping starter receives `{error, boom}` (not
`{error, {boom, []}}`). -/
theorem init_raise_trapping_returns_plain_reason :
    Concurrent.check (only (.ok (triple (err (.atom "boom")) (err (.atom "normal")) (.atom "timeout"))) ·.outcome) 64
      (.start {} (do
        let _ ← trap
        let first ← launch fun _ => .error (.error (.atom "boom"))
        let second ← launch fun _ => .error (.exit (.atom "normal"))
        let left ← poll
        pure (triple first second left))) = true := by decide_check

theorem init_bad_return_exits_bad_return_from_init :
    Concurrent.check (only (.ok (pair (err (pair (.atom "bad_return_from_init") (.atom "nope")))
        (.atom "timeout"))) ·.outcome) 64 (.start {} (do
      let _ ← trap
      let started ← launch fun _ => pure (.atom "nope")
      let left ← poll
      pure (pair started left))) = true := by decide_check

/-- `proc_lib:sync_start/2` matches `{ack, ChildPid, Value}`, so an early
`{ack, self(), early}` sent from `init/1` becomes the return value of `start`
and leaves the normal `{ack, ChildPid, {ok, ChildPid}}` in the caller's mailbox. -/
theorem init_early_ack_matches_child_pid :
    Concurrent.check (only (.ok (pair (.atom "early") (triple (.atom "ack") (.pid [1]) (okPid [1])))) ·.outcome)
      64 (.start {} (do
        let started ← launch fun _ => do
          let me ← «self/0» dispatcher
          let _ ← «send/2» dispatcher root (triple (.atom "ack") me (.atom "early"))
          pure (ok2 (.atom "s0") .nil)
        let leftover ← receiveAny
        let _ ← «unlink/1» dispatcher (.pid [1])
        let _ ← «exit/2» dispatcher (.pid [1]) (.atom "kill")
        pure (pair started leftover))) = true := by decide_check

theorem init_improper_actions_crashes_badarg :
    Concurrent.check (only (.ok (pair (okPid [1])
        (.tuple #[.atom "EXIT", .pid [1], pair (.atom "badarg") .nil]))) ·.outcome) 64 (.start {} (do
      let _ ← trap
      let started ← launch fun _ => pure (ok3 (.atom "s0") .nil (.cons (.atom "hibernate") (.atom "bad")))
      let exited ← receiveAny
      pure (pair started exited))) = true := by decide_check

theorem init_postpone_does_not_postpone_init_state :
    Concurrent.check (only (.ok (quad (.atom "ev") (.atom "info") (.atom "go") (.atom "s0"))) ·.outcome) 64
      (.start {} (do
        let started ← serve {
          «callback_mode/0» := some handleEventMode
          «init/1» := some fun _ => pure (ok3 (.atom "s0") .nil (.atom "postpone"))
          «handle_event/4» := some fun type content state data =>
            tell (quad (.atom "ev") type content state) (triple (.atom "next_state") (.atom "s1") data)
        }
        let _ ← sendTo started (.atom "go")
        let handled ← receiveAny
        let _ ← shutdown started
        pure handled)) = true := by decide_check

theorem callback_mode_bad_calls_terminate :
    Concurrent.check (only (.ok (pair
        (quad (.atom "terminate") (pair (.atom "bad_return_from_callback_mode") (.atom "bad")) (.atom "s0") (.integer 7))
        (.tuple #[.atom "EXIT", .pid [1], pair (pair (.atom "bad_return_from_callback_mode") (.atom "bad")) .nil])))
        ·.outcome) 64 (.start {} (do
      let _ ← trap
      let _ ← serve {
        «callback_mode/0» := some (pure (.atom "bad"))
        «init/1» := some fun _ => pure (ok2 (.atom "s0") (.integer 7))
        «terminate/3» := some reportTerminate
      }
      let terminated ← receiveAny
      let exited ← receiveAny
      pure (pair terminated exited))) = true := by decide_check

theorem callback_mode_improper_tail_exits_function_clause_without_terminate :
    Concurrent.check (only (.ok (triple
        (.tuple #[.atom "EXIT", .pid [1], pair (.atom "function_clause") .nil])
        (quad (.atom "terminate")
          (pair (.atom "bad_return_from_callback_mode") (.cons (.atom "bad") (.atom "tail")))
          (.atom "s0") (.integer 7))
        (.tuple #[.atom "EXIT", .pid [2],
          pair (pair (.atom "bad_return_from_callback_mode") (.cons (.atom "bad") (.atom "tail"))) .nil])))
        ·.outcome) 64 (.start {} (do
      let _ ← trap
      let _ ← serve {
        «callback_mode/0» := some (pure (.cons (.atom "handle_event_function") (.atom "bad")))
        «init/1» := some fun _ => pure (ok2 (.atom "s0") (.integer 7))
        «terminate/3» := some reportTerminate
      }
      let firstExit ← receiveAny
      let _ ← serve {
        «callback_mode/0» := some (pure (.cons (.atom "bad") (.atom "tail")))
        «init/1» := some fun _ => pure (ok2 (.atom "s0") (.integer 7))
        «terminate/3» := some reportTerminate
      }
      let secondTerm ← receiveAny
      let secondExit ← receiveAny
      pure (triple firstExit secondTerm secondExit))) = true := by decide_check

theorem callback_mode_state_functions_exhausts :
    Concurrent.check (only (.error .exhausted) ·.outcome) 64 (.start {} (do
      let _ ← trap
      let _ ← launch (fun _ => pure (ok2 (.atom "s0") .nil)) (pure (.atom "state_functions"))
      receiveAny)) = true := by decide_check

theorem callback_mode_last_wins_and_throw :
    Concurrent.check (only (.ok (pair (.atom "ok1") (.atom "ok2"))) ·.outcome) 64 (.start {} (do
      let first ← serve {
        «callback_mode/0» := some (pure (tlist [.atom "state_functions", .atom "handle_event_function"]))
        «init/1» := some fun _ => pure (ok2 (.atom "s0") .nil)
        «handle_event/4» := some fun _ _ _ _ => tell (.atom "ok1") (.atom "keep_state_and_data")
      }
      let _ ← sendTo first (.atom "ping")
      let r1 ← receiveAny
      let _ ← shutdown first
      let second ← serve {
        «callback_mode/0» := some (.error (.throw (.atom "handle_event_function")))
        «init/1» := some fun _ => pure (ok2 (.atom "s0") .nil)
        «handle_event/4» := some fun _ _ _ _ => tell (.atom "ok2") (.atom "keep_state_and_data")
      }
      let _ ← sendTo second (.atom "ping")
      let r2 ← receiveAny
      let _ ← shutdown second
      pure (pair r1 r2))) = true := by decide_check

/-! ### `state_enter`, `repeat_state`, and enter restrictions -/

theorem state_enter_init_change_same_and_repeat :
    Concurrent.check (only (.ok (tlist [
        triple (.atom "enter") (.atom "s0") (.atom "s0"),
        triple (.atom "ev") (.atom "go") (.atom "s0"),
        triple (.atom "enter") (.atom "s0") (.atom "s1"),
        triple (.atom "ev") (.atom "same") (.atom "s1"),
        triple (.atom "ev") (.atom "rep") (.atom "s1"),
        triple (.atom "enter") (.atom "s1") (.atom "s1")])) ·.outcome) 128 (.start {} (do
      let started ← serve {
        «callback_mode/0» := some stateEnterMode
        «init/1» := some fun _ => pure (ok2 (.atom "s0") .nil)
        «handle_event/4» := some fun type content state data =>
          match type, content with
          | .atom "enter", old => tell (triple (.atom "enter") old state) (.atom "keep_state_and_data")
          | .atom "info", .atom "go" =>
            tell (triple (.atom "ev") (.atom "go") state) (triple (.atom "next_state") (.atom "s1") data)
          | .atom "info", .atom "same" =>
            tell (triple (.atom "ev") (.atom "same") state) (triple (.atom "next_state") state data)
          | .atom "info", .atom "rep" =>
            tell (triple (.atom "ev") (.atom "rep") state) (.atom "repeat_state_and_data")
          | _, _ => pure (.atom "keep_state_and_data")
      }
      let e1 ← receiveAny
      let _ ← sendTo started (.atom "go")
      let e2 ← receiveAny
      let e3 ← receiveAny
      let _ ← sendTo started (.atom "same")
      let e4 ← receiveAny
      let _ ← sendTo started (.atom "rep")
      let e5 ← receiveAny
      let e6 ← receiveAny
      let _ ← shutdown started
      pure (tlist [e1, e2, e3, e4, e5, e6]))) = true := by decide_check

theorem state_enter_restrictions :
    Concurrent.check (only (.ok (triple
        (pair (.atom "bad_state_enter_return_from_state_function") (triple (.atom "next_state") (.atom "s2") .nil))
        (pair (.atom "bad_state_enter_action_from_state_function") (.atom "postpone"))
        (pair (.atom "bad_action_from_state_function") (pair (.atom "postpone") (.atom "true"))))) ·.outcome) 128
      (.start {} (do
        let _ ← trap
        let _ ← serve {
          «callback_mode/0» := some stateEnterMode
          «init/1» := some fun _ => pure (ok2 (.atom "s0") .nil)
          «handle_event/4» := some fun _ _ _ data => pure (triple (.atom "next_state") (.atom "s2") data)
          «terminate/3» := some fun reason _ _ => tell reason (.atom "ok")
        }
        let r1 ← receiveAny
        let _ ← receiveAny
        let _ ← serve {
          «callback_mode/0» := some stateEnterMode
          «init/1» := some fun _ => pure (ok2 (.atom "s0") .nil)
          «handle_event/4» := some fun _ _ _ data => pure (triple (.atom "keep_state") data (.atom "postpone"))
          «terminate/3» := some fun reason _ _ => tell reason (.atom "ok")
        }
        let r2 ← receiveAny
        let _ ← receiveAny
        let _ ← serve {
          «callback_mode/0» := some stateEnterMode
          «init/1» := some fun _ => pure (ok2 (.atom "s0") .nil)
          «handle_event/4» := some fun _ _ _ data =>
            pure (triple (.atom "keep_state") data (pair (.atom "postpone") (.atom "true")))
          «terminate/3» := some fun reason _ _ => tell reason (.atom "ok")
        }
        let r3 ← receiveAny
        let _ ← receiveAny
        pure (triple r1 r2 r3))) = true := by decide_check

/-- An uncaught error during `state_enter` passes the previous `{State, Data}`
to `terminate/3`, matching OTP's `loop_state_callback/11`. -/
theorem state_enter_exception_terminates_with_prev_state :
    Concurrent.check (only (.ok (pair
        (quad (.atom "terminate") (.atom "enter_boom") (.atom "s0") (.integer 1))
        (.tuple #[.atom "EXIT", .pid [1], pair (.atom "enter_boom") .nil]))) ·.outcome) 128 (.start {} (do
      let _ ← trap
      let started ← serve {
        «callback_mode/0» := some stateEnterMode
        «init/1» := some fun _ => pure (ok2 (.atom "s0") (.integer 1))
        «handle_event/4» := some fun type _ state _ =>
          match type, state with
          | .atom "enter", .atom "s0" => tell (.atom "ready") (.atom "keep_state_and_data")
          | .atom "enter", .atom "s1" => .error (.error (.atom "enter_boom"))
          | .atom "info", _ => pure (triple (.atom "next_state") (.atom "s1") (.integer 2))
          | _, _ => pure (.atom "keep_state_and_data")
        «terminate/3» := some reportTerminate
      }
      let _ ← receiveAny
      let _ ← sendTo started (.atom "go")
      let terminated ← receiveAny
      let exited ← receiveAny
      pure (pair terminated exited))) = true := by decide_check

/-! ### `postpone` and `next_event` ordering -/

theorem postpone_and_next_event_order :
    Concurrent.check (only (.ok (tlist [
        triple (.atom "internal") (.atom "n1") (.atom "s1"),
        triple (.atom "internal") (.atom "n2") (.atom "s1"),
        triple (.atom "info") (.atom "p1") (.atom "s1"),
        triple (.atom "info") (.atom "p2") (.atom "s1")])) ·.outcome) 128 (.start {} (do
      let started ← serve {
        «callback_mode/0» := some handleEventMode
        «init/1» := some fun _ => pure (ok2 (.atom "s0") .nil)
        «handle_event/4» := some fun type content state data =>
          match state, content with
          | .atom "s0", .atom "p1" | .atom "s0", .atom "p2" =>
            pure (triple (.atom "keep_state") data (.atom "postpone"))
          | .atom "s0", .atom "go" =>
            pure (quad (.atom "next_state") (.atom "s1") data
              (tlist [triple (.atom "next_event") (.atom "internal") (.atom "n1"),
                      triple (.atom "next_event") (.atom "internal") (.atom "n2")]))
          | .atom "s1", _ =>
            tell (triple type content state) (.atom "keep_state_and_data")
          | _, _ => pure (.atom "keep_state_and_data")
      }
      let _ ← sendTo started (.atom "p1")
      let _ ← sendTo started (.atom "p2")
      let _ ← sendTo started (.atom "go")
      let m1 ← receiveAny
      let m2 ← receiveAny
      let m3 ← receiveAny
      let m4 ← receiveAny
      let _ ← shutdown started
      pure (tlist [m1, m2, m3, m4]))) = true := by decide_check

/-! ### Timers (`timeout`, `state_timeout`, `{timeout, Name}`, `t0q`, cancel, update, races) -/

theorem t0q_order_override_and_update_missing :
    Concurrent.check (only (.ok (tlist [
        pair (.atom "internal") (.atom "first"),
        pair (pair (.atom "timeout") (.atom "g1")) (.atom "g1_msg"),
        pair (.atom "state_timeout") (.atom "st_new"),
        pair (pair (.atom "timeout") (.atom "g2")) (.atom "upd")])) ·.outcome) 128 (.start {} (do
      let started ← serve {
        «callback_mode/0» := some handleEventMode
        «init/1» := some fun _ => pure (ok2 (.atom "s0") .nil)
        «handle_event/4» := some fun type content _ data =>
          match type, content with
          | .atom "info", .atom "go" =>
            pure (triple (.atom "keep_state") data (tlist [
              triple (.atom "state_timeout") (.integer 0) (.atom "st_old"),
              triple (pair (.atom "timeout") (.atom "g1")) (.integer 0) (.atom "g1_msg"),
              triple (.atom "state_timeout") (.integer 0) (.atom "st_new"),
              triple (pair (.atom "timeout") (.atom "g2")) (.atom "update") (.atom "upd"),
              triple (.atom "next_event") (.atom "internal") (.atom "first")]))
          | _, _ => tell (pair type content) (.atom "keep_state_and_data")
      }
      let _ ← sendTo started (.atom "go")
      let m1 ← receiveAny
      let m2 ← receiveAny
      let m3 ← receiveAny
      let m4 ← receiveAny
      let _ ← shutdown started
      pure (tlist [m1, m2, m3, m4]))) = true := by decide_check

/-- `{state_timeout, 0, Msg, [{abs, true}]}` queues a zero-duration `t0q` event
without consulting the monotonic clock (`gen_statem:loop_timeouts/16`). -/
theorem absolute_zero_timeout_fires_as_zero_timer :
    Concurrent.check (only (.ok (pair (.atom "state_timeout") (.atom "fired"))) ·.outcome) 128 (.start {} (do
      let started ← serve {
        «callback_mode/0» := some handleEventMode
        «init/1» := some fun _ => pure (ok2 (.atom "s0") .nil)
        «handle_event/4» := some fun type content _ data =>
          match type, content with
          | .atom "info", .atom "go" =>
            pure (pair (.atom "keep_state_and_data")
              (quad (.atom "state_timeout") (.integer 0) (.atom "fired")
                (tlist [pair (.atom "abs") (.atom "true")])))
          | _, _ => tell (pair type content) (triple (.atom "keep_state") data .nil)
      }
      let _ ← sendTo started (.atom "go")
      let result ← receiveAny
      let _ ← shutdown started
      pure result)) = true := by decide_check

theorem positive_state_timeout_fires_and_cancels_on_state_change :
    Concurrent.check (fun last => match last.outcome with
      | .ok (.atom "fired_in_s0") | .ok (.atom "cancelled_by_s1") => true
      | _ => false) 128 (.start {} (do
      -- Two-turn budget: discarding a stale canceled timer must not spend a turn.
      let started ← GenStatem.start (Dispatcher.ofTable [] 2) module {
        «callback_mode/0» := some handleEventMode
        «init/1» := some fun _ => pure (ok3 (.atom "s0") .nil
          (triple (.atom "state_timeout") (.integer 10) (.atom "tick")))
        «handle_event/4» := some fun type content state data =>
          match type, state with
          | .atom "state_timeout", .atom "s0" =>
            tell (.atom "fired_in_s0") (triple (.atom "next_state") (.atom "done") data)
          | .atom "state_timeout", _ =>
            tell (.atom "bug_stale_timeout") (.atom "keep_state_and_data")
          | .atom "info", .atom "s0" =>
            if Term.equalExact (Term.fuel content (.atom "go")) content (.atom "go") then
              tell (.atom "cancelled_by_s1") (triple (.atom "next_state") (.atom "s1") data)
            else tell (.atom "bug_info") (.atom "keep_state_and_data")
          | .atom "info", .atom "s1" =>
            -- Must NEVER receive stale `{timeout, Ref, state_timeout}` as `info`!
            if Term.equalExact (Term.fuel content (.atom "check")) content (.atom "check") then
              tell (.atom "clean") (.atom "keep_state_and_data")
            else tell (.atom "bug_leaked_timeout_info") (.atom "keep_state_and_data")
          | _, _ => pure (.atom "keep_state_and_data")
      } .nil
      let _ ← sendTo started (.atom "go")
      let outcome ← receiveAny
      let _ ← sendTo started (.atom "check")
      let _ ← match outcome with
        | .atom "cancelled_by_s1" => do
          let check ← receiveAny
          if Term.equalExact (Term.fuel check (.atom "clean")) check (.atom "clean") then pure Term.nil
          else .error (.exit check)
        | _ => pure Term.nil
      let _ ← shutdown started
      pure outcome)) = true := by decide_check

/-- Updating a generic timeout across a state change retains the active kernel
timer with its new payload (rather than canceling and creating a zero-duration
`t0q` replacement): every run delivers `updated` in `s1`, and a `probe` message
sent after `switch` can arrive before `{timeout, g}` fires (which would be
impossible for a `t0q` replacement). -/
private def genericTimeoutUpdateProgram : Result := do
  let started ← serve {
    «callback_mode/0» := some handleEventMode
    «init/1» := some fun _ => pure (ok3 (.atom "s0") .nil
      (triple (pair (.atom "timeout") (.atom "g")) (.integer 10) (.atom "initial")))
    «handle_event/4» := some fun type content state data =>
      match type, content, state with
      | .atom "info", .atom "switch", .atom "s0" =>
        pure (quad (.atom "next_state") (.atom "s1") data
          (triple (pair (.atom "timeout") (.atom "g")) (.atom "update") (.atom "updated")))
      | .atom "info", .atom "probe", .atom "s1" =>
        tell (.atom "probed") (.atom "keep_state_and_data")
      | .tuple ⟨[.atom "timeout", .atom "g"]⟩, msg, .atom "s1" =>
        tell (pair (.atom "timeout_s1") msg) (.atom "keep_state_and_data")
      | .tuple ⟨[.atom "timeout", .atom "g"]⟩, msg, .atom "s0" =>
        tell (pair (.atom "timeout_s0") msg) (triple (.atom "next_state") (.atom "done") data)
      | _, _, _ => pure (.atom "keep_state_and_data")
  }
  let _ ← sendTo started (.atom "switch")
  let _ ← sendTo started (.atom "probe")
  let first ← receiveAny
  let result ← match first with
    | .tuple ⟨[.atom "timeout_s0", _]⟩ => pure first
    | _ => do
      let second ← receiveAny
      pure (pair first second)
  let _ ← shutdown started
  pure result

theorem generic_timeout_survives_state_change_and_updates :
    Concurrent.check (fun last => match last.outcome with
      | .ok (.tuple ⟨[.atom "timeout_s0", .atom "initial"]⟩) => true
      | .ok (.tuple ⟨[.atom "probed", .tuple ⟨[.atom "timeout_s1", .atom "updated"]⟩]⟩) => true
      | .ok (.tuple ⟨[.tuple ⟨[.atom "timeout_s1", .atom "updated"]⟩, .atom "probed"]⟩) => true
      | _ => false) 128 (.start {} genericTimeoutUpdateProgram) = true := by decide_check

theorem generic_timeout_update_retains_kernel_timer :
    Concurrent.check (fun last => match last.outcome with
      | .ok (.tuple ⟨[.atom "probed", .tuple ⟨[.atom "timeout_s1", .atom "updated"]⟩]⟩) => false
      | _ => true) 128 (.start {} genericTimeoutUpdateProgram) = false := by decide_check

/-- Four-tuple timeout actions with an invalid time (such as
`{state_timeout, -1, msg, []}`) terminate via `terminate/3` with
`{bad_action_from_state_function, Action}`. This intentionally models the
intended OTP behavior rather than OTP's `case_clause` bug in
`gen_statem:loop_actions_list/13` (erlang/otp#12424, companion option-list bug
erlang/otp#12425). -/
theorem timeout_action_four_tuple_invalid_time_calls_terminate :
    let badAction := quad (.atom "state_timeout") (.integer (-1)) (.atom "msg") .nil
    Concurrent.check (only (.ok (pair
        (quad (.atom "terminate") (pair (.atom "bad_action_from_state_function") badAction) (.atom "s0") (.integer 0))
        (.tuple #[.atom "EXIT", .pid [1], pair (pair (.atom "bad_action_from_state_function") badAction) .nil])))
        ·.outcome) 128 (.start {} (do
      let _ ← trap
      let started ← serve {
        «callback_mode/0» := some handleEventMode
        «init/1» := some fun _ => pure (ok2 (.atom "s0") (.integer 0))
        «handle_event/4» := some fun _ _ _ _ => pure (pair (.atom "keep_state_and_data") badAction)
        «terminate/3» := some reportTerminate
      }
      let _ ← sendTo started (.atom "go")
      let terminated ← receiveAny
      let exited ← receiveAny
      pure (pair terminated exited))) = true := by decide_check

/-- Out-of-range relative (`10^16`, `2^63 - 1`) and absolute (`-2^63`, `10^16`,
`2^63 - 1`, `2^63`) timeouts fail with `badarg` without calling `terminate/3`
(matching `erlang:start_timer/4`), while valid relative durations above
`2^32 - 1` exhaust as unmodeled. -/
theorem timeout_bounds_badarg_without_terminate :
    Concurrent.check (only (.ok (tlist [
        .tuple #[.atom "EXIT", .pid [1], pair (.atom "badarg") .nil],
        .tuple #[.atom "EXIT", .pid [2], pair (.atom "badarg") .nil],
        .tuple #[.atom "EXIT", .pid [3], pair (.atom "badarg") .nil],
        .tuple #[.atom "EXIT", .pid [4], pair (.atom "badarg") .nil],
        .tuple #[.atom "EXIT", .pid [5], pair (.atom "badarg") .nil],
        .tuple #[.atom "EXIT", .pid [6], pair (.atom "badarg") .nil],
        .atom "timeout"])) ·.outcome) 128 (.start {} (do
      let _ ← trap
      let runBad (action : Term) : Result := do
        let started ← serve {
          «callback_mode/0» := some handleEventMode
          «init/1» := some fun _ => pure (ok2 (.atom "s0") (.integer 0))
          «handle_event/4» := some fun _ _ _ _ =>
            pure (pair (.atom "keep_state_and_data") action)
          «terminate/3» := some reportTerminate
        }
        let _ ← sendTo started (.atom "go")
        receiveAny
      let absOpts := tlist [pair (.atom "abs") (.atom "true")]
      let e1 ← runBad (triple (.atom "state_timeout") (.integer 10000000000000000) (.atom "m"))
      let e2 ← runBad (triple (.atom "state_timeout") (.integer (2 ^ 63 - 1)) (.atom "m"))
      let e3 ← runBad (quad (.atom "state_timeout") (.integer (-(2 ^ 63))) (.atom "m") absOpts)
      let e4 ← runBad (quad (.atom "state_timeout") (.integer 10000000000000000) (.atom "m") absOpts)
      let e5 ← runBad (quad (.atom "state_timeout") (.integer (2 ^ 63 - 1)) (.atom "m") absOpts)
      let e6 ← runBad (quad (.atom "state_timeout") (.integer (2 ^ 63)) (.atom "m") absOpts)
      let left ← poll
      pure (tlist [e1, e2, e3, e4, e5, e6, left]))) = true := by decide_check

theorem relative_timeout_above_32bit_exhausts :
    Concurrent.check (only (.error .exhausted) ·.outcome) 128 (.start {} (do
      let _ ← trap
      let started ← serve {
        «callback_mode/0» := some handleEventMode
        «init/1» := some fun _ => pure (ok2 (.atom "s0") (.integer 0))
        «handle_event/4» := some fun _ _ _ _ =>
          pure (pair (.atom "keep_state_and_data")
            (triple (.atom "state_timeout") (.integer (2 ^ 32)) (.atom "m")))
      }
      let _ ← sendTo started (.atom "go")
      receiveAny)) = true := by decide_check

/-! ### Calls, replies, `stop_and_reply`, `terminate/3`, and system messages -/

theorem stop_and_reply_replies_before_terminate :
    Concurrent.check (only (.ok (triple
        (pair (.reference [1]) (.atom "answer"))
        (quad (.atom "terminate") (.atom "normal") (.atom "s0") (.integer 9))
        (.atom "timeout"))) ·.outcome) 128 (.start {} (do
      let _ ← trap
      let started ← serve {
        «callback_mode/0» := some handleEventMode
        «init/1» := some fun _ => pure (ok2 (.atom "s0") (.integer 0))
        «handle_event/4» := some fun type content _ _ =>
          match type, content with
          | .tuple ⟨[.atom "call", from']⟩, .atom "stop" =>
            pure (quad (.atom "stop_and_reply") (.atom "normal")
              (triple (.atom "reply") from' (.atom "answer")) (.integer 9))
          | _, _ => pure (.atom "keep_state_and_data")
        «terminate/3» := some reportTerminate
      }
      let _ ← sendTo started (triple (.atom "$gen_call") (pair root (.reference [1])) (.atom "stop"))
      let first ← receiveAny
      let second ← receiveAny
      let exited ← receiveAny
      -- `exited` is `{'EXIT', Pid, normal}`; verify nothing left after it.
      let left ← poll
      match exited with
      | .tuple ⟨[.atom "EXIT", .pid [1], .atom "normal"]⟩ => pure (triple first second left)
      | other => pure other)) = true := by decide_check

/-- A callback module exporting `format_status/1` finishes normally on `normal`
stops (where OTP skips `error_info`), but exhausts on abnormal exits so
unmodeled formatter side effects are never silently dropped. -/
private def withFormatStatus : Dispatcher :=
  { deep with exports := (fun mod name arity =>
      some (mod == "statem" && name == "format_status" && arity == 1)) }

theorem format_status_normal_stop_ok :
    Concurrent.check (only (.ok (.tuple #[.atom "EXIT", .pid [1], .atom "normal"])) ·.outcome) 128
      (.start {} (do
        let _ ← trap
        let started ← GenStatem.start withFormatStatus module {
          «callback_mode/0» := some handleEventMode
          «init/1» := some fun _ => pure (ok2 (.atom "s0") .nil)
          «handle_event/4» := some fun _ _ _ _ => pure (.atom "stop")
        } .nil
        let _ ← sendTo started (.atom "go")
        receiveAny)) = true := by decide_check

theorem format_status_abnormal_exit_exhausts :
    Concurrent.check (only (.error .exhausted) ·.outcome) 128
      (.start {} (do
        let _ ← trap
        let started ← GenStatem.start withFormatStatus module {
          «callback_mode/0» := some handleEventMode
          «init/1» := some fun _ => pure (ok2 (.atom "s0") .nil)
          «handle_event/4» := some fun _ _ _ _ => pure (pair (.atom "stop") (.atom "boom"))
        } .nil
        let _ ← sendTo started (.atom "go")
        receiveAny)) = true ∧
    Concurrent.check (only (.error .exhausted) ·.outcome) 128
      (.start {} (do
        let _ ← trap
        let started ← GenStatem.start (Dispatcher.ofTable [] 8) module {
          «callback_mode/0» := some handleEventMode
          «init/1» := some fun _ => pure (ok2 (.atom "s0") .nil)
          «handle_event/4» := some fun _ _ _ _ => pure (pair (.atom "stop") (.atom "boom"))
        } .nil
        let _ ← sendTo started (.atom "go")
        receiveAny)) = true :=
  ⟨by decide_check, by decide_check⟩

theorem format_status_init_failures_exhaust_when_error_info_runs :
    Concurrent.check (only (.error .exhausted) ·.outcome) 128
      (.start {} (do
        let _ ← trap
        GenStatem.start withFormatStatus module {
          «callback_mode/0» := some handleEventMode
          «init/1» := some fun _ => .error (.error (.atom "boom"))
        } .nil)) = true ∧
    Concurrent.check (only (.error .exhausted) ·.outcome) 128
      (.start {} (do
        let _ ← trap
        GenStatem.start withFormatStatus module {
          «callback_mode/0» := some handleEventMode
          «init/1» := some fun _ => pure (.atom "nope")
        } .nil)) = true ∧
    Concurrent.check (only (.ok (err (.atom "boom"))) ·.outcome) 128
      (.start {} (do
        let _ ← trap
        GenStatem.start withFormatStatus module {
          «callback_mode/0» := some handleEventMode
          «init/1» := some fun _ => pure (pair (.atom "stop") (.atom "boom"))
        } .nil)) = true :=
  ⟨by decide_check, by decide_check, by decide_check⟩

theorem system_terminate_replies_ok_and_calls_terminate :
    Concurrent.check (only (.ok (triple
        (pair (.reference [1]) (.atom "ok"))
        (quad (.atom "terminate") (.atom "shutdown") (.atom "s0") (.integer 5))
        (.tuple #[.atom "EXIT", .pid [1], .atom "shutdown"]))) ·.outcome) 128 (.start {} (do
      let _ ← trap
      let started ← serve {
        «callback_mode/0» := some handleEventMode
        «init/1» := some fun _ => pure (ok2 (.atom "s0") (.integer 5))
        «terminate/3» := some reportTerminate
      }
      let _ ← sendTo started (triple (.atom "system") (pair root (.reference [1]))
        (pair (.atom "terminate") (.atom "shutdown")))
      let first ← receiveAny
      let second ← receiveAny
      let third ← receiveAny
      pure (triple first second third))) = true := by decide_check

theorem invariant_violation_crashes_server :
    Concurrent.check (only (.ok (.tuple #[.atom "EXIT", .pid [1],
        pair (.atom "lynx_invariant") (.atom "false")])) ·.outcome) 128 (.start {} (do
      let _ ← trap
      let started ← serve {
        «callback_mode/0» := some handleEventMode
        «init/1» := some fun _ => pure (ok2 (.atom "s0") (.integer 0))
        «handle_event/4» := some fun _ _ _ _ => pure (triple (.atom "keep_state") (.integer (-1)) .nil)
        invariant := some fun state _ =>
          match state with
          | .tuple ⟨[_, .integer n]⟩ => pure (if n ≥ 0 then Term.true else Term.false)
          | _ => pure Term.false
      }
      let _ ← sendTo started (.atom "dec")
      receiveAny)) = true := by decide_check

theorem stop_new_data_checks_invariant :
    Concurrent.check (only (.ok (.tuple #[.atom "EXIT", .pid [1],
        pair (.atom "lynx_invariant") (.atom "false")])) ·.outcome) 128 (.start {} (do
      let _ ← trap
      let started ← serve {
        «callback_mode/0» := some handleEventMode
        «init/1» := some fun _ => pure (ok2 (.atom "s0") (.integer 0))
        «handle_event/4» := some fun _ _ _ _ =>
          pure (triple (.atom "stop") (.atom "normal") (.integer (-1)))
        «terminate/3» := some reportTerminate
        invariant := some fun state _ =>
          match state with
          | .tuple ⟨[_, .integer n]⟩ => pure (if n ≥ 0 then Term.true else Term.false)
          | _ => pure Term.false
      }
      let _ ← sendTo started (.atom "stop")
      receiveAny)) = true := by decide_check

/-- With `histories := true`, a `gen_statem` collects events and `{reply, From, Reply}`
actions in order and makes them visible to invariants even on a plain dispatcher. -/
theorem histories_collect_call_and_reply :
    Concurrent.check (only (.ok (pair (.reference [1]) (.atom "pong"))) ·.outcome) 128 (.start {} (do
      let started ← serve {
        «callback_mode/0» := some handleEventMode
        «init/1» := some fun _ => pure (ok2 (.atom "s0") (.integer 0))
        «handle_event/4» := some fun type content _ _ =>
          match type, content with
          | .tuple ⟨[.atom "call", from']⟩, .atom "ping" =>
            pure (quad (.atom "next_state") (.atom "s1") (.integer 1)
              (triple (.atom "reply") from' (.atom "pong")))
          | _, _ => pure (.atom "keep_state_and_data")
        histories := true
        invariant := some fun state history =>
          match state, history with
          | .tuple ⟨[.atom "s0", .integer 0]⟩, .nil => pure Term.true
          | .tuple ⟨[.atom "s1", .integer 1]⟩,
              .cons (.tuple ⟨[.atom "reply", _, .atom "pong"]⟩)
                (.cons (.tuple ⟨[.atom "noreply_call", .atom "ping", _]⟩) .nil) => pure Term.true
          | _, _ => pure Term.false
      }
      let _ ← sendTo started (triple (.atom "$gen_call") (pair root (.reference [1])) (.atom "ping"))
      let reply ← receiveAny
      let _ ← shutdown started
      pure reply)) = true := by decide_check

/-- A `{reply, From, Reply}` action returned by `init/1` is flushed into the
server's history before entering the loop, rather than left buffered until a
later event. -/
theorem init_reply_action_flushed_into_history :
    Concurrent.check (only (.ok (pair (.reference [1]) (.atom "init_pong"))) ·.outcome) 128 (.start {} (do
      let started ← serve {
        «callback_mode/0» := some handleEventMode
        «init/1» := some fun _ =>
          pure (ok3 (.atom "s0") (.integer 0)
            (triple (.atom "reply") (pair root (.reference [1])) (.atom "init_pong")))
        «handle_event/4» := some fun _ _ _ _ =>
          pure (triple (.atom "next_state") (.atom "s1") (.integer 1))
        histories := true
        invariant := some fun state history =>
          match state, history with
          | .tuple ⟨[.atom "s0", .integer 0]⟩, .nil => pure Term.true
          | .tuple ⟨[.atom "s0", .integer 0]⟩,
              .cons (.tuple ⟨[.atom "reply", _, .atom "init_pong"]⟩) .nil => pure Term.true
          | .tuple ⟨[.atom "s1", .integer 1]⟩,
              .cons (.tuple ⟨[.atom "info", .atom "ping", _]⟩)
                (.cons (.tuple ⟨[.atom "reply", _, .atom "init_pong"]⟩) .nil) => pure Term.true
          | _, _ => pure Term.false
      }
      let reply ← receiveAny
      let _ ← sendTo started (.atom "ping")
      let _ ← shutdown started
      pure reply)) = true := by decide_check

/-- A `gen_statem` trapping exits ends with its parent's reason, calling
`terminate/3`, once its parent's `EXIT` message arrives. -/
private def parentTable : Term.FunTable := [
  { module := "test", name := "parent", arity := 0, entry := .effectful fun _ _ _ => do
      let _ ← GenStatem.start deep module {
        «callback_mode/0» := some handleEventMode
        «init/1» := some fun _ => do
          let _ ← «process_flag/2» deep (.atom "trap_exit") (.atom "true")
          pure (ok2 (.atom "s0") (.integer 3))
        «terminate/3» := some reportTerminate
      } .nil
      .error (.exit (.atom "bye")) }
]

theorem parent_exit_terminates :
    Concurrent.check (only (.ok (quad (.atom "terminate") (.atom "bye") (.atom "s0") (.integer 3))) ·.outcome) 128
      (.start {} (do
        let _ ← trap
        let _ ← «spawn/1» (Dispatcher.ofTable parentTable 1) (.function false "test" "parent" 0 #[])
        receiveAny)) = true := by decide_check

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Servers.GenStatem
  LynxTest.ProofAudit.checkModule `LynxTest.GenStatem

end LynxTest.GenStatem
