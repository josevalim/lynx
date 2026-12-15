module

import Lynx.Modules.Erlang.erlang
import Lynx.Modules.Erlang.gen_server
import Lynx.Modules.Elixir.GenServer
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

/-! Starting generic servers, as `GenServer.start_link/2` does in OTP 30. Each
`init/1` outcome is checked over every run, with and without the starter
trapping exits. -/

namespace LynxTest.GenServer
open Lynx Lynx.Servers Erlang.erlang

private def dispatcher : Dispatcher := Dispatcher.ofTable [] 1

private def module : Term := .atom "server"

/-- Start a server whose `init/1` is `init`. -/
private def launch (init : Term → Result) : Result :=
  GenServer.start dispatcher module { «init/1» := some init } .nil

private def trap : Result := «process_flag/2» dispatcher (.atom "trap_exit") (.atom "true")

/-- Receive a queued message, or `timeout` when there is none. -/
private def poll : Result :=
  .receive .immediate (fun _ _ message => some message) fun
    | some message => .ok message
    | none => .ok (.atom "timeout")

private def receiveAny : Result :=
  .receive .infinity (fun _ _ message => some message) fun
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
    Concurrent.Kernel.check (only (.ok (pair (ok (.pid [1])) (.atom "timeout"))) ·.outcome) 64 (.start {} (do
      let started ← launch fun _ => pure (ok .nil)
      let left ← poll
      let _ ← shutdown started
      pure (pair started left))) = true := by decide_check

theorem ok_keeps_running :
    Concurrent.Kernel.check (only .deadlock ·.outcome) 64 (.start {} (do
      launch fun _ => pure (ok .nil))) = true := by decide_check

/-- A valid action starts the server, too. -/
theorem ok_hibernate_starts :
    Concurrent.Kernel.check (only (.ok (ok (.pid [1]))) ·.outcome) 64 (.start {} (do
      let started ← launch fun _ => pure (.tuple #[.atom "ok", .nil, .atom "hibernate"])
      let _ ← shutdown started
      pure started)) = true := by
  decide_check

/-- Timeout actions with options start the server unless they start a timer,
and invalid times or options end it with `bad_return_value`. -/
theorem timeout_options_start :
    Concurrent.Kernel.check (only (.ok (pair (ok (.pid [1])) (ok (.pid [2])))) ·.outcome) 64 (.start {} (do
      let first ← launch fun _ =>
        pure (.tuple #[.atom "ok", .nil, .tuple #[.atom "timeout", .atom "infinity", .nil, .nil]])
      let _ ← shutdown first
      let second ← launch fun _ =>
        pure (.tuple #[.atom "ok", .nil, .tuple #[.atom "hibernate", .atom "infinity", .nil,
          .tuple #[.atom "abs", .atom "true"]]])
      let _ ← shutdown second
      pure (pair first second))) = true := by decide_check

theorem timeout_options_trapping_are_checked :
    Concurrent.Kernel.check (only (.ok (pair
        (error (pair (.atom "bad_return_value")
          (.tuple #[.atom "ok", .nil, .tuple #[.atom "timeout", .atom "bad", .nil, .nil]])))
        (error (pair (.atom "bad_return_value")
          (.tuple #[.atom "ok", .nil, .tuple #[.atom "timeout", .integer 10, .nil,
            .cons (.atom "bad") .nil]]))))) ·.outcome) 64
      (.start {} (do
        let _ ← trap
        let first ← launch fun _ =>
          pure (.tuple #[.atom "ok", .nil, .tuple #[.atom "timeout", .atom "bad", .nil, .nil]])
        let second ← launch fun _ =>
          pure (.tuple #[.atom "ok", .nil, .tuple #[.atom "timeout", .integer 10, .nil,
            .cons (.atom "bad") .nil]])
        pure (pair first second))) = true := by decide_check

/-- A throw from `init/1` is its return value. -/
theorem throw_is_returned :
    Concurrent.Kernel.check (only (.ok (ok (.pid [1]))) ·.outcome) 64 (.start {} (do
      let started ← launch fun _ => .error (.throw (ok .nil))
      let _ ← shutdown started
      pure started)) = true := by decide_check

/-- `ignore` and `{error, Reason}` end the server normally, so the link
spares the starter, and leave no `EXIT` or `DOWN` message, even when the
starter traps exits. -/
theorem ignore_is_returned :
    Concurrent.Kernel.check (only (.ok (pair (.atom "ignore") (.atom "timeout"))) ·.outcome) 64 (.start {} (do
      let started ← launch fun _ => pure (.atom "ignore")
      let left ← poll
      pure (pair started left))) = true := by decide_check

theorem ignore_trapping_leaves_no_message :
    Concurrent.Kernel.check (only (.ok (pair (.atom "ignore") (.atom "timeout"))) ·.outcome) 64 (.start {} (do
      let _ ← trap
      let started ← launch fun _ => pure (.atom "ignore")
      let left ← poll
      pure (pair started left))) = true := by decide_check

theorem error_trapping_is_returned :
    Concurrent.Kernel.check (only (.ok (pair (error (.atom "no")) (.atom "timeout"))) ·.outcome) 64 (.start {} (do
      let _ ← trap
      let started ← launch fun _ => pure (error (.atom "no"))
      let left ← poll
      pure (pair started left))) = true := by decide_check

/-- `{stop, Reason}` ends the server with that reason, and the link takes the
starter down with it. -/
theorem stop_kills_starter :
    Concurrent.Kernel.check (only (.error (.exit (.atom "no"))) ·.outcome) 64 (.start {} (do
      launch fun _ => pure (.tuple #[.atom "stop", .atom "no"]))) = true := by decide_check

/-- A starter trapping exits gets `{error, Reason}`, and its `EXIT` and `DOWN`
messages are consumed. -/
theorem stop_trapping_is_returned :
    Concurrent.Kernel.check (only (.ok (pair (error (.atom "no")) (.atom "timeout"))) ·.outcome) 64 (.start {} (do
      let _ ← trap
      let started ← launch fun _ => pure (.tuple #[.atom "stop", .atom "no"])
      let left ← poll
      pure (pair started left))) = true := by decide_check

/-- An error raised by `init/1` ends the server as an uncaught one would. -/
theorem raise_trapping_is_returned :
    Concurrent.Kernel.check (only (.ok (pair (error (pair (.atom "boom") .nil)) (.atom "timeout"))) ·.outcome) 64
      (.start {} (do
        let _ ← trap
        let started ← launch fun _ => .error (.error (.atom "boom"))
        let left ← poll
        pure (pair started left))) = true := by decide_check

/-- A module without `init/1` fails to start with `undef`. -/
theorem undefined_init_trapping_is_returned :
    Concurrent.Kernel.check (only (.ok (pair (error (pair (.atom "undef") .nil)) (.atom "timeout"))) ·.outcome) 64
      (.start {} (do
        let _ ← trap
        let started ← GenServer.start dispatcher module {} .nil
        let left ← poll
        pure (pair started left))) = true := by decide_check

/-- Other returns end the server with `bad_return_value`, as do invalid
actions. -/
theorem bad_return_trapping_is_returned :
    Concurrent.Kernel.check (only (.ok (error (pair (.atom "bad_return_value") (.atom "nope")))) ·.outcome) 64
      (.start {} (do
        let _ ← trap
        launch fun _ => pure (.atom "nope"))) = true := by decide_check

theorem bad_action_trapping_is_returned :
    Concurrent.Kernel.check (only (.ok (error (pair (.atom "bad_return_value")
        (.tuple #[.atom "ok", .nil, .integer (-1)])))) ·.outcome) 64
      (.start {} (do
        let _ ← trap
        launch fun _ => pure (.tuple #[.atom "ok", .nil, .integer (-1)]))) = true := by
  decide_check

/-- `init/1` runs with its initial call and the starter as its only ancestor
in its process dictionary. -/
theorem init_sees_process_dictionary :
    Concurrent.Kernel.check (only (.ok (.cons (pair (.atom "$initial_call")
        (.tuple #[module, .atom "init", .integer 1])) (.cons (pair (.atom "$ancestors")
        (.cons (.pid []) .nil)) .nil))) ·.outcome)
      64 (.start {} (do
        let _ ← launch fun _ => do
          let dictionary ← «get/0» dispatcher
          let _ ← «send/2» dispatcher (.pid []) dictionary
          pure (ok .nil)
        let started ← receiveAny
        let _ ← shutdown (pair .nil (.pid [1]))
        pure started)) = true := by decide_check

/-! Handling messages with `handle_info/2`, and ending with `terminate/2`. -/

/-- A dispatcher deep enough for a server to handle a few messages, one level
each, and wait for the next one. -/
private def deep : Dispatcher := Dispatcher.ofTable [] 4

/-- Start a server with the given callbacks. -/
private def serve (callbacks : GenServer.Callbacks) (argument : Term := .nil) : Result :=
  GenServer.start deep module callbacks argument

private def root : Term := .pid []

/-- Send the root a message, then return `value`. -/
private def tell (message value : Term) : Result := do
  let _ ← «send/2» deep root message
  pure value

/-- `init/1` keeps its argument as the state. -/
private def keep (argument : Term) : Result := pure (ok argument)

/-- `handle_info/2` reports each message and its state to the root, then
returns what `returned` makes of the message and state. -/
private def report (returned : Term → Term → Term) (message state : Term) : Result :=
  tell (pair message state) (returned message state)

private def noreply (state : Term) : Term := .tuple #[.atom "noreply", state]
private def stop (reason state : Term) : Term := .tuple #[.atom "stop", reason, state]

/-- `terminate/2` reports its reason and state to the root. -/
private def reportTerminate (reason state : Term) : Result :=
  tell (.tuple #[.atom "terminate", reason, state]) (.atom "ok")

private def sendTo (started message : Term) : Result :=
  match started with
  | .tuple ⟨[_, server]⟩ => «send/2» deep server message
  | _ => pure .nil

/-- Each message reaches `handle_info/2` with the state the previous one left. -/
theorem info_updates_state :
    Concurrent.Kernel.check (only (.ok (pair (pair (.atom "first") (.integer 0))
        (pair (.atom "second") (.atom "first")))) ·.outcome) 64 (.start {} (do
      let started ← serve
        { «init/1» := some keep
          «handle_info/2» := some (report fun message _ => noreply message) }
        (.integer 0)
      let _ ← sendTo started (.atom "first")
      let _ ← sendTo started (.atom "second")
      let first ← receiveAny
      let second ← receiveAny
      let _ ← shutdown started
      pure (pair first second))) = true := by decide_check

/-- A server that does not define `handle_info/2` keeps its state, and keeps
running. -/
theorem info_undefined_keeps_running :
    Concurrent.Kernel.check (only .deadlock ·.outcome) 64 (.start {} (do
      let started ← serve { «init/1» := some keep }
      sendTo started (.atom "hello"))) = true := by decide_check

/-- A throw from `handle_info/2` is its return value. -/
theorem info_throw_is_returned :
    Concurrent.Kernel.check (only (.ok (pair (.atom "second") (.atom "first"))) ·.outcome) 64 (.start {} (do
      let started ← serve
        { «init/1» := some keep
          «handle_info/2» := some fun message state => do
              let _ ← tell (pair message state) .nil
              .error (.throw (noreply message)) }
      let _ ← sendTo started (.atom "first")
      let _ ← sendTo started (.atom "second")
      let _ ← receiveAny
      let second ← receiveAny
      let _ ← shutdown started
      pure second)) = true := by decide_check

/-- `{stop, Reason, State}` calls `terminate/2` with the new state, then ends
the server with the reason, which the link spares when it is `normal`. -/
theorem info_stop_terminates :
    Concurrent.Kernel.check (only (.ok (pair (pair (.atom "bye") .nil)
        (.tuple #[.atom "terminate", .atom "normal", .atom "done"]))) ·.outcome) 64 (.start {} (do
      let started ← serve
        { «init/1» := some keep
          «handle_info/2» := some (report fun _ _ => stop (.atom "normal") (.atom "done"))
          «terminate/2» := some reportTerminate }
      let _ ← sendTo started (.atom "bye")
      let handled ← receiveAny
      let terminated ← receiveAny
      pure (pair handled terminated))) = true := by decide_check

/-- Other reasons take a starter trapping exits a message, after
`terminate/2` ran. -/
theorem info_stop_exits_linked :
    Concurrent.Kernel.check (only (.ok (pair (.tuple #[.atom "terminate", .atom "boom", .nil])
        (.tuple #[.atom "EXIT", .pid [1], .atom "boom"]))) ·.outcome) 64 (.start {} (do
      let _ ← trap
      let started ← serve
        { «init/1» := some keep
          «handle_info/2» := some (fun _ state => pure (stop (.atom "boom") state))
          «terminate/2» := some reportTerminate }
      let _ ← sendTo started (.atom "bye")
      let terminated ← receiveAny
      let exited ← receiveAny
      pure (pair terminated exited))) = true := by decide_check

/-- An error from `handle_info/2` reaches `terminate/2` with an empty stack
trace, and ends the server as an uncaught error would. -/
theorem info_raise_terminates :
    Concurrent.Kernel.check (only (.ok (pair (.tuple #[.atom "terminate", pair (.atom "boom") .nil, .nil])
        (.tuple #[.atom "EXIT", .pid [1], pair (.atom "boom") .nil]))) ·.outcome) 64 (.start {} (do
      let _ ← trap
      let started ← serve
        { «init/1» := some keep
          «handle_info/2» := some (fun _ _ => .error (.error (.atom "boom")))
          «terminate/2» := some reportTerminate }
      let _ ← sendTo started (.atom "bye")
      let terminated ← receiveAny
      let exited ← receiveAny
      pure (pair terminated exited))) = true := by decide_check

/-- Other returns, and invalid actions, end the server with `bad_return_value`
and the state before the message. -/
theorem info_bad_return_terminates :
    Concurrent.Kernel.check (only (.ok (pair (.tuple #[.atom "terminate",
          pair (.atom "bad_return_value") (.atom "nope"), .atom "kept"])
        (.tuple #[.atom "EXIT", .pid [1], pair (.atom "bad_return_value") (.atom "nope")]))) ·.outcome) 64
      (.start {} (do
        let _ ← trap
        let started ← serve
          { «init/1» := some keep
            «handle_info/2» := some (fun _ _ => pure (.atom "nope"))
            «terminate/2» := some reportTerminate } (.atom "kept")
        let _ ← sendTo started (.atom "bye")
        let terminated ← receiveAny
        let exited ← receiveAny
        pure (pair terminated exited))) = true := by decide_check

/-- What `terminate/2` raises replaces the reason, and a throw from it is
ignored. -/
theorem terminate_raise_replaces_reason :
    Concurrent.Kernel.check (only (.ok (.tuple #[.atom "EXIT", .pid [1], .atom "other"])) ·.outcome) 64
      (.start {} (do
        let _ ← trap
        let started ← serve
          { «init/1» := some keep
            «handle_info/2» := some (fun _ state => pure (stop (.atom "boom") state))
            «terminate/2» := some (fun _ _ => .error (.exit (.atom "other"))) }
        let _ ← sendTo started (.atom "bye")
        receiveAny)) = true := by decide_check

theorem terminate_throw_is_ignored :
    Concurrent.Kernel.check (only (.ok (.tuple #[.atom "EXIT", .pid [1], .atom "boom"])) ·.outcome) 64
      (.start {} (do
        let _ ← trap
        let started ← serve
          { «init/1» := some keep
            «handle_info/2» := some (fun _ state => pure (stop (.atom "boom") state))
            «terminate/2» := some (fun _ _ => .error (.throw (.atom "other"))) }
        let _ ← sendTo started (.atom "bye")
        receiveAny)) = true := by decide_check

/-- A timeout of `0` handles `timeout` at once when no message is queued, and
`{timeout, 0, Message}` handles the message. -/
theorem init_timeout_zero_handles_timeout :
    Concurrent.Kernel.check (only (.ok (pair (.atom "timeout") .nil)) ·.outcome) 64 (.start {} (do
      let started ← serve
        { «init/1» := some (fun state => pure (.tuple #[.atom "ok", state, .integer 0]))
          «handle_info/2» := some (report fun _ state => noreply state) }
      let handled ← receiveAny
      let _ ← shutdown started
      pure handled)) = true := by decide_check

theorem init_timeout_message_is_handled :
    Concurrent.Kernel.check (only (.ok (pair (.atom "ping") .nil)) ·.outcome) 64 (.start {} (do
      let started ← serve
        { «init/1» := some (fun state =>
              pure (.tuple #[.atom "ok", state, .tuple #[.atom "timeout", .integer 0, .atom "ping"]]))
          «handle_info/2» := some (report fun _ state => noreply state) }
      let handled ← receiveAny
      let _ ← shutdown started
      pure handled)) = true := by decide_check

/-- A server trapping exits ends with its parent's reason, calling
`terminate/2`, once its parent's `EXIT` message arrives. The root traps exits
and starts a parent, which starts the server and exits with `bye`. -/
private def parentOf : Term.FunTable := [
  { module := "test", name := "parent", arity := 0, entry := .effectful fun _ _ _ => do
      let _ ← GenServer.start deep module {
        «init/1» := some fun state => do
          let _ ← «process_flag/2» deep (.atom "trap_exit") (.atom "true")
          pure (ok state),
        «terminate/2» := some reportTerminate } .nil
      .error (.exit (.atom "bye")) }]

theorem parent_exit_terminates :
    Concurrent.Kernel.check (only (.ok (.tuple #[.atom "terminate", .atom "bye", .nil])) ·.outcome) 64
      (.start {} (do
        let _ ← trap
        let _ ← «spawn/1» (Dispatcher.ofTable parentOf 1) (.function false "test" "parent" 0 #[])
        receiveAny)) = true := by decide_check

/-! Calls with `handle_call/3`, and casts with `handle_cast/2`. -/

/-- A server whose calls `stop` after replying, or never reply with
`noreply`, while `handle_info/2` replies to the caller kept as the state, and other requests get
`{got, Request}`. Casts are reported to
the root. -/
private def answering : GenServer.Callbacks :=
  { «init/1» := some keep
    «handle_call/3» := some fun request _ state => pure (match request with
      | .atom "stop" => .tuple #[.atom "stop", .atom "bye", .atom "reply", state]
      | .atom "noreply" => noreply state
      | request => .tuple #[.atom "reply", pair (.atom "got") request, state])
    «handle_cast/2» := some fun request state => tell (pair (.atom "cast") request) (noreply state)
    «handle_info/2» := some fun message state => do
      let _ ← GenServer.respond deep state (.atom "late")
      pure (noreply message)
    «terminate/2» := some reportTerminate }

/-- Call a started server as `gen:call/4` does, returning `{ok, Reply}`. -/
private def call (started request timeout : Term) : Result :=
  match started with
  | .tuple ⟨[_, server]⟩ => GenServer.genCall deep server (.atom "$gen_call") request timeout
  | _ => pure .nil

private def callExit (reason : Term) : Outcome Term := .error (.exit reason)

/-- A call gets the reply of `handle_call/3`, with or without a timeout. -/
theorem call_replies :
    Concurrent.Kernel.check (only (.ok (ok (pair (.atom "got") (.atom "hi")))) ·.outcome) 64 (.start {} (do
      let started ← serve answering
      let reply ← call started (.atom "hi") (.atom "infinity")
      let _ ← shutdown started
      pure reply)) = true := by decide_check

theorem call_with_timeout_replies_or_times_out :
    Concurrent.Kernel.check ((fun outcome =>
      only (.ok (pair (ok (pair (.atom "got") (.atom "hi"))) (.atom "timeout"))) outcome ||
      only (callExit (.atom "timeout")) outcome) ·.outcome) 64
      (.start {} (do
        let started ← serve answering
        let reply ← call started (.atom "hi") (.integer 100)
        -- A reply after the timeout is dropped, as it goes to the alias.
        let left ← poll
        let _ ← shutdown started
        pure (pair reply left))) = true := by decide_check

/-- A reply can come later, from another callback. -/
theorem call_replies_later :
    Concurrent.Kernel.check (only (.ok (ok (.atom "late"))) ·.outcome) 64 (.start {} (do
      let started ← serve { answering with
        «handle_call/3» := some fun _ caller _ => do
          let _ ← «send/2» deep (.pid [1]) (.atom "reply")
          pure (noreply caller) }
      let reply ← call started (.atom "later") (.atom "infinity")
      let _ ← shutdown started
      pure reply)) = true := by decide_check

/-- `GenServer.reply/2` and `gen_server:reply/2` reply later through the
call's alias. -/
theorem reply_replies_later :
    [Elixir.GenServer.«reply/2», Erlang.gen_server.«reply/2»].all (fun reply =>
      Concurrent.Kernel.check (only (.ok (ok (.atom "late"))) ·.outcome) 64 (.start {} (do
        let started ← serve { answering with
          «handle_call/3» := some fun _ caller _ => do
            let _ ← «send/2» deep (.pid [1]) (.atom "reply")
            pure (noreply caller)
          «handle_info/2» := some fun _ caller => do
            let _ ← reply deep caller (.atom "late")
            pure (noreply caller) }
        let reply ← call started (.atom "later") (.atom "infinity")
        let _ ← shutdown started
        pure reply))) = true := by decide_check

/-- Replying to a caller that is not `{To, Tag}` raises `function_clause`,
and errors sending to `To` are ignored, as `gen:reply/2` does. -/
theorem reply_checks_callers :
    Concurrent.Kernel.check (only (.ok (GenServer.list [.atom "function_clause", .atom "ok",
        pair (.atom "tag") (.atom "hi")])) ·.outcome) 64 (.start {} (do
      let attempt (caller : Term) : Result :=
        Result.tryWith (Erlang.gen_server.«reply/2» deep caller (.atom "hi")) pure
          fun exception => pure exception.reason
      let bad ← attempt (.atom "nobody")
      let ignored ← attempt (pair (.integer 1) (.atom "tag"))
      let _ ← attempt (pair (.pid []) (.atom "tag"))
      let received ← receiveAny
      pure (GenServer.list [bad, ignored, received]))) = true := by decide_check

/-- `{stop, Reason, Reply, State}` replies after `terminate/2` ran. -/
theorem call_stop_replies_after_terminate :
    Concurrent.Kernel.check (only (.ok (pair (ok (.atom "reply"))
        (.tuple #[.atom "terminate", .atom "bye", .nil]))) ·.outcome) 64 (.start {} (do
      let _ ← trap
      let started ← serve answering
      let reply ← call started (.atom "stop") (.atom "infinity")
      let terminated ← receiveAny
      let _ ← receiveAny
      pure (pair reply terminated))) = true := by decide_check

/-- Calling a server that ended exits with `noproc`, and calling oneself with
`calling_self`. -/
theorem call_dead_is_noproc :
    Concurrent.Kernel.check (only (callExit (.atom "noproc")) ·.outcome) 64
      (.start {} (do
        let started ← serve answering
        let _ ← shutdown started
        call started (.atom "x") (.atom "infinity"))) = true := by decide_check

theorem call_self_is_calling_self :
    Concurrent.Kernel.check (only (callExit (.atom "calling_self")) ·.outcome) 64
      (.start {} (GenServer.genCall deep (.pid []) (.atom "$gen_call") (.atom "x") (.integer 10))) =
      true := by decide_check

/-- Calls to names exhaust, while `{Pid, node()}` names `Pid`. -/
private def exhausts (server : Term) : Bool :=
  Concurrent.Kernel.check (only (.error .exhausted) ·.outcome) 64
    (.start {} (GenServer.genCall deep server (.atom "$gen_call") (.atom "x") (.integer 10)))

theorem call_names_are_exhausted :
    [.atom "nobody", .tuple #[.atom "global", .atom "nobody"],
      .tuple #[.atom "via", .atom "registry", .atom "nobody"],
      .tuple #[.atom "nobody", .atom "nonode@nohost"],
      .tuple #[.atom "nobody", .atom "other@host"]].all exhausts = true := by decide_check

theorem call_pid_on_this_node :
    Concurrent.Kernel.check (only (callExit (.atom "calling_self")) ·.outcome) 64
      (.start {} (GenServer.genCall deep (.tuple #[.pid [], .atom "nonode@nohost"])
        (.atom "$gen_call") (.atom "x") (.integer 10))) = true := by decide_check

/-- Invalid timeouts raise `function_clause` before the process is looked up,
and so do servers that are not processes or names. Timeouts past 2^32 - 1
pass the guard, and raise `timeout_value` once the request was sent. -/
theorem call_invalid_arguments :
    Concurrent.Kernel.check (only (.ok (GenServer.list [.atom "function_clause", .atom "function_clause",
        .atom "timeout_value"])) ·.outcome) 64 (.start {} (do
      let first ← Result.tryWith
        (GenServer.genCall deep (.atom "nobody") (.atom "$gen_call") (.atom "x") (.integer (-1)))
        pure fun exception => pure exception.reason
      let second ← Result.tryWith
        (GenServer.genCall deep (.tuple #[.atom "x", .integer 1]) (.atom "$gen_call") (.atom "x")
          (.integer 10))
        pure fun exception => pure exception.reason
      let started ← serve answering
      let third ← Result.tryWith (call started (.atom "hi") (.integer 4294967296))
        pure fun exception => pure exception.reason
      let _ ← shutdown started
      pure (GenServer.list [first, second, third]))) = true := by decide_check

/-- `GenServer.call/3` returns the reply, and wraps how the call exited with
`{GenServer, call, [Server, Request, Timeout]}`. Invalid timeouts raise
`function_clause`, and names do not return. -/
theorem elixir_call_wraps_exits :
    let wrapped (server timeout reason : Term) : Term :=
      pair reason (.tuple #[.atom "Elixir.GenServer", .atom "call",
        GenServer.list [server, .atom "hi", timeout]])
    Concurrent.Kernel.check (only (.ok (GenServer.list [pair (.atom "got") (.atom "hi"),
        wrapped (.pid []) (.integer 10) (.atom "calling_self"),
        .atom "function_clause",
        wrapped (.pid [1]) (.atom "infinity") (.atom "noproc")])) ·.outcome) 64 (.start {} (do
      let attempt (server timeout : Term) : Result :=
        Result.tryWith (Elixir.GenServer.«call/3» deep server (.atom "hi") timeout) pure
          fun exception => pure exception.reason
      let started ← serve answering
      let server := match started with
        | .tuple ⟨[_, server]⟩ => server
        | _ => .nil
      let replied ← attempt server (.atom "infinity")
      let itself ← attempt (.pid []) (.integer 10)
      let invalid ← attempt server (.atom "never")
      let _ ← shutdown started
      let dead ← attempt server (.atom "infinity")
      pure (GenServer.list [replied, itself, invalid, dead]))) = true := by decide_check

theorem elixir_call_names_are_exhausted :
    [.atom "nobody", .tuple #[.atom "global", .atom "nobody"],
        .tuple #[.atom "nobody", .atom "other@host"]].all (fun server =>
      Concurrent.Kernel.check (only (.error .exhausted) ·.outcome) 64
        (.start {} (Elixir.GenServer.«call/2» deep server (.atom "x")))) = true := by decide_check

/-- Casts to names do not return. -/
theorem cast_names_are_exhausted :
    [.atom "nobody", .tuple #[.atom "global", .atom "nobody"],
        .tuple #[.atom "nobody", .atom "other@host"]].all (fun server =>
      Concurrent.Kernel.check (only (.error .exhausted) ·.outcome) 64
        (.start {} (Erlang.gen_server.«cast/2» deep server (.atom "x")))) = true := by decide_check

/-- A cast reaches `handle_cast/2`. -/
theorem cast_is_handled :
    Concurrent.Kernel.check (only (.ok (pair (.atom "ok") (pair (.atom "cast") (.atom "c")))) ·.outcome) 64
      (.start {} (do
        let started ← serve answering
        let sent ← match started with
          | .tuple ⟨[_, server]⟩ => Erlang.gen_server.«cast/2» deep server (.atom "c")
          | _ => pure .nil
        let cast ← receiveAny
        let _ ← shutdown started
        pure (pair sent cast))) = true := by decide_check

/-- A server without `handle_call/3` or `handle_cast/2` ends with `undef` when
one arrives. -/
theorem call_undefined_is_undef :
    Concurrent.Kernel.check (only (.ok (pair (.atom "EXIT") (pair (.atom "undef") .nil))) ·.outcome) 64
      (.start {} (do
        let _ ← trap
        let started ← serve { «init/1» := some keep }
        let _ ← Result.tryWith (call started (.atom "x") (.atom "infinity")) pure fun _ => pure .nil
        let exited ← receiveAny
        match exited with
        | .tuple ⟨[tag, _, reason]⟩ => pure (pair tag reason)
        | other => pure other)) = true := by decide_check

theorem cast_undefined_is_undef :
    Concurrent.Kernel.check (only (.ok (.tuple #[.atom "EXIT", .pid [1], pair (.atom "undef") .nil])) ·.outcome) 64
      (.start {} (do
        let _ ← trap
        let started ← serve { «init/1» := some keep }
        let _ ← match started with
          | .tuple ⟨[_, server]⟩ => Erlang.gen_server.«cast/2» deep server (.atom "c")
          | _ => pure .nil
        receiveAny)) = true := by decide_check

/-- A call whose caller is not `{To, Tag}` ends the server with
`function_clause`, without calling `terminate/2`. -/
theorem call_bad_caller_is_function_clause :
    Concurrent.Kernel.check (only (.ok (.tuple #[.atom "EXIT", .pid [1], pair (.atom "function_clause") .nil])) ·.outcome)
      64 (.start {} (do
        let _ ← trap
        let started ← serve answering
        let _ ← sendTo started (.tuple #[.atom "$gen_call", .atom "bad", .atom "hi"])
        receiveAny)) = true := by decide_check

/-! Continues with `handle_continue/2`. -/

private def continueWith (continuation state : Term) : Term :=
  .tuple #[.atom "noreply", state, .tuple #[.atom "continue", continuation]]

/-- A continue from `init/1` runs `handle_continue/2` once the server started,
before any message. -/
theorem init_continue_runs :
    Concurrent.Kernel.check (only (.ok (pair (pair (.atom "go") .nil) (pair (.atom "hello") .nil))) ·.outcome) 64
      (.start {} (do
        let started ← serve
          { «init/1» := some fun state =>
              pure (.tuple #[.atom "ok", state, .tuple #[.atom "continue", .atom "go"]])
            «handle_continue/2» := some (report fun _ state => noreply state)
            «handle_info/2» := some (report fun _ state => noreply state) }
        let _ ← sendTo started (.atom "hello")
        let first ← receiveAny
        let second ← receiveAny
        let _ ← shutdown started
        pure (pair first second))) = true := by decide_check

/-- A continue from `handle_info/2` runs before the next message, with the
state it returned. -/
theorem info_continue_runs_before_next_message :
    Concurrent.Kernel.check (only (.ok (.cons (pair (.atom "first") .nil)
        (.cons (pair (.atom "again") (.atom "first")) (.cons (pair (.atom "second") (.atom "again"))
        .nil)))) ·.outcome) 64
      (.start {} (do
        let started ← serve
          { «init/1» := some keep
            «handle_info/2» := some (report fun message _ => match message with
              | .atom "first" => continueWith (.atom "again") message
              | _ => noreply message)
            «handle_continue/2» := some (report fun message _ => noreply message) }
        let _ ← sendTo started (.atom "first")
        let _ ← sendTo started (.atom "second")
        let first ← receiveAny
        let second ← receiveAny
        let third ← receiveAny
        let _ ← shutdown started
        pure (.cons first (.cons second (.cons third .nil))))) = true := by decide_check

/-- A module that does not define `handle_continue/2` ends with `undef` when
it continues, calling `terminate/2`. -/
theorem continue_undefined_is_undef :
    Concurrent.Kernel.check (only (.ok (pair (.tuple #[.atom "terminate", pair (.atom "undef") .nil, .nil])
        (.tuple #[.atom "EXIT", .pid [1], pair (.atom "undef") .nil]))) ·.outcome) 64
      (.start {} (do
        let _ ← trap
        let _ ← serve
          { «init/1» := some fun state =>
              pure (.tuple #[.atom "ok", state, .tuple #[.atom "continue", .atom "go"]])
            «terminate/2» := some reportTerminate }
        let terminated ← receiveAny
        let exited ← receiveAny
        pure (pair terminated exited))) = true := by decide_check

/-- `handle_continue/2` may stop the server. -/
theorem continue_stop_terminates :
    Concurrent.Kernel.check (only (.ok (pair (.tuple #[.atom "terminate", .atom "done", .atom "go"])
        (.tuple #[.atom "EXIT", .pid [1], .atom "done"]))) ·.outcome) 64
      (.start {} (do
        let _ ← trap
        let _ ← serve
          { «init/1» := some fun state =>
              pure (.tuple #[.atom "ok", state, .tuple #[.atom "continue", .atom "go"]])
            «handle_continue/2» := some fun continuation _ =>
              pure (stop (.atom "done") continuation)
            «terminate/2» := some reportTerminate }
        let terminated ← receiveAny
        let exited ← receiveAny
        pure (pair terminated exited))) = true := by decide_check

/-- A call that continues gets its reply before `handle_continue/2` runs,
even when the continue stops the server. -/
theorem call_continue_replies_first :
    Concurrent.Kernel.check (only (.ok (pair (ok (.atom "done"))
        (.tuple #[.atom "terminate", .atom "bye", .atom "continued"]))) ·.outcome) 64 (.start {} (do
      let started ← serve
        { «init/1» := some keep
          «handle_call/3» := some fun _ _ state =>
            pure (.tuple #[.atom "reply", .atom "done", state, .tuple #[.atom "continue", .atom "go"]])
          «handle_continue/2» := some fun _ _ => pure (stop (.atom "bye") (.atom "continued"))
          «terminate/2» := some reportTerminate }
      match started with
      | .tuple ⟨[_, server]⟩ => do
        let _ ← «unlink/1» deep server
        let reply ← GenServer.genCall deep server (.atom "$gen_call") (.atom "hi") (.atom "infinity")
        let terminated ← receiveAny
        pure (pair reply terminated)
      | _ => pure .nil)) = true := by decide_check

/-- A bad return from `handle_continue/2` ends the server with
`bad_return_value` and the state before the continue. -/
theorem continue_bad_return_terminates :
    Concurrent.Kernel.check (only (.ok (pair (.tuple #[.atom "terminate",
          pair (.atom "bad_return_value") (.atom "nope"), .atom "kept"])
        (.tuple #[.atom "EXIT", .pid [1], pair (.atom "bad_return_value") (.atom "nope")]))) ·.outcome) 64
      (.start {} (do
        let _ ← trap
        let _ ← serve
          { «init/1» := some fun state =>
              pure (.tuple #[.atom "ok", state, .tuple #[.atom "continue", .atom "go"]])
            «handle_continue/2» := some fun _ _ => pure (.atom "nope")
            «terminate/2» := some reportTerminate } (.atom "kept")
        let terminated ← receiveAny
        let exited ← receiveAny
        pure (pair terminated exited))) = true := by decide_check

/-! Stopping servers. -/

private def serverOf (started : Term) : Term :=
  match started with
  | .tuple ⟨[_, server]⟩ => server
  | _ => .nil

private def stopArguments (server reason : Term) : Term :=
  .tuple #[.atom "Elixir.GenServer", .atom "stop", GenServer.list [server, reason, .atom "infinity"]]

/-- Stopping calls `terminate/2` with the reason and returns `ok` once the
server ended, and a `normal` reason leaves the caller and its mailbox alone. -/
theorem stop_terminates :
    Concurrent.Kernel.check (only (.ok (.tuple #[.atom "ok",
        .tuple #[.atom "terminate", .atom "normal", .atom "kept"], .atom "timeout"])) ·.outcome) 64
      (.start {} (do
        let started ← serve { «init/1» := some keep, «terminate/2» := some reportTerminate }
          (.atom "kept")
        let stopped ← Elixir.GenServer.«stop/1» deep (serverOf started)
        let terminated ← receiveAny
        let left ← poll
        pure (.tuple #[stopped, terminated, left]))) = true := by decide_check

/-- Other reasons reach the caller through the link, as an `EXIT` message
when it traps exits. -/
theorem stop_reason_exits_linked :
    Concurrent.Kernel.check (only (.ok (pair (.atom "ok") (.tuple #[.atom "EXIT", .pid [1], .atom "bye"]))) ·.outcome)
      64 (.start {} (do
        let _ ← trap
        let started ← serve { «init/1» := some keep }
        let stopped ← Elixir.GenServer.«stop/2» deep (serverOf started) (.atom "bye")
        let exited ← receiveAny
        pure (pair stopped exited))) = true := by decide_check

theorem stop_reason_kills_linked :
    Concurrent.Kernel.check (only (.error (.exit (.atom "bye"))) ·.outcome) 64 (.start {} (do
      let started ← serve { «init/1» := some keep }
      Elixir.GenServer.«stop/2» deep (serverOf started) (.atom "bye"))) = true := by
  decide_check

/-- A server that ends with another reason, here from `terminate/2`, makes
the stop exit with it. -/
theorem stop_other_reason_exits :
    Concurrent.Kernel.check (only (.error (.exit (pair (.atom "other") (stopArguments (.pid [1])
        (.atom "normal"))))) ·.outcome) 64
      (.start {} (do
        let _ ← trap
        let started ← serve
          { «init/1» := some keep, «terminate/2» := some fun _ _ => .error (.exit (.atom "other")) }
        Elixir.GenServer.«stop/1» deep (serverOf started))) = true := by decide_check

/-- Stopping a server that ended raises `noproc`, which Elixir wraps, and
stopping oneself raises `calling_self`. -/
theorem stop_dead_is_noproc :
    Concurrent.Kernel.check (only (.ok (pair (.tuple #[.atom "EXIT", .atom "noproc"])
        (.tuple #[.atom "EXIT", pair (.atom "noproc") (stopArguments (.pid [1]) (.atom "normal"))]))) ·.outcome)
      64 (.start {} (do
        let _ ← trap
        let started ← serve { «init/1» := some keep }
        let _ ← Elixir.GenServer.«stop/1» deep (serverOf started)
        let _ ← receiveAny
        let erlang ← Result.tryWith (Erlang.gen_server.«stop/1» deep (serverOf started)) pure
          (fun exception => pure (GenServer.caught exception))
        let elixir ← Result.tryWith (Elixir.GenServer.«stop/1» deep (serverOf started)) pure
          (fun exception => pure (GenServer.caught exception))
        pure (pair erlang elixir))) = true := by decide_check

theorem stop_self_is_calling_self :
    Concurrent.Kernel.check (only (.ok (pair
        (.tuple #[.atom "EXIT", pair (.atom "calling_self") (.tuple #[.atom "sys", .atom "terminate",
          GenServer.list [root, .atom "normal", .atom "infinity"]])])
        (.tuple #[.atom "EXIT", pair (.atom "calling_self") (stopArguments root (.atom "normal"))]))) ·.outcome)
      64 (.start {} (do
        let erlang ← Result.tryWith (Erlang.gen_server.«stop/1» deep root) pure
          (fun exception => pure (GenServer.caught exception))
        let elixir ← Result.tryWith (Elixir.GenServer.«stop/1» deep root) pure
          (fun exception => pure (GenServer.caught exception))
        pure (pair erlang elixir))) = true := by decide_check

/-- A process that answers `sys:terminate/3` with something other than `ok`
makes the stop raise `try_clause`, leaving its monitor, whose `DOWN` arrives
later. -/
private def fakeServer : Term.FunTable := [
  { module := "test", name := "fake", arity := 0, entry := .effectful fun _ _ _ =>
      .receive .infinity (fun _ _ message => match message with
          | .tuple ⟨[.atom "system", .tuple ⟨[caller, tag]⟩, .tuple ⟨[.atom "terminate", reason]⟩]⟩ =>
            some (caller, tag, reason)
          | _ => none) fun
        | some (caller, tag, reason) => do
          let _ ← «send/2» deep caller (pair tag (.atom "notok"))
          .error (.exit reason)
        | none => pure .nil }]

theorem stop_other_reply_is_try_clause :
    Concurrent.Kernel.check (only (.ok (pair
        (.tuple #[.atom "EXIT", pair (pair (.atom "try_clause") (.atom "notok")) .nil])
        (.tuple #[.atom "DOWN", .reference [1], .atom "process", .pid [1], .atom "normal"]))) ·.outcome) 64
      (.start {} (do
        let fake ← «spawn/1» (Dispatcher.ofTable fakeServer 1) (.function false "test" "fake" 0 #[])
        let stopped ← Result.tryWith (Elixir.GenServer.«stop/1» deep fake) pure
          (fun exception => pure (GenServer.caught exception))
        let down ← receiveAny
        pure (pair stopped down))) = true := by decide_check

/-- An invalid timeout raises `function_clause` once `proc_lib:stop/3`
monitored the server. -/
theorem stop_invalid_timeout_is_function_clause :
    Concurrent.Kernel.check (only (.ok (pair
        (.tuple #[.atom "EXIT", pair (.atom "function_clause") .nil])
        (.tuple #[.atom "DOWN", .reference [3], .atom "process", .pid [1], .atom "killed"]))) ·.outcome) 64
      (.start {} (do
        let started ← serve { «init/1» := some keep }
        let stopped ← Result.tryWith
          (Elixir.GenServer.«stop/3» deep (serverOf started) (.atom "normal") (.atom "foo")) pure
          (fun exception => pure (GenServer.caught exception))
        let _ ← shutdown started
        let down ← receiveAny
        pure (pair stopped down))) = true := by decide_check

end LynxTest.GenServer
