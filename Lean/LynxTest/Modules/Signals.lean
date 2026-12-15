module

import Lynx.Modules.Erlang.erlang
import Lynx.Modules.Erlang.lists
meta import LynxTest.ProofAudit
import Lynx
import LynxTest.Decide
import Lynx.Runner.Elab
-- The reaches search runs the runtime in compiled code, which needs its imports compiled.
meta import Lynx.Modules.Erlang.erlang
import all Lynx.Term
import all Lynx.Term.DataTypes
import all Lynx.Term.Compare
import all Lynx.Term.Dispatch
import all Lynx.Term.Runner
import all Std
import all Init.Data.List.Basic
import all Init.Data.List.Control
import all Init.Data.Ord.String

/-! Links, monitors, aliases, and exit signals between local processes. -/

namespace LynxTest.Modules.Signals
open Lynx Erlang.erlang

private def receiveAny : Result :=
  .receive .infinity (fun _ _ message => some message) fun
    | some message => .ok message
    | none => .ok .nil

/-- Receive a queued message, or `timeout` when there is none. -/
private def poll : Result :=
  .receive .immediate (fun _ _ message => some message) fun
    | some message => .ok message
    | none => .ok (.atom "timeout")

/-- Spawned processes: one returns, one raises, and one waits for a message. -/
private def functions : Term.FunTable := [
  { module := "test", name := "raises", arity := 0, entry := .effectful fun _ _ _ =>
      .error (.error (.atom "boom")) },
  { module := "test", name := "returns", arity := 0, entry := .effectful fun _ _ _ => .ok .nil },
  { module := "test", name := "waits", arity := 0, entry := .effectful fun _ _ _ => receiveAny },
  { module := "test", name := "waitsTwice", arity := 0, entry := .effectful fun _ _ _ => do
      let _ ← receiveAny
      receiveAny }]

private def dispatcher : Dispatcher := Dispatcher.ofTable functions 1

/-- A child that sends itself `alma` with `exit/2`, then tells the root it survived. -/
private def suicide : Result := do
  let me ← «self/0» dispatcher
  let _ ← «exit/2» dispatcher me (.atom "alma")
  «send/2» dispatcher (.pid []) (.atom "survived")

private def suicides : Term := .function false "test" "suicides" 0 #[]
private def suicidal : Dispatcher := Dispatcher.ofTable [
  { module := "test", name := "suicides", arity := 0, entry := .effectful fun _ _ _ =>
      suicide }] 1

private def returns : Term := .function false "test" "returns" 0 #[]
private def raises : Term := .function false "test" "raises" 0 #[]
private def waits : Term := .function false "test" "waits" 0 #[]
private def waitsTwice : Term := .function false "test" "waitsTwice" 0 #[]

/-- Accept exactly one outcome, for proofs over every schedule. -/
private def only (expected : Outcome Term) (actual : Outcome Term) : Bool :=
  match expected, actual with
  | .ok expected, .ok actual => Term.equalExact (Term.fuel expected actual) expected actual
  | .error (.exit expected), .error (.exit actual) => Term.equalExact (Term.fuel expected actual) expected actual
  | .error (.error expected), .error (.error actual) => Term.equalExact (Term.fuel expected actual) expected actual
  | .error .exhausted, .error .exhausted => true
  | .deadlock, .deadlock => true
  | _, _ => false

private def down (reference : List Nat) (processId : PID) (reason : Term) : Term :=
  .tuple #[.atom "DOWN", .reference reference, .atom "process", .pid processId, reason]

/-- A monitor reports how the process ended, whatever the schedule. -/
theorem monitor_reports_normal_exit :
    Concurrent.Kernel.check (only (.ok (down [1] [1] (.atom "normal"))) ·.outcome) 32 (.start {} (do
      let _ ← «spawn_monitor/1» dispatcher returns
      receiveAny)) = true := by decide_check

theorem monitor_reports_raised_reason :
    Concurrent.Kernel.check (only (.ok (down [1] [1] (.tuple #[.atom "boom", .nil]))) ·.outcome) 32 (.start {} (do
      let _ ← «spawn_monitor/1» dispatcher raises
      receiveAny)) = true := by decide_check

/-- A monitor set after `spawn/1` reports the child's exit reason, or `noproc`
when the child has already exited. -/
private def exitedWith (reason : Term) (outcome : Outcome Term) : Bool :=
  only (.ok (down [1] [1] reason)) outcome || only (.ok (down [1] [1] (.atom "noproc"))) outcome

/-- `spawn/1` applies any function value to no arguments, so one of another
arity spawns a child that exits with `badarity`, as `erlang:apply/2` does. -/
theorem spawn_other_arity_exits_badarity :
    Concurrent.Kernel.check (fun last => exitedWith (.tuple #[.tuple #[.atom "badarity",
        .tuple #[.function false "test" "takesOne" 1 #[], .nil]], .nil]) last.outcome) 32
      (.start {} (do
        let child ← «spawn/1» dispatcher (.function false "test" "takesOne" 1 #[])
        let _ ← «monitor/2» dispatcher (.atom "process") child
        receiveAny)) = true := by decide_check

/-- A `{Module, Function}` tuple is not a function value, so its child exits
with `badfun`. -/
theorem spawn_tuple_exits_badfun :
    Concurrent.Kernel.check (fun last => exitedWith (.tuple #[.tuple #[.atom "badfun",
        .tuple #[.atom "lists", .atom "reverse"]], .nil]) last.outcome) 32
      (.start {} (do
        let child ← «spawn/1» dispatcher (.tuple #[.atom "lists", .atom "reverse"])
        let _ ← «monitor/2» dispatcher (.atom "process") child
        receiveAny)) = true := by decide_check

/-- Anything else is `badarg` in the caller. -/
theorem spawn_other_terms_badarg :
    Lynx.sequential («spawn/1» dispatcher (.atom "returns")) =
      .error (.error (.atom "badarg")) := by cbv

/-- A child spawned with `spawn_opt/2`, which raises at once, linked and
monitored by a parent trapping exits: the reply holds the monitor's reference,
and the parent gets both an `EXIT` and a `DOWN` message, as the link and the
monitor exist before the child runs. They come in that order, as OTP's
`erts_continue_exit_process` sends link exits before the `DOWN` of the
monitor the spawn created, and signals between two processes keep their
order. -/
private def linkedAndMonitored (options : Term) : Result := do
  let _ ← «process_flag/2» dispatcher (.atom "trap_exit") (.atom "true")
  let reply ← «spawn_opt/2» dispatcher raises options
  let first ← receiveAny
  let second ← receiveAny
  pure (.tuple #[reply, first, second])

private def exitedAndDown (outcome : Outcome Term) : Bool :=
  let reply := Term.tuple #[.pid [1], .reference [1]]
  let exited := Term.tuple #[.atom "EXIT", .pid [1], .tuple #[.atom "boom", .nil]]
  let downed := down [1] [1] (.tuple #[.atom "boom", .nil])
  only (.ok (.tuple #[reply, exited, downed])) outcome

/-- `spawn_opt/2` links and monitors as the options say, in the same step as it
spawns, ignoring the options that change no reply, and replies the PID alone
without `monitor`. A linked child that raises takes a parent that does not
trap exits down with its reason. -/
theorem spawn_opt_links_and_monitors :
    Concurrent.Kernel.check (exitedAndDown ·.outcome) 32
        (.start {} (linkedAndMonitored (Term.list [.atom "link", .atom "monitor"]))) = true ∧
      Concurrent.Kernel.check (exitedAndDown ·.outcome) 32
        (.start {} (linkedAndMonitored (Term.list [.tuple #[.atom "priority", .atom "high"],
          .tuple #[.atom "monitor", .nil], .tuple #[.atom "fullsweep_after", .integer 0],
          .tuple #[.atom "link", .nil], .tuple #[.atom "message_queue_data", .atom "off_heap"]]))) = true ∧
      Concurrent.Kernel.check (only (.ok (.pid [1])) ·.outcome) 32
        (.start {} («spawn_opt/2» dispatcher returns
          (Term.list [.tuple #[.atom "fullsweep_after", .integer (2 ^ 59 - 1)]]))) = true ∧
      Concurrent.Kernel.check (only (.error (.exit (.tuple #[.atom "boom", .nil]))) ·.outcome) 32
        (.start {} (do
          let _ ← «spawn_opt/2» dispatcher raises (Term.list [.atom "link"])
          receiveAny)) = true := by
  decide_check

/-- OTP checks the function before the options. Invalid options raise `badarg`,
even after an option that otherwise exhausts. -/
theorem spawn_opt_rejects :
    Lynx.sequential («spawn_opt/2» dispatcher (.atom "returns") (.atom "invalid")) =
        .error (.error (.atom "badarg")) ∧
      Lynx.sequential («spawn_opt/2» dispatcher returns (.cons (.atom "link") (.atom "tail"))) =
        .error (.error (.atom "badarg")) ∧
      Lynx.sequential («spawn_opt/2» dispatcher returns (Term.list [.atom "linked"])) =
        .error (.error (.atom "badarg")) ∧
      Lynx.sequential («spawn_opt/2» dispatcher returns
        (Term.list [.tuple #[.atom "priority", .atom "urgent"]])) = .error (.error (.atom "badarg")) ∧
      Lynx.sequential («spawn_opt/2» dispatcher returns
        (Term.list [.tuple #[.atom "fullsweep_after", .integer (-1)]])) = .error (.error (.atom "badarg")) ∧
      Lynx.sequential («spawn_opt/2» dispatcher returns
        (Term.list [.tuple #[.atom "fullsweep_after", .integer (2 ^ 59)]])) = .error (.error (.atom "badarg")) ∧
      Lynx.sequential («spawn_opt/2» dispatcher returns
        (Term.list [.tuple #[.atom "reply", .atom "yes"]])) = .error (.error (.atom "badarg")) ∧
      Lynx.sequential («spawn_opt/2» dispatcher returns
        (Term.list [.tuple #[.atom "reply_tag", .atom "tag"]])) = .error (.error (.atom "badarg")) ∧
      Lynx.sequential («spawn_opt/2» dispatcher returns
        (Term.list [.tuple #[.atom "link", .cons (.atom "priority") (.atom "tail")]])) =
        .error (.error (.atom "badarg")) ∧
      Lynx.sequential («spawn_opt/2» dispatcher returns
        (Term.list [.tuple #[.atom "monitor", Term.list [.atom "alias"]]])) = .error (.error (.atom "badarg")) ∧
      Lynx.sequential («spawn_opt/2» dispatcher returns
        (Term.list [.tuple #[.atom "min_heap_size", .integer 1000], .atom "linked"])) =
        .error (.error (.atom "badarg")) ∧
      Lynx.sequential («spawn_opt/2» dispatcher returns
        (Term.list [.tuple #[.atom "min_heap_size", .integer 1000]])) = .error .exhausted ∧
      Lynx.sequential («spawn_opt/2» dispatcher returns
        (Term.list [.tuple #[.atom "min_bin_vheap_size", .integer (2 ^ 52)]])) = .error .exhausted ∧
      Lynx.sequential («spawn_opt/2» dispatcher returns
        (Term.list [.tuple #[.atom "monitor", Term.list [.tuple #[.atom "tag", .atom "tag"]]],
          .atom "monitor"])) = .error .exhausted ∧
      Lynx.sequential («spawn_opt/2» dispatcher returns
        (Term.list [.tuple #[.atom "monitor", Term.list [.tuple #[.atom "alias", .atom "demonitor"]]]])) =
        .error .exhausted := by
  repeat' apply And.intro
  all_goals rfl

/-- Monitoring a process that does not exist reports `noproc`. -/
theorem monitor_missing_process :
    Lynx.sequential (do
      let _ ← «monitor/2» dispatcher (.atom "process") (.pid [99])
      receiveAny) = .ok (down [1] [99] (.atom "noproc")) := by cbv

/-- OTP raises `badarg` for another node, as distribution is disabled, and for
other kinds. -/
theorem monitor_targets_not_modeled :
    Lynx.sequential («monitor/2» dispatcher (.atom "process")
        (.tuple #[.atom "server", .atom "nonode@nohost"])) = .error .exhausted ∧
      Lynx.sequential («monitor/2» dispatcher (.atom "port") (.atom "server")) = .error .exhausted ∧
      Lynx.sequential («monitor/2» dispatcher (.atom "port")
        (.tuple #[.atom "server", .atom "nonode@nohost"])) = .error .exhausted ∧
      Lynx.sequential («monitor/2» dispatcher (.atom "time_offset") (.atom "clock_service")) =
        .error .exhausted ∧
      Lynx.sequential («monitor/3» dispatcher (.atom "port") (.atom "server") .nil) = .error .exhausted ∧
      Lynx.sequential («monitor/2» dispatcher (.atom "process")
        (.tuple #[.atom "server", .atom "other@host"])) = .error (.error (.atom "badarg")) ∧
      Lynx.sequential («monitor/2» dispatcher (.atom "port")
        (.tuple #[.atom "server", .atom "other@host"])) = .error (.error (.atom "badarg")) ∧
      Lynx.sequential («monitor/2» dispatcher (.atom "time_offset") (.atom "other")) =
        .error (.error (.atom "badarg")) ∧
      Lynx.sequential («monitor/2» dispatcher (.atom "process") (.tuple #[.atom "server"])) =
        .error (.error (.atom "badarg")) := by
  cbv

/-- Flushing removes the monitor's `DOWN` message. -/
theorem demonitor_flushes_down :
    Lynx.sequential (do
      let reference ← «monitor/2» dispatcher (.atom "process") (.pid [99])
      let _ ← «demonitor/2» dispatcher reference (.cons (.atom "flush") .nil)
      poll) = .ok (.atom "timeout") := by cbv

/-- Flushing removes only the oldest message shaped like a `DOWN` message,
which is not necessarily the `DOWN` message itself. -/
theorem demonitor_flushes_oldest_monitor_message :
    Lynx.sequential (do
      let reference ← «monitor/2» dispatcher (.atom "process") (.pid [99])
      let self ← «self/0» dispatcher
      let _ ← «send/2» dispatcher self (.tuple #[.atom "other", reference, .nil, .nil, .nil])
      let _ ← «demonitor/2» dispatcher reference (.cons (.atom "flush") .nil)
      poll) = .ok (.tuple #[.atom "other", .reference [1], .nil, .nil, .nil]) := by cbv

/-- An active monitor has not delivered its `DOWN` message, so flushing it
leaves the mailbox alone, even messages of the same shape. -/
theorem demonitor_active_does_not_flush :
    Concurrent.Kernel.check (only (.ok (.tuple #[.atom "other", .reference [1], .nil, .nil, .nil])) ·.outcome)
      32 (.start {} (do
        let child ← «spawn/1» dispatcher waits
        let reference ← «monitor/2» dispatcher (.atom "process") child
        let self ← «self/0» dispatcher
        let _ ← «send/2» dispatcher self (.tuple #[.atom "other", reference, .nil, .nil, .nil])
        let _ ← «demonitor/2» dispatcher reference (.cons (.atom "flush") .nil)
        let message ← poll
        let _ ← «send/2» dispatcher child (.atom "stop")
        pure message)) = true := by decide_check

/-- A demonitor makes its target forget the monitor, whether the target handled
the monitor signal before the demonitor or not, as the demonitor signal that
follows it does in OTP. The watcher stays alive, so it is not its exit that
ends the monitor. -/
theorem demonitor_forgets_at_target :
    Concurrent.Kernel.check (fun (last : Concurrent.Kernel.Config Term) => match last with
        | .running state _ _ _ => (state.process [1]).monitors.isEmpty
        | _ => false) 64 (.start {} (do
      let child ← «spawn/1» dispatcher waitsTwice
      let reference ← «monitor/2» dispatcher (.atom "process") child
      let _ ← «send/2» dispatcher child (.atom "go")
      let _ ← «demonitor/2» dispatcher reference (.cons (.atom "flush") .nil)
      receiveAny)) = true := by decide_check

/-- A target exiting while its watcher demonitors it with `flush` sends the
watcher no `DOWN`, whichever comes first. -/
theorem demonitor_while_target_exits :
    Concurrent.Kernel.check (only (.ok (.atom "timeout")) ·.outcome) 64 (.start {} (do
      let child ← «spawn/1» dispatcher waits
      let reference ← «monitor/2» dispatcher (.atom "process") child
      let _ ← «send/2» dispatcher child (.atom "stop")
      let _ ← «demonitor/2» dispatcher reference (.cons (.atom "flush") .nil)
      poll)) = true := by
  decide_check

/-- Without the demonitor, the child keeps the monitor of a watcher still alive
once it handled its signal. -/
theorem monitor_kept_at_target :
    Concurrent.Kernel.check (fun (last : Concurrent.Kernel.Config Term) => match last with
        | .running state _ _ _ => !(state.process [1]).monitors.isEmpty
        | _ => false) 64 (.start {} (do
      let child ← «spawn/1» dispatcher waitsTwice
      let _ ← «monitor/2» dispatcher (.atom "process") child
      let _ ← «send/2» dispatcher child (.atom "go")
      receiveAny)) = true := by decide_check

/-- A linked process that raises takes its linked parent down with its reason. -/
theorem linked_crash_kills_parent :
    Concurrent.Kernel.check (only (.error (.exit (.tuple #[.atom "boom", .nil]))) ·.outcome) 32 (.start {} (do
      let _ ← «spawn_link/1» dispatcher raises
      receiveAny)) = true := by decide_check

/-- A normal exit does not affect linked processes. -/
theorem linked_normal_exit_is_ignored :
    Concurrent.Kernel.check (only (.ok (.atom "done")) ·.outcome) 32 (.start {} (do
      let _ ← «spawn_link/1» dispatcher returns
      pure (.atom "done"))) = true := by decide_check

/-- Trapping exits turns the signal into a message. -/
theorem trapped_exit_is_a_message :
    Concurrent.Kernel.check (only (.ok (.tuple #[.atom "EXIT", .pid [1], .tuple #[.atom "boom", .nil]])) ·.outcome)
      32 (.start {} (do
        let _ ← «process_flag/2» dispatcher (.atom "trap_exit") (.atom "true")
        let _ ← «spawn_link/1» dispatcher raises
        receiveAny)) = true := by decide_check

/-- A root killed by a signal reports the environment it last had: the
process dictionary it filled before its linked child raised. -/
theorem killed_root_keeps_environment :
    let run := (do
      let _ ← «put/2» dispatcher (.atom "key") (.integer 1)
      let _ ← «spawn_link/1» dispatcher raises
      receiveAny : Result).run {} []
    run.1 = .error (.exit (.tuple #[.atom "boom", .nil])) ∧
      run.2.pdict = [(.atom "key", .integer 1)] := by
  cbv

/-- `kill` cannot be trapped, and monitors report it as `killed`. -/
theorem kill_cannot_be_trapped :
    Concurrent.Kernel.check (only (.ok (down [1] [1] (.atom "killed"))) ·.outcome) 32 (.start {} (do
      let child ← «spawn_monitor/1» dispatcher waits
      match child with
      | .tuple ⟨[pid, _]⟩ =>
        let _ ← «exit/2» dispatcher pid (.atom "kill")
        receiveAny
      | _ => pure .nil)) = true := by decide_check

/-- Exit signals with reason `normal` are ignored by processes that do not trap
exits, so the child keeps waiting until it is told to stop. -/
theorem normal_exit_signal_is_ignored :
    Concurrent.Kernel.check (only (.ok (down [1] [1] (.atom "normal"))) ·.outcome) 32 (.start {} (do
      let child ← «spawn_monitor/1» dispatcher waits
      match child with
      | .tuple ⟨[pid, _]⟩ =>
        let _ ← «exit/2» dispatcher pid (.atom "normal")
        let _ ← «send/2» dispatcher pid (.atom "stop")
        receiveAny
      | _ => pure .nil)) = true := by decide_check

/-- With `exit/2`, a process sending itself `normal` ends at once with it,
unless it traps exits. -/
theorem exit_self_normal_ends :
    Concurrent.Kernel.check (only (.error (.exit (.atom "normal"))) ·.outcome) 32 (.start {} (do
      let me ← «self/0» dispatcher
      let _ ← «exit/2» dispatcher me (.atom "normal")
      pure (.atom "survived"))) = true := by decide_check

/-- With `exit/2`, a process sending itself `kill` ends at once, even trapping exits. -/
theorem exit_self_kill_ends_trapping :
    Concurrent.Kernel.check (only (.error (.exit (.atom "killed"))) ·.outcome) 32 (.start {} (do
      let _ ← «process_flag/2» dispatcher (.atom "trap_exit") (.atom "true")
      let me ← «self/0» dispatcher
      let _ ← «exit/2» dispatcher me (.atom "kill")
      pure (.atom "survived"))) = true := by decide_check

/-- A child ending on its own `exit/2` signal never reports that it survived:
its trapping parent gets its reason. -/
theorem exit_self_ends_before_returning :
    Concurrent.Kernel.check (only (.ok (.tuple #[.atom "EXIT", .pid [1], .atom "alma"])) ·.outcome) 32 (.start {} (do
      let _ ← «process_flag/2» dispatcher (.atom "trap_exit") (.atom "true")
      let _ ← «spawn_link/1» suicidal suicides
      receiveAny)) = true := by decide_check

/-- Accept either of two outcomes. -/
private def either (first second : Outcome Term) (actual : Outcome Term) : Bool :=
  only first actual || only second actual

/-- A process trapping its own `exit/2` signal handles it later, against its flags
by then: as an `EXIT` message if it handled it before clearing `trap_exit`, and
exiting otherwise. -/
theorem exit_self_trapped_is_handled_later :
    Concurrent.Kernel.check (either (.ok (.tuple #[.atom "EXIT", .pid [], .atom "alma"])) (.error (.exit (.atom "alma"))) ·.outcome)
      32 (.start {} (do
        let _ ← «process_flag/2» dispatcher (.atom "trap_exit") (.atom "true")
        let me ← «self/0» dispatcher
        let _ ← «exit/2» dispatcher me (.atom "alma")
        let _ ← «process_flag/2» dispatcher (.atom "trap_exit") (.atom "false")
        poll)) = true := by decide_check

/-- A process handles its own `exit_signal/2` signal later: it may return before. -/
theorem exit_signal_self_is_handled_later :
    Concurrent.Kernel.check (either (.ok (.atom "survived")) (.error (.exit (.atom "alma"))) ·.outcome) 32 (.start {} (do
      let me ← «self/0» dispatcher
      let _ ← «exit_signal/2» dispatcher me (.atom "alma")
      pure (.atom "survived"))) = true := by decide_check

/-- A `receive … after 0` handles everything queued first, so a process sending
itself `exit_signal/2` never times out. -/
theorem exit_signal_self_ends_before_timeout :
    Concurrent.Kernel.check (only (.error (.exit (.atom "alma"))) ·.outcome) 32 (.start {} (do
      let me ← «self/0» dispatcher
      let _ ← «exit_signal/2» dispatcher me (.atom "alma")
      poll)) = true := by decide_check

/-- Exit signals to aliases exhaust. -/
theorem exit_alias_is_exhausted :
    Concurrent.Kernel.check (only (.error .exhausted) ·.outcome) 32 (.start {} (do
      let _ ← «exit/2» dispatcher (.reference [0]) (.atom "alma")
      pure .nil)) = true ∧
    Concurrent.Kernel.check (only (.error .exhausted) ·.outcome) 32 (.start {} (do
      let _ ← «exit_signal/2» dispatcher (.reference [0]) (.atom "alma")
      pure .nil)) = true := by decide_check

/-- `exit_signal/2` sends other processes the signals `exit/2` does. -/
theorem exit_signal_to_others :
    Concurrent.Kernel.check (only (.ok (down [1] [1] (.atom "normal"))) ·.outcome) 32 (.start {} (do
      let child ← «spawn_monitor/1» dispatcher waits
      match child with
      | .tuple ⟨[pid, _]⟩ =>
        let _ ← «exit_signal/2» dispatcher pid (.atom "normal")
        let _ ← «send/2» dispatcher pid (.atom "stop")
        receiveAny
      | _ => pure .nil)) = true ∧
    Concurrent.Kernel.check (only (.ok (down [1] [1] (.atom "killed"))) ·.outcome) 32 (.start {} (do
      let child ← «spawn_monitor/1» dispatcher waits
      match child with
      | .tuple ⟨[pid, _]⟩ =>
        let _ ← «exit_signal/2» dispatcher pid (.atom "kill")
        receiveAny
      | _ => pure .nil)) = true := by decide_check

/-- `monitor/3` accepts priority, tags, and every kind of alias, as OTP's
`erts_monitor_opts` does, but models only `{alias, demonitor}`. The others do
not return, unless another option is invalid, which raises `badarg`. -/
theorem monitor_options_not_modeled :
    Lynx.sequential («monitor/3» dispatcher (.atom "process") (.pid [99])
        (Term.list [.atom "priority"])) = .error .exhausted ∧
      Lynx.sequential («monitor/3» dispatcher (.atom "process") (.pid [99])
        (Term.list [.tuple #[.atom "tag", .atom "down"], .tuple #[.atom "alias", .atom "demonitor"]])) =
        .error .exhausted ∧
      Lynx.sequential («monitor/3» dispatcher (.atom "process") (.pid [99])
        (Term.list [.atom "priority", .atom "invalid"])) = .error (.error (.atom "badarg")) ∧
      Lynx.sequential («monitor/3» dispatcher (.atom "process") (.pid [99])
        (Term.list [.tuple #[.atom "alias", .atom "explicit_unalias"], .atom "invalid"])) =
        .error (.error (.atom "badarg")) := by
  cbv

/-- An alias delivers to its owner until the monitor ends. -/
theorem alias_ends_with_demonitor :
    Concurrent.Kernel.check (only (.ok (.tuple #[.atom "hello", .atom "timeout"])) ·.outcome) 32 (.start {} (do
      let child ← «spawn/1» dispatcher waits
      let alias ← «monitor/3» dispatcher (.atom "process") child
        (.cons (.tuple #[.atom "alias", .atom "demonitor"]) .nil)
      let _ ← «send/2» dispatcher alias (.atom "hello")
      let first ← receiveAny
      let _ ← «demonitor/1» dispatcher alias
      let _ ← «send/2» dispatcher alias (.atom "again")
      let second ← poll
      let _ ← «send/2» dispatcher child (.atom "stop")
      pure (.tuple #[first, second]))) = true := by decide_check

/-- `send/3` delivers to an alias as `send/2` does, replying `ok`. -/
theorem alias_receives_send_with_options :
    Concurrent.Kernel.check (only (.ok (.tuple #[.atom "ok", .atom "hello", .atom "timeout"])) ·.outcome) 32
      (.start {} (do
        let child ← «spawn/1» dispatcher waits
        let alias ← «monitor/3» dispatcher (.atom "process") child
          (.cons (.tuple #[.atom "alias", .atom "demonitor"]) .nil)
        let sent ← «send/3» dispatcher alias (.atom "hello") (.cons (.atom "noconnect") .nil)
        let first ← receiveAny
        let _ ← «demonitor/1» dispatcher alias
        let _ ← «send/3» dispatcher alias (.atom "again") .nil
        let second ← poll
        let _ ← «send/2» dispatcher child (.atom "stop")
        pure (.tuple #[sent, first, second]))) = true := by decide_check

/-- Linking to a process that does not exist raises `noproc`. -/
theorem link_to_missing_process :
    Lynx.sequential («link/1» dispatcher (.pid [99])) = .error (.error (.atom "noproc")) := by
  cbv

theorem liveness :
    Lynx.sequential (do
      let alive ← «is_process_alive/1» dispatcher (.pid [])
      let missing ← «is_process_alive/1» dispatcher (.pid [99])
      let name ← «process_info/2» dispatcher (.pid []) (.atom "registered_name")
      let gone ← «process_info/2» dispatcher (.pid [99]) (.atom "registered_name")
      pure (Term.tuple #[alive, missing, name, gone])) =
      .ok (.tuple #[.atom "true", .atom "false", .nil, .atom "undefined"]) := by cbv

/-- A monitor signal parked while its process runs is sent once it waits: the
`DOWN` reports the reason when the target handles the monitor first, and
`noproc` when it exits first. -/
theorem parked_monitor_sent_while_waiting :
    Concurrent.Kernel.check (either (.ok (down [1] [1] (.tuple #[.atom "boom", .nil])))
      (.ok (down [1] [1] (.atom "noproc"))) ·.outcome) 32 (.start {} (do
        let child ← «spawn/1» dispatcher raises
        let _ ← «monitor/2» dispatcher (.atom "process") child
        receiveAny)) = true := by decide_check

/-- What a process observes of a child that raises right after it monitors it:
`DOWN` with the reason or `noproc`, or `other` when it observes something else
first. -/
private def downOr (other : Term → Bool) : Outcome Term → Bool
  | .ok (.tuple ⟨[.atom "DOWN", _, .atom "process", _, reason]⟩) =>
      only (.ok (.tuple #[.atom "boom", .nil])) (.ok reason) || only (.ok (.atom "noproc")) (.ok reason)
  | .ok value => other value
  | _ => false

private def monitorsRaising (observe : Term → Result) : Result := do
  let child ← «spawn/1» dispatcher raises
  let reference ← «monitor/2» dispatcher (.atom "process") child
  observe reference

/-- The monitor signal may be sent before a poll right after the monitor, so
its `DOWN` may already be there, or not. -/
theorem parked_monitor_before_poll :
    Concurrent.Kernel.check (downOr (· matches .atom "timeout") ·.outcome) 32 (.start {} (monitorsRaising fun _ => poll)) = true ∧
    Concurrent.Kernel.check (only (.ok (.atom "timeout")) ·.outcome) 32 (.start {} (monitorsRaising fun _ => poll)) = false := by
  constructor <;> decide_check

/-- Removing the monitor reports whether it was still active, which it is no
longer once its `DOWN` was handled. While the `DOWN` is queued, OTP may handle
it at any time. -/
theorem parked_monitor_before_demonitor :
    Concurrent.Kernel.check ((fun outcome => only (.ok (.atom "true")) outcome || only (.ok (.atom "false")) outcome ||
        only (.error .exhausted) outcome) ·.outcome) 32
      (.start {} (monitorsRaising fun reference =>
        «demonitor/2» dispatcher reference (.cons (.atom "info") .nil))) = true ∧
    Concurrent.Kernel.check (only (.ok (.atom "true")) ·.outcome) 32
      (.start {} (monitorsRaising fun reference =>
        «demonitor/2» dispatcher reference (.cons (.atom "info") .nil))) = false := by
  constructor <;> decide_check

/-- A message a process sends itself after a monitor may arrive after its `DOWN`. -/
theorem parked_monitor_before_self_send :
    Concurrent.Kernel.check (downOr (· matches .atom "x") ·.outcome) 32 (.start {} (monitorsRaising fun _ => do
      let _ ← «send/2» dispatcher (.pid []) (.atom "x")
      receiveAny)) = true ∧
    Concurrent.Kernel.check (only (.ok (.atom "x")) ·.outcome) 32 (.start {} (monitorsRaising fun _ => do
      let _ ← «send/2» dispatcher (.pid []) (.atom "x")
      receiveAny)) = false := by
  constructor <;> decide_check

/-- A process may find a monitored process dead after the monitor reached it,
so the `DOWN` reports the reason, or before, so it reports `noproc`. -/
theorem parked_monitor_before_liveness :
    Concurrent.Kernel.check ((fun (outcome : Outcome Term) => match outcome with
        | .ok (.tuple ⟨[.atom "false", .tuple ⟨[.atom "DOWN", _, _, _, reason]⟩]⟩) =>
            only (.ok (.tuple #[.atom "boom", .nil])) (.ok reason) || only (.ok (.atom "noproc")) (.ok reason)
        | .ok (.tuple ⟨[.atom "true", _]⟩) => true
        | _ => false) ·.outcome) 32
      (.start {} (monitorsRaising fun _ => do
        let alive ← «is_process_alive/1» dispatcher (.pid [1])
        let down ← receiveAny
        pure (.tuple #[alive, down]))) = true ∧
    Concurrent.Kernel.check ((fun (outcome : Outcome Term) => match outcome with
        | .ok (.tuple ⟨[.atom "false", .tuple ⟨[.atom "DOWN", _, _, _, .atom "noproc"]⟩]⟩) => true
        | .ok (.tuple ⟨[.atom "true", _]⟩) => true
        | _ => false) ·.outcome) 32
      (.start {} (monitorsRaising fun _ => do
        let alive ← «is_process_alive/1» dispatcher (.pid [1])
        let down ← receiveAny
        pure (.tuple #[alive, down]))) = false := by
  constructor <;> decide_check

/-- A stack trace with one entry. -/
private def trace (entry : Array Term) : Term := .cons (.tuple entry) .nil

private def fn : Term := .function false "m" "-f/0-fun-0-" 0 #[]

/-- As in OTP, `erlang:raise/3` returns `badarg` for an unknown class or a stack
trace it would not produce, instead of raising. -/
theorem raise_classes :
    «raise/3» (.atom "throw") (.atom "value") .nil = .error (.throw (.atom "value")) ∧
    «raise/3» (.atom "exit") (.atom "value") .nil = .error (.exit (.atom "value")) ∧
    «raise/3» (.atom "error") (.atom "value") (trace #[fn, .nil]) = .error (.error (.atom "value")) ∧
    «raise/3» (.atom "error") (.atom "value") (trace #[fn, .nil, .nil]) =
      .error (.error (.atom "value")) ∧
    «raise/3» (.atom "error") (.atom "value") (trace #[.atom "m", .atom "f", .integer 0]) =
      .error (.error (.atom "value")) ∧
    «raise/3» (.atom "error") (.atom "value")
      (trace #[.atom "m", .atom "f", .nil, .cons (.tuple #[.atom "line", .integer 1]) .nil]) =
      .error (.error (.atom "value")) ∧
    «raise/3» (.atom "other") (.atom "value") .nil = .ok (.atom "badarg") ∧
    «raise/3» (.atom "error") (.atom "value") (.atom "stack") = .ok (.atom "badarg") ∧
    «raise/3» (.atom "error") (.atom "value") (.cons (.atom "entry") .nil) = .ok (.atom "badarg") ∧
    «raise/3» (.atom "error") (.atom "value") (trace #[.atom "m", .nil]) = .ok (.atom "badarg") ∧
    «raise/3» (.atom "error") (.atom "value") (trace #[fn, .nil, .atom "line"]) =
      .ok (.atom "badarg") ∧
    «raise/3» (.atom "error") (.atom "value") (trace #[.atom "m", .integer 1, .nil]) =
      .ok (.atom "badarg") ∧
    «raise/3» (.atom "error") (.atom "value") (trace #[.atom "m", .atom "f", .nil, .atom "line"]) =
      .ok (.atom "badarg") ∧
    «raise/3» (.atom "error") (.atom "value") (trace #[.atom "m"]) = .ok (.atom "badarg") := by
  cbv

theorem keyfind_finds_first_match :
    Erlang.lists.«keyfind/3» (.atom "b") (.integer 1)
        (.cons (.atom "skipped") (.cons (.tuple #[.atom "a", .integer 1])
          (.cons (.tuple #[.atom "b", .integer 2]) .nil))) =
      .ok (.tuple #[.atom "b", .integer 2]) ∧
    Erlang.lists.«keyfind/3» (.atom "c") (.integer 1) (.cons (.tuple #[.atom "a"]) .nil) =
      .ok (.atom "false") := by
  constructor <;> cbv

/-- Receive a message, or `timeout` once the timer expires. -/
private def receiveWithin : Result :=
  .receive .finite (fun _ _ message => some message) fun
    | some message => .ok message
    | none => .ok (.atom "timeout")

/-- A positive timeout starts once the process handled what was queued, so a
message queued before the receive is received. -/
theorem receive_takes_queued_message :
    Concurrent.Kernel.check (only (.ok (.atom "hello")) ·.outcome) 32 (.start {} (do
      let me ← «self/0» dispatcher
      let _ ← «send/2» dispatcher me (.atom "hello")
      receiveWithin)) = true := by decide_check

/-- An exit signal queued from a linked process that crashed acts on the link
it finds when handled: relinking while trapping exits after unlinking makes
it arrive as an `EXIT` message, unless the child handled the unlink first. -/
private def relinks : Result := do
  let _ ← «process_flag/2» dispatcher (.atom "trap_exit") (.atom "true")
  let child ← «spawn_link/1» dispatcher raises
  let _ ← «unlink/1» dispatcher child
  let _ ← «link/1» dispatcher child
  receiveAny

theorem relink_acts_on_queued_exit :
    Concurrent.Kernel.check (either (.ok (.tuple #[.atom "EXIT", .pid [1], .atom "noproc"]))
      (.ok (.tuple #[.atom "EXIT", .pid [1], .tuple #[.atom "boom", .nil]])) ·.outcome) 64 (.start {} relinks) = true := by
  decide_check

theorem relink_may_receive_crash :
    (match Concurrent.Kernel.counterexample (only (.ok (.tuple #[.atom "EXIT", .pid [1], .atom "noproc"])) ·.outcome) 64
        (.start {} relinks) with
      | some (_, .rejected last) => (match last.outcome with
        | .ok result => Term.equalExact (Term.fuel result (.tuple #[.atom "EXIT", .pid [1], .tuple #[.atom "boom", .nil]])) result
            (.tuple #[.atom "EXIT", .pid [1], .tuple #[.atom "boom", .nil]])
        | _ => false)
      | _ => false) = true := by decide_check

/-- Linking again after unlinking keeps the new link when the acknowledgement of
the unlink arrives after it: it names an unlink the link superseded, so it
removes nothing (`erl_proc_sig_queue.c`, `unlinking` must match the id). The
child handles the unlink, the link and the kill in order, so its `EXIT` always
arrives. -/
private def relinksBeforeAck : Result := do
  let _ ← «process_flag/2» dispatcher (.atom "trap_exit") (.atom "true")
  let child ← «spawn_link/1» dispatcher waits
  let _ ← «unlink/1» dispatcher child
  let _ ← «link/1» dispatcher child
  let _ ← «exit/2» dispatcher child (.atom "kill")
  receiveAny

theorem stale_unlink_ack_keeps_new_link :
    Concurrent.Kernel.check (only (.ok (.tuple #[.atom "EXIT", .pid [1], .atom "killed"])) ·.outcome) 64
      (.start {} relinksBeforeAck) = true := by
  decide_check

/-- Receive the oldest message that `accepts` accepts. -/
private def receiveMatch (accepts : Term → Bool) : Result :=
  .receive .infinity (fun _ _ message => if accepts message then some message else none) fun
    | some message => .ok message
    | none => .ok .nil

/-- Receive the oldest message that `accepts` accepts, or `timeout` when there is none. -/
private def pollMatch (accepts : Term → Bool) : Result :=
  .receive .immediate (fun _ _ message => if accepts message then some message else none) fun
    | some message => .ok message
    | none => .ok (.atom "timeout")

private def isExit : Term → Bool
  | .tuple ⟨[.atom "EXIT", _, _]⟩ => true
  | _ => false

private def isDown : Term → Bool
  | .tuple ⟨[.atom "DOWN", _, _, _, _]⟩ => true
  | _ => false

private def isAtom (name : String) : Term → Bool
  | .atom found => found == name
  | _ => false

private def reasonOf : Term → Term
  | .tuple ⟨[.atom "EXIT", _, reason]⟩ => reason
  | other => other

private def plain : Dispatcher := Dispatcher.ofTable [] 1

/-- Whether an `EXIT` is already handled when a message arrives that was sent
after it: `found`, or `early`. -/
private def exitHandled : Result := do
  let found ← pollMatch isExit
  pure (match found with
    | .atom "timeout" => .atom "early"
    | _ => .atom "found")

/-- `[1]` traps exits, and tells the root once it gets an `EXIT`. -/
private def fanOutFirst : Result := do
  let _ ← «process_flag/2» plain (.atom "trap_exit") (.atom "true")
  let _ ← «send/2» plain (.pid []) (.atom "ready")
  let _ ← receiveMatch isExit
  «send/2» plain (.pid []) (.atom "hi")

/-- `[2]` links to the root and `[1]`, then crashes. -/
private def fanOutCrash : Result := do
  let _ ← «link/1» plain (.pid [])
  let _ ← «link/1» plain (.pid [1])
  .error (.error (.atom "boom"))

/-- The root traps exits, and reports whether its `EXIT` from `[2]` is handled
once `[1]` tells it it got its own. -/
private def fanOut : Result := do
  let table := Dispatcher.ofTable [
    { module := "test", name := "first", arity := 0, entry := .effectful fun _ _ _ => fanOutFirst },
    { module := "test", name := "crash", arity := 0, entry := .effectful fun _ _ _ => fanOutCrash }] 2
  let _ ← «process_flag/2» table (.atom "trap_exit") (.atom "true")
  let _ ← «spawn/1» table (.function false "test" "first" 0 #[])
  let _ ← receiveMatch (isAtom "ready")
  let _ ← «spawn/1» table (.function false "test" "crash" 0 #[])
  let _ ← receiveMatch (isAtom "hi")
  exitHandled

/-- A process that ended sends exit signals to its links in any order, as OTP
walks them in an undefined order (`erl_rbtree.h`), and other processes run in
between: the root may get its `EXIT` after `[1]` got its own and told it. -/
theorem link_exits_in_any_order :
    (match Concurrent.Kernel.counterexample (only (.ok (.atom "found")) ·.outcome) 128 (.start {} fanOut) with
      | some (_, .rejected last) => (match last.outcome with
        | .ok (.atom "early") => true
        | _ => false)
      | _ => false) = true := by decide_check

/-- `[3]` links to `[1]` and forwards the reason of its `EXIT` to `[2]`. -/
private def answersFirst : Result := do
  let _ ← «process_flag/2» plain (.atom "trap_exit") (.atom "true")
  let _ ← «link/1» plain (.pid [1])
  let _ ← «send/2» plain (.pid [2]) (.atom "linked")
  let exit ← receiveMatch isExit
  «send/2» plain (.pid [2]) (.tuple #[.atom "hi", reasonOf exit])

/-- `[2]` links to `[1]` after `[3]`, and reports whether its `EXIT` is handled
once `[3]`'s reason arrives. -/
private def answersLast : Result := do
  let _ ← «process_flag/2» plain (.atom "trap_exit") (.atom "true")
  let _ ← receiveMatch (isAtom "linked")
  let _ ← «link/1» plain (.pid [1])
  let hi ← receiveMatch (fun | .tuple ⟨[.atom "hi", _]⟩ => true | _ => false)
  let handled ← exitHandled
  «send/2» plain (.pid []) (.tuple #[handled, hi])

private def answers : Result := do
  let table := Dispatcher.ofTable [
    { module := "test", name := "ends", arity := 0, entry := .effectful fun _ _ _ => .ok (.atom "done") },
    { module := "test", name := "last", arity := 0, entry := .effectful fun _ _ _ => answersLast },
    { module := "test", name := "first", arity := 0, entry := .effectful fun _ _ _ => answersFirst }] 2
  let _ ← «spawn/1» table (.function false "test" "ends" 0 #[])
  let _ ← «spawn/1» table (.function false "test" "last" 0 #[])
  let _ ← «spawn/1» table (.function false "test" "first" 0 #[])
  receiveAny

/-- A process that ended answers its queued requests one at a time, and other
processes run in between (`erts_proc_sig_handle_exit`): `[2]`'s link may be
answered with `noproc` after `[3]` got its own answer and forwarded it. -/
theorem queued_requests_answered_one_at_a_time :
    (match Concurrent.Kernel.counterexample ((fun
        | .ok (.tuple ⟨[.atom "early", .tuple ⟨[.atom "hi", .atom "noproc"]⟩]⟩) => false
        | _ => true) ·.outcome) 128 (.start {} answers) with
      | some (_, .rejected _) => true
      | _ => false) = true := by decide_check

/-- A child that links to the root and returns. -/
private def linksBack : Result := do
  let _ ← «link/1» plain (.pid [])
  .ok .nil

/-- A process that ended sends its link exits before its `DOWN` messages, so
once its watcher handled the `DOWN` of a `normal` exit, it handled the link
exit too: trapping exits afterwards receives no `EXIT`. -/
theorem trap_exit_after_normal_down :
    Concurrent.Kernel.check (only (.ok (.tuple #[.atom "false", .atom "timeout"])) ·.outcome) 64 (.start {} (do
      let table := Dispatcher.ofTable [
        { module := "test", name := "links", arity := 0, entry := .effectful fun _ _ _ => linksBack }] 1
      let _ ← «spawn_monitor/1» table (.function false "test" "links" 0 #[])
      let _ ← receiveMatch isDown
      let previous ← «process_flag/2» table (.atom "trap_exit") (.atom "true")
      let late ← poll
      pure (.tuple #[previous, late]))) = true := by decide_check

/-- Linking again to a process whose `normal` link exit was applied when sent
raises `noproc`: OTP may still hold the link, but finds no exiting process
before it looks at its links. -/
theorem relink_after_applied_exit_raises_noproc :
    Concurrent.Kernel.check ((fun
        | .ok (.atom "true") | .error (.error (.atom "noproc")) => true
        | _ => false) ·.outcome) 64 (.start {} (do
      let table := Dispatcher.ofTable [
        { module := "test", name := "links", arity := 0, entry := .effectful fun _ _ _ => linksBack }] 1
      let child ← «spawn/1» table (.function false "test" "links" 0 #[])
      let _ ← «send/2» table child (.atom "ignored")
      «link/1» table child)) = true := by decide_check

/-- A process that ended is gone before it sends its link exits, so a linked
process may see it gone, time out a receive, and only then trap exits, still
to receive its `EXIT`. A `normal` link exit applied when sent cannot tell, so
trapping exits then stops with `exhausted` rather than lose that reply. -/
theorem trap_exit_after_seeing_link_gone_is_exhausted :
    (match Concurrent.Kernel.counterexample ((fun (outcome : Outcome Term) => match outcome with
        | .error .exhausted => false
        | _ => true) ·.outcome) 64 (.start {} (do
      let child ← «spawn_link/1» dispatcher returns
      let alive ← «is_process_alive/1» dispatcher child
      let _ ← poll
      let _ ← «process_flag/2» dispatcher (.atom "trap_exit") (.atom "true")
      let late ← poll
      pure (Term.tuple #[alive, late]))) with
      | some (_, .rejected last) => (match last.outcome with
        | .error .exhausted => true
        | _ => false)
      | _ => false) = true := by decide_check

/-- Whether a monitored child was alive, and its `DOWN` then found it gone. -/
private def aliveThenNoproc : Result := do
  let child ← «spawn/1» dispatcher returns
  let _ ← «monitor/2» dispatcher (.atom "process") child
  let alive ← «is_process_alive/1» dispatcher child
  let down ← receiveMatch isDown
  pure (match alive, down with
    | .atom "true", .tuple ⟨[_, _, _, _, .atom "noproc"]⟩ => Term.true
    | _, _ => Term.false)

/-- `is_process_alive/1` may reply `true` without signaling its target, leaving
a monitor parked for it, which then finds the target gone. -/
theorem alive_may_leave_monitor_parked : Lynx.reachable aliveThenNoproc (.ok Term.true) :=
  Lynx.reachable_of_schedule aliveThenNoproc Lynx.Outcome.isTrue (fun _ _ => 0) (by lynx_concurrent_reaches (budget := 50))
    fun _ => Lynx.Outcome.eq_of_isTrue

/-- A child that sends the root `kill`. -/
private def killsRoot : Dispatcher := Dispatcher.ofTable [
  { module := "test", name := "kills", arity := 0, entry := .effectful fun _ _ _ =>
      «exit/2» dispatcher (.pid []) (.atom "kill") }] 1

/-- `process_info/2` finds a dead process without handling what is queued, so
the root may see its killer gone and return before handling the `kill`. -/
theorem process_info_of_dead_does_not_flush :
    (match Concurrent.Kernel.counterexample ((fun (outcome : Outcome Term) => match outcome with
        | .ok (.atom "undefined") => false
        | _ => true) ·.outcome) 64 (.start {} (do
      let killer ← «spawn/1» killsRoot (.function false "test" "kills" 0 #[])
      «process_info/2» killsRoot killer (.atom "registered_name"))) with
      | some (_, .rejected last) => (match last.outcome with
        | .ok (.atom "undefined") => true
        | _ => false)
      | _ => false) = true := by decide_check

/-- `process_info/2` signals a target with signals queued, which handles them
first: after a `kill` is queued at it, it is always `undefined`. -/
theorem process_info_after_kill_is_undefined :
    Concurrent.Kernel.check (only (.ok (.atom "undefined")) ·.outcome) 64 (.start {} (do
      let child ← «spawn/1» dispatcher waits
      let _ ← «exit/2» dispatcher child (.atom "kill")
      «process_info/2» dispatcher child (.atom "registered_name"))) = true := by decide_check

/-! ### Monitors taken with the send after them

OTP flushes a monitor signal its scheduler holds with the next signal to the
same process, so a monitor and a message to its target right after arrive
together (`Concurrent.Kernel.State.fusedSend`): one step, unless the process has
another monitor signal parked, which the monitor sends first. -/

/-- The kinds of the root's own steps: a spawn (0), a monitor taken with the send
after it (1), another request (2), a send (3), or anything else (4). -/
private def rootSteps : Nat → Concurrent.Kernel.Config Term → List Nat
  | 0, _ => []
  | fuel + 1, config =>
    match config.stepOf (.own []) with
    | some (event, next) => (match event with
        | .spawn .. => 0
        | .monitorSend .. => 1
        | .request .. => 2
        | .send .. => 3
        | _ => 4) :: rootSteps fuel next
    | none => []

private def rootStepsOf (computation : Result) : List Nat :=
  rootSteps 8 (.running (Concurrent.Kernel.State.initial {}) [([], Concurrent.Kernel.Task.root computation)] none false)

/-- A monitor and a message to its target are one step, as is waiting for its
`DOWN`. A message to another process, or to the process itself, is not, and a
monitor signal parked before keeps the next monitor apart. -/
theorem monitor_joins_send_to_target :
    rootStepsOf (do
      let target ← «spawn/1» dispatcher waits
      let _ ← «monitor/2» dispatcher (.atom "process") target
      let _ ← «send/2» dispatcher target (.atom "hi")
      receiveMatch isDown) = [0, 1] ∧
    rootStepsOf (do
      let target ← «spawn/1» dispatcher waits
      let other ← «spawn/1» dispatcher waits
      let _ ← «monitor/2» dispatcher (.atom "process") target
      let _ ← «send/2» dispatcher other (.atom "hi")
      receiveMatch isDown) = [0, 0, 2, 3] ∧
    rootStepsOf (do
      let me ← «self/0» dispatcher
      let _ ← «monitor/2» dispatcher (.atom "process") me
      let _ ← «send/2» dispatcher me (.atom "hi")
      receiveMatch isDown) = [4, 2, 3] ∧
    rootStepsOf (do
      let first ← «spawn/1» dispatcher waits
      let second ← «spawn/1» dispatcher waits
      let _ ← «monitor/2» dispatcher (.atom "process") first
      let _ ← «monitor/2» dispatcher (.atom "process") second
      let _ ← «send/2» dispatcher second (.atom "hi")
      receiveMatch isDown) = [0, 0, 2, 2, 3] := by
  decide +kernel

/-- A process that kills the process it receives. -/
private def killing : Dispatcher := Dispatcher.ofTable (functions ++ [
  { module := "test", name := "kills", arity := 0, entry := .effectful fun _ _ _ => do
      let target ← receiveAny
      «exit/2» plain target (.atom "kill") }]) 1

private def kills : Term := .function false "test" "kills" 0 #[]

/-- Monitor a waiting process and send it a message right after, while another
process kills it: whether the `DOWN` reports `reason`. It reports the kill, or
`normal` when the target returns with the message first. -/
private def monitorThenSend (reason : String) : Result := do
  let target ← «spawn/1» killing waits
  let killer ← «spawn/1» killing kills
  let _ ← «send/2» killing killer target
  let _ ← «monitor/2» killing (.atom "process") target
  let _ ← «send/2» killing target (.atom "hi")
  let down ← receiveMatch isDown
  pure (match down with
    | .tuple ⟨[_, _, _, _, .atom found]⟩ => if found == reason then Term.true else Term.false
    | _ => Term.false)

theorem monitor_then_send_may_see_kill : Lynx.reachable (monitorThenSend "killed") (.ok Term.true) :=
  Lynx.reachable_of_schedule (monitorThenSend "killed") Lynx.Outcome.isTrue (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 50)) fun _ => Lynx.Outcome.eq_of_isTrue

theorem monitor_then_send_may_see_return : Lynx.reachable (monitorThenSend "normal") (.ok Term.true) :=
  Lynx.reachable_of_schedule (monitorThenSend "normal") Lynx.Outcome.isTrue (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 50)) fun _ => Lynx.Outcome.eq_of_isTrue

/-- A process that asks whether the root is alive, then takes a message or
times out at once, ending with what it got. -/
private def asking : Dispatcher := Dispatcher.ofTable (functions ++ [
  { module := "test", name := "asks", arity := 0, entry := .effectful fun _ _ _ => do
      let _ ← «is_process_alive/1» plain (.pid [])
      let got ← pollMatch fun _ => true
      .error (.exit got) }]) 1

/-- The root monitors the asking process and messages it right after, and
takes its `DOWN`. -/
private def asked : Result := do
  let target ← «spawn/1» asking (.function false "test" "asks" 0 #[])
  let _ ← «monitor/2» asking (.atom "process") target
  let _ ← «send/2» asking target (.atom "hi")
  receiveMatch isDown

/-- Whether the outcome is a `DOWN` reporting the message, a timeout or `noproc`. -/
private def answered : Outcome Term → Bool
  | .ok (.tuple ⟨[_, _, _, _, .atom reason]⟩) => reason == "hi" || reason == "timeout" || reason == "noproc"
  | _ => false

/-- The answer to the asking process's question may reach it between the
monitor and the message only in runs the step taken alone covers: it gets the
message, or times out before the monitor reaches it, or after. -/
theorem monitor_then_send_races_answer :
    Concurrent.Kernel.check (answered ·.outcome) 64 (.start {} asked) = true := by
  decide_check

/-- Whether the `DOWN` of the asking process reports `reason`. -/
private def answerRace (reason : String) : Result := do
  let down ← asked
  pure (match down with
    | .tuple ⟨[_, _, _, _, .atom found]⟩ => if found == reason then Term.true else Term.false
    | _ => Term.false)

/-- It may time out before the message arrives, and the monitor reach it before it exits. -/
theorem monitor_then_send_may_answer_timeout : Lynx.reachable (answerRace "timeout") (.ok Term.true) :=
  Lynx.reachable_of_schedule (answerRace "timeout") Lynx.Outcome.isTrue (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 100)) fun _ => Lynx.Outcome.eq_of_isTrue

/-- Monitor a waiting process, then ask another to kill it: the monitor signal
stays parked while the request goes out, so the kill may reach the target
first, and the `DOWN` then reports `noproc`. -/
private def monitorThenKiller : Result := do
  let target ← «spawn/1» killing waits
  let killer ← «spawn/1» killing kills
  let _ ← «monitor/2» killing (.atom "process") target
  let _ ← «send/2» killing killer target
  let down ← receiveMatch isDown
  pure (match down with
    | .tuple ⟨[_, _, _, _, .atom "noproc"]⟩ => Term.true
    | _ => Term.false)

theorem parked_monitor_may_find_target_killed : Lynx.reachable monitorThenKiller (.ok Term.true) :=
  Lynx.reachable_of_schedule monitorThenKiller Lynx.Outcome.isTrue (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 50)) fun _ => Lynx.Outcome.eq_of_isTrue

/-- A target exiting with the first message it receives, and a relay that
receives it, then `go`, and sends it `bye`. -/
private def relaying : Dispatcher := Dispatcher.ofTable (functions ++ [
  { module := "test", name := "exitsWith", arity := 0, entry := .effectful fun _ _ _ => do
      let reason ← receiveAny
      .error (.exit reason) },
  { module := "test", name := "relays", arity := 0, entry := .effectful fun _ _ _ => do
      let target ← receiveAny
      let _ ← receiveAny
      «send/2» plain target (.atom "bye") }]) 1

/-- Monitor the target, time out, and only then have the relay stop it:
whether the `DOWN` reports `reason`. -/
private def stopsAfter (timeout : ReceiveTimeout) (reason : String) : Result := do
  let target ← «spawn/1» relaying (.function false "test" "exitsWith" 0 #[])
  let relay ← «spawn/1» relaying (.function false "test" "relays" 0 #[])
  let _ ← «send/2» relaying relay target
  let _ ← «monitor/2» relaying (.atom "process") target
  let _ ← Result.receive timeout (fun _ _ _ => (none : Option Term)) fun _ => .ok Term.nil
  let _ ← «send/2» relaying relay (.atom "go")
  let down ← receiveMatch isDown
  pure (match down with
    | .tuple ⟨[_, _, _, _, .atom found]⟩ => if found == reason then Term.true else Term.false
    | _ => Term.false)

/-- A positive timeout expires only once the process waits, which sends its
parked monitor signal (`wait` in OTP's msg_instrs.tab), so the target exits
after the monitor reached it. `after 0` returns without waiting, so the
target may exit first, and the `DOWN` then reports `noproc`. -/
theorem positive_timeout_sends_parked_monitor :
    Concurrent.Kernel.check (only (.ok Term.true) ·.outcome) 40 (.start {} (stopsAfter .finite "bye")) = true ∧
    Lynx.reachable (stopsAfter .immediate "bye") (.ok Term.true) ∧
    Lynx.reachable (stopsAfter .immediate "noproc") (.ok Term.true) :=
  ⟨by decide_check,
   Lynx.reachable_of_schedule (stopsAfter .immediate "bye") Lynx.Outcome.isTrue (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 50)) fun _ => Lynx.Outcome.eq_of_isTrue,
   Lynx.reachable_of_schedule (stopsAfter .immediate "noproc") Lynx.Outcome.isTrue (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 50)) fun _ => Lynx.Outcome.eq_of_isTrue⟩

/-! ### Senders

A process spawned to keep senders (`SpawnOptions.senders`), as a server
keeping its history is, sees who sent each message it receives. Other
processes see none, so runs differing only by senders are explored once. -/

/-- Receive a message, and send the root the pid that sent it, `timer` for a
timer's, or `[]` when it keeps no senders. -/
private def reportSender : Result :=
  .receive .infinity (fun _ sender _ => some (match sender with
      | .process pid => Term.pid pid
      | .timer => .atom "timer"
      | .untracked => .nil)) fun
    | some sender => do
      let _ ← «send/2» dispatcher (.pid []) sender
      pure .nil
    | none => .ok .nil

/-- Spawn `reportSender`, keeping senders or not, and send it a message. -/
private def askSender (senders : Bool) : Result :=
  .schedule { senders } reportSender fun child => do
    let _ ← «send/2» dispatcher (.pid child) (.atom "hello")
    receiveAny

theorem senders_kept_when_spawned_keeping :
    Concurrent.Kernel.check (only (.ok (.pid [])) ·.outcome) 32 (.start {} (askSender true)) = true := by
  decide_check

theorem senders_dropped_otherwise :
    Concurrent.Kernel.check (only (.ok .nil) ·.outcome) 32 (.start {} (askSender false)) = true := by
  decide_check

/-- A `DOWN` message comes from the process that ended. -/
theorem senders_of_down :
    Concurrent.Kernel.check (only (.ok (.pid [1, 1])) ·.outcome) 32 (.start {} (.schedule { senders := true } (do
      let _ ← «spawn_monitor/1» dispatcher returns
      reportSender) fun _ => receiveAny)) = true := by
  decide_check

/-- A trapped `EXIT` comes from the process that sent the exit signal. -/
theorem senders_of_exit :
    Concurrent.Kernel.check (only (.ok (.pid [])) ·.outcome) 64 (.start {} (.schedule { senders := true } (do
      let _ ← «process_flag/2» dispatcher (.atom "trap_exit") (.atom "true")
      let _ ← «send/2» dispatcher (.pid []) (.atom "ready")
      reportSender) fun child => do
        let _ ← receiveAny
        let _ ← «exit/2» dispatcher (.pid child) (.atom "bye")
        receiveAny)) = true := by
  decide_check

/-- A timer's message comes from a timer, which no process is. -/
theorem senders_of_timer :
    Concurrent.Kernel.check (only (.ok (.atom "timer")) ·.outcome) 64 (.start {} (.schedule { senders := true } (do
      let _ ← Result.get fun env => «send_after/3» dispatcher (.integer 1) (.pid env.currentPid) (.atom "tick")
      reportSender) fun _ => receiveAny)) = true := by
  decide_check

/-! ### Reads and writes of a process's own environment -/

/-- Stores a key, makes a reference, and reads the key back. -/
private def storesThenAllocates : Result := do
  let _ ← «put/2» dispatcher (.atom "key") (.atom "value")
  let _ ← «make_ref/0» dispatcher
  «get/1» dispatcher (.atom "key")

/-- The steps a lone process takes, each with whether it is internal and forced. -/
private def ownSteps : Nat → Concurrent.Kernel.Config Term → List (Bool × Bool)
  | 0, _ => []
  | fuel + 1, config =>
    match config.taggedSteps with
    | [(_, event, next, forced)] => (event matches .internal _, forced) :: ownSteps fuel next
    | _ => []

/-- `put/2` and `make_ref/0` each read and write the environment in one step
(`Concurrent.Kernel.State.read`), forced only when it allocates no reference, and the
stored key is still there to read. -/
theorem environment_write_joins_its_read :
    ownSteps 8 (.running (Concurrent.Kernel.State.initial {}) [([], Concurrent.Kernel.Task.root storesThenAllocates)] none false) =
      [(true, true), (true, false), (true, true), (false, false)] := by
  decide +kernel

theorem environment_write_is_read_back :
    Concurrent.Kernel.check (only (.ok (.atom "value")) ·.outcome) 16 (.start {} storesThenAllocates) = true := by
  decide_check

end LynxTest.Modules.Signals

run_cmd LynxTest.ProofAudit.checkModule `LynxTest.Modules.Signals
