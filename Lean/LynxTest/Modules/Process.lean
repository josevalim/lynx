module

import Lynx.Modules.Erlang.erlang
meta import LynxTest.ProofAudit
import Lynx
import all Lynx.Term
import all Lynx.Term.DataTypes
import all Lynx.Term.Compare
import all Lynx.Term.Runner
import all Std
import all Init.Data.List.Basic
import all Init.Data.List.Control
import all Init.Data.Ord.String

/-! References, sending, the dictionary, and receives with guards and timeouts,
within a process. -/

namespace LynxTest.Modules.Process
open Lynx Erlang.erlang

/-- These operations make no dynamic calls. -/
private def noFunctions : Dispatcher := Dispatcher.ofTable [] 0

theorem error_reason (reason arguments : Term) :
    «error/2» reason arguments = .error (.error reason) := by rfl

theorem error_caught (reason arguments : Term) :
    Result.handle (Result.ofExcept («error/2» reason arguments)) (fun
      | .error value => .ok value
      | exception => .error exception) =
      .ok reason := by
  rfl

private def receiveBlocking (select : Term → Option β) (next : β → Result) : Result :=
  .receive .infinity (fun _ => select) (fun
    | some value => next value
    | none => .ok .nil)

private def receiveAny : Result := receiveBlocking some .ok

private def receiveAtom (name : String) : Result :=
  receiveBlocking (fun message => match message with
    | .atom found => if found == name then some message else none
    | _ => none) .ok

/-- Queue messages in the root's mailbox, then run the computation. -/
private def queued (messages : List Term) (computation : Result) : Result :=
  messages.foldr (fun message next => .send [] message next) computation

/-- Consume up to `count` queued messages without blocking, as a list. -/
private def drain : Nat → Result
  | 0 => .ok .nil
  | count + 1 => .receive .immediate (fun _ message => some message) fun
      | some message => do
        let rest ← drain count
        pure (.cons message rest)
      | none => .ok .nil

/-- The computation's value and the messages it leaves in the mailbox. -/
private def leaving (computation : Result) : Result := do
  let value ← computation
  let rest ← drain 8
  pure (.tuple #[value, rest])

private def list (items : List Term) : Term := items.foldr .cons .nil

/-- Allocation changes only the reference counter, for any initial environment. -/
theorem make_ref_preserves_process_state (env : Environment) :
    («make_ref/0» noFunctions) env =
      (.ok (.reference (env.currentPid ++ [env.refCounter + 1])),
        { env with refCounter := env.refCounter + 1 }) := by simp

/-- The process's previously allocated identities lie below the next reference. -/
theorem make_ref_fresh (env : Environment) (previous : Nat)
    (allocated : previous ≤ env.refCounter) :
    Term.reference (env.currentPid ++ [env.refCounter + 1]) ≠
      .reference (env.currentPid ++ [previous]) := by
  intro equal
  simp at equal
  omega

theorem successive_references_are_distinct (env : Environment) :
    (do
      let first ← («make_ref/0» noFunctions)
      let second ← («make_ref/0» noFunctions)
      Result.ofExcept («=:=/2» first second)) env =
    (.ok Term.false, { env with refCounter := env.refCounter + 2 }) := by
  simp [«=:=/2», Nat.add_assoc]

theorem reference_type_guard (input : Term) :
    «is_reference/1» input = .ok Term.true ↔ ∃ id, input = .reference id := by
  cases input <;> simp [«is_reference/1», Term.true, Term.false]

theorem make_ref_is_effectful :
    ¬ Result.IsReadOnly («make_ref/0» noFunctions) ∧ ¬ Result.IsPure («make_ref/0» noFunctions) := by
  constructor
  · intro readOnly
    exact readOnly {}
  · intro pure
    exact (show ¬ Result.IsReadOnly («make_ref/0» noFunctions) from fun readOnly => readOnly {})
      (Result.IsPure.readOnly _ pure)

/-- Dictionary writes must preserve allocation state between calls. -/
theorem dictionary_preserves_reference_counter :
    Result.run (do
      let first ← («make_ref/0» noFunctions)
      let _ ← «put/2» noFunctions (.atom "key") first
      let second ← («make_ref/0» noFunctions)
      pure (Term.tuple #[first, second])) {} =
    (.ok (.tuple #[.reference [1], .reference [2]]), {
      refCounter := 2, pdict := [(.atom "key", .reference [1])] }) := by cbv

private def referenceExchange : Result := do
  let first ← («make_ref/0» noFunctions)
  let _ ← Result.schedule {} (do
    let ref ← («make_ref/0» noFunctions)
    «send/2» noFunctions (.pid []) ref) (fun pid => .ok (Term.pid pid))
  let second ← («make_ref/0» noFunctions)
  let child ← receiveAny
  pure (.tuple #[first, second, child])

/-- Each process allocates references under its own PID, so they are unique
across processes and do not depend on the schedule. -/
theorem references_are_unique_across_processes :
    Result.run referenceExchange {} [.swap [1]] =
      (.ok (.tuple #[.reference [1], .reference [2], .reference [1, 1]]), { refCounter := 2 }) ∧
    Result.run referenceExchange {} [.current] =
      (.ok (.tuple #[.reference [1], .reference [2], .reference [1, 1]]), { refCounter := 2 }) := by
  cbv

/-- Sending returns its argument and appends behind existing messages. -/
theorem send_to_self :
    Lynx.sequential (leaving («send/2» noFunctions (.pid []) (.integer 7))) =
      .ok (.tuple #[.integer 7, list [.integer 7]]) := by cbv

theorem send_rejects_non_pid :
    «send/2» noFunctions (.integer 1) .nil = .error (.error (.atom "badarg")) := by cbv

theorem send_to_missing_pid :
    Lynx.sequential («send/2» noFunctions (.pid [99]) (.integer 7)) = .ok (.integer 7) := by cbv

/-- `send/3` sends as `send/2` does and returns `ok`, whatever local options it is
given, as `noconnect` and `nosuspend` only change sends to other nodes and to
ports. -/
theorem send_with_options_to_self :
    Lynx.sequential (leaving («send/3» noFunctions (.pid []) (.integer 7)
      (list [.atom "noconnect", .atom "nosuspend"]))) =
      .ok (.tuple #[.atom "ok", list [.integer 7]]) := by cbv

/-- Registered names and `{Name, Node}` depend on what is registered and
connected, which is not modeled. -/
theorem send_to_names :
    («send/2» noFunctions (.atom "logger") .nil,
      «send/2» noFunctions (.tuple #[.atom "logger", .atom "nonode@nohost"]) .nil,
      «send/3» noFunctions (.atom "logger") .nil .nil,
      «send/3» noFunctions (.tuple #[.atom "logger", .atom "other@host"]) .nil
        (list [.atom "noconnect"]),
      «send/2» noFunctions (.tuple #[.atom "logger", .integer 1]) .nil) =
      (.error .exhausted, .error .exhausted, .error .exhausted, .error .exhausted,
        .error (.error (.atom "badarg"))) := by cbv

theorem send_with_options_to_missing_pid :
    Lynx.sequential («send/3» noFunctions (.pid [99]) (.integer 7) (list [.atom "noconnect"])) =
      .ok (.atom "ok") := by cbv

/-- Options must be a proper list of known atoms, which OTP checks before the
destination. Priority messages are not modeled, unless another option is invalid. -/
theorem send_options_rejected :
    («send/3» noFunctions (.pid []) .nil (.cons (.atom "noconnect") (.atom "nosuspend")),
      «send/3» noFunctions (.pid []) .nil (list [.atom "noconnect", .atom "unknown"]),
      «send/3» noFunctions (.integer 1) .nil (list [.atom "noconnect"]),
      «send/3» noFunctions (.integer 1) .nil (list [.atom "unknown"]),
      «send/3» noFunctions (.pid []) .nil (list [.atom "priority", .atom "unknown"]),
      «send/3» noFunctions (.pid []) .nil (.cons (.atom "priority") (.atom "noconnect")),
      «send/3» noFunctions (.integer 1) .nil (list [.atom "priority"]),
      «send/3» noFunctions (.pid []) .nil (list [.atom "priority"])) =
      (.error (.error (.atom "badarg")), .error (.error (.atom "badarg")),
        .error (.error (.atom "badarg")), .error (.error (.atom "badarg")),
        .error (.error (.atom "badarg")), .error (.error (.atom "badarg")), .error .exhausted,
        .error .exhausted) := by cbv

/-- A dictionary update must not erase pending messages. -/
theorem dictionary_preserves_mailbox :
    Lynx.sequential (do
      let _ ← «send/2» noFunctions (.pid []) (.integer 7)
      let _ ← «put/2» noFunctions (.atom "key") (.integer 8)
      receiveAny) = .ok (.integer 7) := by cbv

/-- Skip unmatched messages and preserve their order on either side of the match. -/
theorem selective_receive_preserves_unmatched :
    Lynx.sequential (queued [.integer 1, .atom "wanted", .integer 2, .atom "wanted"]
      (leaving (receiveAtom "wanted"))) =
    .ok (.tuple #[.atom "wanted", list [.integer 1, .integer 2, .atom "wanted"]]) := by cbv

/-- Selectors can bind values and encode ordered clauses, not just predicates. -/
theorem receive_bindings_and_clause_priority :
    let computation : Result := receiveBlocking (fun message => match message with
      | .integer n => some (n + 1)
      | _ => some 0) (fun n => .ok (.integer n))
    Lynx.sequential (queued [.integer 7] computation) = .ok (.integer 8) := by cbv

private def receiveTimed (duration : Term) : Result :=
  Result.receiveWith duration (fun _ message => match message with
    | .atom "wanted" => some message
    | _ => none) (fun
      | some value => .ok value
      | none => .ok (.atom "timeout"))

/-- A poll scans past rejected messages and consumes only its first match. -/
theorem zero_timeout_scans_mailbox :
    Lynx.sequential (queued [.integer 1, .atom "wanted", .integer 2]
      (leaving (receiveTimed (.integer 0)))) =
    .ok (.tuple #[.atom "wanted", list [.integer 1, .integer 2]]) := by cbv

theorem zero_timeout_preserves_unmatched :
    Lynx.sequential (queued [.integer 1] (leaving (receiveTimed (.integer 0)))) =
    .ok (.tuple #[.atom "timeout", list [.integer 1]]) := by cbv

theorem infinity_never_expires :
    Result.run (receiveTimed (.atom "infinity")) {} [.timeout []] = (.deadlock, {}) := by cbv

/-- Timeout validation precedes scanning, even with a queued match. -/
theorem timeout_validation_precedes_scan :
    Lynx.sequential (queued [.atom "wanted"]
      (leaving (tryCatch (receiveTimed (.atom "invalid")) fun _ => .ok (.atom "caught")))) =
      .ok (.tuple #[.atom "caught", list [.atom "wanted"]]) ∧
    Lynx.sequential (receiveTimed (.atom "invalid")) = .error (.error (.atom "timeout_value")) ∧
    Lynx.sequential (receiveTimed (.integer (-1))) = .error (.error (.atom "timeout_value")) ∧
    Lynx.sequential (receiveTimed (.integer 4294967296)) =
      .error (.error (.atom "timeout_value")) := by
  repeat' apply And.intro
  all_goals cbv

/-- With no runnable sender, finite receives expire without an execution budget. -/
theorem finite_timeout_progress :
    Lynx.sequential (receiveTimed (.integer 1)) = .ok (.atom "timeout") ∧
    Lynx.sequential (receiveTimed (.integer 10000)) = .ok (.atom "timeout") := by cbv

private def timeoutRace : Result := do
  let _ ← Result.schedule {} («send/2» noFunctions (.pid []) (.atom "wanted")) (fun pid => .ok (Term.pid pid))
  receiveTimed (.integer 10)

/-- Blocking consumes a choice: the same program can receive or time out first. -/
theorem timeout_is_a_scheduler_choice :
    (timeoutRace.run {} [.current, .swap [1]]).1 = .ok (.atom "wanted") ∧
    (timeoutRace.run {} [.current, .timeout []]).1 = .ok (.atom "timeout") := by cbv

/-- Timer choices target waiting children as well as the root process. -/
theorem timeout_can_expire_child :
    Result.run (do
      let _ ← Result.schedule {} (do
        let value ← receiveTimed (.integer 10)
        «send/2» noFunctions (.pid []) value) (fun processId => .ok (Term.pid processId))
      receiveAny) {} [.current, .timeout [1]] = (.ok (.atom "timeout"), {}) := by cbv

/-- A timeout choice cannot discard a matching message already in the queue. -/
theorem queued_match_precedes_timeout_choice :
    ((queued [.atom "wanted"] (receiveTimed (.integer 10))).run {} [.timeout []]).1 =
      .ok (.atom "wanted") := by cbv

/-- Timeout exceptions and bodies remain covered by the receiving caller's handler. -/
theorem timeout_handler_scope :
    Lynx.sequential (tryCatch (receiveTimed (.integer (-1)))
      (fun _ => .ok (.atom "caught"))) = .ok (Term.atom "caught") ∧
    Lynx.sequential (tryCatch
      (Result.receiveWith (.integer 0) (β := Unit) (fun _ _ => none) (fun _ =>
        .error (.error (.atom "failure"))))
      (fun _ => .ok (.atom "caught"))) = .ok (Term.atom "caught") := by cbv

/-- Guard reads use the receiver's state while the scheduler scans other PIDs. -/
private def receiveSelf : Result :=
  Result.receiveWith (.atom "infinity") (fun env message =>
    match Result.toExceptRead (do
      let receiver ← («self/0» noFunctions)
      Result.ofExcept («=:=/2» message receiver)) env (by simp) with
    | .ok (.atom "true") => some message
    | _ => none) (fun reply => .ok (reply.getD .nil))

theorem guard_reads_waiting_child_identity :
    Result.run (do
      let child ← Result.schedule {} (do
        let value ← receiveSelf
        «send/2» noFunctions (.pid []) value) (fun pid => .ok (Term.pid pid))
      let _ ← «send/2» noFunctions child child
      receiveAny) {} [.swap [1]] = (.ok (.pid [1]), {}) := by cbv

private def receiveFalse : Result :=
  Result.receiveWith (.integer 0) (fun env message =>
    match Result.toExceptRead (Result.tryWith (Result.ofExcept («not/1» message))
      Result.ok (fun _ => .ok Term.false)) env
      (by simp (config := { maxDischargeDepth := 64 })) with
    | .ok (.atom "true") => some message
    | _ => none) (fun reply => .ok (reply.getD (.atom "timeout")))

/-- General try catches guard errors; both errors and false guards reject a
message without consuming it, and scanning continues to the next candidate. -/
theorem guard_errors_and_false_preserve_messages :
    Lynx.sequential (queued [.integer 7, .atom "true", .atom "false", .atom "tail"]
      (leaving receiveFalse)) =
    .ok (.tuple #[.atom "false", list [.integer 7, .atom "true", .atom "tail"]]) := by cbv

theorem guard_cannot_perform_process_effects :
    ¬ Result.IsReadOnly («send/2» noFunctions (.pid []) .nil) ∧
    ¬ Result.IsReadOnly («put/2» noFunctions (.atom "key") .nil) := by
  constructor
  · cbv
  · intro readOnly
    exact readOnly {}

theorem try_success_body_is_outside_handler :
    Lynx.sequential (Result.tryWith (.ok (.integer 7))
      (fun value => .error (.throw value)) (fun _ => .ok (Term.atom "caught"))) =
      .error (.throw (.integer 7)) := by cbv

theorem try_handler_exception_propagates :
    Lynx.sequential (Result.tryWith (.error (.error (.atom "protected")) : Result)
      Result.ok (fun _ => .error (.exit (.atom "handler")))) =
      .error (.exit (.atom "handler")) := by cbv

end LynxTest.Modules.Process

run_cmd LynxTest.ProofAudit.checkModule `LynxTest.Modules.Process

run_cmd LynxTest.ProofAudit.checkModule `Lynx.Term.Runner
run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Termination
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Reduction
run_cmd LynxTest.ProofAudit.checkModule `Lynx.Term.DataTypes

run_cmd LynxTest.ProofAudit.checkModule `Lynx.Modules.Erlang.erlang.Exceptions
