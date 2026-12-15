module

import Lynx.Modules.Erlang.erlang
meta import LynxTest.ProofAudit
import Lynx
import LynxTest.Decide
import all Lynx.Term
import all Lynx.Term.DataTypes
import all Lynx.Term.Compare
import all Lynx.Term.Runner
import all Std
import all Init.Data.List.Basic
import all Init.Data.List.Control
import all Init.Data.Ord.String

/-! How the scheduler interleaves processes: blocking, deadlocks, termination and
isolation. -/

namespace LynxTest.Modules.Scheduling
open Lynx Erlang.erlang

/-- These operations make no dynamic calls. -/
private def noFunctions : Dispatcher := Dispatcher.ofTable [] 0

private def receiveBlocking (select : Term → Option β) (next : β → Result) : Result :=
  .receive .infinity (fun _ _ => select) (fun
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

private def handshake : Result := do
  let child ← Result.schedule {} (do
    let _ ← receiveAtom "start"
    «send/2» noFunctions (.pid []) (.atom "done")) (fun pid => .ok (Term.pid pid))
  let _ ← «send/2» noFunctions child (.atom "start")
  receiveAtom "done"

/-- Either process can block first, and both resume with their own state. -/
theorem blocked_processes_resume :
    Result.run handshake {} [.swap [1]] = (.ok (.atom "done"), {}) ∧
    Result.run handshake {} [.current] = (.ok (.atom "done"), {}) := by
  cbv

private def interleavedSends : Result := do
  let _ ← Result.schedule {} («send/2» noFunctions (.pid []) (.atom "child")) (fun pid => .ok (Term.pid pid))
  let _ ← «send/2» noFunctions (.pid []) (.atom "first")
  let _ ← «send/2» noFunctions (.pid []) (.atom "second")
  let first ← receiveAny
  let second ← receiveAny
  let third ← receiveAny
  pure (.tuple #[first, second, third])

/-- Only the choice after the first send changes: the child runs between the
parent's two sends, despite the parent winning the spawn decision. -/
theorem send_is_a_scheduling_boundary :
    (interleavedSends.run {} [.current, .current]).1 =
      .ok (.tuple #[.atom "first", .atom "second", .atom "child"]) ∧
    (interleavedSends.run {} [.current, .swap [1]]).1 =
      .ok (.tuple #[.atom "first", .atom "child", .atom "second"]) := by
  cbv

private def twoSenders : Result := do
  let _ ← Result.schedule {} («send/2» noFunctions (.pid []) (.atom "left")) (fun pid => .ok (Term.pid pid))
  let _ ← Result.schedule {} («send/2» noFunctions (.pid []) (.atom "right")) (fun pid => .ok (Term.pid pid))
  let first ← receiveAny
  let second ← receiveAny
  pure (.tuple #[first, second])

/-- With three processes, swap can select either worker at the same boundary. -/
theorem swap_selects_the_named_process :
    (twoSenders.run {} [.current, .swap [1]]).1 =
      .ok (.tuple #[.atom "left", .atom "right"]) ∧
    (twoSenders.run {} [.current, .swap [2]]).1 =
      .ok (.tuple #[.atom "right", .atom "left"]) := by
  cbv

/-- An unavailable PID choice must not strand runnable processes. -/
theorem invalid_schedule_falls_back :
    (interleavedSends.run {} [.swap [999]]).1 =
      .ok (.tuple #[.atom "first", .atom "second", .atom "child"]) := by cbv

/-- Empty receive blocks, rather than raising or returning a fabricated value. -/
theorem empty_receive_deadlocks : Lynx.sequential receiveAny = .deadlock := by cbv

theorem nonmatching_receive_deadlocks :
    Lynx.sequential (queued [.integer 7] (receiveAtom "wanted")) = .deadlock := by cbv

/-- Whole-tree completion cannot hide a child that is still waiting. -/
theorem blocked_child_prevents_completion :
    Result.run (Result.schedule {} receiveAny (fun _ => .ok (Term.atom "done"))) {} =
      (.deadlock, {}) := by cbv

/-- A receive cannot be recovered by an exception handler when no message matches. -/
theorem blocking_is_not_an_exception :
    Lynx.sequential (tryCatch receiveAny (fun _ => .ok (.atom "caught"))) = .deadlock := by cbv

/-- A selected receive body still raises in the receiving process. -/
theorem receive_body_exception_is_caught :
    Lynx.sequential (do
      let _ ← «send/2» noFunctions (.pid []) (.integer 7)
      tryCatch (receiveBlocking some (fun _ => .error (.error (.atom "failure"))))
        (fun _ => .ok (.atom "caught"))) = .ok (Term.atom "caught") := by cbv

/-- A child finishing first disappears; sending to its old PID creates no state. -/
theorem terminated_child_is_not_revived :
    Result.run (do
      let child ← Result.schedule {} (.ok .nil) (fun pid => .ok (Term.pid pid))
      «send/2» noFunctions child (.atom "ignored")) {} [.swap [1]] =
      (.ok (.atom "ignored"), {}) := by cbv

/-- Root termination also closes its mailbox: a late message neither revives
the root nor blocks the remaining children, in any run. -/
theorem terminated_root_discards_late_messages :
    Lynx.concurrent (Result.schedule {} («send/2» noFunctions (.pid []) (.atom "late"))
      (fun _ => .ok Term.nil)) (.ok Term.nil) :=
  concurrent_of_check _ (fun | .ok .nil => true | _ => false) 16 (.everyElapsed fun _ => by cbv)
    fun result accepted => by split at accepted <;> simp_all

/-- Child exceptions do not become exceptions in the unlinked parent. -/
theorem child_exception_is_isolated :
    Result.run (Result.schedule {} (.error (.error (.atom "failure")))
      (fun _ => .ok (Term.atom "done"))) {} [.swap [1]] =
      (.ok (.atom "done"), {}) := by cbv

private def isolatedDictionaries : Result := do
  let _ ← «put/2» noFunctions (.atom "key") (.atom "parent")
  let child ← Result.schedule {} (do
    let _ ← «put/2» noFunctions (.atom "key") (.atom "child")
    let _ ← receiveAtom "start"
    «send/2» noFunctions (.pid []) (← «get/1» noFunctions (.atom "key"))) (fun pid => .ok (Term.pid pid))
  let _ ← «send/2» noFunctions child (.atom "start")
  let reply ← receiveAny
  let own ← «get/1» noFunctions (.atom "key")
  pure (.tuple #[own, reply])

theorem suspended_processes_keep_their_dictionaries :
    (isolatedDictionaries.run {} [.swap [1]]).1 =
      .ok (.tuple #[.atom "parent", .atom "child"]) := by cbv

private def receiveBoundary : Result := do
  let _ ← Result.schedule {} (do
    let _ ← receiveAtom "start"
    «send/2» noFunctions (.pid []) (.atom "child")) (fun pid => .ok (Term.pid pid))
  let _ ← «send/2» noFunctions (.pid [1]) (.atom "start")
  let _ ← «send/2» noFunctions (.pid []) (.atom "ready")
  let _ ← receiveAtom "ready"
  let _ ← «send/2» noFunctions (.pid []) (.atom "parent")
  receiveAny

theorem successful_receive_is_a_scheduling_boundary :
    (receiveBoundary.run {} []).1 = .ok (.atom "parent") ∧
    (receiveBoundary.run {} [.current, .current, .current, .swap [1]]).1 = .ok (.atom "child") := by
  cbv

/-- Selecting a blocked process falls back without discarding its continuation. -/
theorem waiting_schedule_choice_falls_back :
    Result.run handshake {} [.swap [1], .swap []] =
      (.ok (.atom "done"), {}) := by cbv

/-! Exploring every interleaving proves outcomes for every run, and so for all
scheduler choices, not only for the schedules listed above. -/

theorem handshake_every_run : Lynx.concurrent handshake (.ok (.atom "done")) :=
  concurrent_of_check handshake (fun | .ok (.atom "done") => true | _ => false) 32 (.everyElapsed fun _ => by cbv)
    fun result accepted => by split at accepted <;> simp_all

/-- Both delivery orders are possible, and no other outcome is. -/
theorem two_senders_every_run {events : List Concurrent.Event} {last : Concurrent.Kernel.Config Term}
    {outcome : Outcome Term} (run : Concurrent.Kernel.Run (.start {} twoSenders) events last)
    (terminal : Concurrent.Kernel.Terminal last outcome) :
    outcome = .ok (.tuple #[.atom "left", .atom "right"]) ∨
    outcome = .ok (.tuple #[.atom "right", .atom "left"]) := by
  have checked := Concurrent.Kernel.check_sound (accept := fun last => match last.outcome with
      | .ok (.tuple ⟨[.atom "left", .atom "right"]⟩) => true
      | .ok (.tuple ⟨[.atom "right", .atom "left"]⟩) => true
      | _ => false) (depth := 32) (by decide_check) run terminal.successors_eq_nil
  rw [terminal.outcome_eq] at checked
  split at checked
  · exact .inl rfl
  · exact .inr rfl
  · contradiction

/-- Exploration reaches both delivery orders, so a single order is not provable. -/
theorem two_senders_check_rejects_one_order :
    Concurrent.Kernel.check ((fun
      | .ok (.tuple ⟨[.atom "left", .atom "right"]⟩) => true
      | _ => false) ·.outcome) 32 (.start {} twoSenders) = false := by decide_check

/-- A deadlocked computation cannot have a successful return. -/
theorem deadlock_cannot_accept (computation : Result) (env final : Environment)
    (stuck : computation env = (.deadlock, final)) :
    ¬ ∃ value returnedEnv, computation env = (.ok value, returnedEnv) := by
  rintro ⟨value, returnedEnv, returned⟩
  rw [stuck] at returned
  cases returned

private def sends : Nat → Result
  | 0 => .ok .nil
  | n + 1 => .send [99] .nil (sends n)

/-- Many sends complete: the runner follows steps until none remain, and
`Lynx.Concurrent.Kernel.Config.terminates` shows runs end, so there is no fixed
execution cutoff. -/
theorem many_sends : Lynx.sequential (sends 30) = .ok .nil := by cbv

end LynxTest.Modules.Scheduling

run_cmd LynxTest.ProofAudit.checkModule `LynxTest.Modules.Scheduling
