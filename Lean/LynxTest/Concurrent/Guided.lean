module

import Lynx.Modules.Erlang.erlang
import Lynx
import Lynx.Runner.Elab
-- Hints are computed in the interpreter, which needs the runtime's compiled
-- code, including the private declarations it calls.
meta import Lynx.Modules.Erlang.erlang
meta import Lynx
meta import all Lynx.Concurrent.Memo

/-! Checking concurrent programs in the kernel with hints, which compiled code
computes (`Lynx.Concurrent.memoHints`): configurations it checked already are
skipped, and wrong hints never make a check accept more. -/

namespace LynxTest.Concurrent.Guided
open Lynx Lynx.Concurrent Erlang.erlang

attribute [local instance] Lynx.Term.decEqWritten Lynx.Term.hashableWritten

private def receiveAny : Result :=
  .receive .infinity (fun _ message => some message) fun
    | some message => .ok message
    | none => .ok .nil

private def functions : Term.FunTable := [
  { module := "test", name := "returns", arity := 0, entry := .effectful fun _ _ _ => .ok .nil }]

private def dispatcher : Dispatcher := Dispatcher.ofTable functions 1
private def returns : Term := .function false "test" "returns" 0 #[]

private def accept (config : Config Term) : Bool := config.outcome matches .ok _

private def hits : MemoHint → Nat
  | .explore children | .save _ children => (children.attach.map fun ⟨child, _⟩ => hits child).sum
  | .hit _ => 1

private def sends : Term := .function false "test" "sends" 0 #[]

/-- Children that send `ok` to the root. -/
private def senders (root : Term) : Dispatcher := Dispatcher.ofTable [
  { module := "test", name := "sends", arity := 0, entry := .effectful fun dispatcher _ _ => do
      let _ ← «send/2» dispatcher root (.atom "ok")
      .ok .nil }] 1

/-- The root spawns linked children that each send it `ok`, and receives
them: their steps reach the same configurations in many orders. -/
private def two : Result := do
  let root ← «self/0» dispatcher
  let _ ← «spawn_link/1» (senders root) sends
  let _ ← «spawn_link/1» (senders root) sends
  let _ ← receiveAny
  receiveAny

private def three : Result := do
  let root ← «self/0» dispatcher
  let _ ← «spawn_link/1» (senders root) sends
  let _ ← «spawn_link/1» (senders root) sends
  let _ ← «spawn_link/1» (senders root) sends
  let _ ← receiveAny
  let _ ← receiveAny
  receiveAny

/-- The guided store, counting the configurations it skips. -/
private def counting : Store Term (Memo.Guided Term × Nat) where
  lookup hint key fits s := match Memo.guided.lookup hint key fits s.1 with
    | (some entry, ticket, saved) => (some entry, ticket, (saved, s.2 + 1))
    | (none, ticket, saved) => (none, ticket, (saved, s.2))
  record ticket key entry s := (Memo.guided.record ticket key entry s.1, s.2)
  reset s := (Memo.guided.reset s.1, s.2)

/-- How many configurations the kernel's check skips with the hints compiled
code computes, against how many the hints say it skips. -/
private def skipped (config : Config Term) : Nat × Nat :=
  let hints := memoHints accept 60 config
  ((checkWith counting accept 60 config hints (.empty, 0)).2.2, hits hints)

-- Compiled code skips configurations it checked already, and the kernel skips
-- each one the hints say.
#guard let (done, hinted) := skipped (.start {} three fun _ _ => 0); hinted > 0 && done == hinted

#guard_msgs in
/-- `lynx_kernel` checks with the hints compiled code computes, without warnings. -/
theorem senders_return : check accept 60 (.start {} three fun _ _ => 0) = true := by lynx_kernel

/-- Children that send `ok` once the root canceled a timer yet to fire, whose
reply depends on the time elapsed. -/
private def canceling : Result := do
  let root ← «self/0» dispatcher
  let timer ← «send_after/3» dispatcher (.integer 10) root (.atom "late")
  let left ← «cancel_timer/1» dispatcher timer
  let _ ← «spawn_link/1» (senders root) sends
  let _ ← «spawn_link/1» (senders root) sends
  let _ ← «spawn_link/1» (senders root) sends
  let _ ← receiveAny
  let _ ← receiveAny
  let _ ← receiveAny
  .ok left

-- Skips are hinted only in runs where no timer yet to fire was canceled, as the
-- kernel cannot compare configurations holding the time elapsed, and the
-- kernel skips each one hinted.
#guard let (done, hinted) := skipped (.start {} canceling fun _ _ => 0); done == hinted

#guard_msgs in
/-- `lynx_kernel` checks for every time elapsed. -/
theorem canceling_returns : Checked accept 60 canceling := by lynx_kernel

-- Wrong hints never skip a configuration not saved.
example : checkGuided accept 60 (.save 0 [.hit 0, .hit 7, .save 3 [.hit 3]]) (.start {} two fun _ _ => 0) = true := by
  decide +kernel
example : checkGuided (fun _ => false) 60 (.save 0 [.hit 0, .hit 0]) (.start {} two fun _ _ => 0) = false := by
  decide +kernel

end LynxTest.Concurrent.Guided
