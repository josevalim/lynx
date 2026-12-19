module

import Lynx.Modules.Erlang.erlang
import Lynx.Modules.Erlang.maps
import Lynx
import LynxTest.Decide
import Lynx.Runner.Elab
-- Hints are computed in the interpreter, which needs the runtime's compiled
-- code, including the private declarations it calls.
meta import Lynx.Modules.Erlang.erlang
meta import Lynx.Modules.Erlang.maps
meta import Lynx
meta import all Lynx.Concurrent.Memo

/-! Checking concurrent programs in the kernel with hints, which compiled code
computes (`Lynx.Concurrent.Kernel.memoHints`): configurations it checked already are
skipped, and wrong hints never make a check accept more. -/

namespace LynxTest.Concurrent.Guided
open Lynx Lynx.Concurrent Erlang.erlang Lynx.Concurrent.Kernel

attribute [local instance] Lynx.Term.decEqWritten Lynx.Term.hashableWritten

private def receiveAny : Result :=
  .receive .infinity (fun _ _ message => some message) fun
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
/-- `lynx_concurrent_kernel` checks with the hints compiled code computes, without warnings. -/
theorem senders_return : check accept 60 (.start {} three fun _ _ => 0) = true := by lynx_concurrent_kernel

/-- Children that send a float to the root. -/
private def floatSenders (root : Term) : Dispatcher := Dispatcher.ofTable [
  { module := "test", name := "sends", arity := 0, entry := .effectful fun dispatcher _ _ => do
      let _ ← «send/2» dispatcher root (.float ⟨false, 1023, 0⟩)
      .ok .nil }] 1

private def threeFloats : Result := do
  let root ← «self/0» dispatcher
  let _ ← «spawn_link/1» (floatSenders root) sends
  let _ ← «spawn_link/1» (floatSenders root) sends
  let _ ← «spawn_link/1» (floatSenders root) sends
  let _ ← receiveAny
  let _ ← receiveAny
  receiveAny

/-- The kernel compares the configurations it skips by their content, floats
included, which it decides by their fields. -/
theorem float_senders_return : check accept 60 (.start {} threeFloats fun _ _ => 0) = true := by
  lynx_concurrent_kernel

/-- The kernel orders timers by their references, as it does once a run has
more than one live. -/
example : (SortBy.insert (·.reference) refBefore (⟨[0, 2], [], .nil, 1⟩ : Timer)
    [⟨[0, 1], [], .nil, 1⟩, ⟨[1, 0, 1], [], .nil, 1⟩]).map (·.reference) == [[0, 1], [0, 2], [1, 0, 1]] := by decide +kernel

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
/-- `lynx_check` checks in the kernel for every time elapsed. -/
theorem canceling_returns : Checked accept 60 canceling := by lynx_check

/-- Accepts no run. -/
private def never (_ : Config Term) : Bool := false

/-- Accepts runs returning `ok`, which some runs of `canceling` do not. -/
private def returnsOk (config : Config Term) : Bool := config.outcome matches .ok (.atom "ok")

/-- Whether plain, memoized and guided checks agree. -/
private def agree (accepts : Config Term → Bool) (computation : Result) : Bool :=
  let config := Config.start {} computation fun _ _ => 0
  let checked := check accepts 60 config
  checkMemo accepts 60 config == checked && checkGuided accepts 60 (memoHints accepts 60 config) config == checked

-- Plain, memoized and guided checks accept and reject the same programs.
#guard [two, three, canceling].all fun program => [accept, never, returnsOk].all fun accepts => agree accepts program
#guard !check never 60 (.start {} three fun _ _ => 0) && !check returnsOk 60 (.start {} canceling fun _ _ => 0)

/-- Both tactics prove the same laws, in the kernel and in compiled code. -/
theorem senders_return_native : check accept 60 (.start {} three fun _ _ => 0) = true := by lynx_concurrent_native
theorem two_return : check accept 60 (.start {} two fun _ _ => 0) = true := by lynx_concurrent_kernel
theorem two_return_native : check accept 60 (.start {} two fun _ _ => 0) = true := by lynx_concurrent_native

-- Compiled code finds a check false before the kernel evaluates it.
/--
error: lynx_check: compiled code finds the check
  check never 60 (Config.start { } three)
false, so the kernel cannot prove it. A run also fails when a loop runs out of the turns the call depth gives it. Increase the depth or use `lynx_counterexample` to get a failing run.
-/
#guard_msgs in
example : check never 60 (.start {} three fun _ _ => 0) = true := by lynx_concurrent_kernel

-- The kernel cannot evaluate a check at a call depth it does not know.
/--
error: lynx_check: the kernel did not evaluate the check to `true`. It is false, or the kernel cannot evaluate it, as when it needs the value of a variable, such as a law's input or the time elapsed when a timer yet to fire is canceled, or calls a function only compiled code runs. A run also fails when a loop runs out of the turns the call depth gives it. Increase the depth or use `lynx_counterexample` to get a failing run.
-/
#guard_msgs in
example (depth : Nat) : check accept depth (.start {} two fun _ _ => 0) = true := by lynx_concurrent_kernel

/-- A program that lists a map's keys, whose order only compiled code computes. -/
private def listsKeys : Result := Result.ofExcept (Erlang.maps.«keys/1» (.map [(.atom "a", .nil)]))

-- The kernel cannot enumerate a map that compiled code enumerates, and says so.
/--
error: lynx_check: compiled code finds the check true, but the kernel did not evaluate it, as the program calls a function only compiled code computes. It may enumerate a map, as `maps:keys/1`, `maps:to_list/1` or `maps:fold/3` do, whose order only compiled code computes. If so, check the law in compiled code with `trust: :native`.
-/
#guard_msgs in
example : check (fun last => match last.outcome with | .ok (.cons (.atom "a") .nil) => true | _ => false) 60
    (.start {} listsKeys fun _ _ => 0) = true := by
  lynx_concurrent_kernel

/-- Walks down to zero, returning `x`, a `partial_fixpoint` whose fixed
parameter `x` does not come first, which Lean defines through `walk.mutual`. -/
private def walk (n : Nat) (x : Term) : Option Term := if n = 0 then some x else walk (n - 1) x
partial_fixpoint

mutual
/-- `ping` and `pong` take turns down to zero, a mutual `partial_fixpoint`. -/
private def ping (n : Nat) : Option Term := if n = 0 then some (.atom "ping") else pong (n - 1)
partial_fixpoint
private def pong (n : Nat) : Option Term := if n = 0 then some (.atom "pong") else ping (n - 1)
partial_fixpoint
end

/-- A program that lists a map's keys and calls `walk` and `ping`. -/
private def computesOnly : Result := do
  let keys ← Result.ofExcept (Erlang.maps.«keys/1» (.map [(.atom "a", .nil)]))
  .ok (.tuple #[keys, (walk 2 .nil).getD .nil, (ping 3).getD .nil])

private def computedOnly (last : Config Term) : Bool :=
  last.outcome matches .ok (.tuple #[.cons (.atom "a") .nil, .nil, .atom "pong"])

-- The kernel cannot evaluate what compiled code finds true for every time
-- elapsed, as no run cancels a timer yet to fire, and says what it may call.
/--
error: lynx_check: compiled code finds the check true, but the kernel did not evaluate it, as the program calls a function only compiled code computes. It may enumerate a map, as `maps:keys/1`, `maps:to_list/1` or `maps:fold/3` do, whose order only compiled code computes, or call `LynxTest.Concurrent.Guided.walk` and `LynxTest.Concurrent.Guided.ping` which are defined by `partial_fixpoint`. If so, check the law in compiled code with `trust: :native`, or give `LynxTest.Concurrent.Guided.walk` and `LynxTest.Concurrent.Guided.ping` a `termination_suffix` with structural recursion.
-/
#guard_msgs in
example : ∀ elapsed, check computedOnly 60 (.start {} computesOnly elapsed) = true := by
  intro elapsed
  lynx_concurrent_kernel

-- Compiled code cannot check at a call depth it does not know.
/--
error: lynx_check: the kernel did not evaluate the check to `true`. Its program may enumerate a map, as `maps:keys/1`, `maps:to_list/1` or `maps:fold/3` do, whose order only compiled code computes, or call `LynxTest.Concurrent.Guided.walk` and `LynxTest.Concurrent.Guided.ping` which are defined by `partial_fixpoint`. If so, check the law in compiled code with `trust: :native`, or give `LynxTest.Concurrent.Guided.walk` and `LynxTest.Concurrent.Guided.ping` a `termination_suffix` with structural recursion. Otherwise, it is false, or the kernel cannot evaluate it, as when it needs the value of a variable, such as a law's input or the time elapsed when a timer yet to fire is canceled, or calls a function only compiled code runs. A run also fails when a loop runs out of the turns the call depth gives it. Increase the depth or use `lynx_counterexample` to get a failing run.
-/
#guard_msgs in
example (depth : Nat) : check computedOnly depth (.start {} computesOnly fun _ _ => 0) = true := by
  lynx_concurrent_kernel

-- A run canceling a timer yet to fire reads the time elapsed, so what compiled
-- code finds with none elapsed may not hold for every time elapsed.
/--
error: lynx_check: the kernel did not evaluate the check to `true`. Its program may call `LynxTest.Concurrent.Guided.walk` which is defined by `partial_fixpoint`. If so, check the law in compiled code with `trust: :native`, or give it a `termination_suffix` with structural recursion. Otherwise, it is false, or the kernel cannot evaluate it, as when it needs the value of a variable, such as a law's input or the time elapsed when a timer yet to fire is canceled, or calls a function only compiled code runs. A run also fails when a loop runs out of the turns the call depth gives it. Increase the depth or use `lynx_counterexample` to get a failing run.
-/
#guard_msgs in
example : ∀ elapsed, check (fun last => accept last && (walk 2 .nil).isSome) 60 (.start {} canceling elapsed) = true := by
  intro elapsed
  lynx_concurrent_kernel

-- Compiled code checks for one elapsed time, so it rejects runs canceling a
-- timer yet to fire (`Checked.uncanceled`), which the kernel checks for every
-- elapsed time (`canceling_returns`).
#guard !check (fun last => accept last && last.uncanceled) 60 (.start {} canceling fun _ _ => 0)

-- Wrong hints never skip a configuration not saved.
example : checkGuided accept 60 (.save 0 [.hit 0, .hit 7, .save 3 [.hit 3]]) (.start {} two fun _ _ => 0) = true := by
  decide_check
example : checkGuided (fun _ => false) 60 (.save 0 [.hit 0, .hit 0]) (.start {} two fun _ _ => 0) = false := by
  decide_check

end LynxTest.Concurrent.Guided
