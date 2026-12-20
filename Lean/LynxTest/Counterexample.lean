module

import Lynx
import Lynx.Runner.Elab
import Lynx.Modules.Erlang.erlang
import Lynx.Modules.Erlang.ets
meta import LynxTest.ProofAudit
-- The search runs the runtime in the interpreter, which needs its compiled code.
meta import Lynx.Modules.Erlang.erlang
meta import Lynx.Modules.Erlang.ets
meta import Lynx.Servers.Counterexample

/-! Counterexample search for concurrent checks. -/

namespace LynxTest.Counterexample
open Lynx Erlang.erlang

/-- Receive a queued message, or `timeout` when there is none. -/
private def poll : Result :=
  .receive .immediate (fun _ _ message => some message) fun
    | some message => .ok message
    | none => .ok (.atom "timeout")

/-- A child that sends `hello` to the PID it captured. -/
private def functions : Term.FunTable := [
  { module := "test", name := "greet", arity := 0, entry := .effectful fun dispatcher captures _ =>
      match captures.toList with
      | [parent] => «send/2» dispatcher parent (.atom "hello")
      | _ => .error .exhausted }]

private def dispatcher : Dispatcher := Dispatcher.ofTable functions 1

/-- The parent polls for the child's message, which may not have arrived yet. -/
private def race : Result := do
  let self ← «self/0» dispatcher
  let _ ← «spawn/1» dispatcher (.function false "test" "greet" 0 #[self])
  poll

private def hello : Outcome Term → Bool
  | .ok (.atom "hello") => true
  | _ => false

private def answered : Outcome Term → Bool
  | .ok (.atom "hello") | .ok (.atom "timeout") => true
  | _ => false

/--
error: Found a schedule where the program returns timeout:
  1. <0> spawns <0.1>
  2. <0> times out waiting for a message
  3. <0> exits with normal
  4. <0.1> sends hello to <0>
  5. <0.1> exits with normal
-/
#guard_msgs in
example : Concurrent.Kernel.check (hello ·.outcome) 32 (.start {} race) = true := by
  lynx_counterexample
  cbv

/--
error: Found a schedule where the program returns timeout:
  1. <0> spawns <0.1>
  2. <0> times out waiting for a message
  3. <0> exits with normal
  4. <0.1> sends hello to <0>
  5. <0.1> exits with normal
where elapsed = fun _ _ => 0
-/
#guard_msgs in
example : Concurrent.Kernel.Checked (hello ·.outcome) 32 race := by
  lynx_counterexample
  lynx_check

/-- A loop that takes two turns, then has none left. -/
private def twoTurns : Result :=
  let turn : Term → Result := fun _ => .request (.iterate 0 .nil) fun _ => .ok .nil
  .request (.iterate 2 .nil) turn

-- A process left waiting because its loop ran out of turns is named.
/--
error: Found a schedule where the program leaves <0> blocked, <0> waiting forever as its loop ran out of turns (a server's loop has as many as the call depth):
-/
#guard_msgs in
example : Concurrent.Kernel.check (·.outcome matches .ok _) 32 (.start {} twoTurns) = true := by
  lynx_counterexample
  cbv

/-- A program that returns `false`, whatever the run. -/
private def returnsFalse (_ : Dispatcher) : Result := .ok (.atom "false")

-- A law over some run fails with the search `lynx_check` proves it with.
/--
error: lynx_check found that no run ends in an accepted outcome
-/
#guard_msgs in
example : ∃ depth : Nat, Lynx.reachable (Lynx.apply returnsFalse [] depth) (.ok Term.true) := by
  lynx_counterexample

/-- Locals a tactic introduced are in the search's context. -/
example : ∀ elapsed, Concurrent.Kernel.check (answered ·.outcome) 32 (.start {} race elapsed) = true := by
  intro elapsed
  lynx_counterexample
  lynx_concurrent_kernel

/-- Without a counterexample, a `Checked` goal is left as it is. -/
example : Concurrent.Kernel.Checked (answered ·.outcome) 32 race := by
  lynx_counterexample
  lynx_check

/-- Without a counterexample, the goal is left for the kernel to prove. -/
example : Concurrent.Kernel.check (answered ·.outcome) 32 (.start {} race) = true := by
  lynx_counterexample
  cbv

/--
error: Found a schedule that takes more than 4 steps; increase the depth:
  1. <0> spawns <0.1>
  2. <0> times out waiting for a message
-/
#guard_msgs in
example : Concurrent.Kernel.check (answered ·.outcome) 4 (.start {} race) = true := by
  lynx_counterexample
  cbv

/-- Laws state checks from some call depth on, which the search takes to be zero. -/
private def deep (depth : Nat) : Result := do
  let self ← «self/0» (Dispatcher.ofTable functions depth)
  let _ ← «spawn/1» (Dispatcher.ofTable functions depth) (.function false "test" "greet" 0 #[self])
  poll

/--
error: Found a schedule where the program returns timeout:
  1. <0> spawns <0.1>
  2. <0> times out waiting for a message
  3. <0> exits with normal
  4. <0.1> sends hello to <0>
  5. <0.1> exits with normal
where depth = 0
-/
#guard_msgs in
example (depth : Nat) : Concurrent.Kernel.check (hello ·.outcome) 32 (.start {} (deep (depth + 1))) = true := by
  lynx_counterexample
  sorry

/-- Kernel evaluation proves a check, with the call depth and the time elapsed
when timers are canceled free. -/
example (depth : Nat) (elapsed : PID → Nat → Nat) :
    Concurrent.Kernel.check (answered ·.outcome) 32 (.start {} (deep (depth + 1)) elapsed) = true := by
  lynx_concurrent_kernel

/-- Let-bound locals are unfolded in the auxiliary theorem rather than passed to it. -/
example (depth : Nat) (elapsed : PID → Nat → Nat) :
    let calls := depth + 1
    Concurrent.Kernel.check (answered ·.outcome) 32 (.start {} (deep calls) elapsed) = true := by
  intro calls
  lynx_concurrent_kernel

/-- Kernel evaluation decides Erlang's term comparisons through the public
interface: atoms, numbers, tuples, lists, and maps. -/
example : (match Erlang.erlang.«</2» (.tuple #[.atom "a", .integer 1, .map [(.atom "k", .nil)]])
    (.tuple #[.atom "a", .float ⟨false, 1023, 0⟩, .map [(.atom "k", .cons (.integer 2) .nil)]]) with
    | .ok (.atom "true") => true
    | _ => false) = true := by
  lynx_concurrent_kernel

example : (match Erlang.erlang.«=:=/2» (.map [(.atom "b", .integer 2), (.atom "a", .integer 1)])
    (.map [(.atom "a", .integer 1), (.atom "b", .integer 2)]) with
    | .ok (.atom "true") => true
    | _ => false) = true := by
  lynx_concurrent_kernel

/-- error: lynx_counterexample runs closed programs, but this one depends on [message] -/
#guard_msgs in
example (message : Term) :
    Concurrent.Kernel.check (hello ·.outcome) 32 (.start {} (pure message : Result)) = true := by
  lynx_counterexample
  sorry

/-- Calling a function value at depth 0 does not return; reports say why. -/
private def shallow : Result := do
  let self ← «self/0» dispatcher
  (Dispatcher.ofTable functions 0).call (.function false "test" "greet" 0 #[self]) #[]

/--
error: Found a schedule where the program does not return:
Runs explored did not return because:
  - the depth ran out, as each receive and each call of a function value takes one level; prove the law at a larger depth
-/
#guard_msgs in
example : Concurrent.Kernel.check (hello ·.outcome) 32 (.start {} shallow) = true := by
  lynx_counterexample
  cbv

-- Each search records its reasons again.
/--
error: Found a schedule where the program does not return:
Runs explored did not return because:
  - the depth ran out, as each receive and each call of a function value takes one level; prove the law at a larger depth
-/
#guard_msgs in
example : Concurrent.Kernel.check (hello ·.outcome) 32 (.start {} shallow) = true := by
  lynx_counterexample
  cbv

-- Reports name the cut off functions runs reach.
/--
error: Found a schedule where the program does not return:
Runs explored did not return because:
  - cut off Kernel.inspect/1
-/
#guard_msgs in
example : Concurrent.Kernel.check (hello ·.outcome) 32
    (.start {} (.get fun _ => Result.ofExcept (Except.cutoff "Kernel.inspect/1"))) = true := by
  lynx_counterexample
  cbv

-- Compiled modules record a reason given as a constant each time a call
-- reaches it, not only the first time, which a module that imports
-- `exhaustedBy` would evaluate once if it extracted the call.
private unsafe def reasonsOfNamedTable (_ : Nat) : IO Nat := do
  let options ← Exception.forgetReasons (Term.cons (.atom "named_table") .nil)
  return (← Exception.reasonsAfter (Erlang.ets.«new/2» dispatcher (.atom "t") options)).size

/-- Reasons recorded by reaching a cutoff given as a constant. -/
private unsafe def reasonsOfCutoff (n : Nat) : IO Nat := do
  let n ← Exception.forgetReasons n
  return (← Exception.reasonsAfter ((Except.cutoff "Kernel.inspect/1" : Except Exception Nat), n)).size

/-- info: ([1, 1, 1], [1, 1, 1]) -/
#guard_msgs in
#eval show IO (List Nat × List Nat) from do
  return (← [1, 2, 3].mapM fun n => unsafe reasonsOfNamedTable n,
    ← [1, 2, 3].mapM fun n => unsafe reasonsOfCutoff n)

end LynxTest.Counterexample

-- The theorems lynx_concurrent_kernel adds use only the standard axioms.
run_cmd LynxTest.ProofAudit.checkModule `LynxTest.Counterexample
