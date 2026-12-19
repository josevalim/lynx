module

import Lynx.Modules.Erlang.erlang
import Lynx
import Lynx.Runner.Elab
-- The reaches search runs the runtime in compiled code, which needs its imports compiled.
meta import Lynx.Modules.Erlang.erlang

/-! Finding a run that ends with an outcome (`Lynx.Concurrent.Kernel.witness`),
for laws over some run. The search skips configurations it found no such run
from, and orders of steps that commute, as checks of every run do. -/

namespace LynxTest.Concurrent.Witness
open Lynx Erlang.erlang

/-- Sends itself `count` messages and returns. -/
private def busy (dispatcher : Dispatcher) : Nat → Result
  | 0 => .ok .nil
  | count + 1 => do
    let me ← «self/0» dispatcher
    let _ ← «send/2» dispatcher me (.integer count)
    busy dispatcher count

private def isDown : Term → Bool
  | .tuple #[.atom "DOWN", _, _, _, _] => true
  | _ => false

/-- A holder that sends itself five messages and returns, and a waiter that
monitors a holder and sends the root `acquired` once its `DOWN` arrives, or
`timeout` once its receive times out first. -/
private def functions : Term.FunTable := [
  { module := "test", name := "holder", arity := 0, entry := .effectful fun dispatcher _ _ => busy dispatcher 5 },
  { module := "test", name := "waiter", arity := 0, entry := .effectful fun dispatcher captures _ =>
      match captures.toList with
      | [holder, root] => do
        let _ ← «monitor/2» dispatcher (.atom "process") holder
        let got ← .receive .finite (fun _ _ message => if isDown message then some message else none) fun
          | some _ => .ok (.atom "acquired")
          | none => .ok (.atom "timeout")
        «send/2» dispatcher root got
      | _ => .error .exhausted }]

private def dispatcher : Dispatcher := Dispatcher.ofTable functions 1

private def child (name : String) (captures : Array Term) : Term := .function false "test" name 0 captures

/-- The root spawns a holder and a waiter for it, and returns what the waiter sends. -/
private def lease : Result := do
  let root ← «self/0» dispatcher
  let holder ← «spawn/1» dispatcher (child "holder" #[])
  let _ ← «spawn/1» dispatcher (child "waiter" #[holder, root])
  .receive .infinity (fun _ _ message => some message) fun
    | some message => .ok message
    | none => .ok .nil

private def exactly (expected : Term) : Outcome Term → Bool
  | .ok actual => expected.identical actual
  | _ => false

private theorem eq_of_exactly {expected : Term} {outcome : Outcome Term}
    (accepted : exactly expected outcome = true) : outcome = .ok expected := by
  cases outcome with
  | ok actual => simp only [exactly] at accepted; rw [Term.eq_of_identical accepted]
  | _ => simp [exactly] at accepted

/-- The waiter's receive may time out before the holder ends. -/
theorem lease_times_out : Lynx.reachable lease (.ok (.atom "timeout")) :=
  Lynx.reachable_of_schedule lease (exactly (.atom "timeout")) (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 1000)) fun _ => eq_of_exactly

/-- The waiter may get its `DOWN` first. The search tries its timeout first,
and after it the holder's steps, in orders that reach the same
configurations. Following one order of the steps that commute, and skipping
the configurations it found no run from already, it finds this run in fewer
than 1000 visits, where following every order takes about 18000
(josevalim/lynx#99). -/
theorem lease_acquires : Lynx.reachable lease (.ok (.atom "acquired")) :=
  Lynx.reachable_of_schedule lease (exactly (.atom "acquired")) (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 1000)) fun _ => eq_of_exactly

-- Once it has followed every run, the search tells that none ends with an outcome.
/--
error: lynx_check found that no run ends in an accepted outcome
-/
#guard_msgs in
example : Lynx.reachable lease (.ok (.atom "released")) :=
  Lynx.reachable_of_schedule lease (exactly (.atom "released")) (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 1000)) fun _ => eq_of_exactly

/-- Counts down to zero, a `partial_fixpoint` that only compiled code computes. -/
private def countdown (n : Nat) : Option Term := if n = 0 then some (.atom "done") else countdown (n - 1)
partial_fixpoint

-- The kernel cannot follow a schedule through a `partial_fixpoint`, and says which one.
/--
error: lynx_check: the kernel cannot follow the schedule compiled code found, as the program calls a function only compiled code computes. It may call `LynxTest.Concurrent.Witness.countdown` which is defined by `partial_fixpoint`. If so, give it a `termination_suffix` with structural recursion.
-/
#guard_msgs in
example : Lynx.reachable (.ok ((countdown 2).getD .nil)) (.ok (.atom "done")) :=
  Lynx.reachable_of_schedule _ (exactly (.atom "done")) (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 1000)) fun _ => eq_of_exactly

end LynxTest.Concurrent.Witness
