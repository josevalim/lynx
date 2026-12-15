module

import Lynx.Modules.Erlang.erlang
import Lynx
import Lynx.Runner.Elab

/-! `lynx_injected_ghosts_alike`, which proves in the kernel what the closure search
assumes of a program's ghosts (`Lynx.Concurrent.Kernel.Closure.GhostsAlike`). -/

namespace LynxTest.Concurrent.Ghosts
open Lynx Lynx.Concurrent Erlang.erlang Lynx.Concurrent.Kernel

private def receiveAny : Result :=
  .receive .infinity (fun _ _ message => some message) fun
    | some message => .ok message
    | none => .ok .nil

/-- A worker answers every request with `reply`, forever. -/
private def worker (dispatcher : Dispatcher) (reply : Term) : Result :=
  let turn : Term → Result := fun parent => do
    let request ← receiveAny
    let .tuple #[from_, _] := request | .ok .nil
    let _ ← «send/2» dispatcher from_ reply
    .request (.iterate 0 parent) fun _ => .ok .nil
  .request (.iterate 1000 .nil) turn

private def dispatcher : Dispatcher := Dispatcher.ofTable [
  { module := "test", name := "a", arity := 0, entry := .effectful fun dispatcher _ _ =>
      worker dispatcher (.atom "a") },
  { module := "test", name := "b", arity := 0, entry := .effectful fun dispatcher _ _ =>
      worker dispatcher (.atom "b") }] 1

/-- The root spawns two workers, the first with `first` and the second with
`second`, then waits forever. -/
private def spawnsTwo (first second : String) : Result := do
  let _ ← «spawn/1» dispatcher (.function false "test" first 0 #[])
  let _ ← «spawn/1» dispatcher (.function false "test" second 0 #[])
  receiveAny

-- Two workers alike are, in a goal with locals too.
example : Closure.GhostsAlike (spawnsTwo "a" "a") (fun _ => 0) [[1, 2]] := by lynx_injected_ghosts_alike
example (n : Nat) (_ : n = 1) : Closure.GhostsAlike (spawnsTwo "a" "a") (fun _ => 0) [[1, 2]] := by
  lynx_injected_ghosts_alike

/--
error: lynx_injected_ghosts_alike: evaluation finds that the root goes on differently with the pid of a client it spawns, or that two instances of a role start differently
-/
#guard_msgs in
example : Closure.GhostsAlike (spawnsTwo "a" "b") (fun _ => 0) [[1, 2]] := by lynx_injected_ghosts_alike

end LynxTest.Concurrent.Ghosts
