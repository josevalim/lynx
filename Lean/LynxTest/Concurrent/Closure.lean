module

import Lynx
import Lynx.Modules
import all Lynx.Concurrent.Closure
-- The checks run the runtime in the interpreter, which needs its compiled code.
meta import Lynx
meta import Lynx.Modules
meta import all Lynx.Concurrent.Closure

/-! The closure search over programs whose runs never repeat a configuration
exactly, as each turn allocates a fresh reference, but repeat one up to
renaming and up to their loops' turns left. -/

namespace LynxTest.Concurrent.Closure
open Lynx Lynx.Concurrent Lynx.Concurrent.Kernel.Closure Erlang.erlang Lynx.Concurrent.Kernel

private def receiveAny : Result :=
  .receive .infinity (fun _ _ message => some message) fun
    | some message => .ok message
    | none => .ok .nil

/-- A worker sends back a fresh reference for each message, forever. -/
private def worker (dispatcher : Dispatcher) : Result :=
  let turn : Term → Result := fun parent => do
    let request ← receiveAny
    let .tuple #[from_, _] := request | .ok .nil
    let fresh ← «make_ref/0» dispatcher
    let _ ← «send/2» dispatcher from_ fresh
    .request (.iterate 0 parent) fun _ => .ok .nil
  .request (.iterate 1000 .nil) turn

private def dispatcher : Dispatcher := Dispatcher.ofTable [
  { module := "test", name := "worker", arity := 0, entry := .effectful fun dispatcher _ _ =>
      worker dispatcher }] 1

private def workerFun : Term := .function false "test" "worker" 0 #[]

/-- The root asks the worker for references forever. -/
private def root : Result := do
  let child ← «spawn/1» dispatcher workerFun
  let turn : Term → Result := fun _ => do
    let me ← «self/0» dispatcher
    let tag ← «make_ref/0» dispatcher
    let _ ← «send/2» dispatcher child (.tuple #[me, tag])
    let _ ← receiveAny
    .request (.iterate 0 .nil) fun _ => .ok .nil
  .request (.iterate 1000 .nil) turn

/-- info: some 26 -/
#guard_msgs in #eval closureSize root 1000

#guard closed root (fun _ => true) 1000
-- The budget counts keys.
#guard closureSize root 26 == some 26 && closureSize root 25 == none

/-- The root spawns three workers, then waits forever. The first two start
fresh, from the root's history as it spawns each (`ghostsFor`), and swapping
them keeps the closure closed. -/
private def threeWorkers : Result := do
  let _ ← «spawn/1» dispatcher workerFun
  let _ ← «spawn/1» dispatcher workerFun
  let _ ← «spawn/1» dispatcher workerFun
  receiveAny

#guard (closureSize threeWorkers 1000 (groups := [[1, 2]])).isSome &&
  closureSize threeWorkers 1000 (groups := [[1, 2]]) == closureSize threeWorkers 1000
#guard closed threeWorkers (fun _ => true) 1000 (groups := [[1, 2]])

/-- A loop that keeps every reference it allocates never closes. -/
private def hoarding : Result :=
  let turn : Term → Result := fun held => do
    let fresh ← «make_ref/0» dispatcher
    .request (.iterate 0 (.cons fresh held)) fun _ => .ok .nil
  .request (.iterate 1000 .nil) turn

#guard closureSize hoarding 100 == none
#guard !closed hoarding (fun _ => true) 100

/-- A loop that fails on its third turn: the search finds the run, which ends
the process with an error, so a check that every process lives rejects it. -/
private def failing : Result :=
  let turn : Term → Result := fun count => match count with
    | .integer 2 => .error (.error (.atom "boom"))
    | .integer n => .request (.iterate 0 (.integer (n + 1))) fun _ => .ok .nil
    | _ => .ok .nil
  .request (.iterate 1000 (.integer 0)) turn

/-- The root process is still running. -/
private def lives : Config Term → Bool
  | .running _ tasks _ _ => tasks.any (·.1 == [])
  | .start .. => true

#guard closureSize failing 100 |>.isSome
#guard !closed failing lives 100

/-- A loop holding a reference it allocated before it started, which gets the
reference each turn allocates as the next turn's argument, and fails if the
two are ever the same, as they never are in OTP. Keys see the reference it
holds only as the one the environment it read allocates next, once later turns
forget theirs. -/
private def holding (spawning : Bool) : Result := do
  -- Without a request first, the reference is allocated before the run starts.
  if spawning then let _ ← «spawn/1» dispatcher workerFun
  let held ← «make_ref/0» dispatcher
  let turn : Term → Result := fun latest => do
    if latest == held then .error (.error (.atom "same")) else
    let fresh ← «make_ref/0» dispatcher
    .request (.iterate 0 fresh) fun _ => .ok .nil
  .request (.iterate 1000 .nil) turn

#guard closed (holding false) lives 100
#guard closed (holding true) lives 100

/-- A process holding a reference only it knows, then monitoring a worker with
the reference after it, which keys see: the two are never the same. -/
private def monitoring : Result := do
  let child ← «spawn/1» dispatcher workerFun
  let held ← «make_ref/0» dispatcher
  let monitor ← «monitor/2» dispatcher (.atom "process") child
  if monitor == held then .error (.error (.atom "same")) else
  .request (.iterate 1000 .nil) fun _ => .request (.iterate 0 .nil) fun _ => .ok .nil

#guard closed monitoring lives 100

end LynxTest.Concurrent.Closure
