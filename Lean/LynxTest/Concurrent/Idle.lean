module

import Lynx
import Lynx.Modules
-- The checks run the runtime in the interpreter, which needs its compiled code.
meta import Lynx
meta import Lynx.Modules

/-! A loop that runs out of turns waits forever (`Lynx.Concurrent.Kernel.Loop.idle`)
instead of failing, and is still killed by an exit signal, as any process is. -/

namespace LynxTest.Concurrent.Idle
open Lynx Lynx.Concurrent Erlang.erlang Lynx.Concurrent.Kernel

private def dispatcher : Dispatcher := Dispatcher.ofTable [
  { module := "test", name := "loop", arity := 0, entry := .effectful fun _ _ _ =>
      let turn : Term → Result := fun state => .request (.iterate 0 state) fun _ => .ok .nil
      .request (.iterate 1 .nil) turn }] 1

private def loopFun : Term := .function false "test" "loop" 0 #[]

/-- The configurations every run of a program ends in. -/
private partial def ends (frontier : List (Config Term)) (found : List (Config Term)) : List (Config Term) :=
  match frontier with
  | [] => found
  | config :: rest =>
    match config.successors with
    | [] => ends rest (config :: found)
    | next => ends (next.map (·.2) ++ rest) found

private def endsOf (program : Result) : List (Config Term) :=
  ends [.start {} program fun _ _ => 0] []

private def idleChildren (config : Config Term) : Nat :=
  match config with
  | .running _ tasks _ _ => (tasks.filter (·.2.idle)).length
  | .start .. => 0

/-- A child loops for its turns, then waits forever. -/
private def spawns : Result := do
  let _ ← «spawn/1» dispatcher loopFun
  .ok .nil

#guard let configs := endsOf spawns; !configs.isEmpty && configs.all (idleChildren · == 1)

/-- Killing the child ends it, idle or not. -/
private def kills : Result := do
  let child ← «spawn/1» dispatcher loopFun
  let _ ← «exit/2» dispatcher child (.atom "kill")
  .ok .nil

#guard let configs := endsOf kills; !configs.isEmpty && configs.all (idleChildren · == 0)

end LynxTest.Concurrent.Idle
