module

import Lynx
import Lynx.Modules
import Std.Data.HashSet
import all Lynx.Concurrent.Memo
import all Lynx.Concurrent.Canonical
-- The checks run the runtime in the interpreter, which needs its compiled code.
meta import Lynx
meta import Lynx.Modules
meta import all Lynx.Concurrent.Memo
meta import all Lynx.Concurrent.Canonical

/-! Canonical keys, over every configuration reachable from programs that
allocate references and spawn processes in racing orders: the ranking of each
key passes its check, so the renaming it comes with gives back its
configuration, renamed configurations get the same key, and keys merge
configurations that differ only by their names. -/

namespace LynxTest.Concurrent.Canonical
open Lynx Lynx.Concurrent Lynx.Concurrent.Kernel.Canonical Erlang.erlang Lynx.Concurrent.Kernel

attribute [local instance] Lynx.Term.decEqWritten Lynx.Term.hashableWritten

private def receiveAny : Result :=
  .receive .infinity (fun _ _ message => some message) fun
    | some message => .ok message
    | none => .ok .nil

/-- A worker: takes its parent and a reference, allocates a reference,
monitors its parent, and sends both references back. -/
private def worker (dispatcher : Dispatcher) : Result := do
  let message ← receiveAny
  let .tuple #[parent, reference] := message | .ok .nil
  let own ← «make_ref/0» dispatcher
  let _ ← «monitor/2» dispatcher (.atom "process") parent
  let me ← «self/0» dispatcher
  «send/2» dispatcher parent (.tuple #[me, own, reference])

private def dispatcher : Dispatcher := Dispatcher.ofTable [
  { module := "test", name := "worker", arity := 0, entry := .effectful fun dispatcher _ _ =>
      worker dispatcher }] 1

private def workerFun : Term := .function false "test" "worker" 0 #[]

/-- A process that spawns two workers, allocating references around them,
and receives their replies in either order. -/
private def main (dispatcher : Dispatcher) : Result := do
  let first ← «make_ref/0» dispatcher
  let one ← «spawn/1» dispatcher workerFun
  let two ← «spawn/1» dispatcher workerFun
  let me ← «self/0» dispatcher
  let _ ← «send/2» dispatcher one (.tuple #[me, first])
  let second ← «make_ref/0» dispatcher
  let _ ← «send/2» dispatcher two (.tuple #[me, second])
  let a ← receiveAny
  let b ← receiveAny
  let last ← «make_ref/0» dispatcher
  .ok (.tuple #[a, b, last])

private def mainDispatcher : Dispatcher := Dispatcher.ofTable [
  { module := "test", name := "worker", arity := 0, entry := .effectful fun dispatcher _ _ =>
      worker dispatcher },
  { module := "test", name := "main", arity := 0, entry := .effectful fun dispatcher _ _ =>
      main dispatcher }] 1

/-- The root runs `main` in a process of its own, as keys keep the numbers of
the root's children, which laws name. -/
private def root : Result := do
  let _ ← «spawn/1» mainDispatcher (.function false "test" "main" 0 #[])
  .ok .nil

private abbrev Frontier := List (Config Term × Hist)

/-- Every key reachable from a configuration, exploring every step. -/
private partial def explore (frontier : Frontier) (seen : Std.HashSet (MemoKey Term)) :
    Std.HashSet (MemoKey Term) :=
  if frontier.isEmpty then seen else
  let (next, seen) := frontier.foldl (init := (([] : Frontier), seen)) fun acc (config, hist) =>
    let visit := fun (acc : Frontier × Std.HashSet (MemoKey Term)) (child : Config Term) (hist : Hist) =>
      match child with
      | .running state tasks finished exhausted =>
        let key := MemoKey.of state tasks hist finished exhausted
        if acc.2.contains key then acc else ((child, hist) :: acc.1, acc.2.insert key)
      | .start .. => ((child, hist) :: acc.1, acc.2)
    match config with
    | .running state tasks _ _ =>
      config.taggedSteps.foldl (init := acc) fun acc (key, event, child, _) =>
        visit acc child (hist.step state tasks key event)
    | .start .. =>
      config.successors.foldl (init := acc) fun acc (_, child) =>
        visit acc child (match child with
          | .running _ tasks _ _ => Hist.initial tasks
          | .start .. => hist)
  explore next seen

private def keysOf (program : Result) : Array Canonical.Key :=
  (explore [(.start {} program fun _ _ => 0, [])] {}).toArray.map Key.ofMemo

/-- A loop that allocates a reference each turn and drops it, after spawning a
worker that sends it a reference. As turns never see how many turns are left,
its configurations between turns differ only by the references it allocated
and by those counts. A turn past its last ends it as exhausted. -/
private def looping : Result := do
  let child ← «spawn/1» dispatcher workerFun
  let me ← «self/0» dispatcher
  let held ← «make_ref/0» dispatcher
  let _ ← «send/2» dispatcher child (.tuple #[me, held])
  let turn : Term → Result := fun state => do
    let _ ← «make_ref/0» dispatcher
    .request (.iterate 0 state) fun _ => .ok .nil
  .request (.iterate 4 (.tuple #[held, child])) turn

/-- An increasing renaming that moves every child number but zero, except
the root's children, which keys keep as laws name them. It keeps reference
counts, as keys are stable only under renamings that fit every environment they
hold (`Lynx.Concurrent.Kernel.Renaming.EnvFits`), and these programs hold
environments at every count from zero. -/
private def spread : Renaming where
  number parent n := if parent = [] then n else if n = 0 then 0 else 2 * n + 1
  injective _ a b same := by split at same <;> (try split at same) <;> (try split at same) <;> omega
  zero _ := by split <;> rfl
  count _ n := n
  countIncreasing _ _ _ lt := lt
  countZero _ := rfl

/-- How many configurations a program reaches, the keys the checked ranking
rejects, the keys that change when their configuration is renamed, how many
distinct configurations there are with their renamed copies, and how many
canonical keys they have. -/
private def report (program : Result) : Nat × Nat × Nat × Nat × Nat :=
  let keys := keysOf program
  let canonical := fun key => (canonicalPoints key).map (·.1)
  let rejected := keys.filter fun key => (canonical key).isNone
  let unstable := keys.filter fun key => canonical (rename spread key) != canonical key
  let renamed := keys.foldl (init := (∅ : Std.HashSet Canonical.Key)) fun acc key =>
    (acc.insert (erase key)).insert (erase (rename spread key))
  let canonicalKeys := keys.foldl (init := (∅ : Std.HashSet (Option Canonical.Key))) fun acc key =>
    (acc.insert (canonical key)).insert (canonical (rename spread key))
  (keys.size, rejected.size, unstable.size, renamed.size, canonicalKeys.size)

private def races := report root
private def loops := report looping

-- Every key's ranking is checked, so that its renaming gives back its
-- configuration (`rename_checked`), and renaming a configuration keeps its key.
/-- info: (0, 0, 0, 0) -/
#guard_msgs in
#eval let (_, rejected, unstable, _) := races
  let (_, rejected', unstable', _) := loops
  (rejected, unstable, rejected', unstable')

-- Renamed copies are told apart by their names, but not by their keys.
#guard let (reached, _, _, renamed, canonicalKeys) := races
  reached > 25 && renamed > reached && canonicalKeys == reached

-- Turns of a loop that differ only by the references they allocated share keys.
#guard let (reached, _, _, _, canonicalKeys) := loops
  reached > 20 && canonicalKeys < reached

end LynxTest.Concurrent.Canonical
