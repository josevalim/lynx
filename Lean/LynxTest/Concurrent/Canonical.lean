module

import Lynx
import Lynx.Modules
import Lynx.Servers.Client
import Std.Data.HashSet
import all Lynx.Concurrent.Memo
import all Lynx.Concurrent.Canonical
-- The checks run the runtime in the interpreter, which needs its compiled code.
meta import Lynx
meta import Lynx.Modules
meta import Lynx.Servers.Client
meta import all Lynx.Concurrent.Memo
meta import all Lynx.Concurrent.Canonical

/-! Canonical keys, over every configuration reachable from programs that
allocate references and spawn processes in racing orders: the renaming each
key comes with gives back its configuration, renamed configurations get the
same key, and keys merge configurations that differ only by their names. -/

namespace LynxTest.Concurrent.Canonical
open Lynx Lynx.Concurrent Lynx.Concurrent.Canonical Erlang.erlang

attribute [local instance] Lynx.Term.decEqWritten Lynx.Term.hashableWritten

private def receiveAny : Result :=
  .receive .infinity (fun _ message => some message) fun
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

/-- The root spawns two workers, allocating references around them, and
receives their replies in either order. -/
private def root : Result := do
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

/-- A client that allocates a reference each turn and drops it, and also
receives a reference from a worker it spawns once. Its turns differ only by
the references it allocated and the moves it has left. -/
private def looping : Servers.Client.Callbacks :=
  { «init/2» := some fun _ _ => do
      let child ← «spawn/1» dispatcher workerFun
      let me ← «self/0» dispatcher
      let held ← «make_ref/0» dispatcher
      let _ ← «send/2» dispatcher child (.tuple #[me, held])
      pure (.tuple #[held, child])
    «step/1» := some fun state => do
      let _ ← «make_ref/0» dispatcher
      pure (.tuple #[.atom "ok", state]) }

/-- An increasing renaming that moves every number but zero. -/
private def spread : Renaming where
  number _ n := if n = 0 then 0 else 2 * n + 1
  increasing _ a b lt := by split <;> split <;> omega
  zero _ := rfl
  count _ n := if n = 0 then 0 else 3 * n + 2
  countIncreasing _ a b lt := by split <;> split <;> omega
  countZero _ := rfl

/-- How many configurations a program reaches, the keys whose renaming does
not give them back, the keys that change when their configuration is renamed,
how many distinct configurations there are with their renamed copies, and how
many canonical keys they have. -/
private def report (program : Result) : Nat × Nat × Nat × Nat × Nat :=
  let keys := keysOf program
  let unexpanded := keys.filter fun key => let (c, ρ) := canonical key; rename ρ c != erase key
  let unstable := keys.filter fun key => (canonical (rename spread key)).1 != (canonical key).1
  let renamed := keys.foldl (init := (∅ : Std.HashSet Canonical.Key)) fun acc key =>
    (acc.insert (erase key)).insert (erase (rename spread key))
  let canonicalKeys := keys.foldl (init := (∅ : Std.HashSet Canonical.Key)) fun acc key =>
    (acc.insert (canonical key).1).insert (canonical (rename spread key)).1
  (keys.size, unexpanded.size, unstable.size, renamed.size, canonicalKeys.size)

private def races := report root
private def loops := report (Servers.Client.run looping (.map []) .nil 4)

-- Every key's renaming gives back its configuration, and renaming a
-- configuration keeps its key.
/-- info: (0, 0, 0, 0) -/
#guard_msgs in
#eval let (_, unexpanded, unstable, _) := races
  let (_, unexpanded', unstable', _) := loops
  (unexpanded, unstable, unexpanded', unstable')

-- Renamed copies are told apart by their names, but not by their keys.
#guard let (reached, _, _, renamed, canonicalKeys) := races
  reached > 50 && renamed > reached && canonicalKeys == reached

-- Turns of a loop that differ only by the references they allocated share keys.
#guard let (reached, _, _, _, canonicalKeys) := loops
  reached > 20 && canonicalKeys < reached

end LynxTest.Concurrent.Canonical
