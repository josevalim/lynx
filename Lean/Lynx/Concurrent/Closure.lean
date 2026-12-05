module

public import Lynx.Concurrent.Canonical
public import Lynx.Concurrent.Turns
public import Std.Data.HashSet
import all Lynx.Concurrent.Memo
import all Lynx.Concurrent.Canonical

/-! The closure search for laws over any number of moves: explore the
configurations of a program up to renaming their pids and references and up to
the turns their loops have left, until every successor's canonical key is one
already explored.

Each key stands for one configuration, rebuilt from it (`configOf`): its state,
and each task replayed from the root over its history. The search explores
these rebuilt configurations, not the ones it reached, so that every
configuration a run reaches is a renaming of one it explored. For each successor
it checks that the expansion the canonical key comes with renames the key back
to the successor's (`Canonical.canonical`), so the keys are only trusted where
they are checked. Exploring takes every step, as the closure must hold under
each of them.

Loops' turns left are erased in keys to `turnsLeft`, so rebuilt configurations
never run out of turns. -/


namespace Lynx.Concurrent.Closure

-- Keys compare and hash terms as written.
attribute [local instance] Lynx.Term.decEqWritten Lynx.Term.hashableWritten

open Lynx

/-- The configuration a key stands for: its state, and each task replayed from
the root task it started from over its history. -/
def configOf (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (key : Canonical.Key) :
    Option (Config Term × Hist) := do
  let mut tasks := #[]
  let mut hist : Array (PID × PID × List Input × UInt64) := #[]
  for (processId, history?) in key.tasks do
    let some (origin, inputs) := history? | none
    let some root := roots.lookup origin | none
    tasks := tasks.push (processId, replayAll elapsed root inputs)
    -- Histories carry their hash for memo keys, which the search does not use.
    hist := hist.push (processId, origin, inputs, 0)
  return (.running (key.state.state elapsed) tasks.toList key.finished key.exhausted, hist.toList)

/-- The successors of an explored configuration, with their histories. -/
def successors (config : Config Term) (hist : Hist) : List (Config Term × Hist) :=
  match config with
  | .running state tasks _ _ =>
    config.taggedSteps.map fun (key, event, child, _) => (child, hist.step state tasks key event)
  | .start .. => []

/-- The canonical key of a configuration reached with histories `hist`, with
the expansion renaming it back, if the expansion does: the keys the search
trusts are those it checks. -/
def keyOf (config : Config Term) (hist : Hist) : Option Canonical.Key :=
  match config with
  | .running state tasks finished exhausted =>
    let memo := Canonical.Key.ofMemo (MemoKey.of state tasks hist finished exhausted)
    let (canonicalKey, expansion) := Canonical.canonical memo
    if Canonical.rename expansion canonicalKey == Canonical.erase memo then some canonicalKey else none
  | .start .. => none

/-- The first running configuration of a program, and its tasks, the roots
every history starts from. -/
def started (computation : Result Term) (elapsed : PID → Nat → Nat) : Option (Config Term) :=
  let rec go (config : Config Term) : Nat → Option (Config Term)
    | 0 => none
    | fuel + 1 => match config with
      | .running .. => some config
      | .start .. => match config.successors with
        | [(_, next)] => go next fuel
        | _ => none
  go (.start {} computation elapsed) 1000

/-- The keys of a program's closure, found breadth first, exploring the
configuration each key stands for, up to `budget` rounds. -/
def keysFrom (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) :
    Nat → List Canonical.Key → Std.HashSet Canonical.Key → Option (Std.HashSet Canonical.Key)
  | _, [], seen => some seen
  | 0, _, _ => none
  | budget + 1, frontier, seen =>
    let (next, seen) := frontier.foldl (init := ([], seen)) fun (next, seen) key =>
      match configOf elapsed roots key with
      | none => (next, seen)
      | some (config, hist) => (successors config hist).foldl (init := (next, seen)) fun (next, seen) (child, childHist) =>
        match keyOf child childHist with
        | some childKey => if seen.contains childKey then (next, seen) else (childKey :: next, seen.insert childKey)
        | none => (next, seen)
    keysFrom elapsed roots budget next seen

/-- Whether a set of keys is closed for a program: the key of its start is in
it, and for each key, the configuration it stands for is accepted, as is each
successor, none exhausts, and each successor's key is in it. -/
def closedUnder (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (accept : Config Term → Bool)
    (start : Canonical.Key) (keys : Std.HashSet Canonical.Key) : Bool :=
  keys.contains start && keys.toList.all fun key =>
    match configOf elapsed roots key with
    | none => false
    | some (config, hist) => !key.exhausted && accept config && (successors config hist).all fun (child, childHist) =>
      match child with
      | .running _ _ _ exhausted => !exhausted && accept child &&
        match keyOf child childHist with
        | some childKey => keys.contains childKey
        | none => false
      | .start .. => false

/-- Whether the closure search of a program, with `budget` rounds, finds a
closed set of keys whose configurations `accept` holds of. Timers a process
cancels had `time count` milliseconds elapsed, by how many it canceled before,
whichever process it is, as renaming changes which pid the time is asked for. -/
def closed (computation : Result Term) (accept : Config Term → Bool) (budget : Nat)
    (time : Nat → Nat := fun _ => 0) : Bool :=
  let elapsed : PID → Nat → Nat := fun _ count => time count
  match started computation elapsed with
  | some (.running state tasks finished exhausted) =>
    match keyOf (.running state tasks finished exhausted) (Hist.initial tasks) with
    | some start =>
      match keysFrom elapsed tasks budget [start] (({} : Std.HashSet Canonical.Key).insert start) with
      | some keys => closedUnder elapsed tasks accept start keys
      | none => false
    | none => false
  | _ => false

/-- How many keys the closure search of a program finds, for diagnostics. -/
def closureSize (computation : Result Term) (budget : Nat) (elapsed : PID → Nat → Nat := fun _ _ => 0) :
    Option Nat :=
  match started computation elapsed with
  | some (.running state tasks finished exhausted) =>
    match keyOf (.running state tasks finished exhausted) (Hist.initial tasks) with
    | some start => (keysFrom elapsed tasks budget [start] (({} : Std.HashSet Canonical.Key).insert start)).map (·.size)
    | none => none
  | _ => none

/-! ### What a closed set gives

The soundness argument relates every configuration a run reaches to a key of
the closed set. These lemmas read the checker's answer, and carry such a
relation along runs. -/

/-- What `closedUnder` checks of each key: the configuration it stands for
rebuilds, does not exhaust, is accepted, and each of its successors is accepted,
does not exhaust, and has a checked key in the set. -/
structure KeyChecked (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (accept : Config Term → Bool)
    (keys : Std.HashSet Canonical.Key) (key : Canonical.Key) : Prop where
  rebuilds : ∃ config hist, configOf elapsed roots key = some (config, hist) ∧ key.exhausted = false ∧
    accept config = true ∧ ∀ child childHist, (child, childHist) ∈ successors config hist →
      accept child = true ∧ (∃ state tasks finished, child = .running state tasks finished false) ∧
      ∃ childKey, keyOf child childHist = some childKey ∧ childKey ∈ keys

theorem closedUnder_spec {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)}
    {accept : Config Term → Bool} {start : Canonical.Key} {keys : Std.HashSet Canonical.Key}
    (closes : closedUnder elapsed roots accept start keys = true) :
    start ∈ keys ∧ ∀ key ∈ keys, KeyChecked elapsed roots accept keys key := by
  simp only [closedUnder, Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_iff_mem] at closes
  obtain ⟨starts, all⟩ := closes
  refine ⟨starts, fun key mem => ⟨?_⟩⟩
  have := all key (Std.HashSet.mem_toList.mpr mem)
  revert this
  cases configOf elapsed roots key with
  | none => simp
  | some rebuilt =>
    obtain ⟨config, hist⟩ := rebuilt
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
    rintro ⟨⟨exhausted, accepted⟩, children⟩
    refine ⟨config, hist, rfl, exhausted, accepted, fun child childHist mem => ?_⟩
    have := children (child, childHist) mem
    revert this
    cases child with
    | start => simp
    | running state tasks finished exhausted =>
      cases exhausted with
      | true => simp
      | false =>
        simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true]
        rintro ⟨accepted, keyed⟩
        refine ⟨accepted, ⟨state, tasks, finished, rfl⟩, ?_⟩
        revert keyed
        cases keyOf (.running state tasks finished false) childHist with
        | none => simp
        | some childKey => simp [Std.HashSet.contains_iff_mem]

/-- A relation between keys and configurations that the start meets and every
step keeps relates every configuration a run reaches. -/
theorem run_related {α κ : Type} {related : κ → Config α → Prop} {member : κ → Prop}
    (steps : ∀ key config event next, member key → related key config → Step config event next →
      ∃ key', member key' ∧ related key' next)
    {first last : Config α} {events : List Event} (run : Run first events last) (key : κ) (mem : member key)
    (rel : related key first) : ∃ key', member key' ∧ related key' last :=
  run.invariant (invariant := fun config => ∃ key, member key ∧ related key config)
    (fun _ _ _ ⟨_, mem, rel⟩ step => steps _ _ _ _ mem rel step) ⟨key, mem, rel⟩

end Lynx.Concurrent.Closure
