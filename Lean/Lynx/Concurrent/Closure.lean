module

public import Lynx.Concurrent
import Lynx.Concurrent.Canonical
import Lynx.Concurrent.Turns
import Std.Data.HashSet
import all Lynx.Concurrent.Memo
import all Lynx.Concurrent.Canonical
import all Lynx.Concurrent.Rename
import all Lynx.Concurrent.Turns
import all Lynx.Concurrent.Sleep
import all Lynx.Concurrent.Diamond
import all Lynx.Concurrent.Confluence
import all Lynx.Concurrent.Elapsed
import all Lynx.Concurrent.Forced
import Lynx.Concurrent.Equivariant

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
they are checked. Exploring takes every step, but for a configuration with a
process's own forced step or forced handling of a signal (`forcedPick`), which
takes that step alone when the key its forced steps stop at is new, was found
later, or stands for a configuration that takes no forced step alone: every
other step commutes with it or absorbs it, and following such steps alone never
comes back to a key. From each successor, the search follows forced steps
(`chain`) and keeps only the key where they stop, which the configurations they
pass reach by forced steps alone (`Chain.pending`).
The search checks each key as it explores it (`visit`), so the keys it ends
with are closed (`explore_spec`).

Loops' turns left are erased in keys to `turnsLeft`, so rebuilt configurations
never run out of turns. -/

namespace Lynx.Concurrent.Closure

universe u v

-- Keys compare and hash terms as written.
attribute [local instance] Lynx.Term.decEqWritten Lynx.Term.hashableWritten

open Lynx

/-- A process a key stands for: its task replayed from the root task it
started from over its history, and the history. -/
def entryOf (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) :
    PID × Option (PID × List Input) → Option ((PID × Task Term) × (PID × PID × List Input × UInt64))
  | (_, none) => none
  | (processId, some (origin, inputs)) => (roots.lookup origin).map fun root =>
    -- Histories carry their hash for memo keys, which the search does not use.
    ((processId, replayAll elapsed root inputs), (processId, origin, inputs, 0))

/-- The configuration a key stands for: its state, and each task replayed from
the root task it started from over its history. -/
def configOf (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (key : Canonical.Key) :
    Option (Config Term × Hist) :=
  (key.tasks.mapM (entryOf elapsed roots)).map fun entries =>
    (.running (key.state.state elapsed) (entries.map (·.1)) key.finished key.exhausted, entries.map (·.2))

/-- The successors of an explored configuration, with their histories. -/
def successors (config : Config Term) (hist : Hist) : List (Config Term × Hist) :=
  match config with
  | .running state tasks _ _ =>
    config.taggedSteps.map fun (key, event, child, _) => (child, hist.step state tasks key event)
  | .start .. => []

/-- An input with the turns a loop has left erased, as keys erase them. -/
def _root_.Lynx.Concurrent.Input.eraseTurns : Input → Input
  | .start _ argument => .start Canonical.turnsLeft argument
  | .turn _ argument | .idle argument => .turn Canonical.turnsLeft argument
  | input => input

/-- Whether an environment is its process's and a renaming fits it. -/
def envFits (ρ : Renaming) (owner : PID) (env : Environment) : Bool :=
  env.currentPid == owner && ρ.count owner (env.refCounter + 1) == ρ.count owner env.refCounter + 1 &&
    ρ.count owner (env.refCounter + 2) == ρ.count owner env.refCounter + 2

/-- Whether a renaming fits every environment a history read, for the process
that read it (`InputsFit`). -/
def inputsFit (ρ : Renaming) (origin : PID) : PID → List Input → Bool
  | owner, [] => owner == origin
  | owner, .child :: rest => inputsFit ρ origin owner.dropLast rest
  | owner, .env view :: rest | owner, .receive view _ :: rest => envFits ρ owner view && inputsFit ρ origin owner rest
  | owner, _ :: rest => inputsFit ρ origin owner rest

/-- Whether points are consecutive from an index on, past which `expandAt` shifts. -/
def shiftsFrom (points : Array Nat) (start : Nat) : Bool :=
  (List.range points.size).all fun index =>
    decide (index < start) || decide (points.size ≤ index + 1) || points.getD (index + 1) 0 == points.getD index 0 + 1

/-- Whether a PID descends from a child a process has yet to spawn. -/
def unborn (processId : PID) (children : Nat) (owner : PID) : Bool :=
  match owner.drop processId.length with
  | child :: _ => processId.isPrefixOf owner && decide (children < child)
  | [] => false

/-- Whether the expansion of `counts` and `numbers` fits a state: each live
process's counters are where its points become consecutive, and no process yet
to be spawned has points. -/
def stateFits (counts numbers : Canonical.Points) (state : StateKey) : Bool :=
  state.processes.all fun (processId, process) => process.exiting.isSome ||
    (shiftsFrom (counts.getD processId #[]) process.refCounter &&
      shiftsFrom (numbers.getD processId #[]) process.children &&
      (counts.keys ++ numbers.keys).all fun owner => !unborn processId process.children owner)

/-- Whether the root's points are consecutive from zero, so that the expansion
leaves the root's children as they are (`expandAt_rootFixed`). -/
def rootFixed (points : Array Nat) : Bool :=
  (List.range points.size).all fun index => points.getD index 0 == index

theorem expandAt_rootFixed {points : Array Nat} (fixed : rootFixed points = true) :
    ∀ index, Canonical.expandAt points index = index := by
  simp only [rootFixed, List.all_eq_true, List.mem_range, beq_iff_eq] at fixed
  have at_ : ∀ index, points.getD index 0 = if index < points.size then index else 0 := by
    intro index
    by_cases inside : index < points.size
    · simp only [inside, ↓reduceIte]; exact fixed index inside
    · simp [Array.getD, inside]
  intro index
  induction index with
  | zero => rfl
  | succ index ih =>
    simp only [Canonical.expandAt, ih, at_]
    split <;> split <;> omega

/-- A key fits the renaming of its expansion: every environment its histories
read (`inputsFit`), its live state (`stateFits`), and the counts of `fixed`,
which it leaves as they are, as it does the root's children. Its histories are
as keys hold them. -/
def keyGuards (counts numbers : Canonical.Points) (fixed : List (PID × Nat)) (key : Canonical.Key) : Bool :=
  let expansion := Canonical.expansion counts numbers
  stateFits counts numbers key.state &&
    key.tasks.all (fun (processId, history?) => match history? with
      | some (origin, inputs) => inputsFit expansion origin processId inputs &&
          inputs.all fun input => input.eraseTurns == input && input != .wait (.choose [])
      | none => false) &&
    (fixed.all fun (owner, upTo) => (List.range (upTo + 1)).all fun n => expansion.count owner n == n) &&
    rootFixed (numbers.getD [] #[])

/-- The canonical key of a configuration reached with histories `hist`, if the
expansion renames it back and fits it (`keyGuards`): the keys the search trusts
are those it checks. -/
def keyOf (fixed : List (PID × Nat)) (config : Config Term) (hist : Hist) : Option Canonical.Key :=
  match config with
  | .running state tasks finished exhausted =>
    let memo := Canonical.Key.ofMemo (MemoKey.of state tasks hist finished exhausted)
    let (canonicalKey, counts, numbers) := Canonical.canonicalPoints memo fixed
    if Canonical.rename (Canonical.expansion counts numbers) canonicalKey == Canonical.erase memo &&
        keyGuards counts numbers fixed canonicalKey then some canonicalKey else none
  | .start .. => none

/-- The first running configuration of a program, and its tasks, the roots
every history starts from, whose loops take `turnsLeft` turns, as many as keys
leave them. -/
def started (computation : Result Term) (elapsed : PID → Nat → Nat) : Option (Config Term) :=
  let rec go (config : Config Term) : Nat → Option (Config Term)
    | 0 => none
    | fuel + 1 => match config with
      | .running .. => some config
      | .start .. => match config.successors with
        | [(_, next)] => go next fuel
        | _ => none
  go (.start {} computation elapsed (some Canonical.turnsLeft)) 1000

/-- Whether the start phase `started` follows reads only environments of the
root, at counters two below `bound` or more: renamings that fix the root's
counts up to `bound` fit each of them. -/
def startsAt (bound : Nat) : Config Term → Nat → Bool
  | _, 0 => false
  | .running .., _ + 1 => true
  | config@(.start env _ _ _), fuel + 1 =>
    env.currentPid == [] && env.refCounter + 2 ≤ bound && match config.successors with
      | [(_, next)] => startsAt bound next fuel
      | _ => false

/-- The counts each process allocated before the run started, up to its
counter and the two it allocates next from an environment it read then: its
first task may hold references to them without any key showing them, so
canonical keys leave them as they are. -/
def fixedOf (state : State) : List (PID × Nat) :=
  state.processes.map fun (processId, process) => (processId, process.refCounter + 2)

/-- Whether a process's latest input is a turn of its loop. A process waiting
forever after its loop ran out of turns has such an input once erased, so a
configuration a key stands for may run a step of it that the configuration
reached, below it, cannot. -/
def atTurn (hist : Hist) : Option PID → Bool
  | some processId => match hist.lookup processId with
    | some (_, .turn .. :: _, _) => true
    | _ => false
  | none => false

/-- Whether a key is a process's own step or its handling of a signal, the
steps the search may take alone. -/
def _root_.Lynx.Concurrent.Key.takenAlone : Key → Bool
  | .own _ | .handle _ => true
  | _ => false

/-- Whether a process's computation asks to choose from no values. -/
def _root_.Lynx.Concurrent.Task.choosesNone {α : Type} (task : Task α) : Bool :=
  match task.computation with
  | .request (.choose []) _ => true
  | _ => false

/-- Whether a process of a configuration asks to choose from no values, which a
process waiting forever may already do in a configuration a key stands for. -/
def choosesNoneAt : Config Term → Option PID → Bool
  | .running _ tasks _ _, some processId => tasks.any fun entry => entry.1 == processId && entry.2.choosesNone
  | _, _ => false

/-- The forced step a configuration a key stands for may take alone: the first
forced step a process takes of its own or handling a signal, whose latest input
is not a turn (`atTurn`), and whose process does not ask to choose from no
values. -/
def forcedPick (config : Config Term) (hist : Hist) : Option (Key × Event × Config Term × Bool) :=
  config.taggedSteps.find? fun step =>
    step.2.2.2 && step.1.takenAlone && !atTurn hist step.1.owner && !choosesNoneAt config step.1.owner

/-- A step of a configuration, with the history after it. -/
def stepped (config : Config Term) (hist : Hist) (step : Key × Event × Config Term × Bool) : Config Term × Hist :=
  match config with
  | .running state tasks _ _ => (step.2.2.1, hist.step state tasks step.1 step.2.1)
  | .start .. => (step.2.2.1, hist)

/-- What the closure search found: the keys found in the current round, and
every key found, each numbered in the order it was found. -/
abbrev Found := List Canonical.Key × Std.HashMap Canonical.Key Nat

/-- How many forced steps the search follows from a successor before keying
where it stopped. -/
def chainSteps : Nat := 64

/-- Follows a successor's forced steps, each as the configuration its key
stands for takes it (`forcedPick`), up to `fuel` of them, and gives where it
stopped, its key, and `true` only when that key's configuration takes no forced
step alone. It fails unless every configuration it passes runs, does not
exhaust, and has a key, which rebuilds unless the fuel ran out there. -/
def chain (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (fixed : List (PID × Nat)) :
    Nat → Config Term × Hist → Option ((Config Term × Hist) × Canonical.Key × Bool)
  | fuel, pair =>
    match pair.1 with
    | .running _ _ _ false =>
      match keyOf fixed pair.1 pair.2 with
      | none => none
      | some key =>
        match fuel with
        | 0 => some (pair, key, false)
        | fuel + 1 =>
          match configOf elapsed roots key with
          | none => none
          | some (config, hist) =>
            match forcedPick config hist with
            | some step => chain elapsed roots fixed fuel (stepped config hist step)
            | none => some (pair, key, true)
    | _ => none

/-- Adds where a successor's chain stopped to the keys found, numbered next if
it is new. The search fails unless that configuration is accepted. -/
def addEnd (accept : Config Term → Bool) (found : Found) (ended : (Config Term × Hist) × Canonical.Key × Bool) :
    Option Found :=
  if accept ended.1.1 then
    some (if found.2.contains ended.2.1 then found else (ended.2.1 :: found.1, found.2.insert ended.2.1 found.2.size))
  else none

/-- Adds a successor of a configuration a key stands for to the keys found,
following its forced steps (`chain`) and adding where it stopped (`addEnd`). -/
def addChild (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (fixed : List (PID × Nat))
    (accept : Config Term → Bool) (found : Option Found) (child : Config Term × Hist) : Option Found :=
  found.bind fun found => (chain elapsed roots fixed chainSteps child).bind (addEnd accept found)

/-- Checks a key found and adds the successors it explores: the configuration
it stands for rebuilds, does not exhaust, is accepted, meets `stuck` if it has
no successors, and its successors are added (`addChild`), or only that of its
forced step (`forcedPick`), when its chain stops at a key that is new, found
after the key's, or whose configuration takes no forced step alone, so that following
forced steps alone never comes back to a key. The search fails when a check
fails. -/
def visit (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (fixed : List (PID × Nat))
    (accept stuck : Config Term → Bool) (found : Option Found) (key : Canonical.Key) : Option Found :=
  found.bind fun (next, seen) =>
    match configOf elapsed roots key with
    | none => none
    | some (config, hist) =>
      if key.exhausted || !accept config || ((successors config hist).isEmpty && !stuck config) then none else
      match forcedPick config hist with
      | some step =>
        match chain elapsed roots fixed chainSteps (stepped config hist step) with
        | some ended =>
          if ended.2.2 || (seen.get? ended.2.1).all ((seen.get? key).getD 0 < ·) then addEnd accept (next, seen) ended
          else (successors config hist).foldl (addChild elapsed roots fixed accept) (some (next, seen))
        | none => none
      | none => (successors config hist).foldl (addChild elapsed roots fixed accept) (some (next, seen))

/-- The keys of a program's closure, found breadth first and each checked as
it is explored (`visit`), giving up once it found more than `budget` keys, or
after as many rounds as its fuel, or when a check fails. -/
def explore (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (fixed : List (PID × Nat))
    (accept stuck : Config Term → Bool) (budget : Nat) :
    Nat → List Canonical.Key → Std.HashMap Canonical.Key Nat → Option (Std.HashMap Canonical.Key Nat)
  | _, [], seen => some seen
  | 0, _, _ => none
  | fuel + 1, frontier, seen =>
    if budget < seen.size then none else
    match frontier.foldl (visit elapsed roots fixed accept stuck) (some ([], seen)) with
    | some (next, seen) => explore elapsed roots fixed accept stuck budget fuel next seen
    | none => none

/-- Whether the closure search of a program, finding at most `budget` keys,
finds a closed set of keys whose configurations `accept` holds of. Timers a process
cancels had `time count` milliseconds elapsed, by how many it canceled before,
whichever process it is, as renaming changes which pid the time is asked for.
Configurations without successors also meet `stuck`. -/
public def closed (computation : Result Term) (accept : Config Term → Bool) (budget : Nat)
    (time : Nat → Nat := fun _ => 0) (stuck : Config Term → Bool := fun _ => true) : Bool :=
  let elapsed : PID → Nat → Nat := fun _ count => time count
  match started computation elapsed with
  | some (.running state tasks finished exhausted) =>
    let fixed := fixedOf state
    -- Renamings keep the root's pid, so the run must start at it.
    fixed.all (·.1 == []) &&
    startsAt ((fixed.lookup []).getD 0) (.start {} computation elapsed (some Canonical.turnsLeft)) 1000 &&
    match keyOf fixed (.running state tasks finished exhausted) (Hist.initial tasks) with
    | some start =>
      (explore elapsed tasks fixed accept stuck budget (budget + 1) [start]
        (({} : Std.HashMap Canonical.Key Nat).insert start 0)).isSome
    | none => false
  | _ => false

/-- How many keys the closure search of a program finds, accepting every
configuration, for diagnostics. It finds none when it exceeds its budget, or a
configuration it reaches does not rebuild, exhausts, or has no key. -/
def closureSize (computation : Result Term) (budget : Nat) (elapsed : PID → Nat → Nat := fun _ _ => 0) :
    Option Nat :=
  match started computation elapsed with
  | some (.running state tasks finished exhausted) =>
    let fixed := fixedOf state
    match keyOf fixed (.running state tasks finished exhausted) (Hist.initial tasks) with
    | some start =>
      (explore elapsed tasks fixed (fun _ => true) (fun _ => true) budget (budget + 1) [start]
        (({} : Std.HashMap Canonical.Key Nat).insert start 0)).map (·.size)
    | none => none
  | _ => none

/-! ### What a closed set gives

The soundness argument relates every configuration a run reaches to one a key
of the closed set covers, through processes' own forced steps and forced
handling of signals (`Pending`).
These lemmas read the checker's answer, and carry such a relation along runs. -/

/-- A successor's forced steps, each as the configuration its key stands for
takes it (`forcedPick`), from the successor to where they stop, which has the
key given: every configuration they pass runs, does not exhaust, and has a key. -/
inductive Chain (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (fixed : List (PID × Nat)) :
    Config Term × Hist → Canonical.Key → Config Term × Hist → Prop
  | stop {pair : Config Term × Hist} {key : Canonical.Key} :
      (∃ state tasks finished, pair.1 = .running state tasks finished false) →
      keyOf fixed pair.1 pair.2 = some key → Chain elapsed roots fixed pair key pair
  | step {pair : Config Term × Hist} {key endKey : Canonical.Key} {config : Config Term} {hist : Hist}
      {picked : Key × Event × Config Term × Bool} {endPair : Config Term × Hist} :
      (∃ state tasks finished, pair.1 = .running state tasks finished false) →
      keyOf fixed pair.1 pair.2 = some key → configOf elapsed roots key = some (config, hist) →
      forcedPick config hist = some picked → Chain elapsed roots fixed (stepped config hist picked) endKey endPair →
      Chain elapsed roots fixed pair endKey endPair

/-- A successor whose forced steps stop at an accepted configuration with a key
in the set. -/
def ChildOk (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (fixed : List (PID × Nat))
    (accept : Config Term → Bool) (keys : Std.HashMap Canonical.Key Nat) (child : Config Term × Hist) : Prop :=
  ∃ endKey endPair, Chain elapsed roots fixed child endKey endPair ∧ accept endPair.1 = true ∧ endKey ∈ keys

/-- What `visit` checks of each key: the configuration it stands for
rebuilds, does not exhaust, is accepted, meets `stuck` if it has no
successors, and either each of its successors is checked (`ChildOk`), or the
forced steps from the successor of its forced step stop at an accepted
configuration whose key is in the set, found after its own, or standing for a
configuration that takes no forced step alone (`forcedPick`). -/
structure KeyChecked (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (fixed : List (PID × Nat))
    (accept stuck : Config Term → Bool)
    (keys : Std.HashMap Canonical.Key Nat) (key : Canonical.Key) : Prop where
  rebuilds : ∃ config hist index, keys.get? key = some index ∧ configOf elapsed roots key = some (config, hist) ∧
    key.exhausted = false ∧ accept config = true ∧ (successors config hist = [] → stuck config = true) ∧
    ((∀ child ∈ successors config hist, ChildOk elapsed roots fixed accept keys child) ∨
      ∃ step, forcedPick config hist = some step ∧ ∃ endKey endPair,
        Chain elapsed roots fixed (stepped config hist step) endKey endPair ∧ accept endPair.1 = true ∧
        endKey ∈ keys ∧ ((∃ index', keys.get? endKey = some index' ∧ index < index') ∨
          ∃ config' hist', configOf elapsed roots endKey = some (config', hist') ∧ forcedPick config' hist' = none))

/-! #### The search's invariants

Keys keep their numbers once found, so what the search checked of a key, and
of a successor, holds of every set of keys it goes on to find. -/

/-- A set of keys found later keeps each key found before, with its number. -/
def Keeps (seen seen' : Std.HashMap Canonical.Key Nat) : Prop :=
  ∀ key index, seen.get? key = some index → seen'.get? key = some index

/-- Each key's number is below how many keys were found. -/
def Numbered (seen : Std.HashMap Canonical.Key Nat) : Prop :=
  ∀ key index, seen.get? key = some index → index < seen.size

theorem Keeps.refl (seen : Std.HashMap Canonical.Key Nat) : Keeps seen seen := fun _ _ found => found

theorem Keeps.trans {seen seen' seen'' : Std.HashMap Canonical.Key Nat} (first : Keeps seen seen')
    (second : Keeps seen' seen'') : Keeps seen seen'' := fun key index found => second key index (first key index found)

theorem mem_of_get? {keys : Std.HashMap Canonical.Key Nat} {key : Canonical.Key} {index : Nat}
    (found : keys.get? key = some index) : key ∈ keys := by
  rw [Std.HashMap.mem_iff_isSome_getElem?, ← Std.HashMap.get?_eq_getElem?, found]
  rfl

theorem get?_of_mem {seen : Std.HashMap Canonical.Key Nat} {key : Canonical.Key} (mem : key ∈ seen) :
    ∃ index, seen.get? key = some index := by
  rw [Std.HashMap.get?_eq_getElem?]
  exact Option.isSome_iff_exists.mp (Std.HashMap.isSome_getElem?_iff_mem.mpr mem)

theorem Keeps.mem {seen seen' : Std.HashMap Canonical.Key Nat} (keeps : Keeps seen seen') {key : Canonical.Key}
    (mem : key ∈ seen) : key ∈ seen' := by
  obtain ⟨index, found⟩ := get?_of_mem mem
  exact mem_of_get? (keeps key index found)

theorem ChildOk.keeps {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : List (PID × Nat)}
    {accept : Config Term → Bool} {keys keys' : Std.HashMap Canonical.Key Nat} {child : Config Term × Hist}
    (keeps : Keeps keys keys') (ok : ChildOk elapsed roots fixed accept keys child) :
    ChildOk elapsed roots fixed accept keys' child := by
  obtain ⟨endKey, endPair, chained, accepted, member⟩ := ok
  exact ⟨endKey, endPair, chained, accepted, keeps.mem member⟩

theorem KeyChecked.keeps {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : List (PID × Nat)}
    {accept stuck : Config Term → Bool} {keys keys' : Std.HashMap Canonical.Key Nat} {key : Canonical.Key}
    (keeps : Keeps keys keys') (checked : KeyChecked elapsed roots fixed accept stuck keys key) :
    KeyChecked elapsed roots fixed accept stuck keys' key := by
  obtain ⟨⟨config, hist, index, found, rebuilt, exhausted, accepted, stops, explored⟩⟩ := checked
  refine ⟨⟨config, hist, index, keeps key index found, rebuilt, exhausted, accepted, stops, ?_⟩⟩
  rcases explored with full | ⟨step, picked, endKey, endPair, chained, accepted', member, later⟩
  · exact .inl fun child mem => (full child mem).keeps keeps
  · refine .inr ⟨step, picked, endKey, endPair, chained, accepted', keeps.mem member, ?_⟩
    rcases later with ⟨index', found', less⟩ | still
    · exact .inl ⟨index', keeps endKey index' found', less⟩
    · exact .inr still

/-- How what the search found grows: every key found keeps its number, the keys
found in the round stay in it, every new key joins the round, the round's keys
stay among those found, and numbers stay below how many keys were found. -/
structure Grows (found found' : Found) : Prop where
  keeps : Keeps found.2 found'.2
  next : ∀ key ∈ found.1, key ∈ found'.1
  new : ∀ key ∈ found'.2, key ∈ found.2 ∨ key ∈ found'.1
  inside : (∀ key ∈ found.1, key ∈ found.2) → ∀ key ∈ found'.1, key ∈ found'.2
  numbered : Numbered found.2 → Numbered found'.2

theorem Grows.refl (found : Found) : Grows found found :=
  ⟨Keeps.refl _, fun _ mem => mem, fun _ mem => .inl mem, fun inside => inside, fun numbered => numbered⟩

theorem Grows.trans {found found' found'' : Found} (first : Grows found found') (second : Grows found' found'') :
    Grows found found'' where
  keeps := first.keeps.trans second.keeps
  next key mem := second.next key (first.next key mem)
  new key mem := by
    rcases second.new key mem with old | fresh
    · rcases first.new key old with older | fresher
      · exact .inl older
      · exact .inr (second.next key fresher)
    · exact .inr fresh
  inside before := second.inside (first.inside before)
  numbered before := second.numbered (first.numbered before)

theorem addChild_none (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (fixed : List (PID × Nat))
    (accept : Config Term → Bool) :
    ∀ children : List (Config Term × Hist), children.foldl (addChild elapsed roots fixed accept) none = none
  | [] => rfl
  | _ :: rest => addChild_none elapsed roots fixed accept rest

/-- Following a successor's forced steps stops where `Chain` says, and at a key
whose configuration takes no forced step when it says so. -/
theorem chain_spec {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : List (PID × Nat)} :
    ∀ {fuel : Nat} {pair : Config Term × Hist} {ended : (Config Term × Hist) × Canonical.Key × Bool},
      chain elapsed roots fixed fuel pair = some ended →
      Chain elapsed roots fixed pair ended.2.1 ended.1 ∧
        (ended.2.2 = true → ∃ config hist, configOf elapsed roots ended.2.1 = some (config, hist) ∧
          forcedPick config hist = none)
  | fuel, (config₀, hist₀), ended, chained => by
    rcases config₀ with _ | ⟨state, tasks, finished, exhausted⟩
    · simp [chain] at chained
    cases exhausted
    case true => simp [chain] at chained
    have running : ∃ state' tasks' finished',
        ((Config.running state tasks finished false, hist₀) : Config Term × Hist).1 =
          .running state' tasks' finished' false := ⟨_, _, _, rfl⟩
    unfold chain at chained
    simp only at chained
    · cases keyed : keyOf fixed (.running state tasks finished false) hist₀ with
      | none => rw [keyed] at chained; cases chained
      | some key =>
        rw [keyed] at chained
        simp only at chained
        cases fuel with
        | zero =>
          simp only [Option.some.injEq] at chained
          subst chained
          exact ⟨.stop running keyed, fun never => by cases never⟩
        | succ fuel =>
          simp only at chained
          cases rebuilt : configOf elapsed roots key with
          | none => rw [rebuilt] at chained; cases chained
          | some rebuiltPair =>
            obtain ⟨config, hist⟩ := rebuiltPair
            rw [rebuilt] at chained
            simp only at chained
            cases picked : forcedPick config hist with
            | none =>
              rw [picked] at chained
              simp only [Option.some.injEq] at chained
              subst chained
              exact ⟨.stop running keyed, fun _ => ⟨config, hist, rebuilt, picked⟩⟩
            | some step =>
              rw [picked] at chained
              obtain ⟨rest, still⟩ := chain_spec chained
              exact ⟨.step running keyed rebuilt picked rest, still⟩

/-- Adding where a chain stopped grows the keys found, with its configuration
accepted, and its key numbered as before, or next if it is new. -/
theorem addEnd_spec {accept : Config Term → Bool} {found found' : Found}
    {ended : (Config Term × Hist) × Canonical.Key × Bool} (added : addEnd accept found ended = some found') :
    Grows found found' ∧ accept ended.1.1 = true ∧ ended.2.1 ∈ found'.2 ∧
      found'.2.get? ended.2.1 = some ((found.2.get? ended.2.1).getD found.2.size) := by
  obtain ⟨next, seen⟩ := found
  obtain ⟨endPair, childKey, natural⟩ := ended
  simp only [addEnd] at added
  split at added
  · rename_i accepted
    simp only [Option.some.injEq] at added
    by_cases known : seen.contains childKey = true
    · simp only [known, ite_true] at added
      subst added
      obtain ⟨index, found⟩ := get?_of_mem (Std.HashMap.contains_iff_mem.mp known)
      exact ⟨Grows.refl _, accepted, Std.HashMap.contains_iff_mem.mp known, by simp only; rw [found]; rfl⟩
    · simp only [Bool.not_eq_true] at known
      simp only [known, Bool.false_eq_true, ite_false] at added
      subst added
      have absent : seen.get? childKey = none := by
        rw [Std.HashMap.get?_eq_getElem?]
        exact Std.HashMap.getElem?_eq_none_of_contains_eq_false known
      have inserted : ∀ key, (seen.insert childKey seen.size).get? key =
          if childKey == key then some seen.size else seen.get? key := by
        intro key
        simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert]
      have size : (seen.insert childKey seen.size).size = seen.size + 1 := by
        rw [Std.HashMap.size_insert]
        split
        · rename_i mem
          rw [← Std.HashMap.contains_iff_mem, known] at mem
          cases mem
        · rfl
      refine ⟨⟨fun key index found => ?_, fun key mem => List.mem_cons_of_mem _ mem, fun key mem => ?_,
        fun inside key mem => ?_, fun numbered key index found => ?_⟩, accepted, Std.HashMap.mem_insert_self, ?_⟩
      · simp only at found ⊢
        rw [inserted]
        by_cases same : childKey = key
        · subst same; rw [absent] at found; cases found
        · simp only [same, beq_iff_eq, ite_false]; exact found
      · rcases Std.HashMap.mem_insert.mp mem with same | old
        · exact .inr (by rw [← beq_iff_eq.mp same]; exact List.mem_cons_self)
        · exact .inl old
      · rcases List.mem_cons.mp mem with rfl | old
        · exact Std.HashMap.mem_insert_self
        · exact Std.HashMap.mem_insert.mpr (.inr (inside key old))
      · simp only at found ⊢
        rw [size]
        rw [inserted] at found
        by_cases same : childKey = key
        · subst same; simp at found; omega
        · simp only [same, beq_iff_eq, ite_false] at found
          have := numbered key index found
          simp only at this
          omega
      · simp only
        rw [inserted, absent]
        simp
  · cases added

/-- Adding a successor grows the keys found, with the successor checked. -/
theorem addChild_spec {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : List (PID × Nat)}
    {accept : Config Term → Bool} {found found' : Found} {child : Config Term × Hist}
    (added : addChild elapsed roots fixed accept (some found) child = some found') :
    Grows found found' ∧ ChildOk elapsed roots fixed accept found'.2 child := by
  simp only [addChild, Option.bind_some] at added
  cases chained : chain elapsed roots fixed chainSteps child with
  | none => rw [chained] at added; cases added
  | some ended =>
    rw [chained] at added
    simp only [Option.bind_some] at added
    obtain ⟨grows, accepted, member, -⟩ := addEnd_spec added
    exact ⟨grows, ended.2.1, ended.1, (chain_spec chained).1, accepted, member⟩

/-- Adding successors grows the keys found, with every successor checked. -/
theorem addChildren_spec {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : List (PID × Nat)}
    {accept : Config Term → Bool} :
    ∀ {children : List (Config Term × Hist)} {found found' : Found},
      children.foldl (addChild elapsed roots fixed accept) (some found) = some found' →
      Grows found found' ∧ ∀ child ∈ children, ChildOk elapsed roots fixed accept found'.2 child
  | [], found, found', added => by
    simp only [List.foldl_nil, Option.some.injEq] at added
    subst added
    exact ⟨Grows.refl _, fun _ mem => by cases mem⟩
  | child :: rest, found, found', added => by
    simp only [List.foldl_cons] at added
    cases first : addChild elapsed roots fixed accept (some found) child with
    | none => rw [first, addChild_none] at added; cases added
    | some found₁ =>
      rw [first] at added
      obtain ⟨grows₁, ok₁⟩ := addChild_spec first
      obtain ⟨grows, oks⟩ := addChildren_spec added
      refine ⟨grows₁.trans grows, fun other mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | inside
      · exact ok₁.keeps grows.keeps
      · exact oks other inside

theorem visit_none (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (fixed : List (PID × Nat))
    (accept stuck : Config Term → Bool) :
    ∀ frontier : List Canonical.Key, frontier.foldl (visit elapsed roots fixed accept stuck) none = none
  | [] => rfl
  | _ :: rest => visit_none elapsed roots fixed accept stuck rest

/-- Visiting a key found grows the keys found, with the key checked. -/
theorem visit_spec {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : List (PID × Nat)}
    {accept stuck : Config Term → Bool} {found found' : Found} {key : Canonical.Key}
    (visited : visit elapsed roots fixed accept stuck (some found) key = some found') (member : key ∈ found.2)
    (numbered : Numbered found.2) :
    Grows found found' ∧ KeyChecked elapsed roots fixed accept stuck found'.2 key := by
  obtain ⟨next, seen⟩ := found
  obtain ⟨index, indexed⟩ := get?_of_mem member
  simp only [visit, Option.bind_some] at visited
  cases rebuilt : configOf elapsed roots key with
  | none => rw [rebuilt] at visited; cases visited
  | some pair =>
  obtain ⟨config, hist⟩ := pair
  rw [rebuilt] at visited
  simp only at visited
  split at visited
  · cases visited
  rename_i good
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, not_or, not_and, Bool.not_eq_false,
    Bool.not_eq_true] at good
  obtain ⟨⟨exhausted, accepted⟩, stops⟩ := good
  have stops' : successors config hist = [] → stuck config = true := fun none => stops (by simp [none])
  have full : (successors config hist).foldl (addChild elapsed roots fixed accept) (some (next, seen)) = some found' →
      Grows (next, seen) found' ∧ KeyChecked elapsed roots fixed accept stuck found'.2 key := fun added => by
    obtain ⟨grows, oks⟩ := addChildren_spec added
    exact ⟨grows, ⟨config, hist, index, grows.keeps key index indexed, rebuilt, exhausted, accepted, stops',
      .inl fun child mem => oks child mem⟩⟩
  cases picked : forcedPick config hist with
  | none => rw [picked] at visited; exact full visited
  | some step =>
    rw [picked] at visited
    simp only at visited
    cases chained : chain elapsed roots fixed chainSteps (stepped config hist step) with
    | none => rw [chained] at visited; cases visited
    | some ended =>
      rw [chained] at visited
      simp only at visited
      obtain ⟨chain', still⟩ := chain_spec chained
      split at visited
      · rename_i later
        obtain ⟨grows, accepted', member', numberedEnd⟩ := addEnd_spec visited
        refine ⟨grows, ⟨config, hist, index, grows.keeps key index indexed, rebuilt, exhausted, accepted, stops',
          .inr ⟨step, picked, ended.2.1, ended.1, chain', accepted', member', ?_⟩⟩⟩
        simp only [Bool.or_eq_true] at later
        rcases later with natural | later
        · exact .inr (still natural)
        · refine .inl ⟨_, numberedEnd, ?_⟩
          simp only at numberedEnd ⊢
          have below := numbered key index indexed
          rw [Std.HashMap.get?_eq_getElem?] at indexed
          simp only [Std.HashMap.get?_eq_getElem?, indexed, Option.getD_some] at later ⊢
          cases foundEnd : seen[ended.2.1]? with
          | none => simpa using below
          | some index' => rw [foundEnd] at later; simpa using later
      · exact full visited

/-- Visiting a round's keys grows the keys found, with each of them checked:
every key found is in the next round, or checked. -/
theorem visits_spec {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : List (PID × Nat)}
    {accept stuck : Config Term → Bool} :
    ∀ {frontier : List Canonical.Key} {found found' : Found},
      frontier.foldl (visit elapsed roots fixed accept stuck) (some found) = some found' →
      (∀ key ∈ frontier, key ∈ found.2) → (∀ key ∈ found.1, key ∈ found.2) → Numbered found.2 →
      (∀ key ∈ found.2, key ∈ frontier ∨ key ∈ found.1 ∨ KeyChecked elapsed roots fixed accept stuck found.2 key) →
      Keeps found.2 found'.2 ∧ (∀ key ∈ found'.1, key ∈ found'.2) ∧ Numbered found'.2 ∧
        ∀ key ∈ found'.2, key ∈ found'.1 ∨ KeyChecked elapsed roots fixed accept stuck found'.2 key
  | [], found, found', visited, _, inside, numbered, covered => by
    simp only [List.foldl_nil, Option.some.injEq] at visited
    subst visited
    refine ⟨Keeps.refl _, inside, numbered, fun key mem => ?_⟩
    rcases covered key mem with never | pending | checked
    · cases never
    · exact .inl pending
    · exact .inr checked
  | key :: rest, found, found', visited, members, inside, numbered, covered => by
    simp only [List.foldl_cons] at visited
    cases first : visit elapsed roots fixed accept stuck (some found) key with
    | none => rw [first, visit_none] at visited; cases visited
    | some found₁ =>
      rw [first] at visited
      obtain ⟨grows, checked⟩ := visit_spec first (members key List.mem_cons_self) numbered
      obtain ⟨keeps, inside', numbered', covered'⟩ := visits_spec visited
        (fun other mem => grows.keeps.mem (members other (List.mem_cons_of_mem _ mem)))
        (grows.inside inside) (grows.numbered numbered) (fun other mem => by
          rcases grows.new other mem with old | pending
          · rcases covered other old with now | waiting | done
            · rcases List.mem_cons.mp now with rfl | later
              · exact .inr (.inr checked)
              · exact .inl later
            · exact .inr (.inl (grows.next other waiting))
            · exact .inr (.inr (done.keeps grows.keeps))
          · exact .inr (.inl pending))
      exact ⟨grows.keeps.trans keeps, inside', numbered', covered'⟩

/-- The keys the search finds keep those found before, and are each checked. -/
theorem explore_spec {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : List (PID × Nat)}
    {accept stuck : Config Term → Bool} {budget : Nat} :
    ∀ {fuel : Nat} {frontier : List Canonical.Key} {seen keys : Std.HashMap Canonical.Key Nat},
      explore elapsed roots fixed accept stuck budget fuel frontier seen = some keys →
      (∀ key ∈ frontier, key ∈ seen) → Numbered seen →
      (∀ key ∈ seen, key ∈ frontier ∨ KeyChecked elapsed roots fixed accept stuck seen key) →
      Keeps seen keys ∧ ∀ key ∈ keys, KeyChecked elapsed roots fixed accept stuck keys key
  | _, [], seen, keys, explored, _, _, covered => by
    simp only [explore, Option.some.injEq] at explored
    subst explored
    refine ⟨Keeps.refl _, fun key mem => ?_⟩
    rcases covered key mem with never | checked
    · cases never
    · exact checked
  | 0, _ :: _, _, _, explored, _, _, _ => by simp [explore] at explored
  | fuel + 1, key :: rest, seen, keys, explored, members, numbered, covered => by
    simp only [explore] at explored
    split at explored
    · cases explored
    split at explored
    · rename_i next seen' visited
      obtain ⟨keeps, inside, numbered', covered'⟩ := visits_spec (found := ([], seen)) visited members
        (fun _ mem => by cases mem) numbered (fun other mem => by
          rcases covered other mem with pending | checked
          · exact .inl pending
          · exact .inr (.inr checked))
      obtain ⟨keeps', checked⟩ := explore_spec explored inside numbered' covered'
      exact ⟨keeps.trans keeps', checked⟩
    · cases explored

/-- The search's start: one key, numbered zero. -/
theorem explore_start {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : List (PID × Nat)}
    {accept stuck : Config Term → Bool} {budget fuel : Nat} {start : Canonical.Key}
    {keys : Std.HashMap Canonical.Key Nat}
    (explored : explore elapsed roots fixed accept stuck budget fuel [start]
      (({} : Std.HashMap Canonical.Key Nat).insert start 0) = some keys) :
    start ∈ keys ∧ ∀ key ∈ keys, KeyChecked elapsed roots fixed accept stuck keys key := by
  have single : ∀ key, (({} : Std.HashMap Canonical.Key Nat).insert start 0).get? key =
      if start == key then some 0 else none := by
    intro key
    simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, Std.HashMap.getElem?_empty]
  have mem : ∀ key, key ∈ ({} : Std.HashMap Canonical.Key Nat).insert start 0 → key = start := by
    intro key inside
    rcases Std.HashMap.mem_insert.mp inside with same | none
    · exact (beq_iff_eq.mp same).symm
    · simp at none
  obtain ⟨keeps, checked⟩ := explore_spec explored
    (fun key inside => by rw [List.mem_singleton.mp inside]; exact Std.HashMap.mem_insert_self)
    (fun key index found => by
      rw [single] at found
      split at found
      · cases found; rw [Std.HashMap.size_insert]; simp
      · cases found)
    (fun key inside => .inl (by rw [mem key inside]; exact List.mem_singleton_self _))
  exact ⟨keeps.mem Std.HashMap.mem_insert_self, checked⟩

/-- A relation between keys and configurations that the start meets and every
step keeps relates every configuration a run reaches. -/
theorem run_related {α κ : Type} {related : κ → Config α → Prop} {member : κ → Prop}
    (steps : ∀ key config event next, member key → related key config → Step config event next →
      ∃ key', member key' ∧ related key' next)
    {first last : Config α} {events : List Event} (run : Run first events last) (key : κ) (mem : member key)
    (rel : related key first) : ∃ key', member key' ∧ related key' last :=
  run.invariant (invariant := fun config => ∃ key, member key ∧ related key config)
    (fun _ _ _ ⟨_, mem, rel⟩ step => steps _ _ _ _ mem rel step) ⟨key, mem, rel⟩

/-! ### Replaying with more turns

A configuration rebuilt from a key replays each process's history with the turns
its loops have left erased (`Canonical.turnsLeft`), a turn with none left read
as a turn, and without waiting for a choice from no values. The process it
rebuilds is above the one that took the history in (`TaskBelow`). -/

/-- A history as keys hold it (`Canonical.key`): turns erased, and without
waiting for a choice from no values. -/
def eraseInputs (inputs : List Input) : List Input :=
  (inputs.filter (· != .wait (.choose []))).map Input.eraseTurns

/-- Keys leave loops some turns. -/
theorem turnsLeft_pos : 0 < Canonical.turnsLeft := Nat.two_pow_pos 30

/-- When a process waits forever, the process above it, rebuilt from its
history, waits for nothing or for a choice from no values, so that handling a
signal resumes neither. -/
def Fresh {α : Type} (task task' : Task α) : Prop :=
  task.WaitsForever → task'.wait = none ∨ ∃ next, task'.wait = some (.choose [], next)

/-- A process below another rebuilt from its history. -/
def Rebuilt {α : Type} (task task' : Task α) : Prop := TaskBelow .positive task task' ∧ Fresh task task'

/-- Processes alike but for their loops are fresh. -/
theorem fresh_of_same {α β : Type} {computation : Result β} {finish : Except Exception β → Option (Except Exception α)}
    {wait : Option (Wait × (Term → Result β))} {loop loop' : Loop β} :
    Fresh (⟨computation, finish, wait, loop⟩ : Task α) ⟨computation, finish, wait, loop'⟩ := by
  intro forever
  cases forever with
  | mk waits => rcases waits with rfl | rfl <;> simp

theorem choosesNone_loop {α β : Type} (computation : Result β) (finish : Except Exception β → Option (Except Exception α))
    (wait : Option (Wait × (Term → Result β))) (loop loop' : Loop β) :
    (⟨computation, finish, wait, loop⟩ : Task α).choosesNone = (⟨computation, finish, wait, loop'⟩ : Task α).choosesNone := by
  cases computation
  case request query next =>
    cases query
    case choose domain => cases domain <;> rfl
    all_goals rfl
  all_goals rfl

theorem choosesNone_of_forever {α : Type} {task : Task α} (forever : task.WaitsForever) : task.choosesNone = true := by
  cases forever
  rfl

/-- Replaying an input but a loop's end into processes alike but for their
loops' turns, when the process takes it in as it is, asks to choose from no
values in the one above when it does in the one below. -/
theorem replay_choosesNone {α β : Type} (elapsed : PID → Nat → Nat) {computation : Result β}
    {finish : Except Exception β → Option (Except Exception α)} {wait : Option (Wait × (Term → Result β))}
    {loop loop' : Loop β} (loops : LoopBelow .positive loop loop') (input : Input) (notIdle : ∀ argument, input ≠ .idle argument)
    (continues : Task.Continues ⟨computation, finish, wait, loop⟩ input)
    (chooses : (Task.replay elapsed ⟨computation, finish, wait, loop⟩ input).choosesNone = true) :
    (Task.replay elapsed ⟨computation, finish, wait, loop'⟩ input.eraseTurns).choosesNone = true := by
  cases input
  case idle argument => exact absurd rfl (notIdle argument)
  case start remaining argument =>
    cases loops <;> cases computation <;> cases wait <;> simp only [Task.replay, Input.eraseTurns] at chooses ⊢ <;>
      first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split <;> first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (revert chooses; split <;> split <;> simp_all) | (simp_all [Task.choosesNone]; done)) | (simp only [Task.replay] at chooses ⊢; first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split at chooses <;> simp_all [Task.choosesNone])) | (rename_i query next; cases query <;> simp only at chooses ⊢ <;> first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses))
  case turn remaining argument =>
    cases loops <;> cases computation <;> cases wait <;> simp only [Task.replay, Input.eraseTurns] at chooses ⊢ <;>
      first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split <;> first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (revert chooses; split <;> split <;> simp_all) | (simp_all [Task.choosesNone]; done)) | (simp only [Task.replay] at chooses ⊢; first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split at chooses <;> simp_all [Task.choosesNone]))
  case reply value =>
    cases wait with
    | some waiting =>
      obtain ⟨w, next⟩ := waiting
      simp only [Task.replay] at chooses ⊢
      first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split <;> first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (revert chooses; split <;> split <;> simp_all) | (simp_all [Task.choosesNone]; done)) | (simp only [Task.replay] at chooses ⊢; first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split at chooses <;> simp_all [Task.choosesNone]))
    | none =>
      cases computation <;> try (first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split <;> first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (revert chooses; split <;> split <;> simp_all) | (simp_all [Task.choosesNone]; done)) | (simp only [Task.replay] at chooses ⊢; first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split at chooses <;> simp_all [Task.choosesNone])))
      rename_i query next
      cases query
      case iterate fuel argument =>
        have notIterating : ¬ loop.Iterating := fun iterating => (continues iterating).1 value rfl
        cases loops <;> simp_all [Loop.Iterating, Task.replay, Input.eraseTurns, Loop.continue]
      all_goals first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split <;> first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (revert chooses; split <;> split <;> simp_all) | (simp_all [Task.choosesNone]; done)) | (simp only [Task.replay] at chooses ⊢; first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split at chooses <;> simp_all [Task.choosesNone]))
  case canceled processId count duration =>
    cases wait with
    | some waiting =>
      obtain ⟨w, next⟩ := waiting
      simp only [Task.replay] at chooses ⊢
      first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split <;> first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (revert chooses; split <;> split <;> simp_all) | (simp_all [Task.choosesNone]; done)) | (simp only [Task.replay] at chooses ⊢; first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split at chooses <;> simp_all [Task.choosesNone]))
    | none =>
      cases computation <;> try (first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split <;> first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (revert chooses; split <;> split <;> simp_all) | (simp_all [Task.choosesNone]; done)) | (simp only [Task.replay] at chooses ⊢; first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split at chooses <;> simp_all [Task.choosesNone])))
      rename_i query next
      cases query
      case iterate fuel argument =>
        have notIterating : ¬ loop.Iterating := fun iterating => (continues iterating).2 processId count duration rfl
        cases loops <;> simp_all [Loop.Iterating, Task.replay, Input.eraseTurns, Loop.continue]
      all_goals first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split <;> first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (revert chooses; split <;> split <;> simp_all) | (simp_all [Task.choosesNone]; done)) | (simp only [Task.replay] at chooses ⊢; first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split at chooses <;> simp_all [Task.choosesNone]))
  all_goals
    cases computation <;> cases wait <;> first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split <;> first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (revert chooses; split <;> split <;> simp_all) | (simp_all [Task.choosesNone]; done)) | (simp only [Task.replay] at chooses ⊢; first | exact chooses | (rw [choosesNone_loop] at chooses; exact chooses) | (split at chooses <;> simp_all [Task.choosesNone]))

/-- Replying to a request of a process with loops alike continues it alike, or
idles a loop out of turns, provided its loop takes no other turn, which a
process takes in as a turn instead (`Task.Continues`). -/
theorem continue_below {α β : Type} {query : Request} {next : Term → Result β}
    {finish : Except Exception β → Option (Except Exception α)} {loop loop' : Loop β}
    (loops : LoopBelow .positive loop loop') (value : Term)
    (turning : ∀ fuel argument, query = .iterate fuel argument → ¬ loop.Turning) :
    Rebuilt
      ⟨(loop.continue query next value).1, finish, none, (loop.continue query next value).2⟩
      ⟨(loop'.continue query next value).1, finish, none, (loop'.continue query next value).2⟩ := by
  cases query
  case iterate fuel argument =>
    have notTurning := turning fuel argument rfl
    cases loops with
    | top => exact absurd trivial notTurning
    | turns body le =>
      rename_i remaining remaining'
      cases remaining with
      | zero => exact ⟨.idle (.inl rfl) (by simp [Loop.continue, Loop.spent]), fun _ => .inl rfl⟩
      | succ => exact absurd trivial notTurning
    | withinNone => exact ⟨.same (.withinSome _), fresh_of_same⟩
    | withinSome remaining =>
      cases remaining with
      | zero => exact ⟨.same (.withinSome _), fresh_of_same⟩
      | succ => exact ⟨.same (.withinSome _), fresh_of_same⟩
  all_goals exact ⟨.same loops, fresh_of_same⟩

/-- `replay_below` for a loop's first turn. -/
private theorem replay_below_start {α : Type} (elapsed : PID → Nat → Nat) {task task' : Task α}
    (below : TaskBelow .positive task task') (remaining : Nat) (argument : Term)
    (settles : task.WaitsForever → (.start remaining argument : Input) = .wait (.choose [])) :
    Rebuilt (task.replay elapsed (.start remaining argument : Input))
      (task'.replay elapsed (Input.start remaining argument).eraseTurns) := by
  cases below with
  | idle waits => cases settles (.mk waits)
  | @same β computation finish wait loop loop' loops =>
    cases loops <;> cases computation <;> cases wait <;> (try (rename_i query _; cases query)) <;>
        simp only [Task.replay, Input.eraseTurns] <;>
        first
          | exact ⟨.same (.top _ _ ‹_›), fresh_of_same⟩
          | exact ⟨.same (.turns _ (fun _ => turnsLeft_pos)), fresh_of_same⟩
          | exact ⟨.same (.turns _ ‹_›), fresh_of_same⟩
          | exact ⟨.same .withinNone, fresh_of_same⟩
          | exact ⟨.same (.withinSome _), fresh_of_same⟩

/-- `replay_below` for a later turn of a loop. -/
private theorem replay_below_turn {α : Type} (elapsed : PID → Nat → Nat) {task task' : Task α}
    (below : TaskBelow .positive task task') (remaining : Nat) (argument : Term)
    (settles : task.WaitsForever → (.turn remaining argument : Input) = .wait (.choose [])) :
    Rebuilt (task.replay elapsed (.turn remaining argument : Input))
      (task'.replay elapsed (Input.turn remaining argument).eraseTurns) := by
  cases below with
  | idle waits => cases settles (.mk waits)
  | @same β computation finish wait loop loop' loops =>
    cases loops <;> cases computation <;> cases wait <;> simp only [Task.replay, Input.eraseTurns] <;>
        first
          | exact ⟨.same (.top _ _ ‹_›), fresh_of_same⟩
          | exact ⟨.same (.turns _ (fun _ => turnsLeft_pos)), fresh_of_same⟩
          | exact ⟨.same (.turns _ ‹_›), fresh_of_same⟩
          | exact ⟨.same .withinNone, fresh_of_same⟩
          | exact ⟨.same (.withinSome _), fresh_of_same⟩

/-- `replay_below` for a request answered by continuing. -/
private theorem replay_below_continued {α : Type} (elapsed : PID → Nat → Nat) {task task' : Task α}
    (below : TaskBelow .positive task task') (staged : Bool)
    (settles : task.WaitsForever → (.continued staged : Input) = .wait (.choose [])) :
    Rebuilt (task.replay elapsed (.continued staged : Input))
      (task'.replay elapsed (Input.continued staged).eraseTurns) := by
  cases below with
  | idle waits => cases settles (.mk waits)
  | @same β computation finish wait loop loop' loops =>
    cases staged <;> cases computation <;> cases wait <;> simp only [Task.replay, Input.eraseTurns] <;>
      exact ⟨.same loops, fresh_of_same⟩

/-- `replay_below` for a turn with none left. -/
private theorem replay_below_idle {α : Type} (elapsed : PID → Nat → Nat) {task task' : Task α}
    (below : TaskBelow .positive task task') (argument : Term)
    (settles : task.WaitsForever → (.idle argument : Input) = .wait (.choose [])) :
    Rebuilt (task.replay elapsed (.idle argument : Input))
      (task'.replay elapsed (Input.idle argument).eraseTurns) := by
  cases below with
  | idle waits => cases settles (.mk waits)
  | @same β computation finish wait loop loop' loops =>
    cases loops <;> cases computation <;> cases wait <;> simp only [Task.replay, Input.eraseTurns] <;>
      first
        | exact ⟨.idle (.inl rfl) (by simp [Loop.spent]), fun _ => .inl rfl⟩
        | exact ⟨.same (.top _ _ ‹_›), fresh_of_same⟩
        | exact ⟨.same .withinNone, fresh_of_same⟩
        | exact ⟨.same (.withinSome _), fresh_of_same⟩

/-- A process above another, replaying an input it takes in as it is, other
than waiting for a choice from no values, with the turns it has left erased,
stays above the other replaying it. -/
theorem replay_below {α : Type} (elapsed : PID → Nat → Nat) {task task' : Task α}
    (below : TaskBelow .positive task task') (input : Input) (notWait : input ≠ .wait (.choose []))
    (settles : task.WaitsForever → input = .wait (.choose [])) (continues : task.Continues input) :
    Rebuilt (task.replay elapsed input) (task'.replay elapsed input.eraseTurns) := by
  cases input
  case start remaining argument => exact replay_below_start elapsed below remaining argument settles
  case turn remaining argument => exact replay_below_turn elapsed below remaining argument settles
  case continued staged => exact replay_below_continued elapsed below staged settles
  case idle argument => exact replay_below_idle elapsed below argument settles
  all_goals cases below with
    | idle waits => exact absurd (settles (.mk waits)) notWait
    | @same β computation finish wait loop loop' loops =>
      cases computation <;> cases wait <;> simp only [Task.replay, Input.eraseTurns]
      all_goals first
        | exact ⟨.same loops, fresh_of_same⟩
        | exact ⟨.same (loops.child id), fresh_of_same⟩
        | (split <;> exact ⟨.same loops, fresh_of_same⟩)
        | (refine continue_below loops _ fun fuel argument same notTurning => ?_
           subst same
           first | exact (continues notTurning.iterating).1 _ rfl | exact (continues notTurning.iterating).2 _ _ _ rfl)

/-- A process waiting forever, starting to wait, stays below what another above
it was. -/
theorem replay_wait_below {α : Type} (elapsed : PID → Nat → Nat) {task task' : Task α}
    (rebuilt : Rebuilt task task') (forever : task.WaitsForever) :
    Rebuilt (task.replay elapsed (.wait (.choose []))) task' := by
  obtain ⟨below, fresh⟩ := rebuilt
  have waiting := fresh forever
  obtain @⟨β, finish, loop, next, wait, waits⟩ := forever
  have result : task'.finish ≍ finish ∧ ∃ c w l, task' = ⟨c, finish, w, l⟩ := by
    cases below <;> exact ⟨.rfl, _, _, _, rfl⟩
  obtain ⟨-, c, w, l, rfl⟩ := result
  rcases waits with rfl | rfl
  · exact ⟨.idle (.inr rfl) below.spent, fun _ => waiting⟩
  · exact ⟨.idle (.inr rfl) below.spent, fun _ => waiting⟩

/-- A process is above itself. -/
theorem TaskBelow.positive_refl {α : Type} : (task : Task α) → TaskBelow .positive task task
  | ⟨_, _, _, .top _⟩ => .same (.top _ _ fun _ => id)
  | ⟨_, _, _, .turns _ body⟩ => .same (.turns body id)
  | ⟨_, _, _, .within none⟩ => .same .withinNone
  | ⟨_, _, _, .within (some _)⟩ => .same (.withinSome _)

/-- A process replaying its history as keys hold it, from a root above its
own, is above the process replaying it as it took it in. -/
theorem replayAll_below {α : Type} (elapsed : PID → Nat → Nat) {root root' : Task α} (rootBelow : Rebuilt root root') :
    ∀ {inputs : List Input}, Settles elapsed root inputs →
      Rebuilt (replayAll elapsed root inputs) (replayAll elapsed root' (eraseInputs inputs))
  | [], _ => rootBelow
  | input :: rest, ⟨settles, waits, continues, forever, _⟩ => by
    have rebuilt := replayAll_below elapsed rootBelow settles
    by_cases same : input = .wait (.choose [])
    · have dropped : eraseInputs (input :: rest) = eraseInputs rest := by
        simp [eraseInputs, same]
      rw [dropped, replayAll_cons, same]
      exact replay_wait_below elapsed rebuilt (forever same)
    · have kept : eraseInputs (input :: rest) = input.eraseTurns :: eraseInputs rest := by
        simp [eraseInputs, same]
      rw [kept, replayAll_cons, replayAll_cons]
      exact replay_below elapsed rebuilt.1 input same waits continues

/-! ### Rebuilding renamed

A key renamed by a renaming that fits it rebuilds to the configuration rebuilt
from the key, renamed: each history replays alike (`replayAll_rename`). -/

/-- An input renamed, as keys rename them. -/
def renameInput (ρ : Renaming) (input : Input) : Input := Id.run (Canonical.input (Canonical.ofRenaming ρ) input)

/-- What replaying an input needs of a renaming: the environment it reads is
the process's, and the renaming fits it. -/
def InputFits (ρ : Renaming) (owner : PID) : Input → Prop
  | .env view | .receive view _ => view.currentPid = owner ∧ ρ.EnvFits owner view
  | _ => True

/-- Renaming an environment read renames it by its process's map. -/
theorem renameInput_env (ρ : Renaming) (view : Environment) :
    renameInput ρ (.env view) = .env (ρ.envOf view.currentPid view) :=
  congrArg Input.env (Canonical.environment_ofRenaming ρ view)

/-- Renaming a received message renames the environment and the message. -/
theorem renameInput_receive (ρ : Renaming) (view : Environment) (message : Term) :
    renameInput ρ (.receive view message) = .receive (ρ.envOf view.currentPid view) (message.rename ρ) := by
  show Input.receive (Id.run (Canonical.environment _ view)) (Id.run (Canonical.term _ message)) = _
  rw [Canonical.environment_ofRenaming, Canonical.term_ofRenaming]

/-- Renaming a reply renames its value. -/
theorem renameInput_reply (ρ : Renaming) (value : Term) : renameInput ρ (.reply value) = .reply (value.rename ρ) :=
  congrArg Input.reply (Canonical.term_ofRenaming ρ value)

/-- Renaming what a process waits for. -/
theorem renameInput_wait (ρ : Renaming) (w : Wait) : renameInput ρ (.wait w) = .wait (ρ.wait w) :=
  congrArg Input.wait (Canonical.wait_ofRenaming ρ w)

/-- Renaming a spawn renames the child. -/
theorem renameInput_spawn (ρ : Renaming) (child : PID) : renameInput ρ (.spawn child) = .spawn (ρ.name child) := rfl

/-- Renaming a loop's first turn erases its turns left. -/
theorem renameInput_start (ρ : Renaming) (remaining : Nat) (argument : Term) :
    renameInput ρ (.start remaining argument) = .start Canonical.turnsLeft (argument.rename ρ) :=
  congrArg (Input.start _) (Canonical.term_ofRenaming ρ argument)

/-- Renaming a later turn erases its turns left. -/
theorem renameInput_turn (ρ : Renaming) (remaining : Nat) (argument : Term) :
    renameInput ρ (.turn remaining argument) = .turn Canonical.turnsLeft (argument.rename ρ) :=
  congrArg (Input.turn _) (Canonical.term_ofRenaming ρ argument)

/-- Renaming a turn with none left reads it as a turn. -/
theorem renameInput_idle (ρ : Renaming) (argument : Term) :
    renameInput ρ (.idle argument) = .turn Canonical.turnsLeft (argument.rename ρ) :=
  congrArg (Input.turn _) (Canonical.term_ofRenaming ρ argument)

/-- Renaming a canceled timer's reply renames its process. -/
theorem renameInput_canceled (ρ : Renaming) (processId : PID) (count duration : Nat) :
    renameInput ρ (.canceled processId count duration) = .canceled (ρ.name processId) count duration := rfl

/-- A process replaying an input other than a spawned child's first, renamed,
stays related to the process replaying it, renamed. -/
theorem replay_rename (elapsed : PID → Nat → Nat) (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count) (ρ : Renaming) {owner : PID} {task task' : Task Term}
    (renamed : TaskRenamed ρ owner (ResultRenamed.Same ρ) task task') (input : Input) (notChild : input ≠ .child)
    (erased : input.eraseTurns = input) (fits : InputFits ρ owner input) :
    TaskRenamed ρ owner (ResultRenamed.Same ρ) (task.replay elapsed input)
      (task'.replay elapsed (renameInput ρ input)) := by
  have renamed₀ := renamed
  rcases task with @⟨β, computation, finish, wait, loop⟩
  rcases task' with @⟨β', computation', finish', wait', loop'⟩
  unfold TaskRenamed at renamed
  obtain ⟨related, computes, finishes, waits, loops⟩ := renamed
  simp only at computes finishes waits loops
  cases input
  case child => exact absurd rfl notChild
  case continued staged =>
    have same : renameInput ρ (.continued staged) = .continued staged := rfl
    rw [same]
    cases waits with
    | some => cases computes <;> cases loops <;> exact renamed₀
    | none =>
      cases computes with
      | request queries nexts =>
        rename_i query query' next next'
        have replies : query'.stagedReply = query.stagedReply.rename ρ := by
          cases query <;> cases query' <;> simp_all [Renaming.RequestRenamed, Renaming.request,
            Request.stagedReply, Term.rename, Term.mapNames]
        cases staged
        · exact ⟨related, .error .exhausted, finishes, .none, loops⟩
        · refine ⟨related, .request rfl fun _ => ?_, finishes, .none, loops⟩
          rw [replies]
          exact nexts _
      | _ => cases loops <;> exact renamed₀
  case idle => simp [Input.eraseTurns] at erased
  case env view =>
    obtain ⟨owned, envFits⟩ := fits
    subst owned
    rw [renameInput_env]
    cases waits with
    | some => cases computes <;> cases loops <;> exact renamed₀
    | none =>
      cases computes with
      | get nexts => exact ⟨related, nexts view envFits, finishes, .none, loops⟩
      | _ => cases loops <;> exact renamed₀
  case receive view message =>
    obtain ⟨owned, envFits⟩ := fits
    subst owned
    rw [renameInput_receive]
    cases waits with
    | some => cases computes <;> cases loops <;> exact renamed₀
    | none =>
      cases computes with
      | receive timeout matched selects continues =>
        exact ⟨related, continues _ _ (selects view message envFits), finishes, .none, loops⟩
      | _ => cases loops <;> exact renamed₀
  case timeout =>
    cases waits with
    | some => cases computes <;> cases loops <;> exact renamed₀
    | none =>
      cases computes with
      | receive timeout matched selects continues => exact ⟨related, continues _ _ .none, finishes, .none, loops⟩
      | _ => cases loops <;> exact renamed₀
  case next =>
    cases waits with
    | some => cases computes <;> cases loops <;> exact renamed₀
    | none =>
      cases computes with
      | set env nexts => exact ⟨related, nexts, finishes, .none, loops⟩
      | send target message nexts => exact ⟨related, nexts, finishes, .none, loops⟩
      | _ => cases loops <;> exact renamed₀
  case spawn child =>
    rw [renameInput_spawn]
    cases waits with
    | some => cases computes <;> cases loops <;> exact renamed₀
    | none =>
      cases computes with
      | schedule options children nexts => exact ⟨related, nexts child, finishes, .none, loops⟩
      | _ => cases loops <;> exact renamed₀
  case reply value =>
    rw [renameInput_reply]
    cases waits with
    | some waited =>
      rename_i waiting waiting'
      obtain ⟨-, nexts⟩ := waited
      cases computes <;> exact ⟨related, nexts value, finishes, .none, loops⟩
    | none =>
      cases computes with
      | request queries nexts =>
        have continued := ρ.continue_rename loops queries nexts value
        exact ⟨related, continued.1, finishes, .none, continued.2⟩
      | _ => cases loops <;> exact renamed₀
  case canceled processId count duration =>
    rw [renameInput_canceled]
    cases waits with
    | some => cases computes <;> cases loops <;> exact renamed₀
    | none =>
      cases computes with
      | request queries nexts =>
        have continued := ρ.continue_rename loops queries nexts
          (.integer ((duration : Int) - (elapsed processId count : Int)))
        simp only [Task.replay]
        rw [ignores (ρ.name processId) processId]
        exact ⟨related, continued.1, finishes, .none, continued.2⟩
      | _ => cases loops <;> exact renamed₀
  case wait w =>
    rw [renameInput_wait]
    cases waits with
    | some => cases computes <;> cases loops <;> exact renamed₀
    | none =>
      cases computes with
      | request queries nexts =>
        exact ⟨related, .request queries nexts, finishes, .some ⟨rfl, nexts⟩, loops⟩
      | _ => cases loops <;> exact renamed₀
  case start remaining argument =>
    have counted : remaining = Canonical.turnsLeft := by simpa [Input.eraseTurns] using erased.symm
    subst counted
    rw [renameInput_start]
    cases waits with
    | some => cases computes <;> cases loops <;> exact renamed₀
    | none =>
      cases computes with
      | request queries nexts =>
        rename_i query query' _ _
        cases query
        case iterate fuel argument₀ =>
          have same : query' = .iterate fuel (argument₀.rename ρ) := queries
          subst same
          cases loops with
          | top => exact ⟨related, nexts argument, finishes, .none, .turns _ nexts⟩
          | _ => exact renamed₀
        case publish published check =>
          cases query' <;> first
            | (cases loops <;> exact renamed₀)
            | simp [Renaming.RequestRenamed, Renaming.request] at queries
        all_goals
          have same := queries
          simp only [Renaming.RequestRenamed] at same
          subst same
          cases loops <;> exact renamed₀
      | _ => cases loops <;> exact renamed₀
  case turn remaining argument =>
    have counted : remaining = Canonical.turnsLeft := by simpa [Input.eraseTurns] using erased.symm
    subst counted
    rw [renameInput_turn]
    cases loops with
    | turns _ bodies =>
      cases waits <;> cases computes <;> exact ⟨related, bodies argument, finishes, .none, .turns _ bodies⟩
    | _ => cases waits <;> cases computes <;> exact renamed₀

/-- A state key renamed, with the time elapsed, when it does not depend on the
process, is the renamed state. -/
theorem renameState_key (elapsed : PID → Nat → Nat) (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count) (ρ : Renaming) (key : StateKey) :
    (Id.run (Canonical.state (Canonical.ofRenaming ρ) key)).state elapsed = ρ.state (key.state elapsed) := by
  have := Canonical.state_ofRenaming ρ (key.state elapsed)
  have same : (key.state elapsed).key = key := rfl
  rw [same] at this
  rw [this]
  simp only [StateKey.state, State.key, Renaming.state]
  congr 1
  funext processId count
  exact ignores _ _ _

/-- A process that spawns another, each renamed, starts the child alike, whatever
its PID. -/
theorem replay_rename_child (elapsed : PID → Nat → Nat) (ρ : Renaming) {owner : PID} {task task' : Task Term}
    (renamed : TaskRenamed ρ owner (ResultRenamed.Same ρ) task task')
    (spawning : ∃ (β : Type) (options : SpawnOptions) (child : Result Term) (next : PID → Result β)
      (finish : Except Exception β → Option (Except Exception Term)) (loop : Loop β),
      task' = ⟨.schedule options child next, finish, none, loop⟩) (childPid : PID) :
    TaskRenamed ρ childPid (ResultRenamed.Same ρ) (task.replay elapsed .child)
      (task'.replay elapsed (renameInput ρ .child)) := by
  obtain ⟨β', options, child', next', finish', loop', rfl⟩ := spawning
  rcases task with @⟨β, computation, finish, wait, loop⟩
  unfold TaskRenamed at renamed
  obtain ⟨related, computes, finishes, waits, loops⟩ := renamed
  simp only at computes finishes waits loops
  cases waits
  cases computes with
  | schedule options children nexts =>
    refine ⟨ResultRenamed.Same ρ, children childPid, fun result result' related => ?_, .none, ?_⟩
    · exact .none
    · cases loops <;> first | exact .top _ | exact .within _

/-- What replaying a history needs of a renaming, newest input first: each
input fits it, for the process that took it in, which spawning (`Input.child`)
makes the child of the one before, up to the process the history started
from. -/
def InputsFit (ρ : Renaming) (origin : PID) : PID → List Input → Prop
  | owner, [] => owner = origin
  | owner, .child :: rest => InputsFit ρ origin owner.dropLast rest
  | owner, input :: rest => InputFits ρ owner input ∧ InputsFit ρ origin owner rest

/-- Every history that starts a child does so as its process spawns it. -/
def ChildrenSpawned (elapsed : PID → Nat → Nat) (root : Task Term) : List Input → Prop
  | [] => True
  | .child :: rest => ChildrenSpawned elapsed root rest ∧
      ∃ (β : Type) (options : SpawnOptions) (child : Result Term) (next : PID → Result β)
        (finish : Except Exception β → Option (Except Exception Term)) (loop : Loop β),
        replayAll elapsed root rest = ⟨.schedule options child next, finish, none, loop⟩
  | _ :: rest => ChildrenSpawned elapsed root rest

/-- A history replayed from a root related to itself, renamed, gives the
process renamed. -/
theorem replayAll_rename (elapsed : PID → Nat → Nat) (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count) (ρ : Renaming) {origin : PID} {root : Task Term}
    (rooted : TaskRenamed ρ origin (ResultRenamed.Same ρ) root root) :
    ∀ {owner : PID} {inputs : List Input}, InputsFit ρ origin owner inputs →
      (∀ input ∈ inputs, input.eraseTurns = input) →
      ChildrenSpawned elapsed root (inputs.map (renameInput ρ)) →
      TaskRenamed ρ owner (ResultRenamed.Same ρ) (replayAll elapsed root inputs)
        (replayAll elapsed root (inputs.map (renameInput ρ)))
  | owner, [], fits, _, _ => by
    simp only [InputsFit] at fits
    subst fits
    exact rooted
  | owner, input :: rest, fits, erased, spawned => by
    rw [List.map_cons, replayAll_cons, replayAll_cons]
    by_cases child : input = .child
    · subst child
      simp only [InputsFit] at fits
      have renamedChild : renameInput ρ .child = .child := rfl
      simp only [List.map_cons, renamedChild, ChildrenSpawned] at spawned
      obtain ⟨spawnedRest, spawning⟩ := spawned
      have previous := replayAll_rename elapsed ignores ρ rooted fits
        (fun input mem => erased input (List.mem_cons_of_mem _ mem)) spawnedRest
      rw [← renamedChild]
      exact replay_rename_child elapsed ρ previous spawning owner
    · have fits' : InputFits ρ owner input ∧ InputsFit ρ origin owner rest := by
        cases input <;> first | exact absurd rfl child | exact fits
      have spawnedRest : ChildrenSpawned elapsed root (rest.map (renameInput ρ)) := by
        cases input <;> first | exact absurd rfl child | exact spawned
      have previous := replayAll_rename elapsed ignores ρ rooted fits'.2
        (fun input mem => erased input (List.mem_cons_of_mem _ mem)) spawnedRest
      exact replay_rename elapsed ignores ρ previous input child (erased input List.mem_cons_self) fits'.1

/-- Mapping an option in `Id`. -/
theorem option_idRun_mapM {α β : Type} {f : α → Id β} : ∀ {o : Option α}, (o.mapM f).run = o.map (f · |>.run)
  | none => rfl
  | some _ => rfl

/-- The processes of a key renamed. -/
theorem rename_tasks (ρ : Renaming) (key : Canonical.Key) : (Canonical.rename ρ key).tasks =
    key.tasks.map fun (processId, history?) => (ρ.name processId, history?.map fun (origin, inputs) =>
      (ρ.name origin, (inputs.filter (· != .wait (.choose []))).map (renameInput ρ))) := by
  simp only [Canonical.rename, Canonical.key, Id.run_bind, Id.run_pure, List.idRun_mapM, option_idRun_mapM]
  rfl

/-- The state of a key renamed. -/
theorem rename_state (ρ : Renaming) (key : Canonical.Key) :
    (Canonical.rename ρ key).state = Id.run (Canonical.state (Canonical.ofRenaming ρ) key.state) := by
  simp only [Canonical.rename, Canonical.key, Id.run_bind, Id.run_pure]

/-- What rebuilding a history renamed needs of the renaming: it fits each
input for the process that took it in, the history is as keys hold it, and
the renamed history spawns its children. -/
def HistoryFits (elapsed : PID → Nat → Nat) (ρ : Renaming) (roots : List (PID × Task Term))
    (processId origin : PID) (inputs : List Input) : Prop :=
  InputsFit ρ origin processId inputs ∧
    (∀ input ∈ inputs, input.eraseTurns = input ∧ input ≠ .wait (.choose [])) ∧
    ∀ root, roots.lookup origin = some root → ChildrenSpawned elapsed root (inputs.map (renameInput ρ))

/-- Histories without waiting for a choice from no values keep it all. -/
theorem filter_waits {inputs : List Input} (kept : ∀ input ∈ inputs, input ≠ .wait (.choose [])) :
    inputs.filter (· != .wait (.choose [])) = inputs :=
  List.filter_eq_self.mpr fun input mem => by simpa using kept input mem

/-- The processes rebuilt from a key's histories, renamed, are those rebuilt
from its renamed histories. -/
theorem entries_rename (elapsed : PID → Nat → Nat) (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count) (ρ : Renaming) {roots : List (PID × Task Term)}
    (rootsFixed : ∀ origin root, roots.lookup origin = some root →
      ρ.name origin = origin ∧ TaskRenamed ρ origin (ResultRenamed.Same ρ) root root) :
    ∀ {tasks : List (PID × Option (PID × List Input))} {entries},
      tasks.mapM (entryOf elapsed roots) = some entries →
      (∀ processId origin inputs, (processId, some (origin, inputs)) ∈ tasks →
        HistoryFits elapsed ρ roots processId origin inputs) →
      ∃ entries', (tasks.map fun (processId, history?) => (ρ.name processId, history?.map fun (origin, inputs) =>
          (ρ.name origin, (inputs.filter (· != .wait (.choose []))).map (renameInput ρ)))).mapM
          (entryOf elapsed roots) = some entries' ∧
        TasksRenamed ρ (ResultRenamed.Same ρ) (entries.map (·.1)) (entries'.map (·.1)) ∧
        entries'.map (·.2) = (entries.map (·.2)).map fun (processId, origin, inputs, digest) =>
          (ρ.name processId, ρ.name origin, inputs.map (renameInput ρ), digest)
  | [], entries, found, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at found
    subst found
    exact ⟨[], rfl, .nil, rfl⟩
  | (processId, history?) :: rest, entries, found, fits => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at found
    cases history? with
    | none => simp [entryOf] at found
    | some history =>
      obtain ⟨origin, inputs⟩ := history
      cases rootFound : roots.lookup origin with
      | none => simp [entryOf, rootFound] at found
      | some root =>
        cases restFound : rest.mapM (entryOf elapsed roots) with
        | none => simp [entryOf, rootFound, restFound] at found
        | some restEntries =>
          simp only [entryOf, rootFound, restFound, Option.map_some, Option.bind_some, Option.some.injEq] at found
          subst found
          obtain ⟨inputsFit, kept, spawned⟩ := fits processId origin inputs List.mem_cons_self
          obtain ⟨fixedOrigin, rooted⟩ := rootsFixed origin root rootFound
          obtain ⟨restEntries', restFound', restRenamed, restHistories⟩ := entries_rename elapsed ignores ρ rootsFixed
            restFound fun processId' origin' inputs' mem => fits processId' origin' inputs' (List.mem_cons_of_mem _ mem)
          refine ⟨((ρ.name processId, replayAll elapsed root (inputs.map (renameInput ρ))),
              (ρ.name processId, ρ.name origin, inputs.map (renameInput ρ), (0 : UInt64))) :: restEntries', ?_, ?_, ?_⟩
          · simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.pure_def, entryOf, fixedOrigin,
              rootFound, restFound', Option.map_some, Option.bind_some, filter_waits fun input mem => (kept input mem).2]
          · exact .cons ⟨rfl, replayAll_rename elapsed ignores ρ rooted inputsFit (fun input mem => (kept input mem).1)
              (spawned root rootFound)⟩ restRenamed
          · simp only [List.map_cons, restHistories]

/-- The outcome of a key renamed. -/
theorem rename_finished (ρ : Renaming) (key : Canonical.Key) :
    Option.Rel (ExceptRenamed ρ (ResultRenamed.Same ρ)) key.finished (Canonical.rename ρ key).finished := by
  have same : (Canonical.rename ρ key).finished = key.finished.map fun
      | .ok value => .ok (value.rename ρ)
      | .error raised => .error (ρ.exception raised) := by
    simp only [Canonical.rename, Canonical.key, Id.run_bind, Id.run_pure, option_idRun_mapM]
    congr 1
    funext result
    cases result <;> simp [Canonical.term_ofRenaming, Canonical.exception_ofRenaming]
  rw [same]
  rcases key.finished with _ | (raised | value)
  · exact .none
  · exact .some (.error raised)
  · exact .some (.ok rfl)

/-- Renaming keeps whether a key's run exhausted. -/
theorem rename_exhausted (ρ : Renaming) (key : Canonical.Key) : (Canonical.rename ρ key).exhausted = key.exhausted := rfl

/-- Rebuilding a key renamed gives the configuration rebuilt from the key,
renamed. -/
theorem configOf_rename (elapsed : PID → Nat → Nat) (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count) (ρ : Renaming) {roots : List (PID × Task Term)}
    (rootsFixed : ∀ origin root, roots.lookup origin = some root →
      ρ.name origin = origin ∧ TaskRenamed ρ origin (ResultRenamed.Same ρ) root root)
    {key : Canonical.Key} {config : Config Term} {hist : Hist} (rebuilt : configOf elapsed roots key = some (config, hist))
    (fits : ∀ processId origin inputs, (processId, some (origin, inputs)) ∈ key.tasks →
      HistoryFits elapsed ρ roots processId origin inputs) :
    ∃ config' hist', configOf elapsed roots (Canonical.rename ρ key) = some (config', hist') ∧
      ConfigRenamed ρ (ResultRenamed.Same ρ) config config' := by
  simp only [configOf, Option.map_eq_some_iff] at rebuilt
  obtain ⟨entries, found, same⟩ := rebuilt
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  obtain ⟨entries', found', renamed, -⟩ := entries_rename elapsed ignores ρ rootsFixed found fits
  refine ⟨.running ((Canonical.rename ρ key).state.state elapsed) (entries'.map (·.1))
      (Canonical.rename ρ key).finished (Canonical.rename ρ key).exhausted, entries'.map (·.2),
    by simp only [configOf, rename_tasks, found', Option.map_some], ?_⟩
  refine ⟨?_, renamed, rename_finished ρ key, rename_exhausted ρ key⟩
  rw [rename_state, renameState_key elapsed ignores]

/-! ### Steps alike

A process renamed, or below another, takes in the same inputs, renamed or with
turns erased, and a configuration below another takes the other's tagged
steps, so that their histories stay alike. -/

/-- A process renamed takes in the renamed input at its own step, as keys hold
it. -/
theorem ownInput_rename (ρ : Renaming) (state : State) (fits : ρ.Fits state) (processId : PID)
    (alive : state.alive processId) {α : Type} {outcome : α → α → Prop} {task task' : Task α}
    (renamed : TaskRenamed ρ processId outcome task task') :
    renameInput ρ (task.ownInput state processId) =
      (task'.ownInput (ρ.state state) (ρ.name processId)).eraseTurns := by
  rcases task with @⟨β, computation, finish, wait, loop⟩
  rcases task' with @⟨β', computation', finish', wait', loop'⟩
  unfold TaskRenamed at renamed
  obtain ⟨related, computes, finishes, waits, loops⟩ := renamed
  simp only at computes finishes waits loops
  cases computes with
  | get nexts =>
    simp only [Task.ownInput, renameInput_env, Renaming.view_state, Input.eraseTurns]
    rfl
  | schedule options child nexts =>
    simp only [Task.ownInput, ρ.state_spawnWith state fits processId alive options, renameInput_spawn,
      Input.eraseTurns]
  | receive timeout matched selects continues =>
    rename_i select select' next next'
    simp only [Task.ownInput, Renaming.view_state, Renaming.process_state, Renaming.process_mailbox]
    have found := ρ.selectMessage_rename (select := select (state.view processId))
      (select' := select' (ρ.envOf processId (state.view processId)))
      (fun message => selects _ message (ρ.view_fits fits alive)) (state.process processId).mailbox
    generalize selectMessage (select (state.view processId)) (state.process processId).mailbox = selected at found ⊢
    generalize selectMessage (select' (ρ.envOf processId (state.view processId)))
      ((state.process processId).mailbox.map (Term.rename ρ)) = selected' at found ⊢
    cases found with
    | none => rfl
    | some found =>
      rename_i selected selected'
      obtain ⟨message, -, -⟩ := found
      obtain ⟨m, v, r⟩ := selected
      obtain ⟨m', v', r'⟩ := selected'
      simp only at message ⊢
      rw [renameInput_receive, message]
      rfl
  | request queries nexts =>
    rename_i query query' next next'
    simp only [Task.ownInput]
    have answered := ρ.request_state state fits processId alive nexts queries
    revert answered
    generalize state.request processId next query = answer
    generalize (ρ.state state).request (ρ.name processId) next' query' = answer'
    intro answered
    cases answered with
    | reply value answeredState =>
      cases query
      case cancelTimer reference =>
        have same : query' = .cancelTimer (ρ.ref reference) := queries
        subst same
        have timers : (ρ.state state).timers = state.timers.map ρ.timer := rfl
        simp only [timers, Kernel.find?_eq, Renaming.find?_timers]
        split <;> split <;> rename_i found found' <;> simp_all [renameInput_canceled, renameInput_reply,
          Loop.input, Input.eraseTurns, Renaming.process_state, Renaming.process_cancels, Renaming.timer]
        · rw [← found']
        · obtain ⟨timer, found, -⟩ := found'
          have := List.find?_some found
          simp only [beq_iff_eq] at this
          exact ‹∀ x ∈ state.timers, ¬x.reference = reference› timer (List.mem_of_find?_eq_some found) this
      case iterate fuel argument =>
        have same : query' = .iterate fuel (argument.rename ρ) := queries
        subst same
        cases loops with
        | top => simp only [Loop.input, renameInput_start, Input.eraseTurns]
        | turns remaining bodies =>
          cases remaining <;> simp only [Loop.input, renameInput_turn, renameInput_idle, Input.eraseTurns]
        | within => simp only [Loop.input, renameInput_reply, Input.eraseTurns]
      case publish published check =>
        cases query' <;> simp [Renaming.RequestRenamed, Renaming.request] at queries
        simp only [Loop.input, renameInput_reply, Input.eraseTurns]
      all_goals
        have same := queries
        simp only [Renaming.RequestRenamed] at same
        subst same
        simp only [Loop.input, renameInput_reply, Renaming.request, Input.eraseTurns]
    | wait w answeredState => rw [renameInput_wait]; rfl
    | «continue» answeredState computes =>
      cases computes <;> rfl
    | suspended => rfl
  | _ => rfl

/-- A process renamed takes in the renamed value as it handles a signal. -/
theorem handleInput_rename (ρ : Renaming) (state : State) (processId : PID) {α : Type} {outcome : α → α → Prop}
    {task task' : Task α} (renamed : TaskRenamed ρ processId outcome task task') :
    (task.handleInput state processId).map (renameInput ρ) = task'.handleInput (ρ.state state) (ρ.name processId) := by
  rcases task with @⟨β, computation, finish, wait, loop⟩
  rcases task' with @⟨β', computation', finish', wait', loop'⟩
  unfold TaskRenamed at renamed
  obtain ⟨related, computes, finishes, waits, loops⟩ := renamed
  simp only at computes finishes waits loops
  unfold Task.handleInput
  simp only [Renaming.process_state, Renaming.process_queue]
  cases (state.process processId).queue with
  | nil => rfl
  | cons entry rest =>
  simp only [List.map_cons]
  have waiting : wait'.map (·.1) = (wait.map (·.1)).map ρ.wait := by
    cases waits with
    | none => rfl
    | some related => rename_i w w'; simp [related.1]
  have start : ((ρ.state state).set (ρ.name processId)
      { ρ.process processId (state.process processId) with queue := rest.map ρ.entry }) =
      ρ.state (state.set processId { state.process processId with queue := rest }) := by
    rw [Renaming.state_set]; rfl
  simp only [waiting, start, Renaming.handle_state]
  generalize (state.set processId { state.process processId with queue := rest }).handle processId
    (wait.map (·.1)) entry = handled
  obtain ⟨handled, resumed, exits⟩ := handled
  cases waits <;> cases resumed <;> cases exits <;> simp [renameInput_reply]

/-- Loops alike take in their turns alike, once turns are erased. -/
theorem loopInput_below {β : Type} {loop loop' : Loop β} (loops : LoopBelow .positive loop loop')
    (query : Request) (value : Term) :
    (loop.input query value).eraseTurns = (loop'.input query value).eraseTurns := by
  cases query <;> try rfl
  cases loops with
  | top => rfl
  | turns body le =>
    rename_i remaining remaining'
    cases remaining with
    | zero => cases remaining' <;> rfl
    | succ => cases remaining' with
      | zero => exact absurd (le (Nat.succ_pos _)) (Nat.lt_irrefl _)
      | succ => rfl
  | withinNone => rfl
  | withinSome => rfl

/-- A process below another, but for one waiting forever, takes in what the
other does at its own step, once turns are erased. -/
theorem ownInput_same (state : State) (processId : PID) {α β : Type} {computation : Result β}
    {finish : Except Exception β → Option (Except Exception α)} {wait : Option (Wait × (Term → Result β))}
    {loop loop' : Loop β} (loops : LoopBelow .positive loop loop') :
    (Task.ownInput state processId ⟨computation, finish, wait, loop⟩).eraseTurns =
      (Task.ownInput state processId ⟨computation, finish, wait, loop'⟩).eraseTurns := by
  cases computation <;> try rfl
  rename_i query next
  simp only [Task.ownInput]
  split <;> try rfl
  repeat' split
  all_goals first | rfl | exact loopInput_below loops _ _

theorem ownInput_below (state : State) (processId : PID) {α : Type} {task task' : Task α}
    (below : TaskBelow .positive task task') (moving : ¬ task.WaitsForever) :
    (task.ownInput state processId).eraseTurns = (task'.ownInput state processId).eraseTurns := by
  cases below with
  | idle waits => exact absurd (.mk waits) moving
  | same loops => exact ownInput_same state processId loops

/-- Handling a signal resumes no process waiting for a choice from no values. -/
theorem handle_idle_resumed (state : State) (processId : PID) (entry : Entry) :
    (state.handle processId (some (.choose [])) entry).2.1 = none := by
  obtain ⟨source, signal⟩ := entry
  cases signal <;> simp only [State.handle] <;> (try split) <;> rfl

/-- A process below another rebuilt from its history takes in what the other
does as it handles a signal. -/
theorem handleInput_below (state : State) (processId : PID) {α : Type} {task task' : Task α}
    (rebuilt : Rebuilt task task') :
    task.handleInput state processId = task'.handleInput state processId := by
  obtain ⟨below, fresh⟩ := rebuilt
  cases below with
  | @same β computation finish wait loop loop' loops =>
    simp only [Task.handleInput]
    split <;> try rfl
    split <;> simp_all
  | @idle β finish loop loop' next wait wait' computation' waits =>
    have idle := Task.WaitsForever.handleInput (state := state) (processId := processId)
      (Task.WaitsForever.mk (α := α) (finish := finish) (loop := loop) waits)
    rw [idle]
    have fresh' := fresh (.mk waits)
    simp only at fresh'
    rcases wait' with _ | ⟨w, next'⟩
    · simp only [Task.handleInput]
      split <;> try rfl
      split <;> simp_all
    · obtain ⟨next'', same⟩ := fresh'.resolve_left (by simp)
      simp only [Option.some.injEq, Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      simp only [Task.handleInput]
      split <;> try rfl
      rename_i entry rest _
      have := handle_idle_resumed (state.set processId { state.process processId with queue := rest }) processId entry
      split
      · rename_i resumed _
        simp only [Option.map_some] at resumed
        rw [resumed] at this
        cases this
      · rfl

/-- Related lists relate their elements at each index. -/
theorem ListRel.zipIdx_mem {γ : Type u} {δ : Type v} {related : γ → δ → Prop} {l : List γ} {l' : List δ}
    (rel : ListRel related l l') : ∀ {start : Nat} {x : γ} {index : Nat}, (x, index) ∈ l.zipIdx start →
    ∃ x', (x', index) ∈ l'.zipIdx start ∧ related x x' := by
  induction rel with
  | nil => intro _ _ _ mem; simp at mem
  | @cons head head' tail tail' here _ ih =>
    intro start x index mem
    rw [List.zipIdx_cons, List.mem_cons] at mem
    rcases mem with same | mem
    · simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      exact ⟨head', by simp [List.zipIdx_cons], here⟩
    · obtain ⟨x', mem', related'⟩ := ih mem
      exact ⟨x', by rw [List.zipIdx_cons]; exact List.mem_cons_of_mem _ mem', related'⟩

/-- An own step of a configuration above another, of a process not waiting
forever in the one below, is a step of the one below too, with the same event
and forced alike: the processes are alike but for their loops' turns. -/
theorem ownTagged_above {α : Type} {state : State} {tasks tasks' : List (PID × Task α)}
    {finished : Option (Except Exception α)} (below : TasksBelow .positive tasks tasks') {processId : PID}
    {event : Event} {next' : Config α} {forced : Bool}
    (mem' : (.own processId, event, next', forced) ∈ (Config.running state tasks' finished false).taggedSteps)
    (notForever : ∀ task, (processId, task) ∈ tasks → ¬ task.WaitsForever) :
    ∃ next, (.own processId, event, next, forced) ∈ (Config.running state tasks finished false).taggedSteps ∧
      ConfigBelow .any next next' := by
  simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
    Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
    Prod.mk.injEq] at mem'
  rcases mem' with ((((⟨⟨before', ⟨processId', task'⟩, after'⟩, split', (own | choose) | handle⟩ | other) | other) |
    other) | other)
  · obtain ⟨transition', possible', sameKey, rfl, rfl, flag⟩ := own
    simp only [Key.own.injEq] at sameKey
    subst processId'
    obtain ⟨⟨before, ⟨processId'', task⟩, after⟩, split, befores, ⟨same, tasked⟩, afters⟩ :=
      ListRel.mem' (ListRel.splits below) _ split'
    simp only at same tasked befores afters split
    subst processId''
    have inside : (processId, task) ∈ tasks := by
      rw [eq_of_mem_splits split]; exact List.mem_append_right _ List.mem_cons_self
    cases tasked with
    | same loops =>
      obtain ⟨transition, possible, transitioned⟩ := ListRel.mem' (own_same state processId loops) _ possible'
      have sameEvent := transitioned.1
      have sameState := transitioned.2.1
      refine ⟨_, ?_, apply_below transitioned (TasksBelow.any befores) (TasksBelow.any afters) finished⟩
      simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
        Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
        Prod.mk.injEq]
      refine .inl (.inl (.inl (.inl ⟨_, split, .inl (.inl ⟨transition, possible, rfl, sameEvent.symm, rfl, ?_⟩)⟩)))
      rw [← flag, sameEvent, sameState]
    | idle waits spent => exact absurd (.mk waits) (notForever _ inside)
  all_goals first
    | (obtain ⟨_, -, phase⟩ := other
       revert phase
       split <;> simp)
    | simp_all

/-- Whether handling a signal is forced does not depend on a loop's turns. -/
theorem forcedHead_loop {α β : Type} (state : State) (processId : PID) (computation : Result β)
    (finish : Except Exception β → Option (Except Exception α)) (wait : Option (Wait × (Term → Result β)))
    (loop loop' : Loop β) (entry : Entry) :
    Task.forcedHead state processId (⟨computation, finish, wait, loop⟩ : Task α) entry =
      Task.forcedHead state processId ⟨computation, finish, wait, loop'⟩ entry := by
  rcases wait with _ | ⟨_ | _ | _ | _, _⟩
  all_goals cases computation
  all_goals first | rfl | (rename_i timeout _ _; cases timeout <;> rfl)

/-- A process's handling of a signal in a configuration above is its handling
in the configuration below, with the same flag, when the process below does not
wait forever. -/
theorem handleTagged_above {α : Type} {state : State} {tasks tasks' : List (PID × Task α)}
    {finished : Option (Except Exception α)} (below : TasksBelow .positive tasks tasks') {processId : PID}
    {event : Event} {next' : Config α} {forced : Bool}
    (mem' : (.handle processId, event, next', forced) ∈ (Config.running state tasks' finished false).taggedSteps)
    (notForever : ∀ task, (processId, task) ∈ tasks → ¬ task.WaitsForever) :
    ∃ next, (.handle processId, event, next, forced) ∈ (Config.running state tasks finished false).taggedSteps ∧
      ConfigBelow .any next next' := by
  simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
    Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
    Prod.mk.injEq] at mem'
  rcases mem' with ((((⟨⟨before', ⟨processId', task'⟩, after'⟩, split', (own | choose) | handle⟩ | other) | other) |
    other) | other)
  · obtain ⟨_, -, sameKey, -⟩ := own; cases sameKey
  · obtain ⟨_, -, sameKey, -⟩ := choose; cases sameKey
  · obtain ⟨transition', possible', sameKey, rfl, rfl, flag⟩ := handle
    simp only [Key.handle.injEq] at sameKey
    subst processId'
    obtain ⟨⟨before, ⟨processId'', task⟩, after⟩, split, befores, ⟨same, tasked⟩, afters⟩ :=
      ListRel.mem' (ListRel.splits below) _ split'
    simp only at same tasked befores afters split
    subst processId''
    have inside : (processId, task) ∈ tasks := by
      rw [eq_of_mem_splits split]; exact List.mem_append_right _ List.mem_cons_self
    cases tasked with
    | same loops =>
      obtain ⟨transition, possible, transitioned⟩ := ListRel.mem' (handle_same state processId loops.any) _ possible'
      refine ⟨_, ?_, apply_below transitioned (TasksBelow.any befores) (TasksBelow.any afters) finished⟩
      simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
        Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
        Prod.mk.injEq]
      refine .inl (.inl (.inl (.inl ⟨_, split, .inr ⟨transition, possible, rfl, transitioned.1.symm, rfl, ?_⟩⟩)))
      rw [← flag]
      simp only
      cases (state.process processId).queue with
      | nil => rfl
      | cons entry _ => exact forcedHead_loop state processId _ _ _ _ _ entry
    | idle waits spent => exact absurd (.mk waits) (notForever _ inside)
  all_goals first
    | (obtain ⟨_, -, phase⟩ := other
       revert phase
       split <;> simp)
    | simp_all

/-- Each tagged step of a configuration below another is the other's step with
the same tag and event, or a process waiting forever starting to wait, which the
other stays above. -/
theorem taggedStep_below {α : Type} {state : State} {tasks tasks' : List (PID × Task α)}
    {finished : Option (Except Exception α)} (below : TasksBelow .positive tasks tasks')
    (normal : state.normalize = state) {key : Key} {event : Event} {next : Config α} {forced : Bool}
    (mem : (key, event, next, forced) ∈ (Config.running state tasks finished false).taggedSteps) :
    (∃ next' forced', (key, event, next', forced') ∈ (Config.running state tasks' finished false).taggedSteps ∧
      ConfigBelow .any next next' ∧
      ∀ processId, key = .own processId → ∃ task task', (processId, task) ∈ tasks ∧ (processId, task') ∈ tasks' ∧
        (task.ownInput state processId).eraseTurns = (task'.ownInput state processId).eraseTurns) ∨
    (∃ processId task, key = .own processId ∧ (processId, task) ∈ tasks ∧ task.WaitsForever ∧
      event = .request processId (.choose []) none ∧ ConfigBelow .positive next (.running state tasks' finished false)) := by
  simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
    Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
    Prod.mk.injEq] at mem
  rcases mem with ((((⟨⟨before, ⟨processId, task⟩, after⟩, split, (own | choose) | handle⟩ |
    ⟨⟨processId, _⟩, records, link | phase⟩) | ⟨⟨processId, task⟩, inside, unpark⟩) | ⟨timer, fires, rfl, rfl, rfl, -⟩) |
    ⟨update, staged, rfl, rfl, rfl, -⟩)
  · -- a process's own step
    obtain ⟨transition, possible, rfl, rfl, rfl, -⟩ := own
    obtain ⟨⟨before', ⟨processId', task'⟩, after'⟩, split', befores, ⟨same, tasked⟩, afters⟩ :=
      ListRel.mem (ListRel.splits below) _ split
    simp only at same tasked befores afters split'
    subst same
    cases tasked with
    | same loops =>
      obtain ⟨transition', possible', transitioned⟩ := ListRel.mem (own_same state processId loops) _ possible
      exact .inl ⟨_, _, by
        simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
        Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
        Prod.mk.injEq]
        exact .inl (.inl (.inl (.inl ⟨_, split', .inl (.inl ⟨transition', possible', rfl, transitioned.1, rfl, rfl⟩)⟩))), apply_below transitioned (TasksBelow.any befores) (TasksBelow.any afters) finished,
        fun other same => by
          cases same
          exact ⟨_, _, by rw [eq_of_mem_splits split]; exact List.mem_append_right _ List.mem_cons_self,
            by rw [eq_of_mem_splits split']; exact List.mem_append_right _ List.mem_cons_self,
            ownInput_same state processId loops⟩⟩
    | idle waits spent =>
      rcases waits with rfl | rfl
      · simp only [Task.own, State.request, List.mem_singleton] at possible
        subst possible
        refine .inr ⟨processId, _, rfl,
          by rw [eq_of_mem_splits split]; exact List.mem_append_right _ List.mem_cons_self, .mk (.inl rfl), rfl, ?_⟩
        rw [eq_of_mem_splits split']
        simp only [Transition.apply, normal, Kernel.append_eq, Option.orElse, Bool.false_eq_true, ↓reduceIte]
        simp only [List.append_assoc, List.singleton_append]
        exact ⟨rfl, befores.append (.cons ⟨rfl, .idle (.inr rfl) spent⟩ afters), rfl, rfl⟩
      · simp [Task.own] at possible
  · -- a choice
    obtain ⟨⟨transition, index⟩, possible, rfl, rfl, rfl, -⟩ := choose
    obtain ⟨⟨before', ⟨processId', task'⟩, after'⟩, split', befores, ⟨same, tasked⟩, afters⟩ :=
      ListRel.mem (ListRel.splits below) _ split
    simp only at same tasked befores afters split'
    subst same
    cases tasked with
    | same loops =>
      obtain ⟨transition', possible', transitioned⟩ :=
        ListRel.zipIdx_mem (choices_same state processId loops.any) possible
      exact .inl ⟨_, _, by
        simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
        Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
        Prod.mk.injEq]
        exact .inl (.inl (.inl (.inl ⟨_, split', .inl (.inr ⟨(transition', index), possible', rfl,
        transitioned.1, rfl, rfl⟩)⟩))), apply_below transitioned (TasksBelow.any befores) (TasksBelow.any afters) finished,
        fun _ same => by cases same⟩
    | idle waits =>
      rcases waits with rfl | rfl <;> simp [Task.choices] at possible
  · -- handling a signal
    obtain ⟨transition, possible, rfl, rfl, rfl, -⟩ := handle
    obtain ⟨⟨before', ⟨processId', task'⟩, after'⟩, split', befores, ⟨same, tasked⟩, afters⟩ :=
      ListRel.mem (ListRel.splits below) _ split
    simp only at same tasked befores afters split'
    subst same
    have handled : ListRel (TransitionBelow .any) (task.handle state processId) (task'.handle state processId) := by
      cases tasked with
      | same loops => exact handle_same state processId loops.any
      | idle waits spent => exact handle_idle_below state processId waits spent
    obtain ⟨transition', possible', transitioned⟩ := ListRel.mem handled _ possible
    exact .inl ⟨_, _, by
      simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
      Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
      Prod.mk.injEq]
      exact .inl (.inl (.inl (.inl ⟨_, split', .inr ⟨transition', possible', rfl, transitioned.1, rfl, rfl⟩⟩))), apply_below transitioned (TasksBelow.any befores) (TasksBelow.any afters) finished,
        fun _ same => by cases same⟩
  · -- a link phase
    obtain ⟨target, links, found⟩ := link
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨phased, phases, rfl, rfl, rfl, -⟩ := found
    refine .inl ⟨_, false, ?_, ConfigBelow.running (TasksBelow.any below), fun _ same => by cases same⟩
    simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
      List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap, Prod.mk.injEq, Option.map_eq_some_iff]
    exact .inl (.inl (.inl (.inr ⟨_, records, .inl ⟨target, links, phased, phases, by simp⟩⟩)))
  · -- a phase
    split at phase
    · simp only [List.mem_singleton, Prod.mk.injEq] at phase
      obtain ⟨rfl, rfl, rfl, -⟩ := phase
      rename_i phased found
      refine .inl ⟨_, state.dropsDown processId, ?_, ConfigBelow.running (TasksBelow.any below), fun _ same => by cases same⟩
      simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
        List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap, Prod.mk.injEq]
      refine .inl (.inl (.inl (.inr ⟨_, records, .inr ?_⟩)))
      simp only [found, List.mem_singleton]
    · simp at phase
  · -- unparking
    split at unpark
    · rename_i unparks
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at unpark
      obtain ⟨parked, isParked, rfl, rfl, rfl, rfl⟩ := unpark
      obtain ⟨⟨processId', task'⟩, inside', same, tasked⟩ := ListRel.mem below _ inside
      simp only at same tasked
      subst same
      refine .inl ⟨_, false, ?_, ConfigBelow.running (TasksBelow.any below), fun _ same => by cases same⟩
      simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
        List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap, Prod.mk.injEq]
      refine .inl (.inl (.inr ⟨(processId, task'), inside', ?_⟩))
      simp [tasked.unparks state processId unparks, isParked]
    · cases unpark
  · -- a timer fires
    refine .inl ⟨_, false, ?_, ConfigBelow.running (TasksBelow.any below), fun _ same => by cases same⟩
    simp only [Config.taggedSteps, Kernel.append_eq, Kernel.map_eq, List.mem_append, List.mem_map, Prod.mk.injEq]
    exact .inl (.inr ⟨timer, fires, by simp⟩)
  · -- a staged update commits
    refine .inl ⟨_, false, ?_, ConfigBelow.running (TasksBelow.any below), fun _ same => by cases same⟩
    simp only [Config.taggedSteps, Kernel.append_eq, Kernel.map_eq, List.mem_append, List.mem_map, Prod.mk.injEq]
    exact .inr ⟨update, staged, by simp⟩

/-! ### Tagged steps renamed -/

/-- A step's tag renamed. -/
def renameKey (ρ : Renaming) : Key → Key
  | .own processId => .own (ρ.name processId)
  | .handle processId => .handle (ρ.name processId)
  | .link processId target => .link (ρ.name processId) (ρ.name target)
  | .phase processId => .phase (ρ.name processId)
  | .unpark processId => .unpark (ρ.name processId)
  | .fire reference => .fire (ρ.ref reference)
  | .commit => .commit
  | .choose processId index => .choose (ρ.name processId) index

theorem ListRel.zipIdx {γ δ : Type 1} {related : γ → δ → Prop} {l : List γ} {l' : List δ}
    (rel : ListRel related l l') : ∀ {start : Nat}, ListRel (fun a b => related a.1 b.1 ∧ a.2 = b.2)
      (l.zipIdx start) (l'.zipIdx start) := by
  induction rel with
  | nil => intro _; exact .nil
  | cons head _ ih => intro start; exact .cons ⟨head, rfl⟩ ih

/-- Mapping a list two ways to related options keeps what each keeps, related. -/
theorem ListRel.filterMap_self {γ : Type} {ε ζ : Type 1} {related : ε → ζ → Prop} {f : γ → Option ε}
    {g : γ → Option ζ} : ∀ {l : List γ}, (∀ x ∈ l, Option.Rel related (f x) (g x)) →
      ListRel related (l.filterMap f) (l.filterMap g)
  | [], _ => .nil
  | x :: rest, all => by
    have rest' := ListRel.filterMap_self (f := f) (g := g) fun y mem => all y (List.mem_cons_of_mem _ mem)
    simp only [List.filterMap_cons]
    have here := all x List.mem_cons_self
    revert here
    cases f x <;> cases g x <;> intro here
    · exact rest'
    · cases here
    · cases here
    · cases here with
      | some head => exact .cons head rest'

/-- A transition renamed leads to the configuration renamed. -/
theorem apply_rename (ρ : Renaming) {α : Type} {outcome : α → α → Prop} {transition transition' : Transition α}
    (rel : TransitionRenamed ρ outcome transition transition') {before after before' after' : List (PID × Task α)}
    (befores : TasksRenamed ρ outcome before before') (afters : TasksRenamed ρ outcome after after')
    {finished finished' : Option (Except Exception α)}
    (finishes : Option.Rel (ExceptRenamed ρ outcome) finished finished') :
    ConfigRenamed ρ outcome (transition.apply before after finished false) (transition'.apply before' after' finished' false) := by
  simp only [Transition.apply, rel.exhausted]
  split
  · refine ⟨?_, .nil, .none, rfl⟩
    rw [rel.state]; rfl
  · refine ⟨by rw [rel.state, Renaming.state_normalize], ?_, ?_, rfl⟩
    · simp only [Kernel.append_eq]; exact (befores.append rel.tasks).append afters
    · have finished := rel.finished
      revert finished
      cases transition.finished <;> cases transition'.finished <;> intro finished
      · exact finishes
      · cases finished
      · cases finished
      · exact finished

theorem matches_ownForced (event : Event) :
    (event matches .internal _ | .receive .. | .request _ .persistentAwait (some _) |
      .request _ (.record _) (some _) | .request _ (.choose _) none | .request _ (.iterate ..) (some _)) =
      event.ownForced := by
  cases event <;> first | rfl | (rename_i query reply; cases query <;> cases reply <;> rfl)

/-- An own step forced, renamed, is forced: of the same kind, and allocating
no reference. -/
theorem ownFlag_rename (ρ : Renaming) {α : Type} {outcome : α → α → Prop} (state : State) (processId : PID)
    {transition transition' : Transition α} (rel : TransitionRenamed ρ outcome transition transition')
    (forced : ((transition.event matches .internal _ | .receive .. | .request _ .persistentAwait (some _) |
      .request _ (.record _) (some _) | .request _ (.choose _) none | .request _ (.iterate ..) (some _)) &&
      (transition.state.process processId).refCounter == (state.process processId).refCounter) = true) :
    ((transition'.event matches .internal _ | .receive .. | .request _ .persistentAwait (some _) |
      .request _ (.record _) (some _) | .request _ (.choose _) none | .request _ (.iterate ..) (some _)) &&
      (transition'.state.process (ρ.name processId)).refCounter ==
        ((ρ.state state).process (ρ.name processId)).refCounter) = true := by
  rw [matches_ownForced] at forced ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at forced ⊢
  refine ⟨by rw [rel.kind]; exact forced.1, ?_⟩
  rw [rel.state, Renaming.process_state, Renaming.process_state, Renaming.process_refCounter,
    Renaming.process_refCounter, forced.2]

/-- Whether a process is blocked, renamed, is whether it was. -/
theorem blocked_rename (ρ : Renaming) {α : Type} {outcome : α → α → Prop} (state : State) (fits : ρ.Fits state)
    (processId : PID) (alive : state.alive processId) {task task' : Task α}
    (tasked : TaskRenamed ρ processId outcome task task') :
    task'.blocked (ρ.state state) (ρ.name processId) = task.blocked state processId := by
  rcases task with @⟨β, computation, finish, wait, loop⟩
  rcases task' with @⟨β', computation', finish', wait', loop'⟩
  obtain ⟨related, computes, -, waits, -⟩ := tasked
  simp only at computes waits
  cases waits with
  | some waited =>
    rename_i waiting waiting'
    obtain ⟨w, next⟩ := waiting
    obtain ⟨w', next'⟩ := waiting'
    obtain ⟨same, -⟩ := waited
    simp only at same
    subst same
    cases w <;> rfl
  | none =>
    cases computes with
    | receive timeout matched selects continues =>
      rename_i select select' next next'
      have found := ρ.selectMessage_rename (select := select (state.view processId))
        (select' := select' (ρ.envOf processId (state.view processId)))
        (fun message => selects _ message (ρ.view_fits fits alive)) (state.process processId).mailbox
      have same : (selectMessage (select' (ρ.envOf processId (state.view processId)))
          ((state.process processId).mailbox.map (Term.rename ρ))).isNone =
          (selectMessage (select (state.view processId)) (state.process processId).mailbox).isNone := by
        revert found
        generalize selectMessage (select (state.view processId)) (state.process processId).mailbox = selected
        generalize selectMessage (select' (ρ.envOf processId (state.view processId)))
          ((state.process processId).mailbox.map (Term.rename ρ)) = selected'
        intro found
        cases found <;> rfl
      cases timeout <;> simp only [Task.blocked, Renaming.view_state, Renaming.process_state,
        Renaming.process_mailbox, same]
    | _ => rfl

attribute [local instance high] Kernel.pidBEq in
/-- Whether handling a signal is forced, renamed, is whether it was. -/
theorem forcedHead_rename (ρ : Renaming) {α : Type} {outcome : α → α → Prop} (state : State) (fits : ρ.Fits state)
    (processId : PID) (alive : state.alive processId) {task task' : Task α}
    (tasked : TaskRenamed ρ processId outcome task task') (entry : Entry) :
    task'.forcedHead (ρ.state state) (ρ.name processId) (ρ.entry entry) = task.forcedHead state processId entry := by
  have blocked := blocked_rename ρ state fits processId alive tasked
  have waits : task'.waits = task.waits := by
    rcases task with @⟨β, computation, finish, wait, loop⟩
    rcases task' with @⟨β', computation', finish', wait', loop'⟩
    obtain ⟨related, -, -, waits, -⟩ := tasked
    simp only at waits
    cases waits with
    | none => rfl
    | some waited =>
      rename_i waiting waiting'
      obtain ⟨w, next⟩ := waiting
      obtain ⟨w', next'⟩ := waiting'
      obtain ⟨same, -⟩ := waited
      simp only at same
      subst same
      cases w <;> rfl
  obtain ⟨source, signal⟩ := entry
  simp only [Task.forcedHead, Renaming.inertEntry_state, Renaming.entry_signal, Renaming.entry_source, blocked,
    waits]
  cases signal
  case message =>
    by_cases same : source = clock
    · subst same; simp [Renaming.signal, Renaming.name_clock]
    · have differ : ρ.name source ≠ clock := fun renamed =>
        same ((Renaming.name_inj ρ).mp (renamed.trans (Renaming.name_clock ρ).symm))
      simp only [Renaming.signal]
      rw [show (ρ.name source != clock) = true from bne_iff_ne.mpr differ,
        show (source != clock) = true from bne_iff_ne.mpr same]
  all_goals simp -failIfUnchanged only [Renaming.signal, Renaming.process_state, Renaming.process_unlinks]

/-- The tagged steps of a renamed configuration are those of the configuration,
renamed, tag by tag. -/
theorem taggedSteps_rename (ρ : Renaming) {α : Type} {outcome : α → α → Prop} (state : State) (fits : ρ.Fits state)
    {tasks tasks' : List (PID × Task α)} (alive : ∀ entry ∈ tasks, state.alive entry.1)
    (renamed : TasksRenamed ρ outcome tasks tasks') {finished finished' : Option (Except Exception α)}
    (finishes : Option.Rel (ExceptRenamed ρ outcome) finished finished') :
    ListRel (fun (step : Key × Event × Config α × Bool) (step' : Key × Event × Config α × Bool) =>
        step'.1 = renameKey ρ step.1 ∧ ConfigRenamed ρ outcome step.2.2.1 step'.2.2.1 ∧
          (step.1.takenAlone = true → step.2.2.2 = true → step'.2.2.2 = true))
      (Config.running state tasks finished false).taggedSteps
      (Config.running (ρ.state state) tasks' finished' false).taggedSteps := by
  simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq]
  refine ((((ListRel.flatMap (ListRel.splits renamed) ?_).append ?_).append ?_).append ?_).append ?_
  · rintro ⟨before, ⟨processId, task⟩, after⟩ ⟨before', ⟨processId', task'⟩, after'⟩ inside
      ⟨befores, ⟨same, tasked⟩, afters⟩
    simp only at same tasked befores afters ⊢
    subst same
    have mine : state.alive processId := by
      have := eq_of_mem_splits inside
      exact alive (processId, task) (by rw [this]; simp)
    refine ListRel.append ?_ (ListRel.map (ρ.handle_rename state processId tasked)
      fun transition transition' rel => ⟨rfl, apply_rename ρ rel befores afters finishes, fun _ forced => by
        simp only at forced ⊢
        rw [Renaming.process_state, Renaming.process_queue]
        revert forced
        cases (state.process processId).queue with
        | nil => simp
        | cons entry rest =>
          simp only [List.map_cons]
          rw [forcedHead_rename ρ state fits processId mine tasked]
          exact id⟩)
    have tasked₀ := tasked
    rcases task with @⟨β, computation, finish, wait, loop⟩
    rcases task' with @⟨β', computation', finish', wait', loop'⟩
    unfold TaskRenamed at tasked
    obtain ⟨related, computes, finishes', waits, loops⟩ := tasked
    simp only at waits
    cases waits with
    | none =>
      simp only [Task.ownTagged, Kernel.map_eq]
      exact ListRel.map (ρ.own_rename state fits processId mine tasked₀)
        fun transition transition' rel => ⟨rfl, apply_rename ρ rel befores afters finishes,
          fun _ forced => ownFlag_rename ρ state processId rel forced⟩
    | some waited =>
      rename_i waiting waiting'
      obtain ⟨w, next⟩ := waiting
      obtain ⟨w', next'⟩ := waiting'
      obtain ⟨same, -⟩ := waited
      simp only at same
      subst same
      cases w with
      | choose domain =>
        simp only [Task.ownTagged, Renaming.wait, Kernel.map_eq, Kernel.zipIdx_eq]
        exact ListRel.map (ListRel.zipIdx (ρ.choices_rename state processId tasked₀))
          fun step step' ⟨rel, index⟩ => ⟨by simp [index, renameKey], apply_rename ρ rel befores afters finishes,
            fun _ forced => by simp at forced⟩
      | _ => exact .nil
  · simp only [Renaming.state_processes, Renaming.records, List.flatMap_map]
    refine ListRel.flatMap_self fun entry _ => ?_
    refine ListRel.append ?_ ?_
    · rw [← Renaming.state_exitLinks, List.filterMap_map]
      refine ListRel.filterMap_self fun target _ => ?_
      simp only [Function.comp_apply]
      rw [← Renaming.state_linkPhase, Option.map_map]
      cases state.linkPhase entry.1 target with
      | none => exact .none
      | some next =>
        exact .some ⟨rfl, (⟨(Renaming.state_normalize ρ next).symm, renamed, finishes, rfl⟩ :
          ConfigRenamed ρ outcome (.running next.normalize tasks finished false)
            (.running (ρ.state next).normalize tasks' finished' false)), fun alone _ => by simp [Key.takenAlone] at alone⟩
    · rw [← Renaming.state_phase]
      cases state.phase entry.1 with
      | none => exact .nil
      | some next =>
        exact .cons ⟨rfl, (⟨(Renaming.state_normalize ρ next).symm, renamed, finishes, rfl⟩ :
          ConfigRenamed ρ outcome (.running next.normalize tasks finished false)
            (.running (ρ.state next).normalize tasks' finished' false)), fun alone _ => by simp [Key.takenAlone] at alone⟩ .nil
  · refine ListRel.filterMap renamed ?_
    rintro ⟨processId, task⟩ ⟨processId', task'⟩ inside ⟨same, tasked⟩
    simp only at same tasked ⊢
    subst same
    have mine : state.alive processId := alive _ inside
    rw [ρ.unparks_rename state fits processId mine tasked, Renaming.process_state, Renaming.process_parked]
    split
    · cases (state.process processId).parked with
      | none => exact .none
      | some _ => exact .some ⟨rfl, ⟨by rw [← Renaming.state_unpark, ← Renaming.state_normalize], renamed,
          finishes, rfl⟩, fun alone _ => by simp [Key.takenAlone] at alone⟩
    · exact .none
  · rw [Renaming.firing_state]
    simp only [List.map_map]
    exact ListRel.map_self fun timer _ => ⟨rfl, (⟨by rw [← Renaming.state_fire, ← Renaming.state_normalize],
      renamed, finishes, rfl⟩ : ConfigRenamed ρ outcome (.running (state.fire timer).normalize tasks finished false)
        (.running ((ρ.state state).fire (ρ.timer timer)).normalize tasks' finished' false)), fun alone _ => by simp [Key.takenAlone] at alone⟩
  · have staged : (ρ.state state).persistent.staged = state.persistent.staged.map ρ.update := rfl
    rw [staged]
    cases state.persistent.staged with
    | none => exact .nil
    | some update => exact .cons ⟨rfl, ⟨by rw [← Renaming.state_commit, ← Renaming.state_normalize], renamed,
        finishes, rfl⟩, fun alone _ => by simp [Key.takenAlone] at alone⟩ .nil

/-- A process its history leaves waiting forever is rebuilt, from its history
erased, as asking to choose from no values, or starting a turn: a loop out of
turns waits forever where the process above it took another turn. -/
theorem replayAll_chooses {α : Type} (elapsed : PID → Nat → Nat) {root root' : Task α} (rootBelow : Rebuilt root root')
    (rootChooses : root.choosesNone = true → root'.choosesNone = true) :
    ∀ {inputs : List Input}, Settles elapsed root inputs → (replayAll elapsed root inputs).WaitsForever →
      (replayAll elapsed root' (eraseInputs inputs)).choosesNone = true ∨
        ∃ argument rest, eraseInputs inputs = .turn Canonical.turnsLeft argument :: rest
  | [], _, forever => .inl (rootChooses (choosesNone_of_forever forever))
  | input :: rest, ⟨settles, waits, continues, forever, _⟩, waiting => by
    have rebuilt := replayAll_below elapsed rootBelow settles
    by_cases same : input = .wait (.choose [])
    · have dropped : eraseInputs (input :: rest) = eraseInputs rest := by simp [eraseInputs, same]
      rw [dropped]
      exact replayAll_chooses elapsed rootBelow rootChooses settles (forever same)
    · have kept : eraseInputs (input :: rest) = input.eraseTurns :: eraseInputs rest := by
        simp [eraseInputs, same]
      rw [kept]
      by_cases idle : ∃ argument, input = .idle argument
      · obtain ⟨argument, rfl⟩ := idle
        exact .inr ⟨argument, _, rfl⟩
      · left
        have notForever : ¬ (replayAll elapsed root rest).WaitsForever := fun prev => same (waits prev)
        rw [replayAll_cons] at waiting ⊢
        obtain ⟨below, -⟩ := rebuilt
        revert below continues waiting notForever
        generalize replayAll elapsed root rest = prev
        generalize replayAll elapsed root' (eraseInputs rest) = prev'
        intro continues waiting notForever below
        cases below with
        | same loops =>
          exact replay_choosesNone elapsed loops input (fun argument same => idle ⟨argument, same⟩) continues
            (choosesNone_of_forever waiting)
        | idle waitsIdle spent => exact absurd (.mk waitsIdle) notForever

/-! ### Rebuilding a reached configuration

The configuration rebuilt from a reached configuration's key, erased, is above
it (`configOf_erase`). -/

/-- Erasing an input renames nothing, and erases its turns. -/
theorem input_unchanged (input : Input) :
    Id.run (Canonical.input Canonical.Names.unchanged input) = input.eraseTurns := by
  cases input <;> simp [Canonical.input, Canonical.environment_pure, Canonical.term_pure, Canonical.wait_pure,
    Input.eraseTurns] <;> rfl

/-- The key of a configuration, erased, holds its histories erased. -/
theorem erase_ofMemo (state : State) (tasks : List (PID × Task Term)) (hist : Hist)
    (finished : Option (Except Exception Term)) (exhausted : Bool) :
    Canonical.erase (Canonical.Key.ofMemo (MemoKey.of state tasks hist finished exhausted)) =
      ⟨state.key, tasks.map fun entry => (entry.1, (hist.lookup entry.1).map fun history =>
        (history.1, eraseInputs history.2.1)), finished, exhausted⟩ := by
  rw [Canonical.erase_eq]
  simp only [Canonical.Key.ofMemo, MemoKey.of, List.map_map]
  congr 1
  refine List.map_congr_left fun entry _ => ?_
  simp only [Function.comp_apply, Prod.mk.injEq, true_and]
  cases entry.1 |> hist.lookup with
  | none => rfl
  | some history =>
    simp only [Option.map_some, eraseInputs]
    rw [List.map_congr_left fun input _ => input_unchanged input]

/-- The roots a run starts from are below those the search explores: the
same processes, each below, as a run's loops take fewer turns. -/
def RootsBelow (rootsR roots : List (PID × Task Term)) : Prop :=
  ∀ origin rootR, rootsR.lookup origin = some rootR → ∃ root, roots.lookup origin = some root ∧ Rebuilt rootR root

theorem entries_erase (elapsed : PID → Nat → Nat) {rootsR roots : List (PID × Task Term)}
    (rootsBelow : RootsBelow rootsR roots) {hist : Hist} :
    ∀ {tasks : List (PID × Task Term)}, Explained elapsed rootsR tasks hist →
      ∃ entries, (tasks.map fun entry => (entry.1, (hist.lookup entry.1).map fun history =>
          (history.1, eraseInputs history.2.1))).mapM (entryOf elapsed roots) = some entries ∧
        ListRel (fun entry entry' => entry.1 = entry'.1 ∧ Rebuilt entry.2 entry'.2) tasks (entries.map (·.1))
  | [], _ => ⟨[], rfl, .nil⟩
  | (processId, task) :: rest, explained => by
    obtain ⟨origin, inputs, digest, rootR, history, rootedR, replayed, settles, -⟩ := explained (processId, task) (by simp)
    obtain ⟨root, rooted, rootBelow⟩ := rootsBelow origin rootR rootedR
    obtain ⟨entries, found, related⟩ := entries_erase elapsed rootsBelow (tasks := rest)
      fun entry mem => explained entry (List.mem_cons_of_mem _ mem)
    refine ⟨((processId, replayAll elapsed root (eraseInputs inputs)),
        (processId, origin, eraseInputs inputs, (0 : UInt64))) :: entries, ?_, ?_⟩
    · simp only at history
      simp only [List.map_cons, List.mapM_cons, history, Option.map_some, entryOf, rooted, found,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    · simp only at replayed
      exact .cons ⟨rfl, replayed ▸ replayAll_below elapsed rootBelow settles⟩ related

/-- A configuration is below the configuration rebuilt from its key, erased. -/
theorem configOf_erase (elapsed : PID → Nat → Nat) {rootsR roots : List (PID × Task Term)}
    (rootsBelow : RootsBelow rootsR roots) {state : State}
    {tasks : List (PID × Task Term)} {finished : Option (Except Exception Term)} {exhausted : Bool} {hist : Hist}
    (explained : Explained elapsed rootsR tasks hist) (within : state.elapsed = elapsed) :
    ∃ tasks' hist', configOf elapsed roots
        (Canonical.erase (Canonical.Key.ofMemo (MemoKey.of state tasks hist finished exhausted))) =
        some (.running state tasks' finished exhausted, hist') ∧
      ListRel (fun entry entry' => entry.1 = entry'.1 ∧ Rebuilt entry.2 entry'.2) tasks tasks' := by
  obtain ⟨entries, found, related⟩ := entries_erase elapsed rootsBelow explained
  refine ⟨entries.map (·.1), entries.map (·.2), ?_, related⟩
  rw [erase_ofMemo]
  simp only [configOf, found, Option.map_some]
  have same : state.key.state elapsed = state := by
    rw [← within]; rfl
  rw [same]

/-! ### Histories alike

The histories of processes a renaming relates, renamed, are those of the
renamed processes, erased (`HistRel`), and a step keeps them so when the inputs
the processes take in match. -/

/-- What an input is to anchoring a history: a turn, a first turn, a spawned
child's start, or anything else. -/
def _root_.Lynx.Concurrent.Input.anchoring : Input → Nat
  | .turn .. | .idle .. => 1
  | .start .. => 2
  | .child => 3
  | _ => 0

/-- Where a history anchors, by what its latest input is to anchoring. -/
private theorem anchorOf_cons (input : Input) (rest : List Input) :
    anchorOf (input :: rest) =
      if input.anchoring = 1 then some rest else if input.anchoring = 2 then some (input :: rest)
      else if input.anchoring = 3 then none else anchorOf rest := by
  cases input <;> rfl

/-- Taking in one more input, by what it is to anchoring. -/
private theorem pushInput_eq (input : Input) (inputs : List Input) :
    pushInput input inputs =
      if input.anchoring = 1 then input :: (anchorOf inputs).getD inputs else input :: inputs := by
  cases input <;> rfl

/-- A history mapped input by input, keeping what each is to anchoring, and
dropping only inputs that are nothing to it, anchors where it did. -/
theorem anchorOf_filterMap {f : Input → Option Input}
    (kinds : ∀ input output, f input = some output → output.anchoring = input.anchoring)
    (dropped : ∀ input, f input = none → input.anchoring = 0) :
    ∀ inputs : List Input, anchorOf (inputs.filterMap f) = (anchorOf inputs).map (·.filterMap f)
  | [] => rfl
  | input :: rest => by
    have ih := anchorOf_filterMap kinds dropped rest
    cases found : f input with
    | none =>
      rw [List.filterMap_cons_none found, ih, anchorOf_cons, dropped input found]
      rfl
    | some output =>
      rw [List.filterMap_cons_some found, anchorOf_cons, anchorOf_cons, kinds input output found]
      split
      · rfl
      · split
        · simp only [Option.map_some, List.filterMap_cons_some found]
        · split
          · rfl
          · exact ih

/-- Taking in one more input commutes with mapping histories input by input,
keeping what each input is to anchoring. -/
theorem pushInput_filterMap {f : Input → Option Input}
    (kinds : ∀ input output, f input = some output → output.anchoring = input.anchoring)
    (dropped : ∀ input, f input = none → input.anchoring = 0) (input : Input) (inputs : List Input) :
    (pushInput input inputs).filterMap f = match f input with
      | none => inputs.filterMap f
      | some output => pushInput output (inputs.filterMap f) := by
  cases found : f input with
  | none =>
    simp only [pushInput_eq, dropped input found, Nat.zero_ne_one, ↓reduceIte,
      List.filterMap_cons_none found]
  | some output =>
    dsimp only
    rw [pushInput_eq, pushInput_eq, kinds input output found, anchorOf_filterMap kinds dropped inputs]
    split
    · rw [List.filterMap_cons_some found]
      cases anchorOf inputs <;> rfl
    · rw [List.filterMap_cons_some found]

/-- A history as keys hold it, input by input. -/
def eraseStep (input : Input) : Option Input :=
  if input = .wait (.choose []) then none else some input.eraseTurns

/-- A history renamed as keys rename it, input by input. -/
def renameStep (ρ : Renaming) (input : Input) : Option Input :=
  if input = .wait (.choose []) then none else some (renameInput ρ input)

theorem eraseInputs_filterMap : ∀ inputs : List Input, eraseInputs inputs = inputs.filterMap eraseStep
  | [] => rfl
  | input :: rest => by
    have ih := eraseInputs_filterMap rest
    simp only [eraseInputs] at ih ⊢
    by_cases same : input = .wait (.choose []) <;> simp [eraseStep, same, ih]

theorem renameHistory_filterMap (ρ : Renaming) : ∀ inputs : List Input,
    (inputs.filter (· != .wait (.choose []))).map (renameInput ρ) = inputs.filterMap (renameStep ρ)
  | [] => rfl
  | input :: rest => by
    have ih := renameHistory_filterMap ρ rest
    by_cases same : input = .wait (.choose []) <;> simp [renameStep, same, ih]

theorem eraseStep_kinds (input output : Input) (found : eraseStep input = some output) :
    output.anchoring = input.anchoring := by
  simp only [eraseStep] at found
  split at found
  · cases found
  · cases found; cases input <;> rfl

theorem eraseStep_dropped (input : Input) (found : eraseStep input = none) : input.anchoring = 0 := by
  simp only [eraseStep] at found
  split at found
  · rename_i same; subst same; rfl
  · cases found

theorem renameStep_kinds (ρ : Renaming) (input output : Input) (found : renameStep ρ input = some output) :
    output.anchoring = input.anchoring := by
  simp only [renameStep] at found
  split at found
  · cases found
  · cases found; cases input <;> rfl

theorem renameStep_dropped (ρ : Renaming) (input : Input) (found : renameStep ρ input = none) :
    input.anchoring = 0 := by
  simp only [renameStep] at found
  split at found
  · rename_i same; subst same; rfl
  · cases found

/-- A history renamed as keys rename it. -/
def renameHistory (ρ : Renaming) (history : PID × List Input × UInt64) : PID × List Input :=
  (ρ.name history.1, history.2.1.filterMap (renameStep ρ))

/-- A history erased as keys hold it. -/
def eraseHistory (history : PID × List Input × UInt64) : PID × List Input :=
  (history.1, history.2.1.filterMap eraseStep)

/-- Histories of the processes `alive` names, renamed, are the histories of
the renamed processes, erased. -/
def HistRel (ρ : Renaming) (alive : PID → Prop) (hist hist' : Hist) : Prop :=
  ∀ processId, alive processId →
    (hist.lookup processId).map (renameHistory ρ) = (hist'.lookup (ρ.name processId)).map eraseHistory

/-- Inputs that rename and erase alike. -/
def InputsMatch (ρ : Renaming) (input input' : Input) : Prop := renameStep ρ input = eraseStep input'

theorem lookup_extend (hist : Hist) (processId other : PID) (input : Input) :
    (hist.extend processId input).lookup other =
      if other = processId then (hist.lookup processId).map fun history =>
        (history.1, pushInput input history.2.1, pushDigest history.1 history.2.2 input)
      else hist.lookup other := by
  split
  · rename_i same; subst same
    cases found : hist.lookup other with
    | none => simp [Hist.extend, found]
    | some history => obtain ⟨o, ins, d⟩ := history; simp [Hist.extend, found]
  · rename_i differ
    have : (other == processId) = false := by simp [differ]
    unfold Hist.extend
    split
    · simp only [List.lookup_cons, this]
      exact lookup_filter_other hist differ
    · rfl

/-- Extending a process's history by matching inputs keeps histories related. -/
theorem HistRel.extend {ρ : Renaming} {alive : PID → Prop} {hist hist' : Hist} (related : HistRel ρ alive hist hist')
    (processId : PID) {input input' : Input} (matching : InputsMatch ρ input input') :
    HistRel ρ alive (hist.extend processId input) (hist'.extend (ρ.name processId) input') := by
  intro other inside
  rw [lookup_extend, lookup_extend]
  by_cases same : other = processId
  · subst same
    simp only [ite_true]
    have := related other inside
    revert this
    cases hist.lookup other <;> cases hist'.lookup (ρ.name other) <;> simp [renameHistory, eraseHistory]
    rename_i history history'
    intro same₁ same₂
    rw [pushInput_filterMap (renameStep_kinds ρ) (renameStep_dropped ρ),
      pushInput_filterMap eraseStep_kinds eraseStep_dropped]
    simp only [InputsMatch] at matching
    rw [matching]
    refine ⟨same₁, ?_⟩
    cases eraseStep input' <;> simp [same₂]
  · have differ : ρ.name other ≠ ρ.name processId := fun h => same (Renaming.name_inj ρ |>.mp h)
    simp only [same, differ, ite_false]
    exact related other inside

/-- A process's own step keeps histories related, the spawned child's included,
when the inputs it takes in match. -/
theorem HistRel.stepOwn {ρ : Renaming} {alive : PID → Prop} {hist hist' : Hist} (related : HistRel ρ alive hist hist')
    {state state' : State} {tasks tasks' : List (PID × Task Term)} {processId : PID} {task task' : Task Term}
    (found : tasks.lookup processId = some task) (found' : tasks'.lookup (ρ.name processId) = some task')
    (inside : alive processId) (tracked : (hist.lookup processId).isSome)
    (matching : InputsMatch ρ (task.ownInput state processId) (task'.ownInput state' (ρ.name processId)))
    (event event' : Event) :
    HistRel ρ (fun other => alive other ∨ task.ownInput state processId = .spawn other)
      (hist.step state tasks (.own processId) event) (hist'.step state' tasks' (.own (ρ.name processId)) event') := by
  have extended := related.extend processId matching
  have here := related processId inside
  simp only [Hist.step, found, found']
  generalize task.ownInput state processId = input at matching extended ⊢
  generalize task'.ownInput state' (ρ.name processId) = input' at matching extended ⊢
  intro other alive'
  -- The child, if any, is renamed alike.
  have childRenamed : ∀ child, input = .spawn child → input' = .spawn (ρ.name child) := by
    intro child same
    subst same
    simp only [InputsMatch, renameStep, eraseStep] at matching
    split at matching
    · rename_i h; cases h
    · split at matching
      · cases matching
      · simp only [Option.some.injEq] at matching
        cases input' <;> simp_all [renameInput_spawn, Input.eraseTurns]
  -- And a spawn there is one here.
  have spawned : ∀ child', input' = .spawn child' → ∃ child, input = .spawn child := by
    intro child' same
    subst same
    simp only [InputsMatch, eraseStep, renameStep] at matching
    split at matching
    · simp_all
    · simp only [reduceCtorEq, ite_false, Option.some.injEq] at matching
      cases input <;> simp_all [renameInput_spawn, renameInput_env, renameInput_receive, renameInput_reply,
        renameInput_wait, renameInput_start, renameInput_turn, renameInput_idle, renameInput_canceled,
        Input.eraseTurns] <;> first | exact ⟨_, rfl⟩ | (revert matching; simp [renameInput, Canonical.input])
  by_cases spawning : ∃ child, input = .spawn child
  · obtain ⟨child, rfl⟩ := spawning
    have renamedChild := childRenamed child rfl
    subst renamedChild
    obtain ⟨⟨origin, inputs, digest⟩, found₁⟩ := Option.isSome_iff_exists.mp tracked
    have here' := here
    rw [found₁] at here'
    cases found₂ : hist'.lookup (ρ.name processId) with
    | none => rw [found₂] at here'; cases here'
    | some history' =>
      obtain ⟨origin', inputs', digest'⟩ := history'
      rw [found₂] at here'
      simp only [Option.map_some, Option.some.injEq, renameHistory, eraseHistory, Prod.mk.injEq] at here'
      simp only [found₁]
      by_cases same : other = child
      · subst same
        simp only [List.lookup_cons, beq_self_eq_true, Option.map_some, renameHistory, eraseHistory,
          List.filterMap_cons]
        simp [renameStep, eraseStep, renameInput, Canonical.input, Input.eraseTurns, here']
      · have differ : (other == child) = false := by simp [same]
        have differ' : (ρ.name other == ρ.name child) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq, Renaming.name_inj]; exact same
        simp only [List.lookup_cons, differ, differ']
        rcases alive' with alive' | spawned'
        · exact extended other alive'
        · cases spawned'; exact absurd rfl same
  · have notSpawn : ∀ child', input' ≠ .spawn child' := fun child' same' => spawning (spawned child' same')
    split
    · exact absurd ⟨_, rfl⟩ spawning
    split
    · exact absurd rfl (notSpawn _)
    rcases alive' with alive' | spawned'
    · exact extended other alive'
    · exact absurd ⟨other, spawned'⟩ spawning

/-- Handling a signal keeps histories related when the values the processes
resume with match. -/
theorem HistRel.stepHandle {ρ : Renaming} {alive : PID → Prop} {hist hist' : Hist} (related : HistRel ρ alive hist hist')
    {state state' : State} {tasks tasks' : List (PID × Task Term)} {processId : PID} {task task' : Task Term}
    (found : tasks.lookup processId = some task) (found' : tasks'.lookup (ρ.name processId) = some task')
    (matching : Option.Rel (InputsMatch ρ) (task.handleInput state processId) (task'.handleInput state' (ρ.name processId)))
    (event event' : Event) :
    HistRel ρ alive (hist.step state tasks (.handle processId) event)
      (hist'.step state' tasks' (.handle (ρ.name processId)) event') := by
  unfold Hist.step
  dsimp only
  rw [found, found']
  dsimp only
  revert matching
  generalize task.handleInput state processId = handled
  generalize task'.handleInput state' (ρ.name processId) = handled'
  intro matching
  cases matching with
  | none => exact related
  | some inputs => exact related.extend processId inputs

/-- Choosing keeps histories related when the values chosen match. -/
theorem HistRel.stepChoose {ρ : Renaming} {alive : PID → Prop} {hist hist' : Hist} (related : HistRel ρ alive hist hist')
    {state state' : State} {tasks tasks' : List (PID × Task Term)} {processId : PID} {task task' : Task Term}
    (found : tasks.lookup processId = some task) (found' : tasks'.lookup (ρ.name processId) = some task')
    {domain domain' : List Term} {next : Term → Result task.β} {next' : Term → Result task'.β}
    (waiting : task.wait = some (.choose domain, next)) (waiting' : task'.wait = some (.choose domain', next'))
    (index : Nat) (matching : Option.Rel (fun value value' => InputsMatch ρ (.reply value) (.reply value'))
      domain[index]? domain'[index]?) (event event' : Event) :
    HistRel ρ alive (hist.step state tasks (.choose processId index) event)
      (hist'.step state' tasks' (.choose (ρ.name processId) index) event') := by
  unfold Hist.step
  dsimp only
  rw [found, found']
  dsimp only
  rw [waiting, waiting']
  dsimp only
  revert matching
  generalize domain[index]? = chosen
  generalize domain'[index]? = chosen'
  intro matching
  cases matching with
  | none => exact related
  | some inputs => exact related.extend processId inputs


/-- The key of a configuration renamed is the key of another, erased, when their
states, processes and outcomes are renamed and their histories related. -/
theorem rename_ofMemo {ρ : Renaming} {state state' : State} {tasks tasks' : List (PID × Task Term)}
    {hist hist' : Hist} {finished finished' : Option (Except Exception Term)} {exhausted : Bool}
    (states : state' = ρ.state state) (pids : tasks'.map (·.1) = tasks.map fun entry => ρ.name entry.1)
    (hists : HistRel ρ (fun processId => processId ∈ tasks.map (·.1)) hist hist')
    (finishes : Option.Rel (ExceptRenamed ρ (ResultRenamed.Same ρ)) finished finished') :
    Canonical.rename ρ (Canonical.Key.ofMemo (MemoKey.of state tasks hist finished exhausted)) =
      Canonical.erase (Canonical.Key.ofMemo (MemoKey.of state' tasks' hist' finished' exhausted)) := by
  rw [erase_ofMemo]
  have stateEq : (Canonical.rename ρ (Canonical.Key.ofMemo (MemoKey.of state tasks hist finished exhausted))).state =
      state'.key := by
    rw [rename_state, states]
    exact Canonical.state_ofRenaming ρ state
  have tasksEq : (Canonical.rename ρ (Canonical.Key.ofMemo (MemoKey.of state tasks hist finished exhausted))).tasks =
      tasks'.map fun entry => (entry.1, (hist'.lookup entry.1).map fun history =>
        (history.1, eraseInputs history.2.1)) := by
    rw [rename_tasks]
    simp only [Canonical.Key.ofMemo, MemoKey.of, List.map_map]
    have : tasks'.map (fun entry => (entry.1, (hist'.lookup entry.1).map fun history =>
        (history.1, eraseInputs history.2.1))) =
        (tasks'.map (·.1)).map fun processId => (processId, (hist'.lookup processId).map fun history =>
          (history.1, eraseInputs history.2.1)) := by simp [List.map_map, Function.comp_def]
    rw [this, pids, List.map_map]
    refine List.map_congr_left fun entry mem => ?_
    have related := hists entry.1 (List.mem_map_of_mem mem)
    simp only [Function.comp_apply, Prod.mk.injEq, true_and]
    revert related
    cases hist.lookup entry.1 <;> cases hist'.lookup (ρ.name entry.1) <;>
      simp [renameHistory, eraseHistory, eraseInputs_filterMap, renameHistory_filterMap]
  have finishedEq : (Canonical.rename ρ (Canonical.Key.ofMemo (MemoKey.of state tasks hist finished exhausted))).finished =
      finished' := by
    simp only [Canonical.rename, Canonical.key, Id.run_bind, Id.run_pure, option_idRun_mapM, Canonical.Key.ofMemo,
      MemoKey.of]
    cases finishes with
    | none => rfl
    | some related =>
      cases related with
      | ok same => simp [same, Canonical.term_ofRenaming]
      | error raised => simp [Canonical.exception_ofRenaming]
  rw [← stateEq, ← tasksEq, ← finishedEq]
  rfl


/-! ### Guards -/

theorem envFits_spec {ρ : Renaming} {owner : PID} {env : Environment} (fits : envFits ρ owner env = true) :
    env.currentPid = owner ∧ ρ.EnvFits owner env := by
  simp only [envFits, Bool.and_eq_true, beq_iff_eq] at fits
  obtain ⟨⟨owned, one⟩, two⟩ := fits
  exact ⟨owned, owned, one, two⟩

theorem inputsFit_spec {ρ : Renaming} {origin : PID} :
    ∀ {owner : PID} {inputs : List Input}, inputsFit ρ origin owner inputs = true → InputsFit ρ origin owner inputs
  | owner, [], fits => by simpa [inputsFit, InputsFit] using fits
  | owner, input :: rest, fits => by
    cases input
    case child => exact inputsFit_spec (owner := owner.dropLast) (by simpa [inputsFit] using fits)
    case env view =>
      simp only [inputsFit, Bool.and_eq_true] at fits
      exact ⟨envFits_spec fits.1, inputsFit_spec fits.2⟩
    case receive view message =>
      simp only [inputsFit, Bool.and_eq_true] at fits
      exact ⟨envFits_spec fits.1, inputsFit_spec fits.2⟩
    all_goals exact ⟨trivial, inputsFit_spec (by simpa [inputsFit] using fits)⟩

/-- Expanding no points renames nothing. -/
theorem expandAt_empty : ∀ n, Canonical.expandAt #[] n = n
  | 0 => rfl
  | n + 1 => by simp [Canonical.expandAt, expandAt_empty n]

theorem expandAt_shift {points : Array Nat} {start : Nat} (shifts : shiftsFrom points start = true) :
    ∀ n, start ≤ n → Canonical.expandAt points (n + 1) = Canonical.expandAt points n + 1 := by
  intro n le
  simp only [Canonical.expandAt]
  by_cases inside : n + 1 < points.size
  · have := List.all_eq_true.mp shifts n (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    rcases this with (less | outside) | consecutive
    · omega
    · omega
    · omega
  · have : points.getD (n + 1) 0 = 0 := by simp [Array.getD, show ¬ n + 1 < points.size from inside]
    omega

private theorem getD_unborn {points : Canonical.Points} {processId : PID} {children child : Nat} {rest : PID}
    (later : children < child)
    (none : (points.keys).all (fun owner => !unborn processId children owner) = true) :
    points.getD (processId ++ child :: rest) #[] = #[] := by
  apply Std.HashMap.getD_eq_fallback
  intro mem
  have := List.all_eq_true.mp none _ (Std.HashMap.mem_keys.mpr mem)
  simp [unborn, later] at this
  rw [List.isPrefixOf_iff_prefix.mpr (List.prefix_append _ _)] at this
  cases this

theorem stateFits_spec {counts numbers : Canonical.Points} {state : StateKey} (fits : stateFits counts numbers state = true)
    (elapsed : PID → Nat → Nat) : (Canonical.expansion counts numbers).Fits (state.state elapsed) := by
  intro processId process mem live
  have checked := List.all_eq_true.mp fits (processId, process) mem
  simp only [live, Option.isSome_none, Bool.false_or, Bool.and_eq_true, List.all_append] at checked
  obtain ⟨⟨counted, numbered⟩, countsUnborn, numbersUnborn⟩ := checked
  refine ⟨fun n le => expandAt_shift counted n le, fun n le => expandAt_shift numbered n le, ?_⟩
  intro child later rest n
  simp only [Canonical.expansion]
  rw [getD_unborn later numbersUnborn, getD_unborn later countsUnborn]
  simp [expandAt_empty]


/-- Renamings that fit an environment, and its renamed environment, compose. -/
theorem EnvFits.comp {first second : Renaming} {owner : PID} {env : Environment}
    (fits : first.EnvFits owner env) (fits' : second.EnvFits (first.name owner) (first.envOf owner env)) :
    (first.comp second).EnvFits owner env := by
  obtain ⟨owned, one, two⟩ := fits
  obtain ⟨-, one', two'⟩ := fits'
  simp only [Renaming.envOf] at one' two'
  refine ⟨owned, ?_, ?_⟩
  · show second.count (first.name owner) (first.count owner (env.refCounter + 1)) =
      second.count (first.name owner) (first.count owner env.refCounter) + 1
    rw [one, one']
  · show second.count (first.name owner) (first.count owner (env.refCounter + 2)) =
      second.count (first.name owner) (first.count owner env.refCounter) + 2
    rw [two, two']

/-- The name of a descendant renamed. -/
theorem name_append_cons (ρ : Renaming) (parent : PID) (child : Nat) (rest : List Nat) :
    ρ.name (parent ++ child :: rest) = ρ.name parent ++ ρ.number parent child :: ρ.namesFrom (parent ++ [child]) rest := by
  have : ∀ (start : PID) (names : List Nat), ρ.namesFrom start (names ++ child :: rest) =
      ρ.namesFrom start names ++ ρ.number (start ++ names) child :: ρ.namesFrom (start ++ names ++ [child]) rest := by
    intro start names
    induction names generalizing start with
    | nil => simp
    | cons n names ih =>
      simp only [List.cons_append, Renaming.namesFrom_cons, ih, List.append_assoc, List.nil_append]
  simpa [Renaming.name] using this [] parent

/-- Renamings that fit a state, and its renamed state, compose. -/
theorem Fits.comp {first second : Renaming} {state : State} (fits : first.Fits state)
    (fits' : second.Fits (first.state state)) : (first.comp second).Fits state := by
  intro processId process mem live
  obtain ⟨counts, numbers, unborn⟩ := fits processId process mem live
  have mem' : (first.name processId, first.process processId process) ∈ (first.state state).processes :=
    List.mem_map.mpr ⟨_, mem, rfl⟩
  obtain ⟨counts', numbers', unborn'⟩ := fits' _ _ mem' (by simp [Renaming.process, live])
  simp only [Renaming.process] at counts' numbers' unborn'
  refine ⟨fun n le => ?_, fun n le => ?_, fun child later rest n => ?_⟩
  · show second.count (first.name processId) (first.count processId (n + 1)) =
      second.count (first.name processId) (first.count processId n) + 1
    rw [counts n le, counts' _ ((Renaming.count_le_iff first processId).mpr le)]
  · show second.number (first.name processId) (first.number processId (n + 1)) =
      second.number (first.name processId) (first.number processId n) + 1
    rw [numbers n le, numbers' _ ((Renaming.number_le_iff first processId).mpr le)]
  · obtain ⟨same, sameCount⟩ := unborn child later rest n
    have shifted : first.number processId child = first.number processId process.children + (child - process.children) := by
      have := first.number_shift numbers (child - process.children)
      rwa [Nat.add_sub_cancel' (Nat.le_of_lt later)] at this
    have later' : first.number processId process.children < first.number processId child := by
      rw [shifted]; omega
    have named := name_append_cons first processId child rest
    obtain ⟨renamedSame, renamedCount⟩ := unborn' _ later' (first.namesFrom (processId ++ [child]) rest) n
    refine ⟨?_, ?_⟩
    · show second.number (first.name (processId ++ child :: rest)) (first.number (processId ++ child :: rest) n) = n
      rw [same, named, renamedSame]
    · show second.count (first.name (processId ++ child :: rest)) (first.count (processId ++ child :: rest) n) = n
      rw [sameCount, named, renamedCount]

/-- What `keyGuards` checks of a key. -/
theorem keyGuards_spec {counts numbers : Canonical.Points} {fixed : List (PID × Nat)} {key : Canonical.Key}
    (guarded : keyGuards counts numbers fixed key = true) (elapsed : PID → Nat → Nat) :
    (Canonical.expansion counts numbers).Fits (key.state.state elapsed) ∧
    (∀ entry ∈ key.tasks, ∃ origin inputs, entry.2 = some (origin, inputs) ∧
      InputsFit (Canonical.expansion counts numbers) origin entry.1 inputs ∧
      ∀ input ∈ inputs, input.eraseTurns = input ∧ input ≠ .wait (.choose [])) ∧
    (∀ entry ∈ fixed, ∀ n ≤ entry.2, (Canonical.expansion counts numbers).count entry.1 n = n) ∧
    (∀ n, (Canonical.expansion counts numbers).number [] n = n) := by
  simp only [keyGuards, Bool.and_eq_true] at guarded
  obtain ⟨⟨⟨stated, histories⟩, fixes⟩, rooted⟩ := guarded
  simp only [List.all_eq_true] at histories fixes
  refine ⟨stateFits_spec stated elapsed, fun entry mem => ?_, fun entry mem n le => ?_,
    expandAt_rootFixed rooted⟩
  · have := histories entry mem
    obtain ⟨processId, history⟩ := entry
    cases history with
    | none => simp at this
    | some history =>
      obtain ⟨origin, inputs⟩ := history
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
      exact ⟨origin, inputs, rfl, inputsFit_spec this.1, fun input mem => this.2 input mem⟩
  · have := fixes entry mem n (List.mem_range.mpr (Nat.lt_succ_of_le le))
    simpa using this

/-! ### Keys and histories -/

/-- A history as keys hold it spawns its children where the history did. -/
theorem childrenSpawned_erase (elapsed : PID → Nat → Nat) {rootR root : Task Term} (rootBelow : Rebuilt rootR root) :
    ∀ {inputs : List Input}, Settles elapsed rootR inputs → ChildrenSpawned elapsed root (eraseInputs inputs)
  | [], _ => trivial
  | input :: rest, ⟨settles, _, _, _, spawning⟩ => by
    have previous := childrenSpawned_erase elapsed rootBelow settles
    by_cases dropped : input = .wait (.choose [])
    · have : eraseInputs (input :: rest) = eraseInputs rest := by simp [eraseInputs, dropped]
      rw [this]; exact previous
    · have kept : eraseInputs (input :: rest) = input.eraseTurns :: eraseInputs rest := by
        simp [eraseInputs, dropped]
      rw [kept]
      by_cases child : input = .child
      · subst child
        refine ⟨previous, ?_⟩
        obtain ⟨below, -⟩ := replayAll_below elapsed rootBelow settles
        have parent := spawning rfl
        revert below parent
        generalize replayAll elapsed rootR rest = task
        generalize replayAll elapsed root (eraseInputs rest) = task'
        intro below parent
        cases parent with
        | mk =>
          cases below with
          | same => exact ⟨_, _, _, _, _, _, rfl⟩
      · cases input <;> first | exact absurd rfl child | exact previous

/-- The histories a key's processes are rebuilt with relate to those of a
configuration whose key, erased, is the key renamed. -/
theorem histRel_of_entries (ρ : Renaming) (elapsed : PID → Nat → Nat) {roots : List (PID × Task Term)} {hist : Hist} :
    ∀ {keyTasks : List (PID × Option (PID × List Input))} {tasks : List (PID × Task Term)} {entries},
      keyTasks.mapM (entryOf elapsed roots) = some entries →
      (keyTasks.map fun (processId, history?) => (ρ.name processId, history?.map fun (origin, inputs) =>
          (ρ.name origin, (inputs.filter (· != .wait (.choose []))).map (renameInput ρ)))) =
        tasks.map (fun entry => (entry.1, (hist.lookup entry.1).map fun history =>
          (history.1, eraseInputs history.2.1))) →
      HistRel ρ (fun processId => processId ∈ keyTasks.map (·.1)) (entries.map (·.2)) hist
  | [], _, _, _, _ => fun _ inside => by simp at inside
  | (processId, history?) :: rest, tasks, entries, found, same => by
    cases tasks with
    | nil => simp at same
    | cons head tail =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at same
      obtain ⟨⟨named, histories⟩, same⟩ := same
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at found
      cases history? with
      | none => simp [entryOf] at found
      | some history =>
        obtain ⟨origin, inputs⟩ := history
        cases rootFound : roots.lookup origin with
        | none => simp [entryOf, rootFound] at found
        | some root =>
          cases restFound : rest.mapM (entryOf elapsed roots) with
          | none => simp [entryOf, rootFound, restFound] at found
          | some restEntries =>
            simp only [entryOf, rootFound, restFound, Option.map_some, Option.bind_some, Option.some.injEq] at found
            subst found
            have previous := histRel_of_entries ρ elapsed restFound same
            intro other inside
            simp only [List.map_cons, List.mem_cons] at inside
            by_cases here : other = processId
            · subst here
              simp only [List.map_cons, List.lookup_cons, beq_self_eq_true, Option.map_some]
              rw [named]
              revert histories
              cases hist.lookup head.1 <;>
                simp [renameHistory, eraseHistory, renameHistory_filterMap, eraseInputs_filterMap]
            · have differ : (other == processId) = false := by simp [here]
              simp only [List.map_cons, List.lookup_cons, differ]
              exact previous other (inside.resolve_left here)

/-! ### Fitting after a step -/

/-- Renaming a key erased is renaming it, as renaming erases too. -/
theorem rename_erase (ρ : Renaming) (key : Canonical.Key) :
    Canonical.rename ρ (Canonical.erase key) = Canonical.rename ρ key := by
  have : Canonical.Names.unchanged.comp (Canonical.ofRenaming ρ) = Canonical.ofRenaming ρ := rfl
  show Id.run (Canonical.key (Canonical.ofRenaming ρ) (Id.run (Canonical.key Canonical.Names.unchanged key))) = _
  rw [Canonical.key_comp, this]
  rfl

/-- The state of a key renamed, with the time elapsed, when it does not depend
on the process, is the state of the configuration whose key it is. -/
theorem state_of_rename {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count) {τ : Renaming} {key : Canonical.Key}
    {state : State} {tasks : List (PID × Task Term)} {hist : Hist} {finished : Option (Except Exception Term)}
    {exhausted : Bool} (renamed : Canonical.rename τ key =
      Canonical.erase (Canonical.Key.ofMemo (MemoKey.of state tasks hist finished exhausted)))
    (within : state.elapsed = elapsed) : τ.state (key.state.state elapsed) = state := by
  have states := congrArg Canonical.Key.state renamed
  rw [rename_state, erase_ofMemo] at states
  simp only at states
  rw [← renameState_key elapsed ignores, states, ← within]
  rfl

/-- The parent of a renamed process is the renamed parent. -/
theorem namesFrom_dropLast (ρ : Renaming) : ∀ (parent : PID) (names : List Nat),
    ρ.namesFrom parent names.dropLast = (ρ.namesFrom parent names).dropLast
  | _, [] => rfl
  | _, [_] => rfl
  | parent, n :: m :: rest => by
    simp only [List.dropLast_cons_cons, Renaming.namesFrom_cons]
    rw [namesFrom_dropLast ρ (parent ++ [n]) (m :: rest)]
    simp [Renaming.namesFrom_cons]

theorem name_dropLast (ρ : Renaming) (names : List Nat) : ρ.name names.dropLast = (ρ.name names).dropLast :=
  namesFrom_dropLast ρ [] names

/-- Renamings that fit a history, and the history renamed, compose. -/
theorem InputsFit.comp {first second : Renaming} {origin : PID} :
    ∀ {owner : PID} {inputs : List Input}, InputsFit first origin owner inputs →
      InputsFit second (first.name origin) (first.name owner) (inputs.map (renameInput first)) →
      InputsFit (first.comp second) origin owner inputs
  | owner, [], fits, _ => fits
  | owner, input :: rest, fits, fits' => by
    cases input
    case child =>
      have renamedChild : renameInput first .child = .child := rfl
      simp only [List.map_cons, renamedChild, InputsFit] at fits fits' ⊢
      rw [← name_dropLast] at fits'
      exact InputsFit.comp fits fits'
    case env view =>
      simp only [List.map_cons, renameInput_env, InputsFit, InputFits] at fits fits' ⊢
      obtain ⟨⟨owned, envFits⟩, restFits⟩ := fits
      obtain ⟨⟨-, envFits'⟩, restFits'⟩ := fits'
      subst owned
      exact ⟨⟨rfl, EnvFits.comp envFits envFits'⟩, InputsFit.comp restFits restFits'⟩
    case receive view message =>
      simp only [List.map_cons, renameInput_receive, InputsFit, InputFits] at fits fits' ⊢
      obtain ⟨⟨owned, envFits⟩, restFits⟩ := fits
      obtain ⟨⟨-, envFits'⟩, restFits'⟩ := fits'
      subst owned
      exact ⟨⟨rfl, EnvFits.comp envFits envFits'⟩, InputsFit.comp restFits restFits'⟩
    all_goals
      simp only [List.map_cons, renameInput_reply, renameInput_wait, renameInput_spawn, renameInput_start,
        renameInput_turn, renameInput_idle, renameInput_canceled, InputsFit, InputFits] at fits fits' ⊢
      first
        | exact ⟨trivial, InputsFit.comp fits.2 fits'.2⟩
        | exact ⟨trivial, InputsFit.comp fits.2 fits'⟩
        | exact ⟨trivial, InputsFit.comp fits fits'⟩

/-- Erasing a history keeps what it read. -/
theorem InputsFit.erase {ρ : Renaming} {origin : PID} :
    ∀ {owner : PID} {inputs : List Input}, InputsFit ρ origin owner inputs →
      InputsFit ρ origin owner (eraseInputs inputs)
  | owner, [], fits => fits
  | owner, input :: rest, fits => by
    by_cases dropped : input = .wait (.choose [])
    · subst dropped
      have : eraseInputs (.wait (.choose []) :: rest) = eraseInputs rest := by simp [eraseInputs]
      rw [this]
      exact InputsFit.erase (by simpa [InputsFit] using fits.2)
    · have kept : eraseInputs (input :: rest) = input.eraseTurns :: eraseInputs rest := by
        simp [eraseInputs, dropped]
      rw [kept]
      cases input
      case child => exact InputsFit.erase (owner := owner.dropLast) fits
      case env view => exact ⟨fits.1, InputsFit.erase fits.2⟩
      case receive view message => exact ⟨fits.1, InputsFit.erase fits.2⟩
      all_goals exact ⟨trivial, InputsFit.erase fits.2⟩

/-- The inputs a loop's later turns go on from fit as the history does. -/
theorem InputsFit.anchor {ρ : Renaming} {origin : PID} :
    ∀ {owner : PID} {inputs anchor : List Input}, InputsFit ρ origin owner inputs → anchorOf inputs = some anchor →
      InputsFit ρ origin owner anchor
  | _, [], _, _, found => by simp [anchorOf] at found
  | owner, input :: rest, anchor, fits, found => by
    cases input
    case child => simp [anchorOf] at found
    case turn =>
      simp only [anchorOf, Option.some.injEq] at found; subst found; exact fits.2
    case idle =>
      simp only [anchorOf, Option.some.injEq] at found; subst found; exact fits.2
    case start =>
      simp only [anchorOf, Option.some.injEq] at found; subst found; exact fits
    all_goals
      simp only [anchorOf] at found
      exact InputsFit.anchor fits.2 found

/-- Taking in an input that fits keeps a history fitting. -/
theorem InputsFit.push {ρ : Renaming} {origin owner : PID} {inputs : List Input} {input : Input}
    (fits : InputsFit ρ origin owner inputs) (fits' : InputFits ρ owner input) (notChild : input ≠ .child) :
    InputsFit ρ origin owner (pushInput input inputs) := by
  cases input
  case child => exact absurd rfl notChild
  case turn =>
    simp only [pushInput]
    refine ⟨trivial, ?_⟩
    cases found : anchorOf inputs with
    | none => exact fits
    | some anchor => exact fits.anchor found
  case idle =>
    simp only [pushInput]
    refine ⟨trivial, ?_⟩
    cases found : anchorOf inputs with
    | none => exact fits
    | some anchor => exact fits.anchor found
  all_goals exact ⟨fits', fits⟩

/-- What a live process takes in at its own step fits a renaming that fits the state. -/
theorem ownInput_fits {ρ : Renaming} {state : State} (fits : ρ.Fits state) {processId : PID}
    (alive : state.alive processId) {α : Type} (task : Task α) :
    InputFits ρ processId (task.ownInput state processId) := by
  rcases task with ⟨computation, finish, wait, loop⟩
  cases computation <;> simp only [Task.ownInput]
  case get => exact ⟨rfl, ρ.view_fits fits alive⟩
  case receive =>
    split
    · exact ⟨rfl, ρ.view_fits fits alive⟩
    · trivial
  case request =>
    repeat' split
    all_goals first | trivial | (unfold Loop.input; split <;> trivial)
  all_goals trivial

/-- A child a process spawns is its own child. -/
theorem ownInput_spawn_parent {α : Type} {state : State} {processId child : PID} {task : Task α}
    (spawned : task.ownInput state processId = .spawn child) : child.dropLast = processId := by
  rcases task with ⟨computation, finish, wait, loop⟩
  cases computation <;> simp only [Task.ownInput] at spawned
  case schedule options body next =>
    simp only [Input.spawn.injEq] at spawned
    subst spawned
    simp [State.spawnWith, Kernel.append_eq]
  case receive => split at spawned <;> cases spawned
  case request =>
    repeat' split at spawned
    all_goals first | cases spawned | (unfold Loop.input at spawned; split at spawned <;> cases spawned)
  all_goals cases spawned

/-- Histories of the processes `alive` names, each fitting a renaming. -/
def HistFits (ρ : Renaming) (alive : PID → Prop) (hist : Hist) : Prop :=
  ∀ processId, alive processId → ∃ origin inputs digest, hist.lookup processId = some (origin, inputs, digest) ∧
    InputsFit ρ origin processId inputs

/-- Taking in an input that fits keeps histories fitting. -/
theorem HistFits.extend {ρ : Renaming} {alive : PID → Prop} {hist : Hist} (fits : HistFits ρ alive hist)
    {processId : PID} {input : Input} (fits' : InputFits ρ processId input) (notChild : input ≠ .child) :
    HistFits ρ alive (hist.extend processId input) := by
  intro other inside
  obtain ⟨origin, inputs, digest, found, fitting⟩ := fits other inside
  rw [lookup_extend]
  split
  · rename_i same; subst same
    rw [found]
    exact ⟨origin, _, _, rfl, fitting.push fits' notChild⟩
  · exact ⟨origin, inputs, digest, found, fitting⟩

/-- A process's own step keeps histories fitting, the child's included. -/
theorem HistFits.stepOwn {ρ : Renaming} {alive : PID → Prop} {hist : Hist} (fits : HistFits ρ alive hist)
    {state : State} {tasks : List (PID × Task Term)} {processId : PID} {task : Task Term}
    (found : tasks.lookup processId = some task) (inside : alive processId)
    (fits' : InputFits ρ processId (task.ownInput state processId)) (notChild : task.ownInput state processId ≠ .child)
    (event : Event) :
    HistFits ρ (fun other => alive other ∨ task.ownInput state processId = .spawn other)
      (hist.step state tasks (.own processId) event) := by
  have extended := fits.extend fits' notChild
  obtain ⟨origin, inputs, digest, history, fitting⟩ := fits processId inside
  have parent : ∀ child, task.ownInput state processId = .spawn child → child.dropLast = processId :=
    fun _ spawned => ownInput_spawn_parent spawned
  simp only [Hist.step, found]
  generalize task.ownInput state processId = input at fits' notChild extended parent ⊢
  intro other alive'
  by_cases spawning : ∃ child, input = .spawn child
  · obtain ⟨child, rfl⟩ := spawning
    simp only [history]
    by_cases same : other = child
    · subst same
      simp only [List.lookup_cons, beq_self_eq_true]
      refine ⟨origin, _, _, rfl, ?_⟩
      show InputsFit ρ origin other.dropLast inputs
      rw [parent other rfl]
      exact fitting
    · have differ : (other == child) = false := by simp [same]
      simp only [List.lookup_cons, differ]
      rcases alive' with alive' | spawned'
      · exact extended other alive'
      · cases spawned'; exact absurd rfl same
  · split
    · exact absurd ⟨_, rfl⟩ spawning
    · rcases alive' with alive' | spawned'
      · exact extended other alive'
      · exact absurd ⟨other, spawned'⟩ spawning

/-- A renaming that fits a state fits it after any step its live processes take. -/
theorem fits_step {ρ : Renaming} {state : State} {tasks : List (PID × Task Term)}
    {finished : Option (Except Exception Term)} (fits : ρ.Fits state) (alive : ∀ entry ∈ tasks, state.alive entry.1)
    {event : Event} {next : State} {tasks' : List (PID × Task Term)} {finished' : Option (Except Exception Term)}
    {exhausted' : Bool} (step : Step (.running state tasks finished false) event (.running next tasks' finished' exhausted')) :
    ρ.Fits next :=
  ρ.fits_grows fits (Grows.successors state alive (event, _) step next tasks' finished' exhausted' rfl)

/-! ### Histories across a step -/

/-- The processes after a step are those before, or a child a process spawned
at its own step. -/
theorem step_pids {α : Type} {state : State} {tasks : List (PID × Task α)} {finished : Option (Except Exception α)}
    {key : Key} {event : Event} {next : Config α} {forced : Bool}
    (mem : (key, event, next, forced) ∈ (Config.running state tasks finished false).taggedSteps) :
    ∀ entry ∈ next.tasks, entry.1 ∈ tasks.map (·.1) ∨
      ∃ processId task, key = .own processId ∧ (processId, task) ∈ tasks ∧ task.ownInput state processId = .spawn entry.1 := by
  simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
    Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
    Prod.mk.injEq] at mem
  have kept : ∀ (before after : List (PID × Task α)) (transition : Transition α) (processId : PID) (task : Task α),
      (before, (processId, task), after) ∈ splits tasks →
      (∀ entry ∈ transition.tasks, entry.1 = processId ∨ (key = .own processId ∧ task.ownInput state processId = .spawn entry.1)) →
      ∀ entry ∈ (transition.apply before after finished false).tasks, entry.1 ∈ tasks.map (·.1) ∨
        ∃ processId task, key = .own processId ∧ (processId, task) ∈ tasks ∧ task.ownInput state processId = .spawn entry.1 := by
    intro before after transition processId task split own entry inside
    have shape := eq_of_mem_splits split
    unfold Transition.apply at inside
    split at inside
    · simp [Config.tasks] at inside
    · simp only [Config.tasks, Kernel.append_eq, List.mem_append] at inside
      rcases inside with (inside | inside) | inside
      · exact .inl (List.mem_map.mpr ⟨entry, by rw [shape]; simp [inside], rfl⟩)
      · rcases own entry inside with same | ⟨keyed, spawned⟩
        · exact .inl (List.mem_map.mpr ⟨(processId, task), by rw [shape]; simp, same.symm⟩)
        · exact .inr ⟨processId, task, keyed, by rw [shape]; simp, spawned⟩
      · exact .inl (List.mem_map.mpr ⟨entry, by rw [shape]; simp [inside], rfl⟩)
  rcases mem with ((((⟨⟨before, ⟨processId, task⟩, after⟩, split, (own | choose) | handle⟩ |
    ⟨⟨processId, _⟩, -, link | phase⟩) | ⟨⟨processId, task⟩, -, unpark⟩) | ⟨timer, -, rfl, rfl, rfl, -⟩) |
    ⟨update, -, rfl, rfl, rfl, -⟩)
  · obtain ⟨transition, possible, rfl, rfl, rfl, -⟩ := own
    refine kept before after transition processId task split fun entry inside => ?_
    rcases Task.own_replay possible entry inside with ⟨same, -⟩ | ⟨-, spawned, -⟩
    · exact .inl same
    · exact .inr ⟨rfl, (Task.ownInput_spawn possible).mpr spawned⟩
  · obtain ⟨⟨transition, index⟩, possible, rfl, rfl, rfl, -⟩ := choose
    obtain ⟨domain, next, value, -, -, tasks'⟩ := Task.choices_index possible
    refine kept before after transition processId task split fun entry inside => ?_
    rw [tasks'] at inside
    simp only [List.mem_singleton] at inside
    subst inside
    exact .inl rfl
  · obtain ⟨transition, possible, rfl, rfl, rfl, -⟩ := handle
    refine kept before after transition processId task split fun entry inside => ?_
    exact .inl (Task.handle_replay possible entry inside).1
  · obtain ⟨target, -, found⟩ := link
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨_, -, rfl, rfl, rfl, -⟩ := found
    exact fun entry inside => .inl (List.mem_map_of_mem inside)
  · split at phase
    · simp only [List.mem_singleton, Prod.mk.injEq] at phase
      obtain ⟨rfl, rfl, rfl, -⟩ := phase
      exact fun entry inside => .inl (List.mem_map_of_mem inside)
    · simp at phase
  · split at unpark
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at unpark
      obtain ⟨_, -, rfl, rfl, rfl, -⟩ := unpark
      exact fun entry inside => .inl (List.mem_map_of_mem inside)
    · cases unpark
  · exact fun entry inside => .inl (List.mem_map_of_mem inside)
  · exact fun entry inside => .inl (List.mem_map_of_mem inside)

/-- A process's own step starting to wait for a choice from no values takes
that in. -/
theorem ownInput_of_wait {α : Type} {state : State} {processId : PID} {task : Task α} {transition : Transition α}
    (mem : transition ∈ task.own state processId)
    (event : transition.event = .request processId (.choose []) none) :
    task.ownInput state processId = .wait (.choose []) := by
  rcases task with ⟨computation, finish, wait, loop⟩
  cases wait with
  | some => simp [Task.own] at mem
  | none =>
  cases computation with
  | request query next =>
    simp only [Task.own] at mem
    split at mem
    · simp only [List.mem_singleton] at mem; subst mem; simp at event
    · rename_i computation' state' answered
      simp only [List.mem_singleton] at mem; subst mem
      simp only [Event.request.injEq] at event
      obtain ⟨-, rfl, -⟩ := event
      simp [State.request] at answered
    · rename_i wait' state' answered
      simp only [List.mem_singleton] at mem; subst mem
      simp only [Event.request.injEq] at event
      obtain ⟨-, rfl, -⟩ := event
      have answered' := answered
      simp only [State.request, Answer.wait.injEq] at answered'
      obtain ⟨rfl, -⟩ := answered'
      simp only [Task.ownInput, answered]
    · simp at mem
  | receive timeout select next =>
    simp only [Task.own] at mem
    split at mem
    · simp at mem; subst mem; simp at event
    · repeat' split at mem
      all_goals first
        | simp at mem; done
        | (simp at mem; subst mem; simp at event)
  | error e => cases e <;> simp [Task.own, Task.returned, Task.ended] at mem <;> subst mem <;> simp at event
  | _ => simp [Task.own, Task.returned, Task.ended] at mem <;> subst mem <;> simp at event

/-- Looking up related lists, keyed by an injective map, finds related values. -/
theorem ListRel.lookup {β γ : Type 1} {entries : PID × β → PID × γ → Prop} {related : PID → β → γ → Prop}
    {f : PID → PID} (injective : ∀ p q, f p = f q → p = q)
    (conv : ∀ entry entry', entries entry entry' → entry'.1 = f entry.1 ∧ related entry.1 entry.2 entry'.2)
    (processId : PID) :
    ∀ {l : List (PID × β)} {l' : List (PID × γ)}, ListRel entries l l' →
      Option.Rel (related processId) (l.lookup processId) (l'.lookup (f processId))
  | [], [], .nil => .none
  | (p, x) :: _, (p', y) :: _, .cons head rest => by
    obtain ⟨same, rel⟩ := conv _ _ head
    simp only at same rel
    subst same
    simp only [List.lookup_cons]
    by_cases equal : processId = p
    · subst equal
      simp only [beq_self_eq_true]
      exact .some rel
    · have differ : (processId == p) = false := by simp [equal]
      have differ' : (f processId == f p) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h => equal (injective _ _ h)
      simp only [differ, differ']
      exact ListRel.lookup injective conv processId rest

/-- Inputs match when renaming one gives the other with its turns erased. -/
theorem inputsMatch_of {ρ : Renaming} {input input' : Input} (same : renameInput ρ input = input'.eraseTurns) :
    InputsMatch ρ input input' := by
  simp only [InputsMatch, renameStep, eraseStep]
  by_cases waiting : input = .wait (.choose [])
  · subst waiting
    rw [renameInput_wait] at same
    have waiting' : input' = .wait (.choose []) := by
      cases input' <;> simp_all [Input.eraseTurns, Renaming.wait]
    simp [waiting']
  · have waiting' : input' ≠ .wait (.choose []) := by
      rintro rfl
      exact waiting (Canonical.input_choose_nil (Canonical.ofRenaming ρ) (by simpa [Input.eraseTurns, renameInput] using same))
    simp [waiting, waiting', same]

/-- The value a process waiting for a choice is given at an index. -/
def choiceOf (task : Task Term) (index : Nat) : Option Term :=
  match task.wait with
  | some (.choose domain, _) => domain[index]?
  | _ => none

theorem step_choose (hist : Hist) (state : State) (tasks : List (PID × Task Term)) (processId : PID) (index : Nat)
    (event : Event) : hist.step state tasks (.choose processId index) event =
      match (tasks.lookup processId).bind fun task => choiceOf task index with
      | some value => hist.extend processId (.reply value)
      | none => hist := by
  simp only [Hist.step]
  cases tasks.lookup processId with
  | none => rfl
  | some task =>
    simp only [Option.bind_some, choiceOf]
    split <;> rename_i heq <;> simp only [heq] <;> split <;> simp_all

theorem choiceOf_rename {ρ : Renaming} {owner : PID} {outcome : Term → Term → Prop} {task task' : Task Term}
    (renamed : TaskRenamed ρ owner outcome task task') (index : Nat) :
    choiceOf task' index = (choiceOf task index).map (Term.rename ρ) := by
  obtain ⟨related, -, -, waits, -⟩ := renamed
  unfold choiceOf
  revert waits
  generalize task.wait = wait
  generalize task'.wait = wait'
  intro waits
  cases waits with
  | none => rfl
  | some same =>
    rename_i waiting waiting'
    obtain ⟨w, next⟩ := waiting
    obtain ⟨w', next'⟩ := waiting'
    obtain ⟨rfl, -⟩ := same
    cases w <;> simp [Renaming.wait]

theorem choiceOf_rebuilt {task task' : Task Term} (rebuilt : Rebuilt task task') (index : Nat) :
    choiceOf task index = choiceOf task' index := by
  obtain ⟨below, fresh⟩ := rebuilt
  cases below with
  | @same β computation finish wait loop loop' loops =>
    simp only [choiceOf]
    rcases wait with _ | ⟨w, n⟩
    · rfl
    · cases w <;> rfl
  | @idle β finish loop loop' next wait wait' computation' waits =>
    have fresh' := fresh (.mk waits)
    simp only at fresh'
    have left : choiceOf ⟨Result.request (.choose []) next, finish, wait, loop⟩ index = none := by
      rcases waits with rfl | rfl <;> simp [choiceOf]
    rw [left]
    rcases fresh' with rfl | ⟨next', rfl⟩ <;> simp [choiceOf]

/-- Renaming an input erases its turns. -/
theorem eraseTurns_renameInput (ρ : Renaming) (input : Input) :
    (renameInput ρ input).eraseTurns = renameInput ρ input := by
  cases input <;> rfl

theorem mem_of_lookup {β : Type u} : ∀ {l : List (PID × β)} {processId : PID} {value : β},
    l.lookup processId = some value → (processId, value) ∈ l
  | [], _, _, found => by simp at found
  | (p, x) :: rest, processId, value, found => by
    simp only [List.lookup_cons] at found
    split at found
    · rename_i same
      simp only [beq_iff_eq] at same
      subst same
      cases found
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup found)

theorem HistRel.mono {ρ : Renaming} {alive alive' : PID → Prop} {hist hist' : Hist}
    (related : HistRel ρ alive hist hist') (sub : ∀ processId, alive' processId → alive processId) :
    HistRel ρ alive' hist hist' := fun processId inside => related processId (sub processId inside)

/-- A step of a configuration and the same step of one it renames to, below
another, keep their histories related, the spawned child's included. -/
theorem histRel_step {ρ : Renaming} {stateD : State} {tasksD tasksX tasks : List (PID × Task Term)}
    {histD hist : Hist} (fitsD : ρ.Fits stateD) (aliveD : ∀ entry ∈ tasksD, stateD.alive entry.1)
    (renamed : TasksRenamed ρ (ResultRenamed.Same ρ) tasksD tasksX)
    (rebuilt : ListRel (fun entry entry' => entry.1 = entry'.1 ∧ Rebuilt entry.2 entry'.2) tasks tasksX)
    (distinctX : tasksX.Pairwise fun entry entry' => entry.1 ≠ entry'.1)
    (distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1)
    (related : HistRel ρ (fun processId => processId ∈ tasksD.map (·.1)) histD hist)
    (tracked : ∀ processId ∈ tasksD.map (·.1), (histD.lookup processId).isSome)
    {keyD : Key}
    (owns : ∀ processId, renameKey ρ keyD = .own processId → ∃ task task', (processId, task) ∈ tasks ∧
      (processId, task') ∈ tasksX ∧
      (task.ownInput (ρ.state stateD) processId).eraseTurns = (task'.ownInput (ρ.state stateD) processId).eraseTurns)
    (eventD event : Event) :
    HistRel ρ (fun processId => processId ∈ tasksD.map (·.1) ∨ ∃ owner task, keyD = .own owner ∧
        tasksD.lookup owner = some task ∧ task.ownInput stateD owner = .spawn processId)
      (histD.step stateD tasksD keyD eventD) (hist.step (ρ.state stateD) tasks (renameKey ρ keyD) event) := by
  have lookupX := fun processId => ListRel.lookup (related := fun owner task task' =>
    TaskRenamed ρ owner (ResultRenamed.Same ρ) task task') (fun _ _ same => (Renaming.name_inj ρ).mp same)
    (fun _ _ rel => rel) processId renamed
  have lookupC := fun processId => ListRel.lookup (related := fun _ task task' => Rebuilt task task')
    (f := id) (fun _ _ same => same) (fun _ _ rel => ⟨rel.1.symm, rel.2⟩) processId rebuilt
  simp only [id] at lookupC
  have lookups : ∀ owner, (tasksD.lookup owner = none ∧ tasks.lookup (ρ.name owner) = none) ∨
      ∃ taskD taskX taskC, tasksD.lookup owner = some taskD ∧ tasksX.lookup (ρ.name owner) = some taskX ∧
        tasks.lookup (ρ.name owner) = some taskC ∧ TaskRenamed ρ owner (ResultRenamed.Same ρ) taskD taskX ∧
        Rebuilt taskC taskX := by
    intro owner
    have foundX := lookupX owner
    have foundC := lookupC (ρ.name owner)
    revert foundX foundC
    cases tasksD.lookup owner <;> cases tasksX.lookup (ρ.name owner) <;> cases tasks.lookup (ρ.name owner) <;>
      intro foundX foundC <;> (try cases foundX) <;> (try cases foundC)
    · exact .inl ⟨rfl, rfl⟩
    · rename_i renamedX rebuiltC
      exact .inr ⟨_, _, _, rfl, rfl, rfl, renamedX, rebuiltC⟩
  cases keyD
  case own owner =>
    have foundX := lookupX owner
    cases foundD : tasksD.lookup owner with
    | none =>
      rw [foundD] at foundX
      cases foundX' : tasksX.lookup (ρ.name owner) with
      | some _ => rw [foundX'] at foundX; cases foundX
      | none =>
        have foundC := lookupC (ρ.name owner)
        rw [foundX'] at foundC
        cases foundC' : tasks.lookup (ρ.name owner) with
        | some _ => rw [foundC'] at foundC; cases foundC
        | none =>
          simp only [Hist.step, renameKey, foundD, foundC']
          exact related.mono fun processId inside => by
            rcases inside with inside | ⟨_, _, same, found, -⟩
            · exact inside
            · cases same; rw [foundD] at found; cases found
    | some taskD =>
      rw [foundD] at foundX
      cases foundX' : tasksX.lookup (ρ.name owner) with
      | none => rw [foundX'] at foundX; cases foundX
      | some taskX =>
      rw [foundX'] at foundX
      cases foundX with | some renamedX =>
      have foundC := lookupC (ρ.name owner)
      rw [foundX'] at foundC
      cases foundC' : tasks.lookup (ρ.name owner) with
      | none => rw [foundC'] at foundC; cases foundC
      | some taskC =>
      have memberD := mem_of_lookup foundD
      have inside : owner ∈ tasksD.map (·.1) := List.mem_map_of_mem memberD
      obtain ⟨task, task', member, member', erased⟩ := owns (ρ.name owner) rfl
      have sameC := lookup_of_mem distinct member
      rw [foundC'] at sameC
      cases sameC
      have sameX := lookup_of_mem distinctX member'
      rw [foundX'] at sameX
      cases sameX
      have matching : InputsMatch ρ (taskD.ownInput stateD owner) (taskC.ownInput (ρ.state stateD) (ρ.name owner)) := by
        apply inputsMatch_of
        rw [ownInput_rename ρ stateD fitsD owner (aliveD _ memberD) renamedX, erased]
      have stepped := related.stepOwn foundD foundC' inside (tracked owner inside) matching eventD event
      refine stepped.mono fun processId alive' => ?_
      rcases alive' with alive' | ⟨_, _, same, found, spawned⟩
      · exact .inl alive'
      · cases same; rw [foundD] at found; cases found; exact .inr spawned
  case handle owner =>
    rcases lookups owner with ⟨foundD, foundC⟩ | ⟨taskD, taskX, taskC, foundD, foundX, foundC, renamedX, rebuiltC⟩
    · simp only [Hist.step, renameKey, foundD, foundC]
      exact related.mono fun processId inside => by
        rcases inside with inside | ⟨_, _, same, -⟩
        · exact inside
        · cases same
    · have matching : Option.Rel (InputsMatch ρ) (taskD.handleInput stateD owner)
          (taskC.handleInput (ρ.state stateD) (ρ.name owner)) := by
        rw [handleInput_below _ _ rebuiltC, ← handleInput_rename ρ stateD owner renamedX]
        cases taskD.handleInput stateD owner with
        | none => exact .none
        | some input => exact .some (inputsMatch_of (eraseTurns_renameInput ρ input).symm)
      refine (related.stepHandle foundD foundC matching eventD event).mono fun processId inside => ?_
      rcases inside with inside | ⟨_, _, same, -⟩
      · exact inside
      · cases same
  case choose owner index =>
    simp only [renameKey]
    rw [step_choose, step_choose]
    rcases lookups owner with ⟨foundD, foundC⟩ | ⟨taskD, taskX, taskC, foundD, foundX, foundC, renamedX, rebuiltC⟩
    · simp only [foundD, foundC, Option.bind_none]
      exact related.mono fun processId inside => by
        rcases inside with inside | ⟨_, _, same, -⟩
        · exact inside
        · cases same
    · simp only [foundD, foundC, Option.bind_some]
      rw [choiceOf_rebuilt rebuiltC, choiceOf_rename renamedX]
      have restrict : HistRel ρ (fun processId => processId ∈ tasksD.map (·.1) ∨ ∃ owner' task, Key.choose owner index = .own owner' ∧
          tasksD.lookup owner' = some task ∧ task.ownInput stateD owner' = .spawn processId) histD hist :=
        related.mono fun processId inside => by
          rcases inside with inside | ⟨_, _, same, -⟩
          · exact inside
          · cases same
      cases choiceOf taskD index with
      | none => exact restrict
      | some value =>
        exact restrict.extend owner (inputsMatch_of (by rw [renameInput_reply]; rfl))
  all_goals
    simp only [Hist.step, renameKey]
    exact related.mono fun processId inside => by
      rcases inside with inside | ⟨_, _, same, -⟩
      · exact inside
      · cases same


/-- A process never takes in being spawned at its own step. -/
theorem ownInput_ne_child {α : Type} (state : State) (processId : PID) (task : Task α) :
    task.ownInput state processId ≠ .child := by
  intro same
  rcases task with ⟨computation, finish, wait, loop⟩
  cases computation <;> simp only [Task.ownInput] at same
  case receive => split at same <;> cases same
  case request =>
    repeat' split at same
    all_goals first | cases same | (unfold Loop.input at same; split at same <;> cases same)
  all_goals cases same

/-- Each step keeps the histories of the processes fitting a renaming that fits
the state, the spawned child's included. -/
theorem histFits_step {ρ : Renaming} {state : State} {tasks : List (PID × Task Term)} {hist : Hist}
    (fitsState : ρ.Fits state) (alive : ∀ entry ∈ tasks, state.alive entry.1)
    (fits : HistFits ρ (fun processId => processId ∈ tasks.map (·.1)) hist) (key : Key) (event : Event) :
    HistFits ρ (fun processId => processId ∈ tasks.map (·.1) ∨ ∃ owner task, key = .own owner ∧
        tasks.lookup owner = some task ∧ task.ownInput state owner = .spawn processId)
      (hist.step state tasks key event) := by
  have restrict : ∀ key' : Key, (∀ owner, key' ≠ Key.own owner) → HistFits ρ (fun processId => processId ∈ tasks.map (·.1) ∨
      ∃ owner task, key' = Key.own owner ∧ tasks.lookup owner = some task ∧ task.ownInput state owner = .spawn processId)
      hist := by
    intro key' notOwn processId inside
    rcases inside with inside | ⟨owner, _, same, -⟩
    · exact fits processId inside
    · exact absurd same (notOwn owner)
  have replied : ∀ owner value, HistFits ρ (fun processId => processId ∈ tasks.map (·.1)) (hist.extend owner (.reply value)) := by
    intro owner value processId inside
    exact HistFits.extend fits (input := .reply value) (processId := owner) trivial (by simp) processId inside
  cases key
  case own owner =>
    cases found : tasks.lookup owner with
    | none =>
      simp only [Hist.step, found]
      intro processId inside
      rcases inside with inside | ⟨_, _, same, found', -⟩
      · exact fits processId inside
      · cases same; rw [found] at found'; cases found'
    | some task =>
      have member := mem_of_lookup found
      have stepped := fits.stepOwn (state := state) found (List.mem_map_of_mem member)
        (ownInput_fits fitsState (alive _ member) task) (ownInput_ne_child state owner task) event
      intro processId inside
      refine stepped processId ?_
      rcases inside with inside | ⟨_, _, same, found', spawned⟩
      · exact .inl inside
      · cases same; rw [found] at found'; cases found'; exact .inr spawned
  case handle owner =>
    have base := restrict (.handle owner) (fun _ => by simp)
    simp only [Hist.step]
    cases found : tasks.lookup owner with
    | none => exact base
    | some task =>
      simp only
      cases handled : task.handleInput state owner with
      | none => exact base
      | some input =>
        obtain ⟨value, rfl⟩ := handleInput_reply handled
        intro processId inside
        rcases inside with inside | ⟨_, _, same, -⟩
        · exact replied owner value processId inside
        · cases same
  case choose owner index =>
    have base := restrict (.choose owner index) (fun _ => by simp)
    rw [step_choose]
    split
    · intro processId inside
      rcases inside with inside | ⟨_, _, same, -⟩
      · exact replied owner _ processId inside
      · cases same
    · exact base
  all_goals
    simp only [Hist.step]
    exact restrict _ (fun _ => by simp)

/-- The processes a key's configuration rebuilds are the key's, each with the
history the key holds for it. -/
theorem entries_spec (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) :
    ∀ {keyTasks : List (PID × Option (PID × List Input))} {entries},
      keyTasks.mapM (entryOf elapsed roots) = some entries →
      (entries.map (·.1)).map (·.1) = keyTasks.map (·.1) ∧
      ∀ processId ∈ keyTasks.map (·.1), ∃ origin inputs, (processId, some (origin, inputs)) ∈ keyTasks ∧
        (entries.map (·.2)).lookup processId = some (origin, inputs, 0)
  | [], _, found => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at found
    subst found
    simp
  | (processId, history?) :: rest, entries, found => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at found
    cases history? with
    | none => simp [entryOf] at found
    | some history =>
      obtain ⟨origin, inputs⟩ := history
      cases rootFound : roots.lookup origin with
      | none => simp [entryOf, rootFound] at found
      | some root =>
        cases restFound : rest.mapM (entryOf elapsed roots) with
        | none => simp [entryOf, rootFound, restFound] at found
        | some restEntries =>
          simp only [entryOf, rootFound, restFound, Option.map_some, Option.bind_some, Option.some.injEq] at found
          subst found
          obtain ⟨pids, histories⟩ := entries_spec elapsed roots restFound
          refine ⟨by simp only [List.map_cons] at pids ⊢; rw [pids], fun other inside => ?_⟩
          simp only [List.map_cons, List.mem_cons] at inside
          by_cases here : other = processId
          · subst here
            exact ⟨origin, inputs, List.mem_cons_self, by simp⟩
          · have differ : (other == processId) = false := by simp [here]
            obtain ⟨origin', inputs', member, lookedUp⟩ := histories other (inside.resolve_left here)
            refine ⟨origin', inputs', List.mem_cons_of_mem _ member, ?_⟩
            simp only [List.map_cons, List.lookup_cons, differ]
            exact lookedUp

/-- Processes renamed have distinct names when the renamed ones do. -/
theorem distinct_of_renamed {ρ : Renaming} {α : Type} {outcome : α → α → Prop} :
    ∀ {tasks tasks' : List (PID × Task α)}, TasksRenamed ρ outcome tasks tasks' →
      tasks'.Pairwise (fun entry entry' => entry.1 ≠ entry'.1) →
      tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons ⟨same, _⟩ rest, distinct => by
    rw [List.pairwise_cons] at distinct ⊢
    refine ⟨fun entry inside equal => ?_, distinct_of_renamed rest distinct.2⟩
    obtain ⟨entry', inside', same', _⟩ := ListRel.mem rest entry inside
    exact distinct.1 entry' inside' (by rw [same, same', equal])

/-- Processes renamed have the renamed names. -/
theorem pids_of_renamed {ρ : Renaming} {α : Type} {outcome : α → α → Prop} :
    ∀ {tasks tasks' : List (PID × Task α)}, TasksRenamed ρ outcome tasks tasks' →
      tasks'.map (·.1) = tasks.map fun entry => ρ.name entry.1
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons ⟨same, _⟩ rest => by
    simp only [List.map_cons, same, pids_of_renamed rest]

/-! ### Covering every reached configuration -/

/-- What a renaming of a key needs to rebuild it renamed. -/
structure KeyFits (elapsed : PID → Nat → Nat) (fixed : List (PID × Nat)) (ρ : Renaming)
    (key : Canonical.Key) : Prop where
  state : ρ.Fits (key.state.state elapsed)
  histories : ∀ entry ∈ key.tasks, ∃ origin inputs, entry.2 = some (origin, inputs) ∧
    InputsFit ρ origin entry.1 inputs ∧ ∀ input ∈ inputs, input.eraseTurns = input ∧ input ≠ .wait (.choose [])
  fixes : ∀ entry ∈ fixed, ∀ n ≤ entry.2, ρ.count entry.1 n = n
  rootChildren : ∀ n, ρ.number [] n = n

/-- What every configuration a run of the program reaches satisfies, for a
closed set of keys: a key in it, renamed, is its key erased. -/
structure Covered (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (fixed : List (PID × Nat))
    (keys : Std.HashMap Canonical.Key Nat) (config : Config Term) (hist : Hist) : Prop where
  reachable : config.Reachable elapsed
  explained : Explained elapsed roots config.tasks hist
  keyed : ∃ key ∈ keys, ∃ ρ, KeyFits elapsed fixed ρ key ∧ ∃ state tasks finished,
    config = .running state tasks finished false ∧
    Canonical.rename ρ key = Canonical.erase (Canonical.Key.ofMemo (MemoKey.of state tasks hist finished false))

/-- What every configuration a run reaches satisfies holds at its end. -/
theorem Config.Ready.run' {elapsed : PID → Nat → Nat} {config last : Config α} {events : List Event}
    (ready : config.Ready elapsed) (run : Run config events last) : last.Ready elapsed := by
  induction run with
  | refl => exact ready
  | step step _ ih => exact ih (ready.step step)

/-- A configuration a run reaches whose key erased is a given key, renamed. -/
structure CoveredAt (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (fixed : List (PID × Nat))
    (key : Canonical.Key) (ρ : Renaming) (config : Config Term) (hist : Hist) : Prop where
  reachable : config.Reachable elapsed
  explained : Explained elapsed roots config.tasks hist
  fits : KeyFits elapsed fixed ρ key
  keyed : ∃ state tasks finished, config = .running state tasks finished false ∧
    Canonical.rename ρ key = Canonical.erase (Canonical.Key.ofMemo (MemoKey.of state tasks hist finished false))

theorem Covered.of_at {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : List (PID × Nat)}
    {keys : Std.HashMap Canonical.Key Nat} {key : Canonical.Key} {ρ : Renaming} {config : Config Term} {hist : Hist}
    (member : key ∈ keys) (covered : CoveredAt elapsed roots fixed key ρ config hist) :
    Covered elapsed roots fixed keys config hist :=
  ⟨covered.reachable, covered.explained, key, member, ρ, covered.fits, covered.keyed⟩

theorem Covered.at {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : List (PID × Nat)}
    {keys : Std.HashMap Canonical.Key Nat} {config : Config Term} {hist : Hist}
    (covered : Covered elapsed roots fixed keys config hist) :
    ∃ key ∈ keys, ∃ ρ, CoveredAt elapsed roots fixed key ρ config hist := by
  obtain ⟨reachable, explained, key, member, ρ, fits, keyed⟩ := covered
  exact ⟨key, member, ρ, reachable, explained, fits, keyed⟩

/-- A process waiting forever takes in starting to wait. -/
theorem ownInput_waitsForever {α : Type} {task : Task α} (forever : task.WaitsForever) (state : State) (processId : PID) :
    task.ownInput state processId = .wait (.choose []) := by
  obtain @⟨β, finish, loop, next, wait, waits⟩ := forever
  simp [Task.ownInput, State.request]

/-- Erasing a history that starts waiting forever drops the wait. -/
theorem eraseInputs_pushWait (inputs : List Input) :
    eraseInputs (pushInput (.wait (.choose [])) inputs) = eraseInputs inputs := by
  simp [pushInput, eraseInputs]

/-- A configuration's key, erased, is the same once a process waiting forever
starts waiting. -/
theorem erase_ofMemo_wait {state : State} {tasks tasks' : List (PID × Task Term)} {hist : Hist}
    {finished : Option (Except Exception Term)} {processId : PID}
    (pids : tasks'.map (·.1) = tasks.map (·.1)) :
    Canonical.erase (Canonical.Key.ofMemo (MemoKey.of state tasks' (hist.extend processId (.wait (.choose [])))
        finished false)) =
      Canonical.erase (Canonical.Key.ofMemo (MemoKey.of state tasks hist finished false)) := by
  rw [erase_ofMemo, erase_ofMemo]
  have each : ∀ other, ((hist.extend processId (.wait (.choose []))).lookup other).map
      (fun history => (history.1, eraseInputs history.2.1)) =
      (hist.lookup other).map fun history => (history.1, eraseInputs history.2.1) := by
    intro other
    rw [lookup_extend]
    split
    · rename_i same; subst same
      cases hist.lookup other <;> simp [eraseInputs_pushWait]
    · rfl
  have mapped : ∀ (l : List (PID × Task Term)), l.map (fun entry =>
      (entry.1, ((hist.extend processId (.wait (.choose []))).lookup entry.1).map
        fun history => (history.1, eraseInputs history.2.1))) =
      (l.map (·.1)).map fun other => (other, (hist.lookup other).map
        fun history => (history.1, eraseInputs history.2.1)) := by
    intro l; simp [List.map_map, Function.comp_def, each]
  have mapped' : tasks.map (fun entry => (entry.1, (hist.lookup entry.1).map
        fun history => (history.1, eraseInputs history.2.1))) =
      (tasks.map (·.1)).map fun other => (other, (hist.lookup other).map
        fun history => (history.1, eraseInputs history.2.1)) := by
    simp [List.map_map, Function.comp_def]
  rw [mapped, mapped', pids]

/-- Lists related with equal first components have the same first components. -/
theorem pids_of_rel {γ δ : Type 1} {related : γ → δ → Prop} {first : γ → PID} {second : δ → PID}
    {l : List γ} {l' : List δ} (rel : ListRel (fun x y => first x = second y ∧ related x y) l l') :
    l.map first = l'.map second := by
  induction rel with
  | nil => rfl
  | cons head _ ih => simp [head.1, ih]

/-- Processes rebuilt are above. -/
theorem tasksBelow_of_rebuilt {tasks tasks' : List (PID × Task Term)}
    (rebuilt : ListRel (fun entry entry' => entry.1 = entry'.1 ∧ Rebuilt entry.2 entry'.2) tasks tasks') :
    TasksBelow .positive tasks tasks' := by
  induction rebuilt with
  | nil => exact .nil
  | cons head _ ih => exact .cons ⟨head.1, head.2.1⟩ ih

/-- The histories of a key covering a reached configuration fit its renaming,
and rebuild the children they spawned. -/
theorem historiesFit {elapsed : PID → Nat → Nat} {rootsR roots : List (PID × Task Term)} {fixed : List (PID × Nat)}
    (rootsBelow : RootsBelow rootsR roots)
    (rooted : ∀ ρ : Renaming, (∀ entry ∈ fixed, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → (∀ n, ρ.number [] n = n) →
      ∀ origin root, roots.lookup origin = some root → ρ.name origin = origin ∧
        TaskRenamed ρ origin (ResultRenamed.Same ρ) root root)
    {ρ : Renaming} {keyK : Canonical.Key} (fitsK : KeyFits elapsed fixed ρ keyK)
    {state : State} {tasks : List (PID × Task Term)} {hist : Hist} {finished : Option (Except Exception Term)}
    (explained : Explained elapsed rootsR tasks hist)
    (renamedK : Canonical.rename ρ keyK = Canonical.erase (Canonical.Key.ofMemo (MemoKey.of state tasks hist finished false))) :
    ∀ processId origin inputs, (processId, some (origin, inputs)) ∈ keyK.tasks →
      HistoryFits elapsed ρ roots processId origin inputs := by
  intro processId origin inputs inside
  obtain ⟨origin', inputs', same, fits, erased⟩ := fitsK.histories _ inside
  simp only [Option.some.injEq, Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  refine ⟨fits, erased, fun root found => ?_⟩
  -- The reached history of the renamed process, erased, is this one renamed.
  have renamedTasks := congrArg Canonical.Key.tasks renamedK
  rw [rename_tasks, erase_ofMemo] at renamedTasks
  simp only at renamedTasks
  have : (ρ.name processId, some (ρ.name origin, (inputs.filter (· != .wait (.choose []))).map (renameInput ρ))) ∈
      tasks.map fun entry => (entry.1, (hist.lookup entry.1).map fun history =>
        (history.1, eraseInputs history.2.1)) := by
    rw [← renamedTasks]
    exact List.mem_map.mpr ⟨_, inside, rfl⟩
  obtain ⟨⟨processId', task⟩, member, same⟩ := List.mem_map.mp this
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, historyOf⟩ := same
  obtain ⟨originC, inputsC, digest, rootC, history, rootedC, -, settles, -⟩ := explained _ member
  simp only at history
  rw [history] at historyOf
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at historyOf
  obtain ⟨sameOrigin, sameInputs⟩ := historyOf
  have fixedOrigin := (rooted ρ fitsK.fixes fitsK.rootChildren origin root found).1
  rw [fixedOrigin] at sameOrigin
  subst sameOrigin
  obtain ⟨root', found', below⟩ := rootsBelow _ _ rootedC
  rw [found] at found'
  simp only [Option.some.injEq] at found'
  subst found'
  rw [filter_waits fun input mem => (erased input mem).2] at sameInputs
  rw [← sameInputs]
  exact childrenSpawned_erase elapsed below settles

/-- A step of a configuration covered by a key leads to one covered by the
key of the matching step of the configuration the key stands for, when that
step is checked (`checks`), or, when a process starts waiting forever, to one
covered by the same key. -/
theorem Covered.step_core {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count)
    {roots : List (PID × Task Term)} {fixed : List (PID × Nat)}
    (rootPids : ∀ entry ∈ fixed, entry.1 = [])
    (rooted : ∀ ρ : Renaming, (∀ entry ∈ fixed, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → (∀ n, ρ.number [] n = n) →
      ∀ origin root, roots.lookup origin = some root → ρ.name origin = origin ∧
        TaskRenamed ρ origin (ResultRenamed.Same ρ) root root)
    {rootsR : List (PID × Task Term)} (rootsBelow : RootsBelow rootsR roots)
    {state : State} {tasks : List (PID × Task Term)} {finished : Option (Except Exception Term)} {hist : Hist}
    {keyK : Canonical.Key} {ρ : Renaming}
    (covered : CoveredAt elapsed rootsR fixed keyK ρ (.running state tasks finished false) hist)
    {configD : Config Term} {histD : Hist} (rebuiltD : configOf elapsed roots keyK = some (configD, histD))
    (Good : Canonical.Key → Prop)
    {key : Key} {event : Event} {next : Config Term} {forced : Bool}
    (checks : ∀ keyD eventD nextD forcedD, (keyD, eventD, nextD, forcedD) ∈ configD.taggedSteps →
      key = renameKey ρ keyD → (∃ state tasks finished, nextD = .running state tasks finished false) ∧
        ∃ childKey, keyOf fixed (stepped configD histD (keyD, eventD, nextD, forcedD)).1
          (stepped configD histD (keyD, eventD, nextD, forcedD)).2 = some childKey ∧ Good childKey)
    (mem : (key, event, next, forced) ∈ (Config.running state tasks finished false).taggedSteps) :
    (∃ childKey, Good childKey ∧ ∃ ρ', CoveredAt elapsed rootsR fixed childKey ρ' next (hist.step state tasks key event)) ∨
      ∃ processId task, key = .own processId ∧ (processId, task) ∈ tasks ∧ task.WaitsForever ∧
        CoveredAt elapsed rootsR fixed keyK ρ next (hist.step state tasks key event) := by
  obtain ⟨reachable, explained, fitsK, state₀, tasks₀, finished₀, same, renamedK⟩ := covered
  simp only [Config.running.injEq, and_true] at same
  obtain ⟨rfl, rfl, rfl⟩ := same
  have step := Config.step_of_stepOf (reachable.stepOf mem)
  have reachable' := reachable.step step
  have within : state.elapsed = elapsed := reachable.1.1.2.1
  have distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1 := reachable.2.1
  have distinctNext : next.distinctTasks = true := by
    obtain ⟨state', tasks', finished', exhausted', rfl⟩ : ∃ state' tasks' finished' exhausted',
        next = .running state' tasks' finished' exhausted' :=
      Config.successors_running (event, next) step
    exact distinctTasks_of_pairwise reachable'.2.1
  have explained' := Explained.step explained within distinct mem distinctNext
  -- The configuration above the reached one, rebuilt from its key erased.
  have explainedC : Explained elapsed rootsR tasks hist := explained
  obtain ⟨tasksX, histX, rebuiltX, rebuiltTasks⟩ := configOf_erase (roots := roots) (finished := finished)
    (exhausted := false) elapsed rootsBelow explainedC within
  -- The configuration the key stands for, which renames to it.
  have historiesK := historiesFit rootsBelow rooted fitsK explainedC renamedK
  obtain ⟨configX', histX', rebuiltX', renamedD⟩ := configOf_rename elapsed ignores ρ
    (rooted ρ fitsK.fixes fitsK.rootChildren) rebuiltD historiesK
  rw [renamedK, rebuiltX] at rebuiltX'
  simp only [Option.some.injEq, Prod.mk.injEq] at rebuiltX'
  obtain ⟨rfl, rfl⟩ := rebuiltX'
  have belowX : TasksBelow .positive tasks tasksX := by
    exact tasksBelow_of_rebuilt rebuiltTasks
  rcases taggedStep_below belowX reachable.1.2.1 mem with ⟨nextX, forcedX, memX, belowNext, ownsX⟩ |
    ⟨processId, task, rfl, inside, forever, rfl, belowNext⟩
  · -- The step X takes, and the step the configuration the key stands for takes.
    rcases configD with _ | ⟨stateD, tasksD, finishedD, exhaustedD⟩
    · exact absurd renamedD id
    obtain ⟨stateRenamed, tasksRenamed, finishes, exhaustedSame⟩ := renamedD
    subst exhaustedSame
    simp only [configOf, Option.map_eq_some_iff] at rebuiltD
    obtain ⟨entries, foundEntries, sameD⟩ := rebuiltD
    simp only [Prod.mk.injEq, Config.running.injEq] at sameD
    obtain ⟨⟨stateD_eq, tasksD_eq, -⟩, histD_eq⟩ := sameD
    subst tasksD_eq histD_eq
    obtain ⟨pidsD, historiesD⟩ := entries_spec elapsed roots foundEntries
    have fitsD : ρ.Fits stateD := stateD_eq ▸ fitsK.state
    have pidsX := pids_of_rel (first := fun entry : PID × Task Term => entry.1)
      (second := fun entry : PID × Task Term => entry.1) rebuiltTasks
    have aliveX : ∀ entry ∈ tasksX, (ρ.state stateD).alive entry.1 := by
      intro entry inside
      have : entry.1 ∈ tasks.map (·.1) := by rw [pidsX]; exact List.mem_map_of_mem inside
      obtain ⟨entry', inside', same⟩ := List.mem_map.mp this
      rw [← stateRenamed, ← same]
      exact reachable.2.2.1 entry' inside'
    have aliveD := ρ.alive_of_renamed tasksRenamed aliveX
    have distinctX : tasksX.Pairwise fun entry entry' => entry.1 ≠ entry'.1 := by
      have mapped := List.pairwise_map.mpr distinct
      rw [pidsX] at mapped
      exact List.pairwise_map.mp mapped
    have distinctD := distinct_of_renamed tasksRenamed distinctX
    -- The key's histories, renamed, are the reached ones erased.
    have renamedTasks := congrArg Canonical.Key.tasks renamedK
    rw [rename_tasks, erase_ofMemo] at renamedTasks
    simp only at renamedTasks
    have relatedD := histRel_of_entries ρ elapsed foundEntries renamedTasks
    rw [← pidsD] at relatedD historiesD
    have tracked : ∀ processId ∈ (entries.map (·.1)).map (·.1), ((entries.map (·.2)).lookup processId).isSome := by
      intro processId inside
      obtain ⟨_, _, -, found⟩ := historiesD processId inside
      rw [found]; rfl
    have histFitsD : HistFits ρ (fun processId => processId ∈ (entries.map (·.1)).map (·.1)) (entries.map (·.2)) := by
      intro processId inside
      obtain ⟨origin, inputs, member, found⟩ := historiesD processId inside
      obtain ⟨origin', inputs', same, fits, -⟩ := fitsK.histories _ member
      simp only [Option.some.injEq, Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      exact ⟨origin, inputs, 0, found, fits⟩
    have related := taggedSteps_rename ρ stateD fitsD aliveD tasksRenamed finishes
    rw [← stateRenamed] at related
    obtain ⟨⟨keyD, eventD, nextD, forcedD⟩, memD, sameKey, renamedNext, -⟩ := ListRel.mem' related _ memX
    simp only at sameKey renamedNext
    subst sameKey
    have stepD := Config.step_of_stepOf (Config.stepOf_of_tagged distinctD memD)
    obtain ⟨⟨stateD', tasksD', finishedD', rfl⟩, keyK', keyed', memberK'⟩ := checks _ _ _ _ memD rfl
    simp only [stepped] at keyed'
    -- The successors: X's and the reached one's.
    rcases nextX with _ | ⟨stateX', tasksX', finishedX', exhaustedX'⟩
    · exact absurd renamedNext id
    obtain ⟨stateX'_eq, tasksRenamed', finishes', exhaustedX'_eq⟩ := renamedNext
    subst exhaustedX'_eq
    rcases next with _ | ⟨stateN, tasksN, finishedN, exhaustedN⟩
    · exact absurd belowNext id
    obtain ⟨stateN_eq, tasksBelowN, finishedN_eq, exhaustedN_eq⟩ := belowNext
    subst stateN_eq finishedN_eq exhaustedN_eq
    have withinN : (ρ.state stateD').elapsed = elapsed := by
      rw [← stateX'_eq]; exact reachable'.1.1.2.1
    have withinD' : stateD'.elapsed = elapsed := by
      funext processId count
      rw [← ρ.state_elapsed stateD' processId, withinN, ignores]
    have fitsD' : ρ.Fits stateD' := fits_step fitsD aliveD stepD
    -- The processes after D's step: those before, or a child spawned.
    have grown : ∀ processId ∈ tasksD'.map (·.1), processId ∈ (entries.map (·.1)).map (·.1) ∨
        ∃ owner task, keyD = .own owner ∧ (entries.map (·.1)).lookup owner = some task ∧
          task.ownInput stateD owner = .spawn processId := by
      intro processId inside
      obtain ⟨entry, inside', rfl⟩ := List.mem_map.mp inside
      rcases step_pids memD entry inside' with old | ⟨owner, task, keyed, member, spawned⟩
      · exact .inl old
      · exact .inr ⟨owner, task, keyed, lookup_of_mem distinctD member, spawned⟩
    -- The next key, and the expansion that renames it to the successor's.
    simp only [keyOf] at keyed'
    revert keyed'
    generalize Canonical.canonicalPoints _ fixed = points
    obtain ⟨keyC, counts, numbers⟩ := points
    intro keyed'
    simp only at keyed'
    split at keyed'
    · rename_i guards
      simp only [Option.some.injEq] at keyed'
      subst keyed'
      simp only [Bool.and_eq_true, beq_iff_eq] at guards
      obtain ⟨renamedK', guarded⟩ := guards
      obtain ⟨fitsτ, historiesτ, fixesτ, rootτ⟩ := keyGuards_spec guarded elapsed
      refine .inl ⟨keyC, memberK', (Canonical.expansion counts numbers).comp ρ, reachable', explained',
        ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · refine Fits.comp fitsτ ?_
        rw [state_of_rename ignores renamedK' withinD']
        exact fitsD'
      · intro entry inside
        obtain ⟨origin, inputs, isSome, fitsT, erased⟩ := historiesτ entry inside
        refine ⟨origin, inputs, isSome, InputsFit.comp fitsT ?_, erased⟩
        have renamedTasks' := congrArg Canonical.Key.tasks renamedK'
        rw [rename_tasks, erase_ofMemo] at renamedTasks'
        simp only at renamedTasks'
        have member : ((Canonical.expansion counts numbers).name entry.1,
            some ((Canonical.expansion counts numbers).name origin,
              (inputs.filter (· != .wait (.choose []))).map (renameInput (Canonical.expansion counts numbers)))) ∈
            tasksD'.map fun entry => (entry.1, ((Hist.step (entries.map (·.2)) stateD (entries.map (·.1)) keyD eventD).lookup
              entry.1).map fun history => (history.1, eraseInputs history.2.1)) := by
          rw [← renamedTasks']
          refine List.mem_map.mpr ⟨entry, inside, ?_⟩
          obtain ⟨processId, history?⟩ := entry
          simp only at isSome
          subst isSome
          rfl
        obtain ⟨entryD, insideD, same⟩ := List.mem_map.mp member
        simp only [Prod.mk.injEq] at same
        obtain ⟨namedD, historyD⟩ := same
        have stepFits := histFits_step fitsD aliveD histFitsD keyD eventD entryD.1
          (grown _ (List.mem_map_of_mem insideD))
        obtain ⟨originD, inputsD, digestD, foundD, fitsD⟩ := stepFits
        rw [foundD] at historyD
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at historyD
        obtain ⟨sameOrigin, sameInputs⟩ := historyD
        rw [filter_waits fun input mem => (erased input mem).2] at sameInputs
        rw [← sameOrigin, ← namedD, ← sameInputs]
        exact fitsD.erase
      · intro entry inside n le
        have root := rootPids entry inside
        have fixesτ' := fixesτ entry inside n le
        have fixesρ := fitsK.fixes entry inside n le
        show ρ.count ((Canonical.expansion counts numbers).name entry.1)
          ((Canonical.expansion counts numbers).count entry.1 n) = n
        rw [fixesτ', root]
        rw [root] at fixesρ
        exact fixesρ
      · intro n
        show ρ.number ((Canonical.expansion counts numbers).name []) ((Canonical.expansion counts numbers).number [] n) = n
        rw [rootτ n, Renaming.name_nil, fitsK.rootChildren n]
      · refine ⟨ρ.state stateD', tasksN, finishedX', by rw [stateX'_eq], ?_⟩
        rw [← Canonical.rename_comp, renamedK', rename_erase]
        have hists := histRel_step fitsD aliveD tasksRenamed rebuiltTasks distinctX distinct relatedD tracked
          (by rw [← stateRenamed]; exact ownsX) eventD event
        rw [← stateRenamed] at hists
        refine rename_ofMemo rfl ?_ (hists.mono fun processId inside => grown processId inside) finishes'
        rw [pids_of_rel (first := fun entry : PID × Task Term => entry.1)
          (second := fun entry : PID × Task Term => entry.1) tasksBelowN, pids_of_renamed tasksRenamed']
    · cases keyed'
  · -- A process waiting forever starts waiting: the key stays.
    refine .inr ⟨processId, task, rfl, inside, forever, reachable', explained', fitsK, ?_⟩
    rcases next with _ | ⟨state', tasks', finished', exhausted'⟩
    · exact absurd belowNext id
    obtain ⟨sameState, tasksBelow, sameFinished, sameExhausted⟩ := belowNext
    subst sameState sameFinished sameExhausted
    refine ⟨state, tasks', finished, rfl, ?_⟩
    have found : tasks.lookup processId = some task := lookup_of_mem distinct inside
    have stepped : hist.step state tasks (.own processId) (.request processId (.choose []) none) =
        hist.extend processId (.wait (.choose [])) := by
      simp only [Hist.step, found, ownInput_waitsForever forever]
    rw [stepped, renamedK]
    have pids : tasks'.map (·.1) = tasks.map (·.1) := by
      rw [pids_of_rel (first := fun entry : PID × Task Term => entry.1)
          (second := fun entry : PID × Task Term => entry.1) tasksBelow,
        ← pids_of_rel (first := fun entry : PID × Task Term => entry.1)
          (second := fun entry : PID × Task Term => entry.1) rebuiltTasks]
    exact (erase_ofMemo_wait pids).symm

/-- A root computation related to itself gives a root task related to itself. -/
theorem taskRenamed_root {ρ : Renaming} {computation : Result Term} {turns : Option Nat}
    (related : Equivariant.Rel ρ [] computation computation) :
    TaskRenamed ρ [] (ResultRenamed.Same ρ) (Task.root computation turns) (Task.root computation turns) :=
  ⟨ResultRenamed.Same ρ, related, fun _ _ renamed => .some renamed, .none, .top _⟩

/-- A renaming that keeps the root's counts and children keeps the empty
environment. -/
theorem envOf_empty (ρ : Renaming) : ρ.envOf [] ({} : Environment) = {} := by
  simp [Renaming.envOf, Renaming.pairs, ρ.countZero]

theorem rel_set_inv {ρ : Renaming} {env : Environment} {next : Result Term}
    (related : Equivariant.Rel ρ [] (.set env next) (.set env next)) :
    ρ.envOf [] env = env ∧ Equivariant.Rel ρ [] next next := by
  have : ∀ first second, Equivariant.Rel ρ [] first second → first = .set env next → second = .set env next →
      ρ.envOf [] env = env ∧ Equivariant.Rel ρ [] next next := by
    intro first second rel same same'
    cases rel <;> simp_all <;> assumption
  exact this _ _ related rfl rfl

theorem rel_get_inv {ρ : Renaming} {next : Environment → Result Term}
    (related : Equivariant.Rel ρ [] (.get next) (.get next)) :
    ∀ env, ρ.EnvFits [] env → Equivariant.Rel ρ [] (next env) (next (ρ.envOf [] env)) := by
  have : ∀ first second, Equivariant.Rel ρ [] first second → first = .get next → second = .get next →
      ∀ env, ρ.EnvFits [] env → Equivariant.Rel ρ [] (next env) (next (ρ.envOf [] env)) := by
    intro first second rel same same'
    cases rel <;> simp_all <;> assumption
  exact this _ _ related rfl rfl

/-- The start phase of a program related to itself, through environments a
renaming keeps, ends in a running configuration whose root task is related to
itself. -/
theorem start_phase {elapsed : PID → Nat → Nat} {turns : Option Nat} {bound : Nat} {ρ : Renaming}
    (fixes : ∀ n ≤ bound, ρ.count [] n = n) :
    ∀ (fuel : Nat) (env : Environment) (computation : Result Term) (result : Config Term),
      started.go (.start env computation elapsed turns) fuel = some result →
      startsAt bound (.start env computation elapsed turns) fuel = true →
      Equivariant.Rel ρ [] computation computation → ρ.envOf [] env = env →
      ∃ env' computation', result = .running (State.initial env' elapsed)
          [(env'.currentPid, Task.root computation' turns)] none false ∧
        env'.currentPid = [] ∧ Equivariant.Rel ρ [] computation' computation'
  | 0, _, _, _, found, _, _, _ => by simp [started.go] at found
  | fuel + 1, env, computation, result, found, starts, related, kept => by
    simp only [startsAt, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at starts
    obtain ⟨⟨owned, below⟩, rest⟩ := starts
    cases computation with
    | get next =>
      simp only [started.go, Config.successors] at found rest
      have fits : ρ.EnvFits [] env := ⟨owned, by rw [fixes _ (by omega), fixes _ (by omega)],
        by rw [fixes _ (by omega), fixes _ (by omega)]⟩
      have related' := rel_get_inv related env fits
      rw [kept] at related'
      exact start_phase fixes fuel env (next env) result found rest related' kept
    | set updated next =>
      simp only [started.go, Config.successors] at found rest
      obtain ⟨kept', related'⟩ := rel_set_inv related
      exact start_phase fixes fuel updated next result found rest related' kept'
    | ok value => simp [started.go, Config.successors, isRequest] at found
    | error exception => simp [started.go, Config.successors, isRequest] at found
    | _ =>
      simp only [started.go, Config.successors, isRequest, ite_true] at found
      cases fuel with
      | zero => simp [started.go] at found
      | succ fuel =>
        simp only [started.go, Option.some.injEq] at found
        exact ⟨env, _, found.symm, owned, related⟩

/-- The first processes of a program related to itself are their own
renamings, for renamings that keep what they allocated before the run started,
when its start phase reads only the root's environments, which those renamings
keep. -/
theorem rooted_of_equivariant {computation : Result Term} {elapsed : PID → Nat → Nat} {state : State}
    {tasks : List (PID × Task Term)} {finished : Option (Except Exception Term)} {exhausted : Bool}
    (found : started computation elapsed = some (.running state tasks finished exhausted))
    (starts : startsAt (((fixedOf state).lookup []).getD 0)
      (.start {} computation elapsed (some Canonical.turnsLeft)) 1000 = true)
    (equivariant : ∀ ρ : Renaming, (∀ n, ρ.number [] n = n) → Equivariant.Rel ρ [] computation computation) :
    ∀ ρ : Renaming, (∀ entry ∈ fixedOf state, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → (∀ n, ρ.number [] n = n) →
      ∀ origin root, tasks.lookup origin = some root → ρ.name origin = origin ∧
        TaskRenamed ρ origin (ResultRenamed.Same ρ) root root := by
  intro ρ fixes children origin root lookedUp
  have fixes' : ∀ n ≤ ((fixedOf state).lookup []).getD 0, ρ.count [] n = n := by
    intro n le
    cases bound : (fixedOf state).lookup [] with
    | none => rw [bound] at le; simp only [Option.getD_none, Nat.le_zero] at le; subst le; exact ρ.countZero []
    | some upTo =>
      rw [bound] at le
      exact fixes ([], upTo) (mem_of_lookup bound) n le
  obtain ⟨env', computation', same, owned, related⟩ :=
    start_phase fixes' 1000 {} computation _ found starts (equivariant ρ children) (envOf_empty ρ)
  simp only [Config.running.injEq] at same
  obtain ⟨-, rfl, -, -⟩ := same
  rw [owned] at lookedUp
  simp only [List.lookup_cons] at lookedUp
  split at lookedUp
  · rename_i same
    simp only [beq_iff_eq] at same
    subst same
    cases lookedUp
    exact ⟨rfl, taskRenamed_root related⟩
  · cases lookedUp

/-! ### Soundness -/

theorem turn_of_renameInput {ρ : Renaming} {input : Input} {remaining : Nat} {argument : Term}
    (renamed : renameInput ρ input = .turn remaining argument) :
    (∃ remaining' argument', input = .turn remaining' argument') ∨ ∃ argument', input = .idle argument' := by
  cases input
  case turn => exact .inl ⟨_, _, rfl⟩
  case idle => exact .inr ⟨_, rfl⟩
  case env view => rw [renameInput_env] at renamed; cases renamed
  case receive view message => rw [renameInput_receive] at renamed; cases renamed
  case reply value => rw [renameInput_reply] at renamed; cases renamed
  case wait w => rw [renameInput_wait] at renamed; cases renamed
  case spawn child => rw [renameInput_spawn] at renamed; cases renamed
  case start => rw [renameInput_start] at renamed; cases renamed
  all_goals (revert renamed; simp [renameInput, Canonical.input])

theorem renameKey_own {ρ : Renaming} {key : Key} {processId : PID} (renamed : renameKey ρ key = .own (ρ.name processId)) :
    key = .own processId := by
  cases key <;> simp only [renameKey, reduceCtorEq, Key.own.injEq] at renamed
  rw [(Renaming.name_inj ρ).mp renamed]

/-- Whether a request asks to choose from no values. -/
def _root_.Lynx.Request.isChooseNone : Request → Bool
  | .choose [] => true
  | _ => false

theorem choosesNone_request {α β : Type} (query : Request) (next : Term → Result β)
    (finish : Except Exception β → Option (Except Exception α)) (wait : Option (Wait × (Term → Result β)))
    (loop : Loop β) : (⟨.request query next, finish, wait, loop⟩ : Task α).choosesNone = query.isChooseNone := by
  cases query
  case choose domain => cases domain <;> rfl
  all_goals rfl

theorem isChooseNone_renamed {ρ : Renaming} {query query' : Request} (queries : ρ.RequestRenamed query query') :
    query'.isChooseNone = query.isChooseNone := by
  unfold Renaming.RequestRenamed at queries
  split at queries
  · rfl
  · rename_i notPublish
    subst queries
    clear notPublish
    cases query <;> first | rfl | (rename_i values; cases values <;> rfl)

theorem choosesNone_renamed {ρ : Renaming} {owner : PID} {outcome : Term → Term → Prop} {task task' : Task Term}
    (renamed : TaskRenamed ρ owner outcome task task') : task'.choosesNone = task.choosesNone := by
  obtain ⟨computation, finish, wait, loop⟩ := task
  obtain ⟨computation', finish', wait', loop'⟩ := task'
  obtain ⟨related, computes, -, -, -⟩ := renamed
  simp only at computes
  cases computes with
  | request queries nexts =>
    rw [choosesNone_request, choosesNone_request]
    exact isChooseNone_renamed queries
  | _ => rfl

theorem entryOf_task (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) :
    ∀ {keyTasks : List (PID × Option (PID × List Input))} {entries}, keyTasks.mapM (entryOf elapsed roots) = some entries →
      ∀ {processId origin inputs}, (processId, some (origin, inputs)) ∈ keyTasks →
        ∃ root, roots.lookup origin = some root ∧ (processId, replayAll elapsed root inputs) ∈ entries.map (·.1)
  | [], _, _, _, _, _, mem => by cases mem
  | (processId', history?) :: rest, entries, found, processId, origin, inputs, mem => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at found
    cases history? with
    | none => simp [entryOf] at found
    | some history =>
      obtain ⟨origin', inputs'⟩ := history
      cases rooted : roots.lookup origin' with
      | none => simp [entryOf, rooted] at found
      | some root' =>
        simp only [entryOf, rooted, Option.map_some, Option.bind_some] at found
        cases rested : rest.mapM (entryOf elapsed roots) with
        | none => simp [rested] at found
        | some entries' =>
          simp only [rested, Option.bind_some, Option.some.injEq] at found
          subst found
          rcases List.mem_cons.mp mem with same | inside
          · simp only [Prod.mk.injEq, Option.some.injEq] at same
            obtain ⟨rfl, rfl, rfl⟩ := same
            exact ⟨_, rooted, by simp⟩
          · obtain ⟨root, foundRoot, member⟩ := entryOf_task elapsed roots rested inside
            exact ⟨root, foundRoot, by simp only [List.map_cons, List.mem_cons]; exact .inr member⟩

attribute [local instance high] Kernel.pidBEq in
theorem mem_of_kernelLookup {β : Type _} {processId : PID} {value : β} :
    ∀ {entries : List (PID × β)}, Kernel.lookup processId entries = some value → (processId, value) ∈ entries
  | [], found => by simp [Kernel.lookup_eq] at found
  | (key, value') :: rest, found => by
      by_cases same : processId = key
      · subst same
        simp only [Kernel.lookup_eq, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at found
        subst found; simp
      · have differ : (processId == key) = false := by simp [same]
        simp only [Kernel.lookup_eq, List.lookup_cons, differ] at found
        exact List.mem_cons_of_mem _ (mem_of_kernelLookup (by simpa [Kernel.lookup_eq] using found))

/-- A configuration's process asking to choose from no values is seen as such. -/
theorem choosesNoneAt_of_mem {state : State} {tasks : List (PID × Task Term)}
    {finished : Option (Except Exception Term)} {exhausted : Bool} {processId : PID} {task : Task Term}
    (inside : (processId, task) ∈ tasks) (chooses : task.choosesNone = true) :
    choosesNoneAt (.running state tasks finished exhausted) (some processId) = true := by
  simp only [choosesNoneAt, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨_, inside, rfl, chooses⟩

theorem renameKey_handle {ρ : Renaming} {key : Key} {processId : PID}
    (renamed : renameKey ρ key = .handle (ρ.name processId)) : key = .handle processId := by
  cases key <;> simp only [renameKey, reduceCtorEq, Key.handle.injEq] at renamed
  rw [(Renaming.name_inj ρ).mp renamed]

theorem Key.kind_of_takenAlone {key : Key} (alone : key.takenAlone = true) :
    ∃ processId, key = .own processId ∨ key = .handle processId := by
  cases key <;> simp only [Key.takenAlone, reduceCtorEq] at alone
  · exact ⟨_, .inl rfl⟩
  · exact ⟨_, .inr rfl⟩

theorem forcedPick_spec {config : Config Term} {hist : Hist} {step : Key × Event × Config Term × Bool}
    (picked : forcedPick config hist = some step) :
    step ∈ config.taggedSteps ∧ step.2.2.2 = true ∧ step.1.takenAlone = true ∧ atTurn hist step.1.owner = false ∧
      choosesNoneAt config step.1.owner = false := by
  have found := List.find?_some picked
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at found
  exact ⟨List.mem_of_find?_eq_some picked, found.1.1.1, found.1.1.2, found.1.2, found.2⟩

/-- The forced step of the configuration a key stands for is a forced step of
a configuration the key covers, renamed, whose process does not wait forever. -/
theorem forced_counterpart {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count)
    {roots : List (PID × Task Term)} {fixed : List (PID × Nat)}
    (rooted : ∀ ρ : Renaming, (∀ entry ∈ fixed, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → (∀ n, ρ.number [] n = n) →
      ∀ origin root, roots.lookup origin = some root → ρ.name origin = origin ∧
        TaskRenamed ρ origin (ResultRenamed.Same ρ) root root)
    {rootsR : List (PID × Task Term)} (rootsBelow : RootsBelow rootsR roots)
    (rootsChoose : ∀ origin rootR root, rootsR.lookup origin = some rootR → roots.lookup origin = some root →
      rootR.choosesNone = true → root.choosesNone = true)
    {state : State} {tasks : List (PID × Task Term)} {finished : Option (Except Exception Term)} {hist : Hist}
    {keyK : Canonical.Key} {ρ : Renaming}
    (covered : CoveredAt elapsed rootsR fixed keyK ρ (.running state tasks finished false) hist)
    {configD : Config Term} {histD : Hist} (rebuiltD : configOf elapsed roots keyK = some (configD, histD))
    {step : Key × Event × Config Term × Bool} (picked : forcedPick configD histD = some step) :
    ∃ processId event next, (renameKey ρ step.1 = .own processId ∨ renameKey ρ step.1 = .handle processId) ∧
      (renameKey ρ step.1, event, next, true) ∈ (Config.running state tasks finished false).taggedSteps ∧
      (∀ task, (processId, task) ∈ tasks → ¬ task.WaitsForever) ∧
      ∀ keyD eventD nextD forcedD, (keyD, eventD, nextD, forcedD) ∈ configD.taggedSteps →
        renameKey ρ keyD = renameKey ρ step.1 →
          stepped configD histD (keyD, eventD, nextD, forcedD) = stepped configD histD step := by
  obtain ⟨reachable, explained, fitsK, state₀, tasks₀, finished₀, same, renamedK⟩ := covered
  simp only [Config.running.injEq, and_true] at same
  obtain ⟨rfl, rfl, rfl⟩ := same
  have within : state.elapsed = elapsed := reachable.1.1.2.1
  have distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1 := reachable.2.1
  have explainedC : Explained elapsed rootsR tasks hist := explained
  obtain ⟨tasksX, histX, rebuiltX, rebuiltTasks⟩ := configOf_erase (roots := roots) (finished := finished)
    (exhausted := false) elapsed rootsBelow explainedC within
  have historiesK := historiesFit rootsBelow rooted fitsK explainedC renamedK
  obtain ⟨configX', histX', rebuiltX', renamedD⟩ := configOf_rename elapsed ignores ρ
    (rooted ρ fitsK.fixes fitsK.rootChildren) rebuiltD historiesK
  rw [renamedK, rebuiltX] at rebuiltX'
  simp only [Option.some.injEq, Prod.mk.injEq] at rebuiltX'
  obtain ⟨rfl, rfl⟩ := rebuiltX'
  have belowX : TasksBelow .positive tasks tasksX := tasksBelow_of_rebuilt rebuiltTasks
  rcases configD with _ | ⟨stateD, tasksD, finishedD, exhaustedD⟩
  · exact absurd renamedD id
  obtain ⟨stateRenamed, tasksRenamed, finishes, exhaustedSame⟩ := renamedD
  subst exhaustedSame
  have rebuiltD₀ := rebuiltD
  simp only [configOf, Option.map_eq_some_iff] at rebuiltD
  obtain ⟨entries, foundEntries, sameD⟩ := rebuiltD
  simp only [Prod.mk.injEq, Config.running.injEq] at sameD
  obtain ⟨⟨stateD_eq, tasksD_eq, -⟩, histD_eq⟩ := sameD
  subst tasksD_eq histD_eq
  obtain ⟨pidsD, historiesD⟩ := entries_spec elapsed roots foundEntries
  have fitsD : ρ.Fits stateD := stateD_eq ▸ fitsK.state
  have pidsX := pids_of_rel (first := fun entry : PID × Task Term => entry.1)
    (second := fun entry : PID × Task Term => entry.1) rebuiltTasks
  have aliveX : ∀ entry ∈ tasksX, (ρ.state stateD).alive entry.1 := by
    intro entry inside
    have : entry.1 ∈ tasks.map (·.1) := by rw [pidsX]; exact List.mem_map_of_mem inside
    obtain ⟨entry', inside', same⟩ := List.mem_map.mp this
    rw [← stateRenamed, ← same]
    exact reachable.2.2.1 entry' inside'
  have aliveD := ρ.alive_of_renamed tasksRenamed aliveX
  have distinctX : tasksX.Pairwise fun entry entry' => entry.1 ≠ entry'.1 := by
    have mapped := List.pairwise_map.mpr distinct
    rw [pidsX] at mapped
    exact List.pairwise_map.mp mapped
  have distinctD := distinct_of_renamed tasksRenamed distinctX
  have renamedTasks := congrArg Canonical.Key.tasks renamedK
  rw [rename_tasks, erase_ofMemo] at renamedTasks
  simp only at renamedTasks
  have relatedD := histRel_of_entries ρ elapsed foundEntries renamedTasks
  rw [← pidsD] at relatedD historiesD
  -- The forced step the key's configuration takes alone is a process's own or its handling.
  obtain ⟨memD, forcedD, aloneD, notTurn, notChoose⟩ := forcedPick_spec picked
  obtain ⟨keyD, eventD, nextD, forcedD'⟩ := step
  simp only at memD forcedD aloneD notTurn notChoose ⊢
  subst forcedD
  obtain ⟨processD, kindD⟩ := Key.kind_of_takenAlone aloneD
  have ownerD : keyD.owner = some processD := by rcases kindD with rfl | rfl <;> rfl
  -- Its renaming is a forced step of the configuration above the covered one.
  have related := taggedSteps_rename ρ stateD fitsD aliveD tasksRenamed finishes
  rw [← stateRenamed] at related
  obtain ⟨⟨keyX, eventX, nextXX, forcedX⟩, memXX, sameKey, -, flagged⟩ := ListRel.mem related _ memD
  simp only at sameKey
  have forcedTrue : forcedX = true := flagged aloneD rfl
  subst sameKey forcedTrue
  -- The process does not wait forever in the covered configuration.
  obtain ⟨taskD, insideD⟩ : ∃ taskD, (processD, taskD) ∈ entries.map (·.1) := by
    rcases kindD with rfl | rfl
    · obtain ⟨task, transition, lookup, -, -⟩ := Config.stepOf_own (Config.stepOf_of_tagged distinctD memD)
      exact ⟨task, mem_of_kernelLookup lookup⟩
    · obtain ⟨task, transition, lookup, -, -⟩ := Config.stepOf_handle (Config.stepOf_of_tagged distinctD memD)
      exact ⟨task, mem_of_kernelLookup lookup⟩
  have pidD : processD ∈ (entries.map (·.1)).map (·.1) := List.mem_map.mpr ⟨_, insideD, rfl⟩
  have notForever : ∀ task, (ρ.name processD, task) ∈ tasks → ¬ task.WaitsForever := by
    intro task inside forever
    obtain ⟨origin, inputs, digest, rootR, history, rootedR, replayed, settles, -⟩ := explained _ inside
    simp only at history replayed
    obtain ⟨root, rootedK, rootBelow⟩ := rootsBelow origin rootR rootedR
    have chooses := replayAll_chooses elapsed rootBelow (rootsChoose origin rootR root rootedR rootedK) settles
      (by rw [replayed]; exact forever)
    obtain ⟨originD, inputsD, memberK, foundD⟩ := historiesD processD pidD
    have rel := relatedD processD pidD
    rw [foundD, history] at rel
    simp only [Option.map_some, Option.some.injEq, renameHistory, eraseHistory, Prod.mk.injEq] at rel
    have renamedInputs : inputsD.filterMap (renameStep ρ) = eraseInputs inputs := by
      rw [rel.2, eraseInputs_filterMap]
    rcases chooses with choosesX | ⟨argument, rest, headTurn⟩
    · -- Rebuilt, it asks to choose from no values, which the key's configuration does too.
      have memberX : (ρ.name processD, some (origin, eraseInputs inputs)) ∈
          tasks.map fun entry => (entry.1, (hist.lookup entry.1).map fun history =>
            (history.1, eraseInputs history.2.1)) :=
        List.mem_map.mpr ⟨_, inside, by simp only [history, Option.map_some]⟩
      have rebuiltX₀ := rebuiltX
      rw [erase_ofMemo] at rebuiltX₀
      simp only [configOf, Option.map_eq_some_iff] at rebuiltX₀
      obtain ⟨entriesX, foundX, sameX⟩ := rebuiltX₀
      simp only [Prod.mk.injEq, Config.running.injEq] at sameX
      obtain ⟨⟨-, tasksX_eq, -⟩, -⟩ := sameX
      obtain ⟨root', rootedK', insideX⟩ := entryOf_task elapsed roots foundX memberX
      rw [rootedK] at rootedK'
      simp only [Option.some.injEq] at rootedK'
      subst rootedK'
      rw [← tasksX_eq] at tasksRenamed
      obtain ⟨⟨processD', taskD'⟩, insideD', sameName, renamedTask⟩ := ListRel.mem' tasksRenamed _ insideX
      simp only at sameName renamedTask
      have sameD : processD' = processD := (Renaming.name_inj ρ).mp sameName.symm
      subst sameD
      have choosesD : taskD'.choosesNone = true := by rw [← choosesNone_renamed renamedTask]; exact choosesX
      have chooses := choosesNoneAt_of_mem (state := stateD) (finished := finishedD) (exhausted := false) insideD'
        choosesD
      rw [ownerD, chooses] at notChoose
      cases notChoose
    · -- Its erased history starts with a turn, which the key's history starts with too.
      rw [← renamedInputs] at headTurn
      obtain ⟨originK, inputsK, sameK, inputFits, clean⟩ := fitsK.histories _ memberK
      simp only [Option.some.injEq, Prod.mk.injEq] at sameK
      obtain ⟨rfl, rfl⟩ := sameK
      cases inputsD with
      | nil => simp at headTurn
      | cons input restD =>
        have notWait := (clean input List.mem_cons_self).2
        simp only [List.filterMap_cons, renameStep, notWait, ↓reduceIte, List.cons.injEq] at headTurn
        rcases turn_of_renameInput headTurn.1 with ⟨remaining', argument', rfl⟩ | ⟨argument', rfl⟩
        · simp [atTurn, ownerD, foundD] at notTurn
        · have := (clean _ List.mem_cons_self).1
          simp [Input.eraseTurns] at this
  obtain ⟨nextX, memX⟩ : ∃ nextX, (renameKey ρ keyD, eventX, nextX, true) ∈
      (Config.running state tasks finished false).taggedSteps := by
    rcases kindD with rfl | rfl
    · obtain ⟨nextX, memX, -⟩ := ownTagged_above belowX memXX notForever
      exact ⟨nextX, memX⟩
    · obtain ⟨nextX, memX, -⟩ := handleTagged_above belowX memXX notForever
      exact ⟨nextX, memX⟩
  refine ⟨ρ.name processD, eventX, nextX, by rcases kindD with rfl | rfl <;> simp [renameKey], memX, notForever, ?_⟩
  intro keyD' eventD' nextD' forcedD'' memD' renamed'
  have sameKey : keyD' = keyD := by
    rcases kindD with rfl | rfl
    · exact renameKey_own renamed'
    · exact renameKey_handle renamed'
  subst sameKey
  have one := Config.stepOf_of_tagged distinctD memD'
  rw [Config.stepOf_of_tagged distinctD memD] at one
  simp only [Option.some.injEq, Prod.mk.injEq] at one
  obtain ⟨rfl, rfl⟩ := one
  rfl

theorem spentRel_refl : ∀ tasks : List (PID × Task Term),
    ListRel (fun entry entry' => entry.1 = entry'.1 ∧ (entry.2.loop.spent = true → entry'.2.loop.spent = true))
      tasks tasks
  | [] => .nil
  | _ :: rest => .cons ⟨rfl, id⟩ (spentRel_refl rest)

attribute [local instance high] Kernel.pidBEq in
/-- Replacing a process's task by one whose loop is spent if its was keeps
every process. -/
theorem rewriteTask_spent {processId : PID} {task task' : Task Term}
    (spent : task.loop.spent = true → task'.loop.spent = true) :
    ∀ {tasks : List (PID × Task Term)}, Kernel.lookup processId tasks = some task →
      ListRel (fun entry entry' => entry.1 = entry'.1 ∧ (entry.2.loop.spent = true → entry'.2.loop.spent = true))
        tasks (rewriteTask processId (fun _ => [(processId, task')]) tasks)
  | [], found => by simp [Kernel.lookup_eq] at found
  | (other, current) :: rest, found => by
    simp only [rewriteTask]
    split
    · rename_i same
      subst same
      simp only [Kernel.lookup_eq, List.lookup_cons, beq_self_eq_true, Option.some.injEq] at found
      subst found
      exact .cons ⟨rfl, spent⟩ (spentRel_refl rest)
    · rename_i differ
      have found' : Kernel.lookup processId rest = some task := by
        simp only [Kernel.lookup_eq, List.lookup_cons] at found ⊢
        split at found
        · rename_i same; exact absurd (beq_iff_eq.mp same).symm differ
        · exact found
      exact .cons ⟨rfl, id⟩ (rewriteTask_spent spent found')

attribute [local instance high] Kernel.pidBEq in
/-- A process's own forced step or forced handling of a signal leaves the
published states, the root's children, and the finished outcome, and keeps every
process, with its loop spent if it was. -/
theorem forced_keeps {elapsed : PID → Nat → Nat} {state : State} {tasks : List (PID × Task Term)}
    {finished : Option (Except Exception Term)} {key : Key} {event : Event} {next : Config Term}
    (reachable : (Config.running state tasks finished false).Reachable elapsed) (alone : key.takenAlone = true)
    (forced : (key, event, next, true) ∈ (Config.running state tasks finished false).taggedSteps) :
    ∃ state' tasks', next = .running state' tasks' finished false ∧ state'.published = state.published ∧
      (state'.process []).children = (state.process []).children ∧
      ListRel (fun entry entry' => entry.1 = entry'.1 ∧ (entry.2.loop.spent = true → entry'.2.loop.spent = true))
        tasks tasks' := by
  obtain ⟨processId, kind⟩ := Key.kind_of_takenAlone alone
  obtain ⟨process, process', task, task', found, children, lookup, spent, rfl⟩ :
      ∃ process process' task task', state.record processId = some process ∧ process'.children = process.children ∧
        Kernel.lookup processId tasks = some task ∧ (task.loop.spent = true → task'.loop.spent = true) ∧
        next = .running (state.set processId process') (rewriteTask processId (fun _ => [(processId, task')]) tasks)
          finished false := by
    rcases kind with rfl | rfl
    · exact Config.own_forced_next reachable forced
    · exact Config.handle_forced_next reachable forced
  refine ⟨_, _, rfl, rfl, ?_, rewriteTask_spent spent lookup⟩
  simp only [State.process, State.record_set]
  split
  · rename_i same; subst same; rw [found]; exact children
  · rfl

/-- How many keys were found after a key, at `index`. -/
def laterKeys (keys : Std.HashMap Canonical.Key Nat) (index : Nat) : Nat :=
  (keys.toList.filter fun entry => index < entry.2).length

theorem length_filter_le_of_imp {γ : Type} {p q : γ → Bool} (sub : ∀ x, q x = true → p x = true) :
    ∀ l : List γ, (l.filter q).length ≤ (l.filter p).length
  | [] => by simp
  | y :: ys => by
    have := length_filter_le_of_imp sub ys
    simp only [List.filter_cons]
    by_cases qy : q y = true
    · simp [qy, sub y qy]; omega
    · simp only [Bool.not_eq_true] at qy
      by_cases py : p y = true <;> simp [qy, py] <;> omega

theorem length_filter_lt_of_imp {γ : Type} {p q : γ → Bool} (sub : ∀ x, q x = true → p x = true) {x : γ}
    (px : p x = true) (qx : q x = false) : ∀ {l : List γ}, x ∈ l → (l.filter q).length < (l.filter p).length
  | [], mem => by cases mem
  | y :: ys, mem => by
    have le := length_filter_le_of_imp sub ys
    simp only [List.filter_cons]
    rcases List.mem_cons.mp mem with rfl | mem'
    · simp [px, qx]; omega
    · have lt := length_filter_lt_of_imp sub px qx mem'
      by_cases qy : q y = true
      · simp [qy, sub y qy]; omega
      · simp only [Bool.not_eq_true] at qy
        by_cases py : p y = true <;> simp [qy, py] <;> omega

theorem laterKeys_lt {keys : Std.HashMap Canonical.Key Nat} {index : Nat} {key : Canonical.Key} {index' : Nat}
    (found : keys.get? key = some index') (less : index < index') : laterKeys keys index' < laterKeys keys index := by
  unfold laterKeys
  have mem : (key, index') ∈ keys.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr found
  exact length_filter_lt_of_imp (fun entry later => by simp only [decide_eq_true_eq] at later ⊢; omega)
    (by simpa using less) (by simp) mem

/-- A configuration a run reaches, from which processes' own forced steps and
forced handling of signals lead to a covered one. -/
inductive Pending (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (fixed : List (PID × Nat))
    (keys : Std.HashMap Canonical.Key Nat) : Config Term → Prop
  | covered {config : Config Term} {hist : Hist} : Covered elapsed roots fixed keys config hist →
      Pending elapsed roots fixed keys config
  | forced {config next : Config Term} {key : Key} {event : Event} : key.takenAlone = true →
      (key, event, next, true) ∈ config.taggedSteps → Pending elapsed roots fixed keys next →
      Pending elapsed roots fixed keys config

theorem stepped_mem_successors {config : Config Term} {hist : Hist} {step : Key × Event × Config Term × Bool}
    (mem : step ∈ config.taggedSteps) : stepped config hist step ∈ successors config hist := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩
  · simp [Config.taggedSteps] at mem
  · exact List.mem_map.mpr ⟨step, mem, rfl⟩

theorem Pending.running {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : List (PID × Nat)}
    {keys : Std.HashMap Canonical.Key Nat} {config : Config Term} (pending : Pending elapsed roots fixed keys config) :
    ∃ state tasks finished, config = .running state tasks finished false := by
  cases pending with
  | covered covered =>
    obtain ⟨-, -, -, -, -, -, state, tasks, finished, same, -⟩ := covered
    exact ⟨state, tasks, finished, same⟩
  | forced _ mem _ => exact Config.Reachable.running mem

/-- A configuration a run reaches, from which processes' own forced steps and
forced handling of signals lead to one covered at a given key of the set. -/
inductive PendingAt (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (fixed : List (PID × Nat))
    (keys : Std.HashMap Canonical.Key Nat) (endKey : Canonical.Key) : Config Term → Prop
  | covered {config : Config Term} {hist : Hist} {ρ : Renaming} : endKey ∈ keys →
      CoveredAt elapsed roots fixed endKey ρ config hist → PendingAt elapsed roots fixed keys endKey config
  | forced {config next : Config Term} {key : Key} {event : Event} : key.takenAlone = true →
      (key, event, next, true) ∈ config.taggedSteps → PendingAt elapsed roots fixed keys endKey next →
      PendingAt elapsed roots fixed keys endKey config

theorem PendingAt.pending {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : List (PID × Nat)}
    {keys : Std.HashMap Canonical.Key Nat} {endKey : Canonical.Key} {config : Config Term}
    (pending : PendingAt elapsed roots fixed keys endKey config) : Pending elapsed roots fixed keys config := by
  induction pending with
  | covered member covered => exact .covered (Covered.of_at member covered)
  | forced alone mem _ ih => exact .forced alone mem ih

theorem PendingAt.running {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : List (PID × Nat)}
    {keys : Std.HashMap Canonical.Key Nat} {endKey : Canonical.Key} {config : Config Term}
    (pending : PendingAt elapsed roots fixed keys endKey config) :
    ∃ state tasks finished, config = .running state tasks finished false := pending.pending.running

theorem Chain.head {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : List (PID × Nat)}
    {pair : Config Term × Hist} {endKey : Canonical.Key} {endPair : Config Term × Hist}
    (chained : Chain elapsed roots fixed pair endKey endPair) :
    (∃ state tasks finished, pair.1 = .running state tasks finished false) ∧ ∃ key, keyOf fixed pair.1 pair.2 = some key := by
  cases chained with
  | stop running keyed => exact ⟨running, _, keyed⟩
  | step running keyed => exact ⟨running, _, keyed⟩

/-- A configuration a key covers takes, as the configuration the key stands for
does, its forced step, toward one from which forced steps lead to one covered at
the key that step's chain stops at. -/
theorem CoveredAt.forced_pending {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count)
    {roots : List (PID × Task Term)} {fixed : List (PID × Nat)}
    (rootPids : ∀ entry ∈ fixed, entry.1 = [])
    (rooted : ∀ ρ : Renaming, (∀ entry ∈ fixed, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → (∀ n, ρ.number [] n = n) →
      ∀ origin root, roots.lookup origin = some root → ρ.name origin = origin ∧
        TaskRenamed ρ origin (ResultRenamed.Same ρ) root root)
    {rootsR : List (PID × Task Term)} (rootsBelow : RootsBelow rootsR roots)
    (rootsChoose : ∀ origin rootR root, rootsR.lookup origin = some rootR → roots.lookup origin = some root →
      rootR.choosesNone = true → root.choosesNone = true) {keys : Std.HashMap Canonical.Key Nat}
    {key : Canonical.Key} {ρ : Renaming} {config : Config Term} {hist : Hist}
    (covered : CoveredAt elapsed rootsR fixed key ρ config hist) (ready : config.Ready elapsed)
    {configD : Config Term} {histD : Hist} (rebuiltD : configOf elapsed roots key = some (configD, histD))
    {step : Key × Event × Config Term × Bool} (picked : forcedPick configD histD = some step)
    {endKey : Canonical.Key}
    (running : ∃ state tasks finished, (stepped configD histD step).1 = .running state tasks finished false)
    {childKey : Canonical.Key}
    (keyedC : keyOf fixed (stepped configD histD step).1 (stepped configD histD step).2 = some childKey)
    (restPending : ∀ {ρ : Renaming} {config : Config Term} {hist : Hist},
      CoveredAt elapsed rootsR fixed childKey ρ config hist → config.Ready elapsed →
      PendingAt elapsed rootsR fixed keys endKey config) :
    ∃ processId keyF eventF nextF, (keyF = .own processId ∨ keyF = .handle processId) ∧
      (keyF, eventF, nextF, true) ∈ config.taggedSteps ∧ PendingAt elapsed rootsR fixed keys endKey nextF := by
  obtain ⟨state, tasks, finished, rfl, -⟩ := covered.keyed
  obtain ⟨processId, eventX, nextX, kind, memF, notForever, unique⟩ :=
    forced_counterpart ignores rooted rootsBelow rootsChoose covered rebuiltD picked
  rcases Covered.step_core ignores rootPids rooted rootsBelow covered rebuiltD (· = childKey)
      (fun keyD eventD nextD forcedD memD renamed => by
        have same := unique keyD eventD nextD forcedD memD renamed.symm
        refine ⟨?_, childKey, ?_, rfl⟩
        · rcases configD with _ | ⟨stateD, tasksD, finishedD, exhaustedD⟩
          · simp [Config.taggedSteps] at memD
          · simp only [stepped, Prod.mk.injEq] at same
            rw [same.1]; exact running
        · rw [same]; exact keyedC) memF with
    ⟨_, rfl, ρ1, covered1⟩ | ⟨other, task, sameOther, inside, forever, -⟩
  · have ready1 := ready.step (Config.step_of_stepOf (ready.1.stepOf memF))
    exact ⟨processId, _, eventX, nextX, kind, memF, restPending covered1 ready1⟩
  · rcases kind with same | same <;> rw [same] at sameOther
    · simp only [Key.own.injEq] at sameOther
      subst sameOther
      exact absurd forever (notForever _ inside)
    · cases sameOther

/-- A configuration a key covers, from which a successor's forced steps go on
as `Chain` says, leads by forced steps to one covered at the key they stop
at. -/
theorem Chain.pending {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count)
    {roots : List (PID × Task Term)} {fixed : List (PID × Nat)}
    (rootPids : ∀ entry ∈ fixed, entry.1 = [])
    (rooted : ∀ ρ : Renaming, (∀ entry ∈ fixed, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → (∀ n, ρ.number [] n = n) →
      ∀ origin root, roots.lookup origin = some root → ρ.name origin = origin ∧
        TaskRenamed ρ origin (ResultRenamed.Same ρ) root root)
    {rootsR : List (PID × Task Term)} (rootsBelow : RootsBelow rootsR roots)
    (rootsChoose : ∀ origin rootR root, rootsR.lookup origin = some rootR → roots.lookup origin = some root →
      rootR.choosesNone = true → root.choosesNone = true) {keys : Std.HashMap Canonical.Key Nat} :
    ∀ {pair : Config Term × Hist} {endKey : Canonical.Key} {endPair : Config Term × Hist},
      Chain elapsed roots fixed pair endKey endPair → endKey ∈ keys →
      ∀ {key : Canonical.Key} {ρ : Renaming} {config : Config Term} {hist : Hist},
        keyOf fixed pair.1 pair.2 = some key → CoveredAt elapsed rootsR fixed key ρ config hist →
        config.Ready elapsed → PendingAt elapsed rootsR fixed keys endKey config := by
  intro pair endKey endPair chained member
  induction chained with
  | stop running keyed =>
    intro key ρ config hist keyed' covered _
    rw [keyed] at keyed'
    simp only [Option.some.injEq] at keyed'
    subst keyed'
    exact .covered member covered
  | step running keyed rebuilt picked rest ih =>
    intro key ρ config hist keyed' covered ready
    rw [keyed] at keyed'
    simp only [Option.some.injEq] at keyed'
    subst keyed'
    obtain ⟨running', childKey, keyedC⟩ := rest.head
    obtain ⟨processId, keyF, eventF, nextF, kind, memF, pending⟩ :=
      CoveredAt.forced_pending ignores rootPids rooted rootsBelow rootsChoose covered ready rebuilt picked running'
        keyedC (fun covered1 ready1 => ih member keyedC covered1 ready1)
    have alone : keyF.takenAlone = true := by rcases kind with rfl | rfl <;> rfl
    exact .forced alone memF pending

/-- A step of a configuration from which forced steps lead to one covered at a
key leads to one from which forced steps lead to a covered one, when every step
of a configuration covered at that key does: a forced step stays forced, and
every other step commutes with it or absorbs it (`Config.forced_process_square`). -/
theorem PendingAt.step {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : List (PID × Nat)}
    {keys : Std.HashMap Canonical.Key Nat} {endKey : Canonical.Key}
    (atEnd : ∀ {ρ : Renaming} {config : Config Term} {hist : Hist},
      CoveredAt elapsed roots fixed endKey ρ config hist → config.Ready elapsed →
      ∀ {key : Key} {event : Event} {next : Config Term} {forced : Bool},
        (key, event, next, forced) ∈ config.taggedSteps → Pending elapsed roots fixed keys next)
    {config : Config Term} (pending : PendingAt elapsed roots fixed keys endKey config) :
    config.Ready elapsed → ∀ {key : Key} {event : Event} {next : Config Term} {forced : Bool},
      (key, event, next, forced) ∈ config.taggedSteps → Pending elapsed roots fixed keys next := by
  induction pending with
  | covered _ covered => exact atEnd covered
  | @forced config next1 keyF eventF alone memF pending1 ih =>
    intro ready key event next forced mem
    have ready1 := ready.step (Config.step_of_stepOf (ready.1.stepOf memF))
    obtain ⟨processF, kind⟩ := Key.kind_of_takenAlone alone
    by_cases same : key = keyF
    · subst same
      have one := ready.1.stepOf mem
      rw [ready.1.stepOf memF] at one
      simp only [Option.some.injEq, Prod.mk.injEq] at one
      obtain ⟨-, rfl⟩ := one
      exact pending1.pending
    · obtain ⟨state1, tasks1, finished1, rfl⟩ := pending1.running
      rcases Config.forced_process_square ready.1 ready.2.1 kind memF (ready.1.stepOf mem) same with
        ⟨absorbed, stepped1⟩ | ⟨event'', last, other, memLast, stepped1⟩
      · obtain ⟨key1, forced1, mem1⟩ := Config.tagged_of_step (Config.step_of_stepOf stepped1)
        exact ih ready1 mem1
      · obtain ⟨key1, forced1, mem1⟩ := Config.tagged_of_step (Config.step_of_stepOf stepped1)
        exact .forced alone memLast (ih ready1 mem1)

/-- A step of a configuration covered at a key whose configuration explores
every successor leads to one from which forced steps lead to a covered one. -/
theorem CoveredAt.pending_full {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count)
    {roots : List (PID × Task Term)} {fixed : List (PID × Nat)}
    (rootPids : ∀ entry ∈ fixed, entry.1 = [])
    (rooted : ∀ ρ : Renaming, (∀ entry ∈ fixed, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → (∀ n, ρ.number [] n = n) →
      ∀ origin root, roots.lookup origin = some root → ρ.name origin = origin ∧
        TaskRenamed ρ origin (ResultRenamed.Same ρ) root root)
    {rootsR : List (PID × Task Term)} (rootsBelow : RootsBelow rootsR roots)
    (rootsChoose : ∀ origin rootR root, rootsR.lookup origin = some rootR → roots.lookup origin = some root →
      rootR.choosesNone = true → root.choosesNone = true) {accept : Config Term → Bool}
    {keys : Std.HashMap Canonical.Key Nat} {keyK : Canonical.Key} (memberK : keyK ∈ keys)
    {configD : Config Term} {histD : Hist} (rebuiltD : configOf elapsed roots keyK = some (configD, histD))
    (full : ∀ child ∈ successors configD histD, ChildOk elapsed roots fixed accept keys child)
    {ρ : Renaming} {config : Config Term} {hist : Hist}
    (covered : CoveredAt elapsed rootsR fixed keyK ρ config hist) (ready : config.Ready elapsed)
    {key : Key} {event : Event} {next : Config Term} {forced : Bool}
    (mem : (key, event, next, forced) ∈ config.taggedSteps) : Pending elapsed rootsR fixed keys next := by
  obtain ⟨state, tasks, finished, rfl, -⟩ := covered.keyed
  have ready' := ready.step (Config.step_of_stepOf (ready.1.stepOf mem))
  rcases Covered.step_core ignores rootPids rooted rootsBelow covered rebuiltD
      (fun childKey => ∃ pair ∈ successors configD histD, keyOf fixed pair.1 pair.2 = some childKey ∧
        ChildOk elapsed roots fixed accept keys pair)
      (fun keyD eventD nextD forcedD memD _ => by
        have inside := stepped_mem_successors (hist := histD) memD
        obtain ⟨endKey, endPair, chained, accepted, member⟩ := full _ inside
        obtain ⟨running, childKey, keyed⟩ := chained.head
        refine ⟨?_, childKey, keyed, _, inside, keyed, endKey, endPair, chained, accepted, member⟩
        rcases configD with _ | ⟨stateD, tasksD, finishedD, exhaustedD⟩
        · simp [Config.taggedSteps] at memD
        · exact running) mem with
    ⟨childKey, ⟨pair, -, keyed, endKey, endPair, chained, -, member⟩, ρ', covered'⟩ | ⟨_, _, _, _, _, covered'⟩
  · exact (Chain.pending ignores rootPids rooted rootsBelow rootsChoose chained member keyed covered' ready').pending
  · exact .covered (Covered.of_at memberK covered')

/-- A step of a configuration a key covers leads to one from which forced steps
lead to a covered one: by induction on the keys found after the key, as the key
explores its forced step alone only toward a key found after it, or toward one
whose configuration explores every successor. -/
theorem CoveredAt.pending {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count)
    {roots : List (PID × Task Term)} {fixed : List (PID × Nat)}
    (rootPids : ∀ entry ∈ fixed, entry.1 = [])
    (rooted : ∀ ρ : Renaming, (∀ entry ∈ fixed, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → (∀ n, ρ.number [] n = n) →
      ∀ origin root, roots.lookup origin = some root → ρ.name origin = origin ∧
        TaskRenamed ρ origin (ResultRenamed.Same ρ) root root)
    {rootsR : List (PID × Task Term)} (rootsBelow : RootsBelow rootsR roots)
    (rootsChoose : ∀ origin rootR root, rootsR.lookup origin = some rootR → roots.lookup origin = some root →
      rootR.choosesNone = true → root.choosesNone = true) {accept stuck : Config Term → Bool}
    {keys : Std.HashMap Canonical.Key Nat} (closes : ∀ key ∈ keys, KeyChecked elapsed roots fixed accept stuck keys key) :
    ∀ (n : Nat) {keyK : Canonical.Key} {index : Nat} {ρ : Renaming} {config : Config Term} {hist : Hist},
      keys.get? keyK = some index → laterKeys keys index ≤ n →
      CoveredAt elapsed rootsR fixed keyK ρ config hist → config.Ready elapsed →
      ∀ {key : Key} {event : Event} {next : Config Term} {forced : Bool},
        (key, event, next, forced) ∈ config.taggedSteps → Pending elapsed rootsR fixed keys next := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro keyK index ρ config hist found bound covered ready key event next forcedA mem
  have member : keyK ∈ keys := mem_of_get? found
  obtain ⟨⟨configD, histD, index', found', rebuiltD, -, -, -, explored⟩⟩ := closes keyK member
  rw [found] at found'
  simp only [Option.some.injEq] at found'
  subst found'
  rcases explored with full | ⟨step, picked, endKey, endPair, chained, -, memberE, later⟩
  · exact CoveredAt.pending_full ignores rootPids rooted rootsBelow rootsChoose member rebuiltD full covered ready mem
  · -- The key explores its forced step alone, toward a key found after it, or toward one exploring every
    -- successor.
    obtain ⟨running, childKey, keyedC⟩ := chained.head
    obtain ⟨_, keyF, eventF, nextF, kind, memF, pendingF⟩ :=
      CoveredAt.forced_pending ignores rootPids rooted rootsBelow rootsChoose covered ready rebuiltD picked running
        keyedC (fun covered1 ready1 =>
          Chain.pending ignores rootPids rooted rootsBelow rootsChoose chained memberE keyedC covered1 ready1)
    have alone : keyF.takenAlone = true := by rcases kind with rfl | rfl <;> rfl
    -- Every step of a configuration covered where the chain stops leads on.
    have atEnd : ∀ {ρ : Renaming} {config : Config Term} {hist : Hist},
        CoveredAt elapsed rootsR fixed endKey ρ config hist → config.Ready elapsed →
        ∀ {key : Key} {event : Event} {next : Config Term} {forced : Bool},
          (key, event, next, forced) ∈ config.taggedSteps → Pending elapsed rootsR fixed keys next := by
      intro ρE configE histE coveredE readyE keyE eventE nextE forcedE memE
      rcases later with ⟨indexE, foundE, less⟩ | ⟨configE', histE', rebuiltE, unforced⟩
      · exact ih _ (Nat.lt_of_lt_of_le (laterKeys_lt foundE less) bound) foundE (Nat.le_refl _) coveredE readyE memE
      · obtain ⟨⟨configE'', histE'', indexE, -, rebuiltE', -, -, -, exploredE⟩⟩ := closes endKey memberE
        rw [rebuiltE] at rebuiltE'
        simp only [Option.some.injEq, Prod.mk.injEq] at rebuiltE'
        obtain ⟨rfl, rfl⟩ := rebuiltE'
        rcases exploredE with fullE | ⟨stepE, pickedE, -⟩
        · exact CoveredAt.pending_full ignores rootPids rooted rootsBelow rootsChoose memberE rebuiltE fullE coveredE
            readyE memE
        · rw [unforced] at pickedE; cases pickedE
    exact PendingAt.step atEnd (.forced alone memF pendingF) ready mem

/-- A step of a configuration from which forced steps lead to a covered one
leads to such a configuration: a forced step stays forced, and every other step
commutes with it or absorbs it (`Config.forced_process_square`). -/
theorem Pending.step {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count)
    {roots : List (PID × Task Term)} {fixed : List (PID × Nat)} {accept stuck : Config Term → Bool}
    {keys : Std.HashMap Canonical.Key Nat} (closes : ∀ key ∈ keys, KeyChecked elapsed roots fixed accept stuck keys key)
    (rootPids : ∀ entry ∈ fixed, entry.1 = [])
    (rooted : ∀ ρ : Renaming, (∀ entry ∈ fixed, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → (∀ n, ρ.number [] n = n) →
      ∀ origin root, roots.lookup origin = some root → ρ.name origin = origin ∧
        TaskRenamed ρ origin (ResultRenamed.Same ρ) root root)
    {rootsR : List (PID × Task Term)} (rootsBelow : RootsBelow rootsR roots)
    (rootsChoose : ∀ origin rootR root, rootsR.lookup origin = some rootR → roots.lookup origin = some root →
      rootR.choosesNone = true → root.choosesNone = true)
    {config : Config Term} (pending : Pending elapsed rootsR fixed keys config) :
    config.Ready elapsed → ∀ {key : Key} {event : Event} {next : Config Term} {forced : Bool},
      (key, event, next, forced) ∈ config.taggedSteps → Pending elapsed rootsR fixed keys next := by
  induction pending with
  | covered covered =>
    intro ready key event next forced mem
    obtain ⟨keyK, member, ρ, covered⟩ := covered.at
    obtain ⟨index, found⟩ : ∃ index, keys.get? keyK = some index :=
      Option.isSome_iff_exists.mp (Std.HashMap.isSome_getElem?_iff_mem.mpr member)
    exact CoveredAt.pending ignores rootPids rooted rootsBelow rootsChoose closes _ found (Nat.le_refl _) covered ready mem
  | @forced config next1 keyF eventF alone memF pending1 ih =>
    intro ready key event next forced mem
    have stepF := Config.step_of_stepOf (ready.1.stepOf memF)
    have ready1 := ready.step stepF
    obtain ⟨processF, kind⟩ := Key.kind_of_takenAlone alone
    by_cases same : key = keyF
    · subst same
      have one := ready.1.stepOf mem
      rw [ready.1.stepOf memF] at one
      simp only [Option.some.injEq, Prod.mk.injEq] at one
      obtain ⟨-, rfl⟩ := one
      assumption
    · obtain ⟨state1, tasks1, finished1, rfl⟩ := pending1.running
      rcases Config.forced_process_square ready.1 ready.2.1 kind memF (ready.1.stepOf mem) same with
        ⟨absorbed, stepped1⟩ | ⟨event'', last, other, memLast, stepped1⟩
      · obtain ⟨key1, forced1, mem1⟩ := Config.tagged_of_step (Config.step_of_stepOf stepped1)
        exact ih ready1 mem1
      · obtain ⟨key1, forced1, mem1⟩ := Config.tagged_of_step (Config.step_of_stepOf stepped1)
        exact .forced alone memLast (ih ready1 mem1)

/-- A covered configuration is accepted, when renaming and taking a loop's
turns keep accepting. -/
theorem Covered.accepted {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count)
    {roots : List (PID × Task Term)} {fixed : List (PID × Nat)} {accept stuck : Config Term → Bool}
    {keys : Std.HashMap Canonical.Key Nat} (closes : ∀ key ∈ keys, KeyChecked elapsed roots fixed accept stuck keys key)
    (rooted : ∀ ρ : Renaming, (∀ entry ∈ fixed, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → (∀ n, ρ.number [] n = n) →
      ∀ origin root, roots.lookup origin = some root → ρ.name origin = origin ∧
        TaskRenamed ρ origin (ResultRenamed.Same ρ) root root)
    (acceptRenamed : ∀ ρ state tasks finished exhausted config', ρ.Fits state → (∀ n, ρ.number [] n = n) →
      ConfigRenamed ρ (ResultRenamed.Same ρ) (.running state tasks finished exhausted) config' →
      accept (.running state tasks finished exhausted) = true → accept config' = true)
    (acceptBelow : ∀ config config', ConfigBelow .positive config config' → accept config' = true →
      accept config = true)
    {rootsR : List (PID × Task Term)} (rootsBelow : RootsBelow rootsR roots)
    {config : Config Term} {hist : Hist} (covered : Covered elapsed rootsR fixed keys config hist) :
    accept config = true := by
  obtain ⟨reachable, explained, keyK, member, ρ, fitsK, state, tasks, finished, rfl, renamedK⟩ := covered
  have within : state.elapsed = elapsed := reachable.1.1.2.1
  replace explained : Explained elapsed rootsR tasks hist := explained
  obtain ⟨tasksX, histX, rebuiltX, rebuiltTasks⟩ := configOf_erase (roots := roots) (finished := finished)
    (exhausted := false) elapsed rootsBelow explained within
  obtain ⟨⟨configD, histD, -, -, rebuiltD, -, acceptedD, -, -⟩⟩ := closes keyK member
  obtain ⟨configX', histX', rebuiltX', renamedD⟩ := configOf_rename elapsed ignores ρ
    (rooted ρ fitsK.fixes fitsK.rootChildren) rebuiltD (historiesFit rootsBelow rooted fitsK explained renamedK)
  rw [renamedK, rebuiltX] at rebuiltX'
  simp only [Option.some.injEq, Prod.mk.injEq] at rebuiltX'
  obtain ⟨rfl, rfl⟩ := rebuiltX'
  -- The configuration the key stands for has the key's state, which the renaming fits.
  have fitsD : ρ.Fits (keyK.state.state elapsed) := fitsK.state
  simp only [configOf, Option.map_eq_some_iff, Prod.mk.injEq] at rebuiltD
  obtain ⟨entries, -, rfl, -⟩ := rebuiltD
  exact acceptBelow _ (.running state tasksX finished false)
    ⟨rfl, tasksBelow_of_rebuilt rebuiltTasks, rfl, rfl⟩
    (acceptRenamed ρ _ _ _ _ _ fitsD fitsK.rootChildren renamedD acceptedD)

/-- A covered configuration without steps, none of whose processes waits
forever, meets `stuck`, when renaming and taking a loop's turns keep it: the
configuration its key stands for has no steps either, as the closure checks. -/
theorem Covered.stuck {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count)
    {roots : List (PID × Task Term)} {fixed : List (PID × Nat)} {accept stuck : Config Term → Bool}
    {keys : Std.HashMap Canonical.Key Nat} (closes : ∀ key ∈ keys, KeyChecked elapsed roots fixed accept stuck keys key)
    (rooted : ∀ ρ : Renaming, (∀ entry ∈ fixed, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → (∀ n, ρ.number [] n = n) →
      ∀ origin root, roots.lookup origin = some root → ρ.name origin = origin ∧
        TaskRenamed ρ origin (ResultRenamed.Same ρ) root root)
    (stuckRenamed : ∀ ρ config config', (∀ n, ρ.number [] n = n) →
      ConfigRenamed ρ (ResultRenamed.Same ρ) config config' → stuck config = true → stuck config' = true)
    (stuckBelow : ∀ config config', ConfigBelow .positive config config' → stuck config' = true →
      stuck config = true)
    {rootsR : List (PID × Task Term)} (rootsBelow : RootsBelow rootsR roots)
    {state : State} {tasks : List (PID × Task Term)} {finished : Option (Except Exception Term)} {hist : Hist}
    (covered : Covered elapsed rootsR fixed keys (.running state tasks finished false) hist)
    (busy : ∀ entry ∈ tasks, entry.2.idle = false)
    (still : ∀ event next, ¬ Step (.running state tasks finished false) event next) :
    stuck (.running state tasks finished false) = true := by
  obtain ⟨reachable, explained, keyK, member, ρ, fitsK, state₀, tasks₀, finished₀, same, renamedK⟩ := covered
  simp only [Config.running.injEq, and_true] at same
  obtain ⟨rfl, rfl, rfl⟩ := same
  have within : state.elapsed = elapsed := reachable.1.1.2.1
  have distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1 := reachable.2.1
  replace explained : Explained elapsed rootsR tasks hist := explained
  obtain ⟨tasksX, histX, rebuiltX, rebuiltTasks⟩ := configOf_erase (roots := roots) (finished := finished)
    (exhausted := false) elapsed rootsBelow explained within
  obtain ⟨⟨configD, histD, -, -, rebuiltD, -, -, stops, -⟩⟩ := closes keyK member
  obtain ⟨configX', histX', rebuiltX', renamedD⟩ := configOf_rename elapsed ignores ρ
    (rooted ρ fitsK.fixes fitsK.rootChildren) rebuiltD (historiesFit rootsBelow rooted fitsK explained renamedK)
  rw [renamedK, rebuiltX] at rebuiltX'
  simp only [Option.some.injEq, Prod.mk.injEq] at rebuiltX'
  obtain ⟨rfl, rfl⟩ := rebuiltX'
  have belowX : ConfigBelow .positive (.running state tasks finished false) (.running state tasksX finished false) :=
    ⟨rfl, tasksBelow_of_rebuilt rebuiltTasks, rfl, rfl⟩
  -- The configuration above has no steps, as the one below would take them.
  have stillX : ∀ event next, ¬ Step (.running state tasksX finished false) event next := by
    intro event next step
    obtain ⟨event', next', step'⟩ := ConfigBelow.has_step belowX (fun _ _ _ same => by
      simp only [Config.running.injEq] at same; obtain ⟨-, rfl, -⟩ := same; exact busy) step
    exact still _ _ step'
  -- Nor has the configuration the key stands for, which renames to it.
  rcases configD with _ | ⟨stateD, tasksD, finishedD, exhaustedD⟩
  · exact absurd renamedD id
  have renamedD' := renamedD
  obtain ⟨stateRenamed, tasksRenamed, finishes, exhaustedSame⟩ := renamedD
  subst exhaustedSame
  simp only [configOf, Option.map_eq_some_iff] at rebuiltD
  obtain ⟨entries, foundEntries, sameD⟩ := rebuiltD
  simp only [Prod.mk.injEq, Config.running.injEq] at sameD
  obtain ⟨⟨stateD_eq, tasksD_eq, -⟩, histD_eq⟩ := sameD
  subst tasksD_eq histD_eq
  obtain ⟨pidsD, -⟩ := entries_spec elapsed roots foundEntries
  have fitsD : ρ.Fits stateD := stateD_eq ▸ fitsK.state
  have pidsX := pids_of_rel (first := fun entry : PID × Task Term => entry.1)
    (second := fun entry : PID × Task Term => entry.1) rebuiltTasks
  have aliveX : ∀ entry ∈ tasksX, (ρ.state stateD).alive entry.1 := by
    intro entry inside
    have : entry.1 ∈ tasks.map (·.1) := by rw [pidsX]; exact List.mem_map_of_mem inside
    obtain ⟨entry', inside', same⟩ := List.mem_map.mp this
    rw [← stateRenamed, ← same]
    exact reachable.2.2.1 entry' inside'
  have aliveD := ρ.alive_of_renamed tasksRenamed aliveX
  have distinctX : tasksX.Pairwise fun entry entry' => entry.1 ≠ entry'.1 := by
    have mapped := List.pairwise_map.mpr distinct
    rw [pidsX] at mapped
    exact List.pairwise_map.mp mapped
  have related := taggedSteps_rename ρ stateD fitsD aliveD tasksRenamed finishes
  rw [← stateRenamed] at related
  have none : (Config.running stateD (entries.map (·.1)) finishedD false).taggedSteps = [] := by
    cases taggedD : (Config.running stateD (entries.map (·.1)) finishedD false).taggedSteps with
    | nil => rfl
    | cons stepD rest =>
      rw [taggedD] at related
      obtain ⟨⟨key, event, next, forced⟩, memX, -⟩ := ListRel.mem related stepD List.mem_cons_self
      exact absurd (Config.step_of_stepOf (Config.stepOf_of_tagged distinctX memX)) (stillX _ _)
  have stuckD := stops (by simp [successors, none])
  exact stuckBelow _ _ belowX (stuckRenamed ρ _ _ fitsK.rootChildren renamedD' stuckD)

/-- Every configuration a run reaches from one from which forced steps lead to
a covered one is such a configuration. -/
theorem Pending.run {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count)
    {roots : List (PID × Task Term)} {fixed : List (PID × Nat)} {accept stuck : Config Term → Bool}
    {keys : Std.HashMap Canonical.Key Nat} (closes : ∀ key ∈ keys, KeyChecked elapsed roots fixed accept stuck keys key)
    (rootPids : ∀ entry ∈ fixed, entry.1 = [])
    (rooted : ∀ ρ : Renaming, (∀ entry ∈ fixed, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → (∀ n, ρ.number [] n = n) →
      ∀ origin root, roots.lookup origin = some root → ρ.name origin = origin ∧
        TaskRenamed ρ origin (ResultRenamed.Same ρ) root root)
    {rootsR : List (PID × Task Term)} (rootsBelow : RootsBelow rootsR roots)
    (rootsChoose : ∀ origin rootR root, rootsR.lookup origin = some rootR → roots.lookup origin = some root →
      rootR.choosesNone = true → root.choosesNone = true)
    {config last : Config Term} {events : List Event} (run : Run config events last) :
    config.Ready elapsed → Pending elapsed rootsR fixed keys config →
      last.Ready elapsed ∧ Pending elapsed rootsR fixed keys last := by
  induction run with
  | refl => exact fun ready pending => ⟨ready, pending⟩
  | step step _ ih =>
    intro ready pending
    obtain ⟨state, tasks, finished, rfl⟩ := pending.running
    obtain ⟨key, forced, mem⟩ := Config.tagged_of_step step
    exact ih (ready.step step) (Pending.step ignores closes rootPids rooted rootsBelow rootsChoose pending ready mem)

/-- A configuration from which forced steps lead to a covered one is accepted,
when accepting a configuration after a forced step accepts it before. -/
theorem Pending.accepted {elapsed : PID → Nat → Nat} (ignores : ∀ processId processId' count,
      elapsed processId count = elapsed processId' count)
    {roots : List (PID × Task Term)} {fixed : List (PID × Nat)} {accept stuck : Config Term → Bool}
    {keys : Std.HashMap Canonical.Key Nat} (closes : ∀ key ∈ keys, KeyChecked elapsed roots fixed accept stuck keys key)
    (rooted : ∀ ρ : Renaming, (∀ entry ∈ fixed, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → (∀ n, ρ.number [] n = n) →
      ∀ origin root, roots.lookup origin = some root → ρ.name origin = origin ∧
        TaskRenamed ρ origin (ResultRenamed.Same ρ) root root)
    (acceptRenamed : ∀ ρ state tasks finished exhausted config', ρ.Fits state → (∀ n, ρ.number [] n = n) →
      ConfigRenamed ρ (ResultRenamed.Same ρ) (.running state tasks finished exhausted) config' →
      accept (.running state tasks finished exhausted) = true → accept config' = true)
    (acceptBelow : ∀ config config', ConfigBelow .positive config config' → accept config' = true →
      accept config = true)
    (acceptForced : ∀ state tasks finished key event next,
      (Config.running state tasks finished false).Reachable elapsed → key.takenAlone = true →
      (key, event, next, true) ∈ (Config.running state tasks finished false).taggedSteps →
      accept next = true → accept (.running state tasks finished false) = true)
    {rootsR : List (PID × Task Term)} (rootsBelow : RootsBelow rootsR roots)
    {config : Config Term} (pending : Pending elapsed rootsR fixed keys config) :
    config.Ready elapsed → accept config = true := by
  induction pending with
  | covered covered => exact fun _ => Covered.accepted ignores closes rooted acceptRenamed acceptBelow rootsBelow covered
  | forced alone mem _ ih =>
    intro ready
    obtain ⟨state, tasks, finished, rfl⟩ := Config.Reachable.running mem
    exact acceptForced _ _ _ _ _ _ ready.1 alone mem (ih (ready.step (Config.step_of_stepOf (ready.1.stepOf mem))))

/-- A configuration from which forced steps lead to a covered one, without
steps, is covered. -/
theorem Pending.covered_of_stuck {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)}
    {fixed : List (PID × Nat)} {keys : Std.HashMap Canonical.Key Nat} {config : Config Term}
    (pending : Pending elapsed roots fixed keys config) (reachable : config.Reachable elapsed)
    (still : ∀ event next, ¬ Step config event next) :
    ∃ hist, Covered elapsed roots fixed keys config hist := by
  cases pending with
  | covered covered => exact ⟨_, covered⟩
  | forced _ mem _ =>
    exact absurd (Config.step_of_stepOf (reachable.stepOf mem)) (still _ _)

/-- A step from a configuration starting stays starting, with the same time
elapsed, or begins running. -/
theorem start_successors {env : Environment} {computation : Result Term} {elapsed : PID → Nat → Nat}
    {turns : Option Nat} :
    ∀ step ∈ (Config.start env computation elapsed turns).successors,
      (∃ env' computation', step.2 = .start env' computation' elapsed turns) ∨
      ∃ state tasks finished, step.2 = .running state tasks finished false := by
  intro step mem
  simp only [Config.successors] at mem
  split at mem
  · simp only [List.mem_singleton] at mem; subst mem; exact .inl ⟨_, _, rfl⟩
  · simp only [List.mem_singleton] at mem; subst mem; exact .inl ⟨_, _, rfl⟩
  · split at mem
    · simp only [List.mem_singleton] at mem; subst mem; exact .inr ⟨_, _, _, rfl⟩
    · cases mem

/-- The start phase `started` follows is the only way runs from its first
configuration go: they stay in it or go through where it ends. -/
theorem started_go {elapsed : PID → Nat → Nat} {turns : Option Nat} {result : Config Term} :
    ∀ (fuel : Nat) (env : Environment) (computation : Result Term),
      started.go (.start env computation elapsed turns) fuel = some result →
      (∃ events, Run (.start env computation elapsed turns) events result) ∧
      ∀ events last, Run (.start env computation elapsed turns) events last →
        (∃ env' computation', last = .start env' computation' elapsed turns) ∨ ∃ events', Run result events' last
  | 0, _, _, found => by simp [started.go] at found
  | fuel + 1, env, computation, found => by
    simp only [started.go] at found
    have kinds := start_successors (env := env) (computation := computation) (elapsed := elapsed) (turns := turns)
    revert found kinds
    generalize stepped : (Config.start env computation elapsed turns).successors = steps
    intro found kinds
    match steps, found, kinds with
    | [(event, next)], found, kinds =>
      have only : ∀ event' next', Step (.start env computation elapsed turns) event' next' → next' = next := by
        intro event' next' step
        simp only [Step, stepped, List.mem_singleton, Prod.mk.injEq] at step
        exact step.2
      have first : Step (.start env computation elapsed turns) event next := by
        simp only [Step, stepped, List.mem_singleton]
      simp only at found
      rcases kinds _ List.mem_cons_self with ⟨env', computation', same⟩ | ⟨state, tasks, finished, same⟩
      · simp only at same
        subst same
        obtain ⟨runs, through⟩ := started_go fuel env' computation' found
        obtain ⟨events, run⟩ := runs
        refine ⟨⟨_, .step first run⟩, fun events last run' => ?_⟩
        cases run' with
        | refl => exact .inl ⟨_, _, rfl⟩
        | step step rest =>
          have := only _ _ step
          subst this
          exact through _ _ rest
      · simp only at same
        subst same
        cases fuel with
        | zero => simp [started.go] at found
        | succ fuel =>
          simp only [started.go, Option.some.injEq] at found
          subst found
          refine ⟨⟨_, .step first .refl⟩, fun events last run' => ?_⟩
          cases run' with
          | refl => exact .inl ⟨_, _, rfl⟩
          | step step rest =>
            have := only _ _ step
            subst this
            exact .inr ⟨_, rest⟩
    | [], found, _ => simp at found
    | _ :: _ :: _, found, _ => simp at found

/-- The start phase goes alike whatever turns the run's loops take, ending
with a root task that takes them. -/
theorem started_go_turns {elapsed : PID → Nat → Nat} {chosen turns : Option Nat} :
    ∀ (fuel : Nat) (env : Environment) (computation : Result Term) (result : Config Term),
      started.go (.start env computation elapsed chosen) fuel = some result →
      ∃ state processId computation', result = .running state [(processId, Task.root computation' chosen)] none false ∧
        started.go (.start env computation elapsed turns) fuel =
          some (.running state [(processId, Task.root computation' turns)] none false)
  | 0, _, _, _, found => by simp [started.go] at found
  | fuel + 1, env, computation, result, found => by
    cases computation with
    | get next =>
      simp only [started.go, Config.successors] at found ⊢
      exact started_go_turns fuel env (next env) result found
    | set updated next =>
      simp only [started.go, Config.successors] at found ⊢
      exact started_go_turns fuel updated next result found
    | ok value => simp [started.go, Config.successors, isRequest] at found
    | error exception => simp [started.go, Config.successors, isRequest] at found
    | _ =>
      simp only [started.go, Config.successors, isRequest, ite_true] at found ⊢
      cases fuel with
      | zero => simp [started.go] at found
      | succ fuel =>
        simp only [started.go, Option.some.injEq] at found ⊢
        exact ⟨_, _, _, found.symm, rfl⟩

/-- A key `keyOf` gives is renamed by its expansion to the configuration's key
erased, and passes the guards. -/
theorem keyOf_spec {fixed : List (PID × Nat)} {state : State} {tasks : List (PID × Task Term)} {hist : Hist}
    {finished : Option (Except Exception Term)} {exhausted : Bool} {key : Canonical.Key}
    (keyed : keyOf fixed (.running state tasks finished exhausted) hist = some key) :
    ∃ counts numbers, Canonical.rename (Canonical.expansion counts numbers) key =
        Canonical.erase (Canonical.Key.ofMemo (MemoKey.of state tasks hist finished exhausted)) ∧
      keyGuards counts numbers fixed key = true := by
  simp only [keyOf] at keyed
  revert keyed
  generalize Canonical.canonicalPoints _ fixed = points
  obtain ⟨keyC, counts, numbers⟩ := points
  intro keyed
  simp only at keyed
  split at keyed
  · rename_i guards
    simp only [Option.some.injEq] at keyed
    subst keyed
    simp only [Bool.and_eq_true, beq_iff_eq] at guards
    exact ⟨counts, numbers, guards⟩
  · cases keyed

/-- A configuration without steps, none of whose processes waits forever,
meets `stuck`. -/
def StuckMeets (stuck : Config Term → Bool) (config : Config Term) : Prop :=
  ∀ state tasks finished, config = .running state tasks finished false → (∀ entry ∈ tasks, entry.2.idle = false) →
    (∀ event next, ¬ Step config event next) → stuck config = true

/-- A closed program accepts every configuration its runs reach, whatever
turns its loops take, when its first processes are their own renamings for any
renaming that fixes what they allocated before starting to run, and accepting
is kept by renamings that fit the state and keep the root's children, by taking
turns of loops, and by a process's own forced step or forced handling of a
signal, taken backwards (`acceptForced`), and holds while the program starts.
A configuration without steps, none of whose processes waits forever, also
meets `stuck`, when renaming and taking a loop's turns keep it (`StuckMeets`).

Configurations are accepted when one above them is, with more turns left in
its loops, or with a task in place of one waiting for a choice from no values.
So `accept` can state what holds at every point of a run, such as of the
states servers recorded, but not what holds once a run ends, as a run that
ends may be below one that does not. -/
theorem closed_sound {computation : Result Term} {accept stuck : Config Term → Bool} {budget : Nat}
    {time : Nat → Nat} (closes : closed computation accept budget time stuck = true)
    (equivariant : ∀ ρ : Renaming, (∀ n, ρ.number [] n = n) → Equivariant.Rel ρ [] computation computation)
    (startAccepted : ∀ env computation' turns, accept (.start env computation' (fun _ count => time count) turns) = true)
    (acceptRenamed : ∀ ρ state tasks finished exhausted config', ρ.Fits state → (∀ n, ρ.number [] n = n) →
      ConfigRenamed ρ (ResultRenamed.Same ρ) (.running state tasks finished exhausted) config' →
      accept (.running state tasks finished exhausted) = true → accept config' = true)
    (acceptBelow : ∀ config config', ConfigBelow .positive config config' → accept config' = true →
      accept config = true)
    (stuckRenamed : ∀ ρ config config', (∀ n, ρ.number [] n = n) →
      ConfigRenamed ρ (ResultRenamed.Same ρ) config config' → stuck config = true → stuck config' = true)
    (stuckBelow : ∀ config config', ConfigBelow .positive config config' → stuck config' = true →
      stuck config = true)
    (acceptForced : ∀ state tasks finished key event next,
      (Config.running state tasks finished false).Reachable (fun _ count => time count) → key.takenAlone = true →
      (key, event, next, true) ∈ (Config.running state tasks finished false).taggedSteps →
      accept next = true → accept (.running state tasks finished false) = true) :
    ∀ turns events config, Run (.start {} computation (fun _ count => time count) turns) events config →
      accept config = true ∧ StuckMeets stuck config := by
  intro turns events config run
  have ignores : ∀ processId processId' count,
      (fun (_ : PID) count => time count) processId count = (fun (_ : PID) count => time count) processId' count :=
    fun _ _ _ => rfl
  unfold closed at closes
  simp only at closes
  generalize (fun (_ : PID) count => time count) = elapsed at closes startAccepted run ignores acceptForced
  cases found : started computation elapsed with
  | none => rw [found] at closes; cases closes
  | some first =>
  rw [found] at closes
  -- The run's start phase ends alike, with a root taking the run's turns.
  obtain ⟨state, processId, computation₀, rfl, foundR⟩ := started_go_turns (turns := turns) 1000 {} computation _ found
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at closes
  obtain ⟨⟨rootPids, starts⟩, closes⟩ := closes
  have rooted := rooted_of_equivariant found starts equivariant
  revert closes
  cases keyed : keyOf (fixedOf state) (.running state [(processId, Task.root computation₀ (some Canonical.turnsLeft))]
    none false) (Hist.initial [(processId, Task.root computation₀ (some Canonical.turnsLeft))]) with
  | none => intro closes; cases closes
  | some start =>
  intro closes
  simp only at closes
  revert closes
  cases searched : explore elapsed [(processId, Task.root computation₀ (some Canonical.turnsLeft))] (fixedOf state)
    (fun config => accept config) stuck budget (budget + 1) [start]
    (({} : Std.HashMap Canonical.Key Nat).insert start 0) with
  | none => intro closes; cases closes
  | some keys =>
  intro _
  obtain ⟨startMember, checked⟩ := explore_start searched
  -- The start phase, and the run from where it ends.
  obtain ⟨⟨eventsS, runS⟩, through⟩ := started_go 1000 {} computation foundR
  rcases through events config run with ⟨env, computation', rfl⟩ | ⟨events', run'⟩
  · exact ⟨startAccepted env computation' turns, fun _ _ _ same => by cases same⟩
  -- The first running configuration is covered by the start key.
  have reachableS := Config.Reachable.run' (⟨⟨rfl, trivial, trivial⟩, trivial⟩ :
    (Config.start {} computation elapsed turns : Config Term).Reachable elapsed) runS
  obtain ⟨counts, numbers, renamedStart, guarded⟩ := keyOf_spec keyed
  obtain ⟨fitsτ, historiesτ, fixesτ, rootτ⟩ := keyGuards_spec guarded elapsed
  have rootsBelow : RootsBelow [(processId, Task.root computation₀ turns)]
      [(processId, Task.root computation₀ (some Canonical.turnsLeft))] := by
    intro origin rootR found'
    simp only [List.lookup_cons, List.lookup_nil] at found' ⊢
    split at found'
    · simp only [Option.some.injEq] at found'
      subst found'
      have positive : ∀ fuel, Counts.positive (turns.getD fuel) ((some Canonical.turnsLeft).getD fuel) := by
        intro fuel _
        rw [Option.getD_some]
        exact turnsLeft_pos
      exact ⟨_, rfl, .same (.top _ _ positive), fresh_of_same⟩
    · cases found'
  -- Keys see only the processes' pids, which the run's roots share.
  have sameKey : MemoKey.of state [(processId, Task.root computation₀ turns)]
      (Hist.initial [(processId, Task.root computation₀ turns)]) none false =
      MemoKey.of state [(processId, Task.root computation₀ (some Canonical.turnsLeft))]
        (Hist.initial [(processId, Task.root computation₀ (some Canonical.turnsLeft))]) none false := by
    simp only [MemoKey.of, Hist.initial, List.map_cons, List.map_nil]
  have covered : Covered elapsed [(processId, Task.root computation₀ turns)] (fixedOf state) keys
      (.running state [(processId, Task.root computation₀ turns)] none false)
      (Hist.initial [(processId, Task.root computation₀ turns)]) :=
    ⟨reachableS, Explained.initial reachableS.2.1, start, startMember, _,
      ⟨fitsτ, historiesτ, fixesτ, rootτ⟩, state, _, none, rfl, by rw [sameKey]; exact renamedStart⟩
  have readyS : (Config.running state [(processId, Task.root computation₀ turns)] none false).Ready elapsed :=
    Config.Ready.run' (⟨⟨⟨rfl, trivial, trivial⟩, trivial⟩, trivial, trivial⟩ :
      (Config.start {} computation elapsed turns : Config Term).Ready elapsed) runS
  have rootsChoose : ∀ origin rootR root, [(processId, Task.root computation₀ turns)].lookup origin = some rootR →
      [(processId, Task.root computation₀ (some Canonical.turnsLeft))].lookup origin = some root →
      rootR.choosesNone = true → root.choosesNone = true := by
    intro origin rootR root foundR found chooses
    revert foundR found
    simp only [List.lookup_cons, List.lookup_nil]
    split
    · intro foundR found
      simp only [Option.some.injEq] at foundR found
      subst foundR found
      rw [show (Task.root computation₀ (some Canonical.turnsLeft)).choosesNone =
          (Task.root computation₀ turns).choosesNone from (choosesNone_loop _ _ _ _ _).symm]
      exact chooses
    · intro foundR; cases foundR
  obtain ⟨readyL, pendingL⟩ := Pending.run ignores checked (fun entry inside => rootPids entry inside)
    rooted rootsBelow rootsChoose run' readyS (.covered covered)
  refine ⟨Pending.accepted ignores checked rooted acceptRenamed acceptBelow acceptForced rootsBelow pendingL readyL, ?_⟩
  intro state tasks finished same busy still
  subst same
  obtain ⟨hist', covered'⟩ := pendingL.covered_of_stuck readyL.1 still
  exact Covered.stuck ignores checked rooted stuckRenamed stuckBelow rootsBelow covered' busy still


/-- A closed program, accepting only configurations that never canceled a
timer yet to fire, accepts every configuration its runs reach for every time
elapsed: each step but canceling a timer yet to fire, reading the time it had
left, is the same step for another time. No step forgets a timer it canceled,
so a process's own forced step or forced handling of a signal keeps that part
of acceptance, taken backwards. -/
theorem closed_sound_uncanceled {computation : Result Term} {accept stuck : Config Term → Bool} {budget : Nat}
    {time : Nat → Nat}
    (closes : closed computation (fun config => accept config && config.uncanceled) budget time stuck = true)
    (equivariant : ∀ ρ : Renaming, (∀ n, ρ.number [] n = n) → Equivariant.Rel ρ [] computation computation)
    (startAccepted : ∀ env computation' turns,
      accept (.start env computation' (fun _ count => time count) turns) = true)
    (acceptRenamed : ∀ ρ state tasks finished exhausted config', ρ.Fits state → (∀ n, ρ.number [] n = n) →
      ConfigRenamed ρ (ResultRenamed.Same ρ) (.running state tasks finished exhausted) config' →
      accept (.running state tasks finished exhausted) = true → accept config' = true)
    (acceptBelow : ∀ config config', ConfigBelow .positive config config' → accept config' = true →
      accept config = true)
    (ignores : ∀ config : Config Term, accept (config.withElapsed fun _ count => time count) = accept config)
    (stuckRenamed : ∀ ρ config config', (∀ n, ρ.number [] n = n) →
      ConfigRenamed ρ (ResultRenamed.Same ρ) config config' → stuck config = true → stuck config' = true)
    (stuckBelow : ∀ config config', ConfigBelow .positive config config' → stuck config' = true →
      stuck config = true)
    (stuckRetimed : ∀ config : Config Term, stuck (config.withElapsed fun _ count => time count) = stuck config)
    (acceptForced : ∀ state tasks finished key event next,
      (Config.running state tasks finished false).Reachable (fun _ count => time count) → key.takenAlone = true →
      (key, event, next, true) ∈ (Config.running state tasks finished false).taggedSteps →
      accept next = true → accept (.running state tasks finished false) = true) :
    ∀ turns elapsed events config, Run (.start {} computation elapsed turns) events config →
      accept config = true ∧ StuckMeets stuck config := by
  have sound := closed_sound closes equivariant
    (fun env computation' turns => by simp [startAccepted, Config.uncanceled])
    (fun ρ state tasks finished exhausted config' fits children renamed accepted => by
      simp only [Bool.and_eq_true] at accepted ⊢
      refine ⟨acceptRenamed ρ state tasks finished exhausted _ fits children renamed accepted.1, ?_⟩
      rcases config' with _ | ⟨state', tasks', finished', exhausted'⟩
      · exact absurd renamed id
      obtain ⟨sameState, -, -, sameExhausted⟩ := renamed
      subst sameState sameExhausted
      have := accepted.2
      cases exhausted'
      · simpa [Config.uncanceled, Renaming.state] using this
      · simp [Config.uncanceled] at this)
    (fun config config' below accepted => by
      rcases config with _ | ⟨state, tasks, finished, exhausted⟩ <;>
        rcases config' with _ | ⟨state', tasks', finished', exhausted'⟩
      all_goals try exact absurd below id
      simp only [Bool.and_eq_true] at accepted ⊢
      refine ⟨acceptBelow _ _ below accepted.1, ?_⟩
      obtain ⟨sameState, -, -, sameExhausted⟩ := below
      subst sameState sameExhausted
      have := accepted.2
      cases exhausted'
      · simpa [Config.uncanceled] using this
      · simp [Config.uncanceled] at this) stuckRenamed stuckBelow
    (fun state tasks finished key event next reachable alone mem accepted => by
      simp only [Bool.and_eq_true] at accepted ⊢
      refine ⟨acceptForced state tasks finished key event next reachable alone mem accepted.1, ?_⟩
      -- A step never clears a canceled timer, so the configuration before canceled none.
      simp only [Config.uncanceled, Bool.not_eq_true']
      cases canceled : state.timerCanceled
      · rfl
      · have later := Config.TimerCanceled.step (config := .running state tasks finished false) canceled
          (Config.step_of_stepOf (reachable.stepOf mem))
        have uncanceled := accepted.2
        rcases next with _ | ⟨state', tasks', finished', exhausted'⟩
        · exact later.elim
        · cases exhausted'
          · simp only [Config.TimerCanceled] at later
            simp [Config.uncanceled, later] at uncanceled
          · simp [Config.uncanceled] at uncanceled)
  intro turns elapsed events config run
  suffices mirrored : ∀ {first events last}, Run first events last →
      (∃ events₀, Run (.start {} computation (fun _ count => time count) turns) events₀
        (first.withElapsed fun _ count => time count)) → accept last = true ∧ StuckMeets stuck last from
    mirrored run ⟨[], .refl⟩
  intro first events last run reached
  induction run with
  | @refl current =>
    obtain ⟨events₀, run₀⟩ := reached
    obtain ⟨accepted, stops⟩ := sound _ _ _ run₀
    rw [Bool.and_eq_true] at accepted
    refine ⟨by rw [← ignores]; exact accepted.1, ?_⟩
    intro state tasks finished same busy still
    subst same
    -- Without steps, it cancels no timer, so it has none for the other time either.
    have quiet : (Config.running state tasks finished false).cancelsTimer = false := by
      cases cancels : (Config.running state tasks finished false).cancelsTimer with
      | false => rfl
      | true =>
        obtain ⟨event, next, step, -⟩ := Config.timerCanceled_of_cancelsTimer cancels
        exact absurd step (still _ _)
    have still' : ∀ event next, ¬ Step ((Config.running state tasks finished false).withElapsed
        fun _ count => time count) event next := by
      intro event next step
      unfold Step at step
      rw [Config.retime_successors _ _ quiet] at step
      obtain ⟨⟨event', next'⟩, step', -⟩ := List.mem_map.mp step
      exact still _ _ step'
    rw [← stuckRetimed]
    exact stops _ _ _ rfl busy still'
  | @step first event next events' last' step rest ih =>
    obtain ⟨events₀, run₀⟩ := reached
    cases cancelsTimer : first.cancelsTimer
    · have step₀ : Step (first.withElapsed fun _ count => time count) event
          (next.withElapsed fun _ count => time count) := by
        unfold Step
        rw [Config.retime_successors _ _ cancelsTimer]
        exact List.mem_map.mpr ⟨(event, next), step, rfl⟩
      exact ih ⟨_, run₀.join (.single step₀)⟩
    · have cancels₀ : (first.withElapsed fun _ count => time count).cancelsTimer = true := by
        rw [Config.cancelsTimer_retime]; exact cancelsTimer
      obtain ⟨event₀, canceledNext, cancelingStep, timerCanceled⟩ :=
        Config.timerCanceled_of_cancelsTimer cancels₀
      have accepted := sound _ _ _ (run₀.join (.single cancelingStep))
      rw [Bool.and_eq_true] at accepted
      exfalso
      rcases canceledNext with _ | ⟨state, tasks, finished, exhausted⟩
      · exact timerCanceled
      · cases exhausted
        · have : state.timerCanceled = true := timerCanceled
          simp [Config.uncanceled, this] at accepted
        · simp [Config.uncanceled] at accepted

end Lynx.Concurrent.Closure
