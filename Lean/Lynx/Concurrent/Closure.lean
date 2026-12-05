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
def keyOf (fixed : List (PID × Nat)) (config : Config Term) (hist : Hist) : Option Canonical.Key :=
  match config with
  | .running state tasks finished exhausted =>
    let memo := Canonical.Key.ofMemo (MemoKey.of state tasks hist finished exhausted)
    let (canonicalKey, expansion) := Canonical.canonical memo fixed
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

/-- The counts each process allocated before the run started, up to its
counter: its first task may hold references to them without any key showing
them, so canonical keys leave them as they are. -/
def fixedOf (state : State) : List (PID × Nat) :=
  state.processes.map fun (processId, process) => (processId, process.refCounter)

/-- The keys of a program's closure, found breadth first, exploring the
configuration each key stands for, up to `budget` rounds. -/
def keysFrom (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (fixed : List (PID × Nat)) :
    Nat → List Canonical.Key → Std.HashSet Canonical.Key → Option (Std.HashSet Canonical.Key)
  | _, [], seen => some seen
  | 0, _, _ => none
  | budget + 1, frontier, seen =>
    let (next, seen) := frontier.foldl (init := ([], seen)) fun (next, seen) key =>
      match configOf elapsed roots key with
      | none => (next, seen)
      | some (config, hist) => (successors config hist).foldl (init := (next, seen)) fun (next, seen) (child, childHist) =>
        match keyOf fixed child childHist with
        | some childKey => if seen.contains childKey then (next, seen) else (childKey :: next, seen.insert childKey)
        | none => (next, seen)
    keysFrom elapsed roots fixed budget next seen

/-- Whether a set of keys is closed for a program: the key of its start is in
it, and for each key, the configuration it stands for is accepted, as is each
successor, none exhausts, and each successor's key is in it. -/
def closedUnder (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (fixed : List (PID × Nat))
    (accept : Config Term → Bool)
    (start : Canonical.Key) (keys : Std.HashSet Canonical.Key) : Bool :=
  keys.contains start && keys.toList.all fun key =>
    match configOf elapsed roots key with
    | none => false
    | some (config, hist) => !key.exhausted && accept config && (successors config hist).all fun (child, childHist) =>
      match child with
      | .running _ _ _ exhausted => !exhausted && accept child &&
        match keyOf fixed child childHist with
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
    let fixed := fixedOf state
    match keyOf fixed (.running state tasks finished exhausted) (Hist.initial tasks) with
    | some start =>
      match keysFrom elapsed tasks fixed budget [start] (({} : Std.HashSet Canonical.Key).insert start) with
      | some keys => closedUnder elapsed tasks fixed accept start keys
      | none => false
    | none => false
  | _ => false

/-- How many keys the closure search of a program finds, for diagnostics. -/
def closureSize (computation : Result Term) (budget : Nat) (elapsed : PID → Nat → Nat := fun _ _ => 0) :
    Option Nat :=
  match started computation elapsed with
  | some (.running state tasks finished exhausted) =>
    let fixed := fixedOf state
    match keyOf fixed (.running state tasks finished exhausted) (Hist.initial tasks) with
    | some start => (keysFrom elapsed tasks fixed budget [start] (({} : Std.HashSet Canonical.Key).insert start)).map (·.size)
    | none => none
  | _ => none

/-! ### What a closed set gives

The soundness argument relates every configuration a run reaches to a key of
the closed set. These lemmas read the checker's answer, and carry such a
relation along runs. -/

/-- What `closedUnder` checks of each key: the configuration it stands for
rebuilds, does not exhaust, is accepted, and each of its successors is accepted,
does not exhaust, and has a checked key in the set. -/
structure KeyChecked (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (fixed : List (PID × Nat))
    (accept : Config Term → Bool)
    (keys : Std.HashSet Canonical.Key) (key : Canonical.Key) : Prop where
  rebuilds : ∃ config hist, configOf elapsed roots key = some (config, hist) ∧ key.exhausted = false ∧
    accept config = true ∧ ∀ child childHist, (child, childHist) ∈ successors config hist →
      accept child = true ∧ (∃ state tasks finished, child = .running state tasks finished false) ∧
      ∃ childKey, keyOf fixed child childHist = some childKey ∧ childKey ∈ keys

theorem closedUnder_spec {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : List (PID × Nat)}
    {accept : Config Term → Bool} {start : Canonical.Key} {keys : Std.HashSet Canonical.Key}
    (closes : closedUnder elapsed roots fixed accept start keys = true) :
    start ∈ keys ∧ ∀ key ∈ keys, KeyChecked elapsed roots fixed accept keys key := by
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
        cases keyOf fixed (.running state tasks finished false) childHist with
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

/-! ### Replaying with more turns

A configuration rebuilt from a key replays each process's history with the turns
its loops have left erased (`Canonical.turnsLeft`), a turn with none left read
as a turn, and without waiting for a choice from no values. The process it
rebuilds is above the one that took the history in (`TaskBelow`). -/

/-- An input with the turns a loop has left erased, as keys erase them. -/
def _root_.Lynx.Concurrent.Input.eraseTurns : Input → Input
  | .start _ argument => .start Canonical.turnsLeft argument
  | .turn _ argument | .idle argument => .turn Canonical.turnsLeft argument
  | input => input

/-- A history as keys hold it (`Canonical.key`): turns erased, and without
waiting for a choice from no values. -/
def eraseInputs (inputs : List Input) : List Input :=
  (inputs.filter (· != .wait (.choose []))).map Input.eraseTurns

/-- Keys leave loops some turns. -/
theorem turnsLeft_pos : 0 < Canonical.turnsLeft := Nat.two_pow_pos 30

/-- Replying to a request of a process with loops alike continues it alike, or
idles a loop out of turns, provided its loop takes no other turn, which a
process takes in as a turn instead (`Task.Continues`). -/
theorem continue_below {α β : Type} {query : Request} {next : Term → Result β}
    {finish : Except Exception β → Option (Except Exception α)} {loop loop' : Loop β}
    (loops : LoopBelow .positive loop loop') (value : Term)
    (turning : ∀ fuel argument, query = .iterate fuel argument → ¬ loop.Turning) :
    TaskBelow .positive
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
      | zero => exact .idle (.inl rfl)
      | succ => exact absurd trivial notTurning
    | withinNone => exact .same (.withinSome _)
    | withinSome remaining =>
      cases remaining with
      | zero => exact .same (.withinSome _)
      | succ => exact .same (.withinSome _)
  all_goals exact .same loops

/-- A process above another, replaying an input it takes in as it is, other
than waiting for a choice from no values, with the turns it has left erased,
stays above the other replaying it. -/
theorem replay_below {α : Type} (elapsed : PID → Nat → Nat) {task task' : Task α}
    (below : TaskBelow .positive task task') (input : Input) (notWait : input ≠ .wait (.choose []))
    (settles : task.WaitsForever → input = .wait (.choose [])) (continues : task.Continues input) :
    TaskBelow .positive (task.replay elapsed input) (task'.replay elapsed input.eraseTurns) := by
  cases below with
  | idle waits => exact absurd (settles (.mk waits)) notWait
  | @same β computation finish wait loop loop' loops =>
    cases input
    case start remaining argument =>
      cases loops <;> cases computation <;> cases wait <;> (try (rename_i query _; cases query)) <;>
        simp only [Task.replay, Input.eraseTurns] <;>
        first
          | exact .same .top
          | exact .same (.turns _ (fun _ => turnsLeft_pos))
          | exact .same (.turns _ ‹_›)
          | exact .same .withinNone
          | exact .same (.withinSome _)
    case turn remaining argument =>
      cases loops <;> cases computation <;> cases wait <;> simp only [Task.replay, Input.eraseTurns] <;>
        first
          | exact .same .top
          | exact .same (.turns _ (fun _ => turnsLeft_pos))
          | exact .same (.turns _ ‹_›)
          | exact .same .withinNone
          | exact .same (.withinSome _)
    case idle argument =>
      cases loops <;> cases computation <;> cases wait <;> simp only [Task.replay, Input.eraseTurns] <;>
        first
          | exact .idle (.inl rfl)
          | exact .same .top
          | exact .same .withinNone
          | exact .same (.withinSome _)
    all_goals cases computation <;> cases wait <;> simp only [Task.replay, Input.eraseTurns]
    all_goals first
      | exact .same loops
      | exact .same loops.child
      | (split <;> exact .same loops)
      | (refine continue_below loops _ fun fuel argument same notTurning => ?_
         subst same
         first | exact (continues notTurning).1 _ rfl | exact (continues notTurning).2 _ _ _ rfl)

/-- A process waiting forever, starting to wait, stays below what another above
it was. -/
theorem replay_wait_below {α : Type} (elapsed : PID → Nat → Nat) {task task' : Task α}
    (below : TaskBelow .positive task task') (forever : task.WaitsForever) :
    TaskBelow .positive (task.replay elapsed (.wait (.choose []))) task' := by
  obtain @⟨β, finish, loop, next, wait, waits⟩ := forever
  have result : task'.finish ≍ finish ∧ ∃ c w l, task' = ⟨c, finish, w, l⟩ := by
    cases below <;> exact ⟨.rfl, _, _, _, rfl⟩
  obtain ⟨-, c, w, l, rfl⟩ := result
  rcases waits with rfl | rfl
  · exact .idle (.inr rfl)
  · exact .idle (.inr rfl)

/-- A process is above itself. -/
theorem TaskBelow.positive_refl {α : Type} : (task : Task α) → TaskBelow .positive task task
  | ⟨_, _, _, .top⟩ => .same .top
  | ⟨_, _, _, .turns _ body⟩ => .same (.turns body id)
  | ⟨_, _, _, .within none⟩ => .same .withinNone
  | ⟨_, _, _, .within (some _)⟩ => .same (.withinSome _)

/-- A process replaying its history as keys hold it is above the process
replaying it as it took it in. -/
theorem replayAll_below {α : Type} (elapsed : PID → Nat → Nat) (root : Task α) :
    ∀ {inputs : List Input}, Settles elapsed root inputs →
      TaskBelow .positive (replayAll elapsed root inputs) (replayAll elapsed root (eraseInputs inputs))
  | [], _ => TaskBelow.positive_refl root
  | input :: rest, ⟨settles, waits, continues, forever⟩ => by
    have below := replayAll_below elapsed root settles
    by_cases same : input = .wait (.choose [])
    · have dropped : eraseInputs (input :: rest) = eraseInputs rest := by
        simp [eraseInputs, same]
      rw [dropped, replayAll_cons, same]
      exact replay_wait_below elapsed below (forever same)
    · have kept : eraseInputs (input :: rest) = input.eraseTurns :: eraseInputs rest := by
        simp [eraseInputs, same]
      rw [kept, replayAll_cons, replayAll_cons]
      exact replay_below elapsed below input same waits continues

end Lynx.Concurrent.Closure
