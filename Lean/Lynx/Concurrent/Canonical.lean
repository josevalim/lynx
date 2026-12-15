module

public import Lynx.Concurrent.Rename
public import Std.Data.HashMap
import all Lynx.Concurrent.Memo

/-! Canonical keys of configurations, for laws over any number of turns: two
configurations get the same key when they differ only by a renaming of the
pids and references processes allocate (`Lynx.Concurrent.Kernel.Renaming`), and by how
many turns their loops have left.

Each process's numbers are ranked: the counts of the references it allocated,
and the numbers of the processes it spawned, together with its counters. A key replaces every number by its rank, so
renamings, which keep the order of each process's numbers, give the same key.
The ranks also give back the configuration: `expansion` is a renaming of the
key into the configuration it came from (`rename_checked`), which shifts each number
above a counter by one, as allocation does. -/

namespace Lynx.Concurrent.Kernel.Canonical

-- Memoization compares and hashes terms as written.
attribute [local instance] Lynx.Term.decEqWritten Lynx.Term.hashableWritten

open Lynx

/-- How a traversal renames the names of a configuration: pids, references, and
the reference count and child number of each process, by its PID before
renaming. -/
structure Names (m : Type → Type) where
  pid : PID → m PID
  ref : List Nat → m (List Nat)
  count : PID → Nat → m Nat
  number : PID → Nat → m Nat

section Traversal

variable {m : Type → Type} [Monad m] (names : Names m)

mutual
/-- A term, renamed. -/
def term : Term → m Term
  | .reference reference => return .reference (← names.ref reference)
  | .pid pid => return .pid (← names.pid pid)
  | .function external module name arity captures =>
      return .function external module name arity (← terms captures.toList).toArray
  | .tuple elements => return .tuple (← terms elements.toList).toArray
  | .map entries => return .map (← pairs entries)
  | .cons head tail => return .cons (← term head) (← term tail)
  | other => return other
termination_by structural term => term

/-- Terms, renamed. -/
def terms : List Term → m (List Term)
  | [] => return []
  | first :: rest => return (← term first) :: (← terms rest)
termination_by structural terms => terms

/-- Bindings, renamed. -/
def pairs : List (Term × Term) → m (List (Term × Term))
  | [] => return []
  | (key, value) :: rest => return (← term key, ← term value) :: (← pairs rest)
termination_by structural entries => entries
end

/-- Monitors, renamed: each reference and process. -/
def monitors (monitors : List (List Nat × PID)) : m (List (List Nat × PID)) :=
  monitors.mapM fun (reference, pid) => return (← names.ref reference, ← names.pid pid)

/-- The sender of a message, renamed: only a process's PID is a name. -/
def sender : Sender → m Sender
  | .process pid => return .process (← names.pid pid)
  | .timer => return .timer
  | .untracked => return .untracked

/-- The messages of a mailbox, renamed: each sender and message. -/
def mails (messages : List Mail) : m (List Mail) :=
  messages.mapM fun (from', message) => return (← sender names from', ← term names message)

/-- A signal, renamed. -/
def signal : Signal → m Signal
  | .message message => return .message (← term names message)
  | .aliasMessage alias message => return .aliasMessage (← names.ref alias) (← term names message)
  | .exit reason linked normalKills => return .exit (← term names reason) linked normalKills
  | .monitor reference => return .monitor (← names.ref reference)
  | .down reference reason => return .down (← names.ref reference) (← term names reason)
  | .reply value => return .reply (← term names value)
  | other => return other

/-- A queued signal, renamed. -/
def entry (entry : Entry) : m Entry :=
  return ⟨← names.pid entry.source, ← signal names entry.signal⟩

/-- What a process that ended has left to send, renamed. -/
def exiting (exiting : Exiting) : m Exiting :=
  return ⟨← term names exiting.reason, ← exiting.links.mapM names.pid, ← monitors names exiting.downs⟩

/-- A process's counter of children, renamed through the child it spawns
next, once it spawned any (`Lynx.Concurrent.Kernel.Renaming.renameChildren`). -/
def children (owner : PID) (counter : Nat) : m Nat :=
  if counter = 0 then pure 0 else (· - 1) <$> names.number owner (counter + 1)

/-- The record of a process, renamed, its counters by its own maps. -/
def process (owner : PID) (process : ProcessState) : m ProcessState :=
  return { process with
    queue := ← process.queue.mapM (entry names)
    mailbox := ← mails names process.mailbox
    pdict := ← pairs names process.pdict
    recorded := ← process.recorded.mapM (term names)
    refCounter := ← names.count owner process.refCounter
    children := ← children names owner process.children
    links := ← process.links.mapM fun (pid, unlinking) => return (← names.pid pid, unlinking)
    monitors := ← monitors names process.monitors
    monitoring := ← monitors names process.monitoring
    aliases := ← process.aliases.mapM names.ref
    parked := ← process.parked.mapM fun (pid, reference) => return (← names.pid pid, ← names.ref reference)
    eagerExits := ← process.eagerExits.mapM names.pid
    exiting := ← process.exiting.mapM (exiting names)
    dying := ← process.dying.mapM (term names) }

/-- A timer, renamed. -/
def timer (timer : Timer) : m Timer :=
  return { timer with
    reference := ← names.ref timer.reference
    destination := ← names.pid timer.destination
    message := ← term names timer.message }

/-- Persistent terms, renamed. -/
def persistent (terms : PersistentTerms) : m PersistentTerms :=
  return ⟨← pairs names terms.table, ← terms.staged.mapM fun update =>
    return { update with owner := ← names.pid update.owner, key := ← term names update.key,
                         value := ← update.value.mapM (term names) }⟩

/-- An array of atomics, renamed. -/
def atomics (array : Atomics) : m Atomics :=
  return { array with reference := ← names.ref array.reference }

/-- An ETS table, renamed. -/
def table (table : Table) : m Table :=
  return { table with reference := ← names.ref table.reference, owner := ← names.pid table.owner,
                      objects := ← terms names table.objects,
                      heir := ← table.heir.mapM fun (pid, data) => return (← names.pid pid, ← data.mapM (term names)) }

/-- A state, renamed. -/
def state (state : StateKey) : m StateKey :=
  return { state with
    processes := ← state.processes.mapM fun (pid, record) => return (← names.pid pid, ← process names pid record)
    timers := ← state.timers.mapM (timer names)
    persistent := ← persistent names state.persistent
    atomics := ← state.atomics.mapM (atomics names)
    tables := ← state.tables.mapM (table names)
    published := ← state.published.mapM fun (pid, published) => return (← names.pid pid, ← term names published) }

/-- An environment, renamed, its counter by its process's map. The two
numbers after its counter are the references a process allocates next from it
(`make_ref/0`, and `GenServer.start`'s tag and monitor), which it may hold
without anything else showing them, so they are visited too: a renaming of the
key then fits the environment (`Lynx.Concurrent.Kernel.Renaming.EnvFits`). -/
def environment (env : Environment) : m Environment := do
  let _ ← names.count env.currentPid (env.refCounter + 1)
  let _ ← names.count env.currentPid (env.refCounter + 2)
  return { env with
    currentPid := ← names.pid env.currentPid
    refCounter := ← names.count env.currentPid env.refCounter
    pdict := ← pairs names env.pdict
    recorded := ← env.recorded.mapM (term names) }

/-- What a process waits for, renamed. -/
def wait : Wait → m Wait
  | .flush reply => return .flush (← term names reply)
  | .reply source => return .reply (← names.pid source)
  | .choose domain => return .choose (← terms names domain)
  | .exit => return .exit

/-- The turns a loop has left in a key, whatever it had. A configuration
rebuilt from a key takes a successor's step and at most `chainSteps` forced
steps before the key where they stop erases the count again, so any count above
that works (`Lynx.Concurrent.Kernel.Closure.rebuiltSlack`). Loops of processes
spawned inside a turn (`Lynx.Concurrent.Kernel.Loop.within`) keep their counts, which
their request's fuel bounds, so programs whose turns keep spawning looping
processes do not close. -/
@[expose] public def turnsLeft : Nat := 2 ^ 30

/-- An input of a history, renamed, with the turns a loop has left erased to
`turnsLeft`: a turn with none left (`Lynx.Concurrent.Kernel.Input.idle`) is a turn,
as it is one with turns left. -/
def input : Input → m Input
  | .env env => return .env (← environment names env)
  | .receive env from' message =>
    return .receive (← environment names env) (← sender names from') (← term names message)
  | .reply value => return .reply (← term names value)
  | .fused value => return .fused (← term names value)
  | .wait w => return .wait (← wait names w)
  | .spawn child => return .spawn (← names.pid child)
  | .start _ argument => return .start turnsLeft (← term names argument)
  | .turn _ argument | .idle argument => return .turn turnsLeft (← term names argument)
  | .canceled pid count duration => return .canceled (← names.pid pid) count duration
  | other => return other

/-- An exception, renamed. -/
def exception : Exception → m Exception
  | .error reason => return .error (← term names reason)
  | .throw reason => return .throw (← term names reason)
  | .exit reason => return .exit (← term names reason)
  | .exhausted => return .exhausted

end Traversal

/-- How a run ended, hashed as memo keys hash it. -/
private instance : Hashable (Except Exception Term) where
  hash
    | .ok value => mixHash 1 (hash value)
    | .error raised => mixHash 2 (hash raised)

/-- A configuration up to the turns its loops have left: its state, each task's
history of inputs from the task it started as, and how its root ended. -/
structure Key where
  state : StateKey
  tasks : List (PID × Option (PID × List Input))
  finished : Option (Except Exception Term)
  exhausted : Bool
deriving DecidableEq, Hashable

/-- The key of a memo key, without the hashes of its histories. -/
def Key.ofMemo (memo : MemoKey Term) : Key :=
  ⟨memo.state, memo.tasks.map fun (pid, history) => (pid, history.map fun (origin, inputs, _) => (origin, inputs)),
    memo.finished, memo.exhausted⟩

/-- A key, renamed. Histories leave out waiting for a choice from no values: a
process waiting forever stands below one that goes on, which has not started
waiting (`Lynx.Concurrent.Kernel.TaskBelow`). -/
def key {m : Type → Type} [Monad m] (names : Names m) (key : Key) : m Key :=
  return {
    state := ← state names key.state
    tasks := ← key.tasks.mapM fun (pid, history) => return (← names.pid pid,
      ← history.mapM fun (origin, inputs) =>
        return (← names.pid origin, ← (inputs.filter (· != .wait (.choose []))).mapM (input names)))
    finished := ← key.finished.mapM fun
      | .ok value => return .ok (← term names value)
      | .error raised => return .error (← exception names raised)
    exhausted := key.exhausted }

/-- A key with the turns its loops have left erased, renaming nothing. -/
def erase (k : Key) : Key :=
  Id.run (key ⟨pure, pure, fun _ => pure, fun _ => pure⟩ k)

/-! ### Ranks -/

/-- The numbers of each process: the counts of its references, or the numbers
of its children. -/
abbrev Points := Std.HashMap PID (Array Nat)

/-- The points of a configuration: of references and of children. -/
structure Collected where
  counts : Points := {}
  numbers : Points := {}

namespace Collected

/-! The points of what `key` renames, visited as it visits them, in a pass that
rebuilds nothing. A live process's counters are its largest points, and the
expansion shifts the numbers above the last point by one, so what a live
process allocates later needs no points of its own. The references an
environment allocates next are points (`environment`), as the process may hold
them unseen. -/

def addCount (points : Collected) (owner : PID) (count : Nat) : Collected :=
  { points with counts := points.counts.alter owner fun
    | some counts => some (counts.push count)
    | none => some #[count] }

def addNumber (points : Collected) (parent : PID) (number : Nat) : Collected :=
  { points with numbers := points.numbers.alter parent fun
    | some numbers => some (numbers.push number)
    | none => some #[number] }

/-- Every number along a PID is a child number of the PID before it. -/
def pid (points : Collected) (pid : PID) : Collected :=
  (pid.foldl (init := (points, [])) fun (points, parent) number =>
    (points.addNumber parent number, parent ++ [number])).1

def ref (points : Collected) (reference : List Nat) : Collected :=
  match reference.getLast? with
  | some count => (points.pid reference.dropLast).addCount reference.dropLast count
  | none => points

mutual
def term (points : Collected) : Term → Collected
  | .reference reference => points.ref reference
  | .pid p => points.pid p
  | .function _ _ _ _ captures => terms points captures.toList
  | .tuple elements => terms points elements.toList
  | .map entries => pairs points entries
  | .cons head tail => term (term points head) tail
  | _ => points
termination_by structural term => term

def terms (points : Collected) : List Term → Collected
  | [] => points
  | first :: rest => terms (term points first) rest
termination_by structural terms => terms

def pairs (points : Collected) : List (Term × Term) → Collected
  | [] => points
  | (key, value) :: rest => pairs (term (term points key) value) rest
termination_by structural entries => entries
end

def monitors (points : Collected) (monitors : List (List Nat × PID)) : Collected :=
  monitors.foldl (init := points) fun points (reference, pid) => (points.ref reference).pid pid

/-- The points of a message's sender: a process's PID. -/
def sender (points : Collected) : Sender → Collected
  | .process pid => points.pid pid
  | .timer | .untracked => points

def mails (points : Collected) (messages : List Mail) : Collected :=
  messages.foldl (init := points) fun points (from', message) => (points.sender from').term message

def signal (points : Collected) : Signal → Collected
  | .message message | .exit message _ _ | .reply message => points.term message
  | .aliasMessage alias message | .down alias message => (points.ref alias).term message
  | .monitor reference => points.ref reference
  | _ => points

def process (points : Collected) (owner : PID) (process : ProcessState) : Collected :=
  let points := process.queue.foldl (init := points) fun points entry =>
    (points.pid entry.source).signal entry.signal
  let points := (points.mails process.mailbox).pairs process.pdict
  let points := process.recorded.elim points points.term
  let points := points.addCount owner process.refCounter
  let points := if process.children = 0 then points else points.addNumber owner (process.children + 1)
  let points := process.links.foldl (init := points) fun points (pid, _) => points.pid pid
  let points := (points.monitors process.monitors).monitors process.monitoring
  let points := process.aliases.foldl (init := points) ref
  let points := process.parked.elim points fun (pid, reference) => (points.pid pid).ref reference
  let points := process.eagerExits.foldl (init := points) pid
  let points := process.dying.elim points points.term
  process.exiting.elim points fun exiting =>
    ((exiting.links.foldl (init := points.term exiting.reason) pid).monitors exiting.downs)

def environment (points : Collected) (env : Environment) : Collected :=
  let points := (points.addCount env.currentPid (env.refCounter + 1)).addCount env.currentPid (env.refCounter + 2)
  let points := (points.pid env.currentPid).addCount env.currentPid env.refCounter
  let points := points.pairs env.pdict
  env.recorded.elim points points.term

def input (points : Collected) : Input → Collected
  | .env env => points.environment env
  | .receive env from' message => ((points.environment env).sender from').term message
  | .reply value | .fused value | .start _ value | .turn _ value | .idle value => points.term value
  | .wait (.flush reply) => points.term reply
  | .wait (.reply source) => points.pid source
  | .wait (.choose domain) => points.terms domain
  | .spawn child | .canceled child _ _ => points.pid child
  | _ => points

def state (points : Collected) (state : StateKey) : Collected :=
  let points := state.processes.foldl (init := points) fun points (pid, record) =>
    (points.pid pid).process pid record
  let points := state.timers.foldl (init := points) fun points timer =>
    ((points.ref timer.reference).pid timer.destination).term timer.message
  let points := points.pairs state.persistent.table
  let points := state.persistent.staged.elim points fun update =>
    let points := (points.pid update.owner).term update.key
    update.value.elim points points.term
  let points := state.atomics.foldl (init := points) fun points array => points.ref array.reference
  let points := state.tables.foldl (init := points) fun points table =>
    let points := ((points.ref table.reference).pid table.owner).terms table.objects
    table.heir.elim points fun (pid, data) => data.elim (points.pid pid) (points.pid pid).term
  state.published.foldl (init := points) fun points (pid, published) => (points.pid pid).term published

def key (points : Collected) (key : Key) : Collected :=
  let points := points.state key.state
  let points := key.tasks.foldl (init := points) fun points (pid, history) =>
    history.elim (points.pid pid) fun (origin, inputs) => inputs.foldl (init := (points.pid pid).pid origin) input
  match key.finished with
  | some (.ok value) => points.term value
  | some (.error (.error reason)) | some (.error (.throw reason)) | some (.error (.exit reason)) =>
    points.term reason
  | _ => points

end Collected

/-- Each process's points in increasing order, from zero, each once. -/
def sorted (points : Points) : Std.HashMap PID (Array Nat) :=
  points.fold (init := {}) fun acc owner numbers =>
    acc.insert owner (((numbers.push 0).qsort (· < ·)).foldl (init := #[]) fun once number =>
      if once.back? == some number then once else once.push number)

/-- The rank of a number among points in increasing order, found by bisection,
or the number itself when it is not one of them. -/
def rankIn (points : Array Nat) (number : Nat) : Nat :=
  go 0 points.size
where
  go (low high : Nat) : Nat :=
    if low < high then
      let middle := (low + high) / 2
      let point := points.getD middle 0
      if point == number then middle
      else if point < number then go (middle + 1) high else go low middle
    else number
  termination_by high - low

/-- A PID with each number replaced by its rank among its parent's children. -/
def rankPid (numbers : Std.HashMap PID (Array Nat)) (pid : PID) : PID :=
  (pid.foldl (init := ([], [])) fun (parent, ranked) number =>
    (parent ++ [number], ranked ++ [rankIn (numbers.getD parent #[]) number])).2

/-! ### Expansion -/

/-- The `index`th point, where points are increasing from zero, and beyond the
last one, the numbers after it. Any list gives an increasing map that keeps
zero: each index adds one and the gap to the next point. -/
def expandAt (points : Array Nat) : Nat → Nat
  | 0 => 0
  | index + 1 => expandAt points index + 1 + (points.getD (index + 1) 0 - points.getD index 0 - 1)

theorem expandAt_lt (points : Array Nat) {a b : Nat} (lt : a < b) : expandAt points a < expandAt points b := by
  induction b with
  | zero => omega
  | succ b ih =>
    simp only [expandAt]
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with less | same
    · have := ih less; omega
    · subst same; omega

theorem expandAt_injective (points : Array Nat) {a b : Nat} (same : expandAt points a = expandAt points b) :
    a = b := by
  rcases Nat.lt_trichotomy a b with lt | equal | gt
  · have := expandAt_lt points lt; omega
  · exact equal
  · have := expandAt_lt points gt; omega

/-- The renaming of a key into the configuration it came from, by the points of
each process, keyed by its ranked PID. -/
def expansion (counts numbers : Std.HashMap PID (Array Nat)) : Renaming where
  number parent := expandAt (numbers.getD parent #[])
  injective _ _ _ := expandAt_injective _
  zero _ := rfl
  count owner := expandAt (counts.getD owner #[])
  countIncreasing _ _ _ := expandAt_lt _
  countZero _ := rfl

/-! ### Checked ranks

A canonical key replaces every number by its rank among its process's points,
keeping only ranks the expansion gives back: the expansion then renames the
canonical key into the key it came from (`rename_checked`), whatever the
points are. -/

/-- The rank of a number among points, if the expansion gives it back. -/
def rankOf? (points : Array Nat) (number : Nat) : Option Nat :=
  let rank := rankIn points number
  if expandAt points rank == number then some rank else none

/-- The numbers of a PID after a ranked parent, each replaced by its rank among
the points of the ranked PID before it, if the expansion gives them back. -/
def checkFrom (numbers : Points) : PID → List Nat → Option (List Nat)
  | _, [] => some []
  | parent, number :: rest => do
    let rank ← rankOf? (numbers.getD parent #[]) number
    return rank :: (← checkFrom numbers (parent ++ [rank]) rest)

/-- Replaces every number by its rank among the points the expansion keys by
ranked PIDs, if the expansion gives each back. The child a process spawns next
ranks past the first, so that its counter of children stays apart from zero
(`CountersKept`). -/
def checked (counts numbers : Points) : Names Option where
  pid := checkFrom numbers []
  ref reference := match reference.getLast? with
    | some count => do
      let owner ← checkFrom numbers [] reference.dropLast
      return owner ++ [← rankOf? (counts.getD owner #[]) count]
    | none => some []
  count owner counter := do rankOf? (counts.getD (← checkFrom numbers [] owner) #[]) counter
  number parent counter := do
    let rank ← rankOf? (numbers.getD (← checkFrom numbers [] parent) #[]) counter
    if 2 ≤ rank then some rank else none

/-- What a renaming does to a key. -/
def ofRenaming (ρ : Renaming) : Names Id where
  pid := ρ.name
  ref := ρ.ref
  count := ρ.count
  number := ρ.number

/-- A process record with the lists the model keeps sorted sorted again, as a
renamed record has them (`Lynx.Concurrent.Kernel.Renaming.process`). -/
def sortProcess (process : ProcessState) : ProcessState :=
  { process with eagerExits := sortPids process.eagerExits
                 exiting := process.exiting.map fun exiting => { exiting with links := sortPids exiting.links } }

/-- A state key with the lists the model keeps sorted sorted again, as a renamed
state has them (`Lynx.Concurrent.Kernel.Renaming.state`). -/
def sortStateKey (state : StateKey) : StateKey :=
  { state with processes := sortRecords (state.processes.map fun entry => (entry.1, sortProcess entry.2))
               timers := SortBy.sort (·.reference) refBefore state.timers
               atomics := SortBy.sort (·.reference) refBefore state.atomics
               tables := SortBy.sort (·.reference) refBefore state.tables
               published := sortRecords state.published }

/-- A key renamed, its state's lists sorted again. -/
def rename (ρ : Renaming) (k : Key) : Key :=
  let renamed := Id.run (key (ofRenaming ρ) k)
  { renamed with state := sortStateKey renamed.state }

/-- Whether a state's lists are sorted as the model keeps them, which renaming
sorts again (`sortStateKey`). -/
def stateSorted (state : StateKey) : Bool :=
  decide (SortBy.Sorted (·.1) pidBefore state.processes) &&
    state.processes.all (fun (_, process) => decide (SortBy.Sorted id pidBefore process.eagerExits) &&
      process.exiting.all fun exiting => decide (SortBy.Sorted id pidBefore exiting.links)) &&
    decide (SortBy.Sorted (·.reference) refBefore state.timers) &&
    decide (SortBy.Sorted (·.reference) refBefore state.atomics) &&
    decide (SortBy.Sorted (·.reference) refBefore state.tables) &&
    decide (SortBy.Sorted (·.1) pidBefore state.published)

/-- The canonical key of a key, and the points of the expansion that renames it
back (`rename_checked`), keyed by ranked PIDs, with the turns its loops have
left erased (`erase`), if the expansion gives back each of its names and its
state is sorted. The expansion leaves each process's counts up to the one
`fixed` gives as they are: those a process allocated before the run started,
which its first task may hold without any key showing them. Only roots have
such counts, as the run starts with one process. It also leaves the root's
children as they are, which laws name by their numbers. -/
def canonicalPoints (k : Key) (fixed : List (PID × Nat) := []) : Option (Key × Points × Points) :=
  let collected := Collected.key {} k
  -- Counts a process may hold without any key showing them stay as they are.
  let collected := fixed.foldl (init := collected) fun collected (owner, upTo) =>
    (List.range (upTo + 1)).foldl (init := collected) (·.addCount owner ·)
  -- The root's children stay as they are, so that laws can name them.
  let rootChildren := ((k.state.processes.lookup []).map (·.children)).getD 0
  let collected := (List.range (rootChildren + 1)).foldl (init := collected) (·.addNumber [] ·)
  let numbers := sorted collected.numbers
  -- The expansion is keyed by ranked PIDs, which it renames from.
  let byRanked := fun (points : Points) => points.fold (init := {})
    fun (acc : Points) owner sortedPoints => acc.insert (rankPid numbers owner) sortedPoints
  let counts := byRanked (sorted collected.counts)
  let numbers := byRanked numbers
  if stateSorted k.state then (key (checked counts numbers) k).map (·, counts, numbers) else none

/-- A renaming that undoes a check: it renames back whatever the check renames,
the counts and child numbers of each process by the PID the check renames it to. -/
structure Undoes (check : Names Option) (names : Names Id) : Prop where
  pid : ∀ p q, check.pid p = some q → Id.run (names.pid q) = p
  ref : ∀ r q, check.ref r = some q → Id.run (names.ref q) = r
  count : ∀ o o' n q, check.pid o = some o' → check.count o n = some q → Id.run (names.count o' q) = n
  number : ∀ o o' n q, check.pid o = some o' → check.number o n = some q → 2 ≤ q ∧ Id.run (names.number o' q) = n

/-! ### Renaming as the model does

A key renamed by a renaming (`rename`) is the key of the configuration the
model's renaming gives (`Lynx.Concurrent.Kernel.Renaming`). -/

mutual
theorem term_ofRenaming (ρ : Renaming) : ∀ t : Term, Id.run (term (ofRenaming ρ) t) = t.rename ρ
  | .function _ _ _ _ ⟨captures⟩ => by
    simp only [term, Term.rename, Term.mapNames, Id.run_bind, Id.run_pure]
    rw [terms_ofRenaming ρ captures]
  | .tuple ⟨elements⟩ => by
    simp only [term, Term.rename, Term.mapNames, Id.run_bind, Id.run_pure]
    rw [terms_ofRenaming ρ elements]
  | .map entries => by
    simp only [term, Term.rename, Term.mapNames, Id.run_bind, Id.run_pure]
    rw [pairs_ofRenaming ρ entries]
  | .cons head tail => by
    simp only [term, Term.rename, Term.mapNames, Id.run_bind, Id.run_pure]
    rw [term_ofRenaming ρ head, term_ofRenaming ρ tail]; rfl
  | .reference _ | .pid _ | .atom _ | .integer _ | .float _ | .bitstring .. | .nil => rfl
theorem terms_ofRenaming (ρ : Renaming) : ∀ ts : List Term, Id.run (terms (ofRenaming ρ) ts) = Term.mapNamesList ρ.name ρ.ref ts
  | [] => rfl
  | t :: rest => by
    simp only [terms, Term.mapNamesList, Id.run_bind, Id.run_pure]
    rw [term_ofRenaming ρ t, terms_ofRenaming ρ rest]; rfl
theorem pairs_ofRenaming (ρ : Renaming) : ∀ ps : List (Term × Term), Id.run (pairs (ofRenaming ρ) ps) = Term.mapNamesEntries ρ.name ρ.ref ps
  | [] => rfl
  | (k, v) :: rest => by
    simp only [pairs, Term.mapNamesEntries, Id.run_bind, Id.run_pure]
    rw [term_ofRenaming ρ k, term_ofRenaming ρ v, pairs_ofRenaming ρ rest]; rfl
end

theorem sender_ofRenaming (ρ : Renaming) : ∀ p : Sender, Id.run (sender (ofRenaming ρ) p) = ρ.sender p
  | .process _ | .timer | .untracked => rfl

theorem mails_ofRenaming (ρ : Renaming) :
    ∀ ms : List Mail, Id.run (mails (ofRenaming ρ) ms) = ms.map ρ.mail
  | [] => rfl
  | (p, t) :: rest => by
    have ih := mails_ofRenaming ρ rest
    simp only [mails, List.mapM_cons, Id.run_bind, Id.run_pure, List.map_cons] at ih ⊢
    rw [term_ofRenaming ρ t, ih, sender_ofRenaming]; rfl

private theorem option_idRun_mapM {α β : Type} {f : α → Id β} : ∀ {o : Option α}, (o.mapM f).run = o.map (f · |>.run)
  | none => rfl
  | some _ => rfl

private theorem pairs_eq (ρ : Renaming) (ps : List (Term × Term)) : Term.mapNamesEntries ρ.name ρ.ref ps = ρ.pairs ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih => obtain ⟨k, v⟩ := p; simp only [Term.mapNamesEntries, Renaming.pairs, List.map_cons] at ih ⊢; rw [ih]; rfl

private theorem terms_eq (ρ : Renaming) (ts : List Term) : Term.mapNamesList ρ.name ρ.ref ts = ts.map (Term.rename ρ) := by
  induction ts with
  | nil => rfl
  | cons p rest ih => simp only [Term.mapNamesList, List.map_cons] at ih ⊢; rw [ih]; rfl

private theorem ofRenaming_pid (ρ : Renaming) (p : PID) : (ofRenaming ρ).pid p = ρ.name p := rfl
private theorem ofRenaming_ref (ρ : Renaming) (r : List Nat) : (ofRenaming ρ).ref r = ρ.ref r := rfl
private theorem ofRenaming_count (ρ : Renaming) (o : PID) (n : Nat) : (ofRenaming ρ).count o n = ρ.count o n := rfl
private theorem ofRenaming_number (ρ : Renaming) (o : PID) (n : Nat) : (ofRenaming ρ).number o n = ρ.number o n := rfl
private theorem run_name (ρ : Renaming) (p : PID) : Id.run (ρ.name p : Id PID) = ρ.name p := rfl
private theorem run_ref (ρ : Renaming) (r : List Nat) : Id.run (ρ.ref r : Id (List Nat)) = ρ.ref r := rfl
private theorem run_count (ρ : Renaming) (o : PID) (n : Nat) : Id.run (ρ.count o n : Id Nat) = ρ.count o n := rfl
private theorem run_number (ρ : Renaming) (o : PID) (n : Nat) : Id.run (ρ.number o n : Id Nat) = ρ.number o n := rfl

attribute [local simp] ofRenaming_pid ofRenaming_ref ofRenaming_count ofRenaming_number run_name run_ref run_count run_number Id.run_map term_ofRenaming terms_ofRenaming pairs_ofRenaming pairs_eq terms_eq option_idRun_mapM
  List.idRun_mapM Id.run_bind Id.run_pure

theorem signal_ofRenaming (ρ : Renaming) (s : Signal) : Id.run (signal (ofRenaming ρ) s) = ρ.signal s := by
  cases s <;> simp [signal, Renaming.signal]

theorem children_ofRenaming (ρ : Renaming) (owner : PID) (counter : Nat) :
    Id.run (children (ofRenaming ρ) owner counter) = ρ.renameChildren owner counter := by
  unfold children Renaming.renameChildren
  split <;> rfl

theorem process_ofRenaming (ρ : Renaming) (owner : PID) (p : ProcessState) :
    sortProcess (Id.run (process (ofRenaming ρ) owner p)) = ρ.process owner p := by
  simp [process, children_ofRenaming, Renaming.process, entry, Renaming.entry, signal_ofRenaming, monitors, Renaming.monitors,
    mails_ofRenaming,
    exiting, sortProcess, Option.map_map, Function.comp_def]
  rfl

theorem state_ofRenaming (ρ : Renaming) (s : State) :
    sortStateKey (Id.run (state (ofRenaming ρ) s.key)) = (ρ.state s).key := by
  simp [state, State.key, Renaming.state, timer, persistent, Renaming.persistent, sortStateKey,
    List.map_map, Function.comp_def, process_ofRenaming, atomics, table]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem environment_ofRenaming (ρ : Renaming) (env : Environment) :
    Id.run (environment (ofRenaming ρ) env) = ρ.envOf env.currentPid env := by
  simp [environment, Renaming.envOf]

theorem wait_ofRenaming (ρ : Renaming) (w : Wait) : Id.run (wait (ofRenaming ρ) w) = ρ.wait w := by
  cases w <;> simp [wait, Renaming.wait]

theorem exception_ofRenaming (ρ : Renaming) (e : Exception) : Id.run (exception (ofRenaming ρ) e) = ρ.exception e := by
  cases e <;> simp [exception, Renaming.exception]

/-! ### Renaming twice

A key renamed by one renaming, then another, is the key renamed by their
composition (`rename_comp`), traversal by traversal. -/

/-- Renaming by one way, then another. -/
def Names.comp (first second : Names Id) : Names Id where
  pid processId := second.pid (first.pid processId)
  ref reference := second.ref (first.ref reference)
  count owner n := second.count (first.pid owner) (first.count owner n)
  number parent n := second.number (first.pid parent) (first.number parent n)

mutual
theorem term_comp (first second : Names Id) : ∀ t : Term,
    Id.run (term second (Id.run (term first t))) = Id.run (term (first.comp second) t)
  | .function _ _ _ _ ⟨captures⟩ => by
    simp only [term, Id.run_bind, Id.run_pure]
    rw [terms_comp first second captures]
  | .tuple ⟨elements⟩ => by
    simp only [term, Id.run_bind, Id.run_pure]
    rw [terms_comp first second elements]
  | .map entries => by
    simp only [term, Id.run_bind, Id.run_pure]
    rw [pairs_comp first second entries]
  | .cons head tail => by
    simp only [term, Id.run_bind, Id.run_pure]
    rw [term_comp first second head, term_comp first second tail]
  | .reference _ | .pid _ | .atom _ | .integer _ | .float _ | .bitstring .. | .nil => rfl
theorem terms_comp (first second : Names Id) : ∀ ts : List Term,
    Id.run (terms second (Id.run (terms first ts))) = Id.run (terms (first.comp second) ts)
  | [] => rfl
  | t :: rest => by
    simp only [terms, Id.run_bind, Id.run_pure]
    rw [term_comp first second t, terms_comp first second rest]
theorem pairs_comp (first second : Names Id) : ∀ ps : List (Term × Term),
    Id.run (pairs second (Id.run (pairs first ps))) = Id.run (pairs (first.comp second) ps)
  | [] => rfl
  | (k, v) :: rest => by
    simp only [pairs, Id.run_bind, Id.run_pure]
    rw [term_comp first second k, term_comp first second v, pairs_comp first second rest]
end

private theorem option_run_mapM {α β : Type} {f : α → Id β} : ∀ {o : Option α}, (o.mapM f).run = o.map (f · |>.run)
  | none => rfl
  | some _ => rfl

private theorem Names.comp_pid (first second : Names Id) (p : PID) :
    (first.comp second).pid p = second.pid (first.pid p) := rfl
private theorem Names.comp_ref (first second : Names Id) (r : List Nat) :
    (first.comp second).ref r = second.ref (first.ref r) := rfl
private theorem Names.comp_count (first second : Names Id) (o : PID) (n : Nat) :
    (first.comp second).count o n = second.count (first.pid o) (first.count o n) := rfl
private theorem Names.comp_number (first second : Names Id) (o : PID) (n : Nat) :
    (first.comp second).number o n = second.number (first.pid o) (first.number o n) := rfl

attribute [local simp] term_comp terms_comp pairs_comp option_run_mapM List.idRun_mapM Id.run_bind Id.run_pure
  Id.run_map Names.comp_pid Names.comp_ref Names.comp_count Names.comp_number List.map_map Option.map_map Function.comp_def

theorem signal_comp (first second : Names Id) (s : Signal) :
    Id.run (signal second (Id.run (signal first s))) = Id.run (signal (first.comp second) s) := by
  cases s <;> simp [signal] <;> simp [Id.run]

/-- Names keep a process's counter of children apart from zero once it spawned
any: they take the child it spawns next past the first. Renamings of keys
the search relates do (`Lynx.Concurrent.Kernel.Renaming.renameChildren`). -/
def CountersKept (names : Names Id) (s : StateKey) : Prop :=
  ∀ entry ∈ s.processes, entry.2.children = 0 ∨ 2 ≤ Id.run (names.number entry.1 (entry.2.children + 1))

theorem children_run (names : Names Id) (owner : PID) (counter : Nat) :
    Id.run (children names owner counter) =
      if counter = 0 then 0 else Id.run (names.number owner (counter + 1)) - 1 := by
  unfold children
  split <;> rfl

theorem children_comp (first second : Names Id) (owner : PID) (counter : Nat)
    (kept : counter = 0 ∨ 2 ≤ Id.run (first.number owner (counter + 1))) :
    Id.run (children second (first.pid owner) (Id.run (children first owner counter))) =
      Id.run (children (first.comp second) owner counter) := by
  rw [children_run, children_run, children_run]
  by_cases zero : counter = 0
  · simp [zero]
  · have above := kept.resolve_left zero
    have nonzero : Id.run (first.number owner (counter + 1)) - 1 ≠ 0 := by omega
    simp only [zero, nonzero, ↓reduceIte]
    have same : Id.run (first.number owner (counter + 1)) - 1 + 1 = Id.run (first.number owner (counter + 1)) := by
      omega
    rw [same]
    rfl

theorem sender_comp (first second : Names Id) : ∀ p : Sender,
    Id.run (sender second (Id.run (sender first p))) = Id.run (sender (first.comp second) p)
  | .process _ | .timer | .untracked => rfl

theorem mails_comp (first second : Names Id) : ∀ ms : List Mail,
    Id.run (mails second (Id.run (mails first ms))) = Id.run (mails (first.comp second) ms)
  | [] => rfl
  | (p, t) :: rest => by
    have ih := mails_comp first second rest
    simp only [mails, List.mapM_cons, Id.run_bind, Id.run_pure] at ih ⊢
    rw [term_comp first second t, ih, ← sender_comp]

theorem process_comp (first second : Names Id) (owner : PID) (p : ProcessState)
    (kept : p.children = 0 ∨ 2 ≤ Id.run (first.number owner (p.children + 1))) :
    Id.run (process second (first.pid owner) (Id.run (process first owner p))) =
      Id.run (process (first.comp second) owner p) := by
  have counters := children_comp first second owner p.children kept
  simp [process, entry, signal_comp, monitors, exiting, mails_comp] <;> simp [Id.run] at counters ⊢ <;>
    exact counters

theorem state_comp (first second : Names Id) (s : StateKey) (kept : CountersKept first s) :
    Id.run (state second (Id.run (state first s))) = Id.run (state (first.comp second) s) := by
  simp [state, timer, persistent, atomics, table, terms_comp] <;> simp [Id.run] <;> intro a b inside <;>
    exact process_comp first second a b (kept (a, b) inside)

theorem environment_comp (first second : Names Id) (env : Environment) :
    Id.run (environment second (Id.run (environment first env))) =
      Id.run (environment (first.comp second) env) := by
  simp [environment] <;> simp [Id.run]

theorem wait_comp (first second : Names Id) (w : Wait) :
    Id.run (wait second (Id.run (wait first w))) = Id.run (wait (first.comp second) w) := by
  cases w <;> simp [wait] <;> simp [Id.run]

theorem input_comp (first second : Names Id) (i : Input) :
    Id.run (input second (Id.run (input first i))) = Id.run (input (first.comp second) i) := by
  cases i <;> simp [input, environment_comp, wait_comp] <;> simp [Id.run]
  rename_i sender _
  exact sender_comp first second sender

theorem exception_comp (first second : Names Id) (e : Exception) :
    Id.run (exception second (Id.run (exception first e))) = Id.run (exception (first.comp second) e) := by
  cases e <;> simp [exception] <;> simp [Id.run]

/-- Renaming an input gives waiting for a choice from no values only from one. -/
theorem input_choose_nil (names : Names Id) {i : Input} (same : Id.run (input names i) = .wait (.choose [])) :
    i = .wait (.choose []) := by
  cases i <;> simp [input] at same
  rename_i w
  cases w <;> simp [wait] at same
  rename_i domain
  cases domain with
  | nil => rfl
  | cons => simp [terms] at same

private theorem filter_map_input (names : Names Id) (inputs : List Input) :
    ((inputs.filter (· != .wait (.choose []))).map (fun i => Id.run (input names i))).filter
      (· != .wait (.choose [])) = (inputs.filter (· != .wait (.choose []))).map (fun i => Id.run (input names i)) := by
  refine List.filter_eq_self.mpr fun i mem => ?_
  obtain ⟨original, kept, rfl⟩ := List.mem_map.mp mem
  have kept := (List.mem_filter.mp kept).2
  simp only [bne_iff_ne, ne_eq] at kept ⊢
  exact fun same => kept (input_choose_nil names same)

theorem key_comp (first second : Names Id) (k : Key) (kept : CountersKept first k.state) :
    Id.run (key second (Id.run (key first k))) = Id.run (key (first.comp second) k) := by
  simp only [key, Id.run_bind, Id.run_pure, List.idRun_mapM, option_run_mapM, List.map_map, Option.map_map,
    Function.comp_def]
  congr 1
  · exact state_comp first second k.state kept
  · refine List.map_congr_left fun entry _ => ?_
    obtain ⟨pid, history⟩ := entry
    cases history with
    | none => rfl
    | some history =>
      obtain ⟨origin, inputs⟩ := history
      simp only [Option.map_some]
      have := filter_map_input first inputs
      simp only [Id.run] at this ⊢
      rw [this, List.map_map]
      have each : ((fun x => input second x) ∘ fun i => input first i) = fun x => input (first.comp second) x := by
        funext i
        exact input_comp first second i
      rw [each]
      rfl
  · cases k.finished with
    | none => rfl
    | some result => cases result <;> simp [exception_comp] <;> simp [Id.run]

/-- Renaming by one renaming, then another. -/
def _root_.Lynx.Concurrent.Kernel.Renaming.comp (first second : Renaming) : Renaming where
  number parent n := second.number (first.name parent) (first.number parent n)
  injective _ _ _ same := first.injective _ _ _ (second.injective _ _ _ same)
  zero parent := by simp only [first.zero, second.zero]
  count owner n := second.count (first.name owner) (first.count owner n)
  countIncreasing _ _ _ lt := second.countIncreasing _ _ _ (first.countIncreasing _ _ _ lt)
  countZero owner := by simp only [first.countZero, second.countZero]

theorem _root_.Lynx.Concurrent.Kernel.Renaming.comp_namesFrom (first second : Renaming) :
    ∀ (parent : PID) (names : List Nat),
      (first.comp second).namesFrom parent names = second.namesFrom (first.name parent) (first.namesFrom parent names)
  | _, [] => rfl
  | parent, n :: rest => by
    simp only [Renaming.namesFrom_cons]
    rw [Renaming.comp_namesFrom first second (parent ++ [n]) rest, Renaming.name_append]
    rfl

theorem _root_.Lynx.Concurrent.Kernel.Renaming.comp_name (first second : Renaming) (names : List Nat) :
    (first.comp second).name names = second.name (first.name names) :=
  Renaming.comp_namesFrom first second [] names

theorem _root_.Lynx.Concurrent.Kernel.Renaming.comp_ref (first second : Renaming) (reference : List Nat) :
    (first.comp second).ref reference = second.ref (first.ref reference) := by
  unfold Renaming.ref
  cases found : reference.getLast? with
  | none => simp
  | some last =>
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat,
      Renaming.comp_name]
    rfl

theorem ofRenaming_comp (first second : Renaming) :
    ofRenaming (first.comp second) = (ofRenaming first).comp (ofRenaming second) := by
  simp only [ofRenaming, Names.comp]
  congr 1
  · funext p; exact Renaming.comp_name first second p
  · funext r; exact Renaming.comp_ref first second r

/-- Renaming a record sorted again, and sorting it again, is renaming it and
sorting it again. -/
theorem sortProcess_process (ρ : Renaming) (owner : PID) (p : ProcessState) :
    sortProcess (Id.run (process (ofRenaming ρ) owner (sortProcess p))) =
      sortProcess (Id.run (process (ofRenaming ρ) owner p)) := by
  have pids : ∀ processIds : List PID,
      sortPids ((sortPids processIds).map ρ.name) = sortPids (processIds.map ρ.name) := fun processIds =>
    SortBy.sort_map_sort (key := id) (key' := id) pidBefore_order ρ.name (fun _ _ same => ρ.name_injective same)
      processIds
  rw [process_ofRenaming, process_ofRenaming]
  cases exiting : p.exiting with
  | none => simp [Renaming.process, sortProcess, exiting, pids]
  | some exiting' => simp [Renaming.process, sortProcess, exiting, Renaming.exiting, pids]

/-- Renaming a state key sorted again, and sorting it again, is renaming it and
sorting it again. -/
theorem sortStateKey_state (ρ : Renaming) (s : StateKey) :
    sortStateKey (Id.run (state (ofRenaming ρ) (sortStateKey s))) = sortStateKey (Id.run (state (ofRenaming ρ) s)) := by
  simp only [state, sortStateKey, Id.run_bind, Id.run_pure, List.idRun_mapM, List.map_map, Function.comp_def]
  congr 1
  · simp only [sortRecords]
    rw [SortBy.sort_map_sort pidBefore_order _ fun _ _ same => ρ.name_injective (by simpa using same)]
    simp only [List.map_map, Function.comp_def, ofRenaming_pid, run_name]
    congr 1
    refine List.map_congr_left fun entry _ => ?_
    simp only [Prod.mk.injEq, true_and]
    exact sortProcess_process ρ entry.1 entry.2
  · exact SortBy.sort_map_sort refBefore_order _ (fun _ _ same => ρ.ref_injective (by simpa [timer] using same)) _
  · exact SortBy.sort_map_sort refBefore_order _ (fun _ _ same => ρ.ref_injective (by simpa [atomics] using same)) _
  · exact SortBy.sort_map_sort refBefore_order _ (fun _ _ same => ρ.ref_injective (by simpa [table] using same)) _
  · simp only [sortRecords]
    exact SortBy.sort_map_sort pidBefore_order _ (fun _ _ same => ρ.name_injective (by simpa using same)) _

/-- A key renamed by one renaming, then another, is renamed by both. -/
theorem rename_comp (first second : Renaming) (k : Key) (kept : CountersKept (ofRenaming first) k.state) :
    rename second (rename first k) = rename (first.comp second) k := by
  have keys := key_comp (ofRenaming first) (ofRenaming second) k kept
  simp only [rename, ofRenaming_comp, ← keys]
  simp only [key, Id.run_bind, Id.run_pure]
  congr 1
  rw [sortStateKey_state]

/-! ### Erasing

Erasing a key renames nothing: it keeps its state and outcome, and erases its
histories (`erase_eq`). -/

/-- The names that rename nothing. -/
abbrev Names.unchanged : Names Id := ⟨fun p => p, fun r => r, fun _ n => n, fun _ n => n⟩

mutual
theorem term_pure : ∀ t : Term, Id.run (term Names.unchanged t) = t
  | .function _ _ _ _ ⟨captures⟩ => by
    simp only [term, Id.run_bind, Id.run_pure]
    rw [terms_pure captures]
  | .tuple ⟨elements⟩ => by
    simp only [term, Id.run_bind, Id.run_pure]
    rw [terms_pure elements]
  | .map entries => by
    simp only [term, Id.run_bind, Id.run_pure]
    rw [pairs_pure entries]
  | .cons head tail => by
    simp only [term, Id.run_bind, Id.run_pure]
    rw [term_pure head, term_pure tail]
  | .reference _ | .pid _ | .atom _ | .integer _ | .float _ | .bitstring .. | .nil => rfl
theorem terms_pure : ∀ ts : List Term, Id.run (terms Names.unchanged ts) = ts
  | [] => rfl
  | t :: rest => by
    simp only [terms, Id.run_bind, Id.run_pure]
    rw [term_pure t, terms_pure rest]
theorem pairs_pure : ∀ ps : List (Term × Term), Id.run (pairs Names.unchanged ps) = ps
  | [] => rfl
  | (k, v) :: rest => by
    simp only [pairs, Id.run_bind, Id.run_pure]
    rw [term_pure k, term_pure v, pairs_pure rest]
end

private theorem option_run_mapM' {α β : Type} {f : α → Id β} : ∀ {o : Option α}, (o.mapM f).run = o.map (f · |>.run)
  | none => rfl
  | some _ => rfl

attribute [local simp] term_pure terms_pure pairs_pure option_run_mapM' List.idRun_mapM Id.run_bind Id.run_pure
  Id.run_map

theorem signal_pure (s : Signal) : Id.run (signal Names.unchanged s) = s := by
  cases s <;> simp [signal] <;> simp [Id.run]

theorem children_pure (owner : PID) (counter : Nat) : Id.run (children Names.unchanged owner counter) = counter := by
  rw [children_run]
  split
  · simp_all
  · show counter + 1 - 1 = counter
    omega

theorem sender_pure : ∀ p : Sender, Id.run (sender Names.unchanged p) = p
  | .process _ | .timer | .untracked => rfl

theorem mails_pure : ∀ ms : List Mail, Id.run (mails Names.unchanged ms) = ms
  | [] => rfl
  | (p, t) :: rest => by
    have ih := mails_pure rest
    simp only [mails, List.mapM_cons, Id.run_bind, Id.run_pure] at ih ⊢
    rw [term_pure t, ih, sender_pure]

theorem state_pure (s : StateKey) : Id.run (state Names.unchanged s) = s := by
  simp [state, process, children_pure, entry, signal_pure, monitors, exiting, timer, persistent, mails_pure,
    atomics, table, terms_pure] <;>
    simp [Id.run]

theorem environment_pure (env : Environment) : Id.run (environment Names.unchanged env) = env := by
  simp [environment] <;> simp [Id.run]

theorem wait_pure (w : Wait) : Id.run (wait Names.unchanged w) = w := by
  cases w <;> simp [wait] <;> simp [Id.run]

theorem exception_pure (e : Exception) : Id.run (exception Names.unchanged e) = e := by
  cases e <;> simp [exception] <;> simp [Id.run]

/-- Erasing a key keeps its state and outcome, and erases its histories. -/
theorem erase_eq (k : Key) : erase k = ⟨k.state, k.tasks.map fun (processId, history?) =>
    (processId, history?.map fun (origin, inputs) =>
      (origin, (inputs.filter (· != .wait (.choose []))).map fun input => Id.run (Canonical.input Names.unchanged input))),
    k.finished, k.exhausted⟩ := by
  show Id.run (key Names.unchanged k) = _
  simp only [key, Id.run_bind, Id.run_pure, List.idRun_mapM, option_run_mapM', state_pure]
  congr 1
  cases k.finished with
  | none => rfl
  | some result => cases result <;> simp [exception_pure] <;> simp [Id.run]

/-- An input with the turns its loop has left erased, as `input` erases them. -/
def eraseInput : Input → Input
  | .start _ argument => .start turnsLeft argument
  | .turn _ argument | .idle argument => .turn turnsLeft argument
  | other => other

theorem input_pure (i : Input) : Id.run (input Names.unchanged i) = eraseInput i := by
  cases i <;> simp [input, eraseInput, environment_pure, wait_pure] <;> first | rfl | exact sender_pure _

/-- A key with only its histories erased, which is all `erase` changes
(`erase_eq_eraseHistories`). -/
def eraseHistories (k : Key) : Key :=
  ⟨k.state, k.tasks.map fun (processId, history?) =>
    (processId, history?.map fun (origin, inputs) => (origin, (inputs.filter (· != .wait (.choose []))).map eraseInput)),
    k.finished, k.exhausted⟩

theorem erase_eq_eraseHistories (k : Key) : erase k = eraseHistories k := by
  rw [erase_eq, eraseHistories]
  simp only [input_pure]

/-! ### Checked ranks undone

The expansion renames a canonical key back into the key it came from: each
name the checked ranking ranks, the expansion gives back (`checked_undoes`). -/

section Undo

variable {check : Names Option} {names : Names Id}

theorem mapM_map_of {α β γ : Type} {f : α → Option β} {g : β → γ} {h : α → γ}
    (each : ∀ a b, f a = some b → g b = h a) : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      ys.map g = xs.map h
  | [], ys, found => by simp only [List.mapM_nil, pure, Option.some.injEq] at found; subst found; rfl
  | x :: xs, ys, found => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
    obtain ⟨y, hy, ys', hys, rfl⟩ := found
    simp only [List.map_cons, each _ _ hy, mapM_map_of each hys]

theorem optionMapM_map_of {α β γ : Type} {f : α → Option β} {g : β → γ} {h : α → γ}
    (each : ∀ a b, f a = some b → g b = h a) : ∀ {x : Option α} {y : Option β}, x.mapM f = some y →
      y.map g = x.map h
  | none, y, found => by simp only [Option.mapM_none, pure, Option.some.injEq] at found; subst found; rfl
  | some x, y, found => by
    simp only [Option.mapM_some] at found
    cases hy : f x with
    | none => simp [hy] at found
    | some y' =>
      simp only [hy, Functor.map, Option.map_some, Option.some.injEq] at found
      subst found; simp [each _ _ hy]

theorem mapM_undoes {α β : Type} {f : α → Option β} {g : β → Id α}
    (each : ∀ a b, f a = some b → Id.run (g b) = a) {xs : List α} {ys : List β} (found : xs.mapM f = some ys) :
    ys.map (fun y => Id.run (g y)) = xs := by
  simpa using mapM_map_of (h := id) each found

theorem optionMapM_undoes {α β : Type} {f : α → Option β} {g : β → Id α}
    (each : ∀ a b, f a = some b → Id.run (g b) = a) {x : Option α} {y : Option β} (found : x.mapM f = some y) :
    y.map (fun y => Id.run (g y)) = x := by
  simpa using optionMapM_map_of (h := id) each found

mutual
theorem term_undoes (undoes : Undoes check names) : ∀ (t t' : Term), term check t = some t' →
    Id.run (term names t') = t
  | .function _ _ _ _ ⟨captures⟩, t', found => by
    simp only [term, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
    obtain ⟨captures', inner, rfl⟩ := found
    simp only [term, Id.run_bind, Id.run_pure]
    rw [show Id.run (terms names captures') = captures from terms_undoes undoes _ _ inner]
  | .tuple ⟨elements⟩, t', found => by
    simp only [term, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
    obtain ⟨elements', inner, rfl⟩ := found
    simp only [term, Id.run_bind, Id.run_pure]
    rw [show Id.run (terms names elements') = elements from terms_undoes undoes _ _ inner]
  | .map entries, t', found => by
    simp only [term, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
    obtain ⟨entries', inner, rfl⟩ := found
    simp only [term, Id.run_bind, Id.run_pure]
    rw [show Id.run (pairs names entries') = entries from pairs_undoes undoes _ _ inner]
  | .cons head tail, t', found => by
    simp only [term, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
    obtain ⟨head', inner, tail', inner', rfl⟩ := found
    simp only [term, Id.run_bind, Id.run_pure]
    rw [show Id.run (term names head') = head from term_undoes undoes _ _ inner,
      show Id.run (term names tail') = tail from term_undoes undoes _ _ inner']
  | .reference r, t', found => by
    simp only [term, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
    obtain ⟨r', inner, rfl⟩ := found
    simp only [term, Id.run_bind, Id.run_pure]
    rw [show Id.run (names.ref r') = r from undoes.ref _ _ inner]
  | .pid p, t', found => by
    simp only [term, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
    obtain ⟨p', inner, rfl⟩ := found
    simp only [term, Id.run_bind, Id.run_pure]
    rw [show Id.run (names.pid p') = p from undoes.pid _ _ inner]
  | .atom _, _, found | .integer _, _, found | .float _, _, found | .bitstring .., _, found | .nil, _, found => by
    simp only [term, pure, Option.some.injEq] at found
    subst found; rfl
theorem terms_undoes (undoes : Undoes check names) : ∀ (ts ts' : List Term), terms check ts = some ts' →
    Id.run (terms names ts') = ts
  | [], ts', found => by
    simp only [terms, pure, Option.some.injEq] at found
    subst found; rfl
  | t :: rest, ts', found => by
    simp only [terms, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
    obtain ⟨t', inner, rest', inner', rfl⟩ := found
    simp only [terms, Id.run_bind, Id.run_pure]
    rw [show Id.run (term names t') = t from term_undoes undoes _ _ inner,
      show Id.run (terms names rest') = rest from terms_undoes undoes _ _ inner']
theorem pairs_undoes (undoes : Undoes check names) : ∀ (ps ps' : List (Term × Term)), pairs check ps = some ps' →
    Id.run (pairs names ps') = ps
  | [], ps', found => by
    simp only [pairs, pure, Option.some.injEq] at found
    subst found; rfl
  | (k, v) :: rest, ps', found => by
    simp only [pairs, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
    obtain ⟨k', inner, v', inner', rest', inner'', rfl⟩ := found
    simp only [pairs, Id.run_bind, Id.run_pure]
    rw [show Id.run (term names k') = k from term_undoes undoes _ _ inner,
      show Id.run (term names v') = v from term_undoes undoes _ _ inner',
      show Id.run (pairs names rest') = rest from pairs_undoes undoes _ _ inner'']
end

attribute [local simp] List.idRun_mapM Id.run_bind Id.run_pure Id.run_map

theorem monitors_undoes (undoes : Undoes check names) (ms ms' : List (List Nat × PID))
    (found : monitors check ms = some ms') : Id.run (monitors names ms') = ms := by
  simp only [monitors] at found ⊢
  refine (List.idRun_mapM ..).trans (mapM_undoes (fun ⟨r, p⟩ b found => ?_) found)
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
  obtain ⟨r', inner, p', inner', rfl⟩ := found
  simp [undoes.ref _ _ inner, undoes.pid _ _ inner']

theorem sender_undoes (undoes : Undoes check names) : ∀ (p p' : Sender), sender check p = some p' →
    Id.run (sender names p') = p
  | .timer, p', found | .untracked, p', found => by
    simp only [sender, pure, Option.some.injEq] at found; subst found; rfl
  | .process q, p', found => by
    simp only [sender, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
    obtain ⟨q', inner, rfl⟩ := found
    simp [sender, undoes.pid _ _ inner]

theorem mails_undoes (undoes : Undoes check names) (ms ms' : List Mail)
    (found : mails check ms = some ms') : Id.run (mails names ms') = ms := by
  simp only [mails] at found ⊢
  refine (List.idRun_mapM ..).trans (mapM_undoes (fun ⟨p, t⟩ b found => ?_) found)
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
  obtain ⟨p', inner, t', inner', rfl⟩ := found
  simp [sender_undoes undoes _ _ inner, term_undoes undoes _ _ inner']

theorem signal_undoes (undoes : Undoes check names) (s s' : Signal) (found : signal check s = some s') :
    Id.run (signal names s') = s := by
  cases s <;> simp only [signal, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found <;>
    first
    | (subst found; rfl)
    | (obtain ⟨a, inner, b, inner', rfl⟩ := found
       first
       | simp [signal, undoes.ref _ _ inner, term_undoes undoes _ _ inner']
       | simp [signal, term_undoes undoes _ _ inner'])
    | (obtain ⟨a, inner, rfl⟩ := found
       first
       | simp [signal, term_undoes undoes _ _ inner]
       | simp [signal, undoes.ref _ _ inner])

theorem entry_undoes (undoes : Undoes check names) (e e' : Entry) (found : entry check e = some e') :
    Id.run (entry names e') = e := by
  simp only [entry, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
  obtain ⟨source, inner, signal', inner', rfl⟩ := found
  simp [entry, undoes.pid _ _ inner, signal_undoes undoes _ _ inner']

theorem exiting_undoes (undoes : Undoes check names) (e e' : Exiting) (found : exiting check e = some e') :
    Id.run (exiting names e') = e := by
  simp only [exiting, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
  obtain ⟨reason, inner, links, inner', downs, inner'', rfl⟩ := found
  have links := mapM_undoes (g := names.pid) undoes.pid inner'
  simp [exiting, term_undoes undoes _ _ inner, links, monitors_undoes undoes _ _ inner'']

theorem children_undoes (undoes : Undoes check names) {owner owner' : PID} (counter counter' : Nat)
    (named : check.pid owner = some owner') (found : children check owner counter = some counter') :
    Id.run (children names owner' counter') = counter := by
  rw [children_run]
  unfold children at found
  split at found
  · simp_all
  · simp only [Functor.map, Option.map_eq_some_iff] at found
    obtain ⟨q, inner, rfl⟩ := found
    obtain ⟨atLeast, back⟩ := undoes.number _ _ _ _ named inner
    have nonzero : q - 1 ≠ 0 := by omega
    simp only [nonzero, ↓reduceIte, show q - 1 + 1 = q by omega, back]
    omega

theorem process_undoes (undoes : Undoes check names) {owner owner' : PID} (p p' : ProcessState)
    (named : check.pid owner = some owner') (found : process check owner p = some p') :
    Id.run (process names owner' p') = p := by
  simp only [process, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
  obtain ⟨queue, queueFound, mailbox, mailboxFound, pdict, pdictFound, recorded, recordedFound, refCounter,
    refFound, kids, kidsFound, links, linksFound, monitors', monitorsFound, monitoring, monitoringFound, aliases,
    aliasesFound, parked, parkedFound, eagerExits, eagerFound, exiting', exitingFound, dying, dyingFound, rfl⟩ := found
  have queue := mapM_undoes (entry_undoes undoes) queueFound
  have recorded := optionMapM_undoes (term_undoes undoes) recordedFound
  have links := mapM_undoes (g := fun x => ((names.pid x.1 : PID), x.2))
    (fun ⟨p, u⟩ b found => by
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at found
      obtain ⟨p', inner, rfl⟩ := found
      exact Prod.ext (undoes.pid _ _ inner) rfl) linksFound
  have aliases := mapM_undoes (g := names.ref) undoes.ref aliasesFound
  have parked := optionMapM_undoes (g := fun x => ((names.pid x.1 : PID), (names.ref x.2 : List Nat)))
    (fun ⟨p, r⟩ b found => by
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at found
      obtain ⟨p', inner, r', inner', rfl⟩ := found
      exact Prod.ext (undoes.pid _ _ inner) (undoes.ref _ _ inner')) parkedFound
  have eagerExits := mapM_undoes (g := names.pid) undoes.pid eagerFound
  have exiting' := optionMapM_undoes (exiting_undoes undoes) exitingFound
  have dying := optionMapM_undoes (term_undoes undoes) dyingFound
  have mailbox := mails_undoes undoes _ _ mailboxFound
  have pdict := pairs_undoes undoes _ _ pdictFound
  have refCounter := undoes.count _ _ _ _ named refFound
  have kids := children_undoes undoes _ _ named kidsFound
  have monitors' := monitors_undoes undoes _ _ monitorsFound
  have monitoring := monitors_undoes undoes _ _ monitoringFound
  simp only [process, Id.run_bind, Id.run_pure, List.idRun_mapM, option_idRun_mapM]
  simp only [Id.run] at *
  simp only [queue, mailbox, pdict, recorded, refCounter, kids, links, monitors', monitoring, aliases, parked,
    eagerExits, exiting', dying]

theorem timer_undoes (undoes : Undoes check names) (t t' : Timer) (found : timer check t = some t') :
    Id.run (timer names t') = t := by
  simp only [timer, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
  obtain ⟨reference, inner, destination, inner', message, inner'', rfl⟩ := found
  simp [timer, undoes.ref _ _ inner, undoes.pid _ _ inner', term_undoes undoes _ _ inner'']

theorem persistent_undoes (undoes : Undoes check names) (t t' : PersistentTerms)
    (found : persistent check t = some t') : Id.run (persistent names t') = t := by
  simp only [persistent, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
  obtain ⟨table, inner, staged, inner', rfl⟩ := found
  have staged := optionMapM_undoes
    (g := fun update => (⟨names.pid update.owner, term names update.key, update.value.map (term names ·)⟩ : Update))
    (fun update b found => by
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at found
      obtain ⟨owner, inner, key, inner', value, inner'', rfl⟩ := found
      have value := optionMapM_undoes (term_undoes undoes) inner''
      have owner := undoes.pid _ _ inner
      have key := term_undoes undoes _ _ inner'
      simp only [Id.run] at *
      simp [owner, key, value]) inner'
  have table := pairs_undoes undoes _ _ inner
  simp only [persistent, Id.run_bind, Id.run_pure, option_idRun_mapM]
  simp only [Id.run] at *
  simp [table, staged]

theorem atomics_undoes (undoes : Undoes check names) (a a' : Atomics) (found : atomics check a = some a') :
    Id.run (atomics names a') = a := by
  simp only [atomics, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
  obtain ⟨reference, inner, rfl⟩ := found
  simp [atomics, undoes.ref _ _ inner]

theorem table_undoes (undoes : Undoes check names) (t t' : Table) (found : table check t = some t') :
    Id.run (table names t') = t := by
  simp only [table, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
  obtain ⟨reference, inner, owner, inner', objects, inner'', heir, heirFound, rfl⟩ := found
  have heir := optionMapM_undoes
    (g := fun x => ((names.pid x.1 : PID), x.2.map (term names ·)))
    (fun ⟨p, d⟩ b found => by
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at found
      obtain ⟨p', inner, d', inner', rfl⟩ := found
      have data := optionMapM_undoes (term_undoes undoes) inner'
      simp only [Id.run] at *
      exact Prod.ext (undoes.pid _ _ inner) data) heirFound
  have reference := undoes.ref _ _ inner
  have owner := undoes.pid _ _ inner'
  have objects := terms_undoes undoes _ _ inner''
  simp only [table, Id.run_bind, Id.run_pure, option_idRun_mapM]
  simp only [Id.run] at *
  simp [reference, owner, objects, heir]

theorem state_undoes (undoes : Undoes check names) (s s' : StateKey) (found : state check s = some s') :
    Id.run (state names s') = s := by
  simp only [state, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
  obtain ⟨processes, processesFound, timers, timersFound, persistent', persistentFound, atomics', atomicsFound,
    tables', tablesFound, published, publishedFound, rfl⟩ := found
  have processes := mapM_undoes (g := fun x => ((names.pid x.1 : PID), (process names x.1 x.2 : ProcessState)))
    (fun ⟨p, record⟩ b found => by
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at found
      obtain ⟨p', inner, record', inner', rfl⟩ := found
      exact Prod.ext (undoes.pid _ _ inner) (process_undoes undoes _ _ inner inner')) processesFound
  have published := mapM_undoes (g := fun x => ((names.pid x.1 : PID), (term names x.2 : Term)))
    (fun ⟨p, t⟩ b found => by
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at found
      obtain ⟨p', inner, t', inner', rfl⟩ := found
      exact Prod.ext (undoes.pid _ _ inner) (term_undoes undoes _ _ inner')) publishedFound
  have timers := mapM_undoes (timer_undoes undoes) timersFound
  have persistent' := persistent_undoes undoes _ _ persistentFound
  have atomics' := mapM_undoes (atomics_undoes undoes) atomicsFound
  have tables' := mapM_undoes (table_undoes undoes) tablesFound
  simp only [state, Id.run_bind, Id.run_pure, List.idRun_mapM]
  simp only [Id.run] at *
  simp [processes, timers, persistent', atomics', tables', published]

theorem environment_undoes (undoes : Undoes check names) (env env' : Environment)
    (found : environment check env = some env') : Id.run (environment names env') = env := by
  simp only [environment, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
  obtain ⟨-, -, -, -, pid, pidFound, count, countFound, pdict, pdictFound, recorded, recordedFound, rfl⟩ := found
  have recorded := optionMapM_undoes (term_undoes undoes) recordedFound
  have pdict := pairs_undoes undoes _ _ pdictFound
  have count := undoes.count _ _ _ _ pidFound countFound
  have pid := undoes.pid _ _ pidFound
  simp only [environment, Id.run_bind, Id.run_pure, option_idRun_mapM]
  simp only [Id.run] at *
  simp [pid, count, pdict, recorded]

theorem wait_undoes (undoes : Undoes check names) (w w' : Wait) (found : wait check w = some w') :
    Id.run (wait names w') = w := by
  cases w <;> simp only [wait, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
  · obtain ⟨reply, inner, rfl⟩ := found
    simp [wait, term_undoes undoes _ _ inner]
  · obtain ⟨source, inner, rfl⟩ := found
    simp [wait, undoes.pid _ _ inner]
  · subst found; rfl
  · obtain ⟨domain, inner, rfl⟩ := found
    simp [wait, terms_undoes undoes _ _ inner]

theorem input_undoes (undoes : Undoes check names) (i i' : Input) (found : input check i = some i') :
    Id.run (input names i') = eraseInput i := by
  cases i <;> simp only [input, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
  case env => obtain ⟨view, inner, rfl⟩ := found; simp [input, eraseInput, environment_undoes undoes _ _ inner]
  case receive =>
    obtain ⟨view, inner, sender, inner', message, inner'', rfl⟩ := found
    simp [input, eraseInput, environment_undoes undoes _ _ inner, sender_undoes undoes _ _ inner',
      term_undoes undoes _ _ inner'']
  case reply | fused | start | turn | idle =>
    obtain ⟨value, inner, rfl⟩ := found; simp [input, eraseInput, term_undoes undoes _ _ inner]
  case wait => obtain ⟨w, inner, rfl⟩ := found; simp [input, eraseInput, wait_undoes undoes _ _ inner]
  case spawn | canceled => obtain ⟨pid, inner, rfl⟩ := found; simp [input, eraseInput, undoes.pid _ _ inner]
  all_goals subst found; rfl

theorem exception_undoes (undoes : Undoes check names) (e e' : Exception) (found : exception check e = some e') :
    Id.run (exception names e') = e := by
  cases e <;> simp only [exception, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
  all_goals first
    | (obtain ⟨reason, inner, rfl⟩ := found; simp [exception, term_undoes undoes _ _ inner])
    | (subst found; rfl)

theorem mapM_forall {α β : Type} {f : α → Option β} {P : α → Prop} {Q : β → Prop}
    (each : ∀ a b, P a → f a = some b → Q b) : ∀ {xs : List α} {ys : List β}, (∀ x ∈ xs, P x) →
      xs.mapM f = some ys → ∀ y ∈ ys, Q y
  | [], ys, _, found => by simp only [List.mapM_nil, pure, Option.some.injEq] at found; subst found; simp
  | x :: xs, ys, all, found => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
    obtain ⟨y, hy, ys', hys, rfl⟩ := found
    intro z mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact each _ _ (all x (by simp)) hy
    · exact mapM_forall each (fun x' mem' => all x' (by simp [mem'])) hys z mem

/-- A checked input waits for a choice from no values only if it did. -/
theorem input_choose_nil_checked {i : Input} (found : input check i = some (.wait (.choose []))) :
    i = .wait (.choose []) := by
  cases i <;> simp only [input, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, reduceCtorEq,
    and_false, exists_false] at found
  rename_i w
  obtain ⟨w', inner, same⟩ := found
  cases same
  cases w <;> simp only [wait, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, reduceCtorEq,
    and_false, exists_false] at inner
  rename_i domain
  obtain ⟨domain', inner, same⟩ := inner
  cases same
  cases domain with
  | nil => rfl
  | cons t rest =>
    simp only [terms, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, reduceCtorEq, and_false,
      exists_false] at inner

theorem key_undoes (undoes : Undoes check names) (k k' : Key) (found : key check k = some k') :
    Id.run (key names k') = erase k := by
  rw [erase_eq_eraseHistories]
  simp only [key, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
  obtain ⟨s, stateFound, tasks, tasksFound, finished, finishedFound, rfl⟩ := found
  have inputs {inputs : List Input} {inputs' : List Input}
      (found : (inputs.filter (· != .wait (.choose []))).mapM (input check) = some inputs') :
      (inputs'.filter (· != .wait (.choose []))).map (fun i => Id.run (input names i)) =
        (inputs.filter (· != .wait (.choose []))).map eraseInput := by
    rw [List.filter_eq_self.mpr fun i' mem => ?_]
    · exact mapM_map_of (input_undoes undoes) found
    · refine mapM_forall (P := fun i : Input => (i != .wait (.choose [])) = true)
        (Q := fun i' : Input => (i' != .wait (.choose [])) = true)
        (fun i i' kept inner => ?_) (fun i mem => (List.mem_filter.mp mem).2) found i' mem
      simp only [bne_iff_ne, ne_eq] at kept ⊢
      exact fun same => kept (input_choose_nil_checked (same ▸ inner))
  have tasks := mapM_map_of
    (g := fun x => ((Id.run (names.pid x.1) : PID), x.2.map fun x => ((Id.run (names.pid x.1) : PID),
      (x.2.filter (· != .wait (.choose []))).map fun i => Id.run (input names i))))
    (h := fun x => (x.1, x.2.map fun x => (x.1, (x.2.filter (· != .wait (.choose []))).map eraseInput)))
    (fun ⟨p, history⟩ b found => by
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at found
      obtain ⟨p', inner, history', inner', rfl⟩ := found
      refine Prod.ext (undoes.pid _ _ inner) ?_
      exact optionMapM_map_of (fun ⟨origin, inputs'⟩ b found => by
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at found
        obtain ⟨origin', inner, inputs'', inner', rfl⟩ := found
        exact Prod.ext (undoes.pid _ _ inner) (inputs inner')) inner') tasksFound
  have outcome := optionMapM_map_of (h := id)
    (g := fun x => match x with
      | .ok value => (.ok (Id.run (term names value)) : Except Exception Term)
      | .error raised => .error (Id.run (exception names raised)))
    (fun r b found => by
      cases r <;> simp only [Option.bind_eq_some_iff, Option.some.injEq] at found <;>
        obtain ⟨v, inner, rfl⟩ := found
      · simp [exception_undoes undoes _ _ inner]
      · simp [term_undoes undoes _ _ inner]) finishedFound
  have state' := state_undoes undoes _ _ stateFound
  simp only [key, Id.run_bind, Id.run_pure, List.idRun_mapM, option_idRun_mapM, eraseHistories]
  simp only [Id.run] at *
  simp only [state', tasks, Option.map_id] at *
  rw [show k.finished = id k.finished from rfl, ← outcome]
  congr 1


theorem rankOf?_expands {points : Array Nat} {number rank : Nat} (found : rankOf? points number = some rank) :
    expandAt points rank = number := by
  unfold rankOf? at found
  dsimp only at found
  split at found
  · rename_i same; cases found; exact beq_iff_eq.mp same
  · cases found

theorem checkFrom_expands (counts numbers : Points) :
    ∀ (parent : PID) (p q : List Nat), checkFrom numbers parent p = some q →
      (expansion counts numbers).namesFrom parent q = p
  | _, [], q, found => by simp only [checkFrom, Option.some.injEq] at found; subst found; rfl
  | parent, n :: rest, q, found => by
    simp only [checkFrom, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
    obtain ⟨rank, ranked, rest', inner, rfl⟩ := found
    simp only [Renaming.namesFrom_cons, checkFrom_expands counts numbers _ rest rest' inner]
    exact congrArg (· :: rest) (rankOf?_expands ranked)

/-- The expansion undoes the checked ranking. -/
theorem checked_undoes (counts numbers : Points) :
    Undoes (checked counts numbers) (ofRenaming (expansion counts numbers)) := by
  refine ⟨fun p q found => checkFrom_expands counts numbers [] p q found, fun r q found => ?_,
    fun o o' n q named found => ?_, fun o o' n q named found => ?_⟩
  · simp only [checked] at found
    split at found
    · rename_i count last
      simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
      obtain ⟨owner, owned, rank, ranked, rfl⟩ := found
      show Renaming.ref _ _ = r
      simp only [Renaming.ref, List.getLast?_append, List.getLast?_singleton, Option.some_or,
        List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton, List.append_nil]
      rw [show (expansion counts numbers).name owner = r.dropLast from
        checkFrom_expands counts numbers [] _ _ owned]
      show r.dropLast ++ [expandAt (counts.getD owner #[]) rank] = r
      rw [rankOf?_expands ranked]
      obtain ⟨front, rfl⟩ := List.getLast?_eq_some_iff.mp last
      simp
    · rename_i none
      simp only [Option.some.injEq] at found
      subst found
      exact (List.getLast?_eq_none_iff.mp none).symm
  · simp only [checked, bind, Option.bind_eq_some_iff] at found
    obtain ⟨owner, owned, ranked⟩ := found
    rw [show (checked counts numbers).pid o = checkFrom numbers [] o from rfl, owned, Option.some.injEq] at named
    subst named
    exact rankOf?_expands ranked
  · simp only [checked, bind, Option.bind_eq_some_iff] at found
    obtain ⟨owner, owned, rank, ranked, kept⟩ := found
    rw [show (checked counts numbers).pid o = checkFrom numbers [] o from rfl, owned, Option.some.injEq] at named
    subst named
    split at kept
    · cases kept
      exact ⟨by assumption, rankOf?_expands ranked⟩
    · cases kept

section Sorted

variable {α : Type} {K : Type} {key : α → K} {before : K → K → Bool}

private theorem insert_last (x : α) :
    ∀ l : List α, (∀ y ∈ l, before (key x) (key y) = false) → SortBy.insert key before x l = l ++ [x]
  | [], _ => rfl
  | y :: rest, after => by
    simp only [SortBy.insert_cons, after y (by simp), Bool.false_eq_true, ↓reduceIte,
      insert_last x rest fun z mem => after z (by simp [mem]), List.cons_append]

private theorem foldl_sorted : ∀ (l acc : List α), SortBy.Sorted key before (acc ++ l) →
    l.foldl (fun sorted x => SortBy.insert key before x sorted) acc = acc ++ l
  | [], acc, _ => by simp
  | x :: rest, acc, sorted => by
    have after : ∀ y ∈ acc, before (key x) (key y) = false := fun y mem =>
      List.pairwise_append.mp sorted |>.2.2 y mem x (by simp)
    rw [List.foldl_cons, insert_last x acc after, foldl_sorted rest (acc ++ [x]) (by simpa using sorted)]
    simp

/-- Sorting a sorted list leaves it as it is. -/
private theorem sort_sorted {l : List α} (sorted : SortBy.Sorted key before l) : SortBy.sort key before l = l := by
  unfold SortBy.sort
  simpa using foldl_sorted l [] (by simpa using sorted)

end Sorted

theorem sortStateKey_sorted {s : StateKey} (sorted : stateSorted s = true) : sortStateKey s = s := by
  simp only [stateSorted, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at sorted
  obtain ⟨⟨⟨⟨⟨processes, each⟩, timers⟩, arrays⟩, tables⟩, published⟩ := sorted
  have kept : s.processes.map (fun entry => (entry.1, sortProcess entry.2)) = s.processes := by
    refine (List.map_congr_left fun entry mem => ?_).trans (List.map_id _)
    obtain ⟨eager, exiting⟩ := each entry mem
    obtain ⟨owner, p⟩ := entry
    simp only [sortProcess, sortPids, sort_sorted eager, id]
    congr
    cases left : p.exiting with
    | none => rfl
    | some e =>
      rw [left] at exiting
      simp only [Option.all_some, decide_eq_true_eq] at exiting
      simp [sort_sorted exiting]
  simp only [sortStateKey, kept, sortRecords, sort_sorted processes, sort_sorted timers,
    sort_sorted arrays, sort_sorted tables, sort_sorted published]

/-- The expansion of a canonical key's points renames it into the key it came
from, with the turns its loops have left erased. -/
theorem rename_checked {k k' : Key} {fixed : List (PID × Nat)} {counts numbers : Points}
    (found : canonicalPoints k fixed = some (k', counts, numbers)) :
    rename (expansion counts numbers) k' = erase k := by
  unfold canonicalPoints at found
  dsimp only at found
  split at found
  · rename_i sorted
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨_, checkedFound, rfl, rfl, rfl⟩ := found
    have undone := key_undoes (checked_undoes _ _) _ _ checkedFound
    simp only [rename, undone]
    rw [erase_eq_eraseHistories]
    show { eraseHistories k with state := sortStateKey k.state } = _
    rw [sortStateKey_sorted sorted]
    rfl
  · cases found

end Undo
end Lynx.Concurrent.Kernel.Canonical
