module

public import Lynx.Concurrent.Rename
public import Std.Data.HashMap
import all Lynx.Concurrent.Memo

/-! Canonical keys of configurations, for laws over any number of turns: two
configurations get the same key when they differ only by a renaming of the
pids and references processes allocate (`Lynx.Concurrent.Renaming`), and by how
many turns their loops have left.

Each process's numbers are ranked: the counts of the references it allocated,
and the numbers of the processes it spawned, together with its counters. A key replaces every number by its rank, so
renamings, which keep the order of each process's numbers, give the same key.
The ranks also give back the configuration: `expansion` is a renaming of the
key into the configuration it came from (`expand`), which shifts each number
above a counter by one, as allocation does. -/

namespace Lynx.Concurrent.Canonical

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
next, once it spawned any (`Lynx.Concurrent.Renaming.renameChildren`). -/
def children (owner : PID) (counter : Nat) : m Nat :=
  if counter = 0 then pure 0 else (· - 1) <$> names.number owner (counter + 1)

/-- The record of a process, renamed, its counters by its own maps. -/
def process (owner : PID) (process : ProcessState) : m ProcessState :=
  return { process with
    queue := ← process.queue.mapM (entry names)
    mailbox := ← terms names process.mailbox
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
    exiting := ← process.exiting.mapM (exiting names) }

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

/-- A state, renamed. -/
def state (state : StateKey) : m StateKey :=
  return { state with
    processes := ← state.processes.mapM fun (pid, record) => return (← names.pid pid, ← process names pid record)
    timers := ← state.timers.mapM (timer names)
    persistent := ← persistent names state.persistent
    published := ← state.published.mapM fun (pid, published) => return (← names.pid pid, ← term names published) }

/-- An environment, renamed, its counter by its process's map. The two
numbers after its counter are the references a process allocates next from it
(`make_ref/0`, and `GenServer.start`'s tag and monitor), which it may hold
without anything else showing them, so they are visited too: a renaming of the
key then fits the environment (`Lynx.Concurrent.Renaming.EnvFits`). -/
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
that works (`Lynx.Concurrent.Closure.rebuiltSlack`). Loops of processes
spawned inside a turn (`Lynx.Concurrent.Loop.within`) keep their counts, which
their request's fuel bounds, so programs whose turns keep spawning looping
processes do not close. -/
@[expose] public def turnsLeft : Nat := 2 ^ 30

/-- An input of a history, renamed, with the turns a loop has left erased to
`turnsLeft`: a turn with none left (`Lynx.Concurrent.Input.idle`) is a turn,
as it is one with turns left. -/
def input : Input → m Input
  | .env env => return .env (← environment names env)
  | .receive env message => return .receive (← environment names env) (← term names message)
  | .reply value => return .reply (← term names value)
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
waiting (`Lynx.Concurrent.TaskBelow`). -/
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

def signal (points : Collected) : Signal → Collected
  | .message message | .exit message _ _ | .reply message => points.term message
  | .aliasMessage alias message | .down alias message => (points.ref alias).term message
  | .monitor reference => points.ref reference
  | _ => points

def process (points : Collected) (owner : PID) (process : ProcessState) : Collected :=
  let points := process.queue.foldl (init := points) fun points entry =>
    (points.pid entry.source).signal entry.signal
  let points := (points.terms process.mailbox).pairs process.pdict
  let points := process.recorded.elim points points.term
  let points := points.addCount owner process.refCounter
  let points := if process.children = 0 then points else points.addNumber owner (process.children + 1)
  let points := process.links.foldl (init := points) fun points (pid, _) => points.pid pid
  let points := (points.monitors process.monitors).monitors process.monitoring
  let points := process.aliases.foldl (init := points) ref
  let points := process.parked.elim points fun (pid, reference) => (points.pid pid).ref reference
  let points := process.eagerExits.foldl (init := points) pid
  process.exiting.elim points fun exiting =>
    ((exiting.links.foldl (init := points.term exiting.reason) pid).monitors exiting.downs)

def environment (points : Collected) (env : Environment) : Collected :=
  let points := (points.addCount env.currentPid (env.refCounter + 1)).addCount env.currentPid (env.refCounter + 2)
  let points := (points.pid env.currentPid).addCount env.currentPid env.refCounter
  let points := points.pairs env.pdict
  env.recorded.elim points points.term

def input (points : Collected) : Input → Collected
  | .env env => points.environment env
  | .receive env message => (points.environment env).term message
  | .reply value | .start _ value | .turn _ value | .idle value => points.term value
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

/-- Replaces every number by its rank. -/
def ranking (counts numbers : Std.HashMap PID (Array Nat)) : Names Id where
  pid := rankPid numbers
  ref reference := match reference.getLast? with
    | some count => rankPid numbers reference.dropLast ++ [rankIn (counts.getD reference.dropLast #[]) count]
    | none => []
  count owner counter := rankIn (counts.getD owner #[]) counter
  number parent counter := rankIn (numbers.getD parent #[]) counter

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

/-- What a renaming does to a key. -/
def ofRenaming (ρ : Renaming) : Names Id where
  pid := ρ.name
  ref := ρ.ref
  count := ρ.count
  number := ρ.number

/-- A process record with the lists the model keeps sorted sorted again, as a
renamed record has them (`Lynx.Concurrent.Renaming.process`). -/
def sortProcess (process : ProcessState) : ProcessState :=
  { process with eagerExits := sortPids process.eagerExits
                 exiting := process.exiting.map fun exiting => { exiting with links := sortPids exiting.links } }

/-- A state key with the lists the model keeps sorted sorted again, as a renamed
state has them (`Lynx.Concurrent.Renaming.state`). -/
def sortStateKey (state : StateKey) : StateKey :=
  { state with processes := sortRecords (state.processes.map fun entry => (entry.1, sortProcess entry.2))
               timers := sortTimers state.timers
               published := sortRecords state.published }

/-- A key renamed, its state's lists sorted again. -/
def rename (ρ : Renaming) (k : Key) : Key :=
  let renamed := Id.run (key (ofRenaming ρ) k)
  { renamed with state := sortStateKey renamed.state }

/-- The canonical key of a key, and the points the renaming that gives it back
(`rename`) expands each process's counts and child numbers to, with the turns
its loops have left erased (`erase`). The renaming
leaves each process's counts up to the one `fixed` gives as they are: those a
process allocated before the run started, which its first task may hold
without any key showing them. Only roots have such counts, as the run starts
with one process. It also leaves the root's children as they are, which laws
name by their numbers. -/
def canonicalPoints (k : Key) (fixed : List (PID × Nat) := []) : Key × Points × Points :=
  let collected := Collected.key {} k
  -- Counts a process may hold without any key showing them stay as they are.
  let collected := fixed.foldl (init := collected) fun collected (owner, upTo) =>
    (List.range (upTo + 1)).foldl (init := collected) (·.addCount owner ·)
  -- The root's children stay as they are, so that laws can name them.
  let rootChildren := ((k.state.processes.lookup []).map (·.children)).getD 0
  let collected := (List.range (rootChildren + 1)).foldl (init := collected) (·.addNumber [] ·)
  let counts := sorted collected.counts
  let numbers := sorted collected.numbers
  let ranked := Id.run (key (ranking counts numbers) k)
  -- The expansion is keyed by ranked PIDs, which it renames from.
  let byRanked := fun (points : Std.HashMap PID (Array Nat)) => points.fold (init := {})
    fun (acc : Std.HashMap PID (Array Nat)) owner sortedPoints => acc.insert (rankPid numbers owner) sortedPoints
  (ranked, byRanked counts, byRanked numbers)

/-- The canonical key of a key, and the renaming that gives it back
(`canonicalPoints`). -/
def canonical (k : Key) (fixed : List (PID × Nat) := []) : Key × Renaming :=
  let (ranked, counts, numbers) := canonicalPoints k fixed
  (ranked, expansion counts numbers)

/-! ### Renaming as the model does

A key renamed by a renaming (`rename`) is the key of the configuration the
model's renaming gives (`Lynx.Concurrent.Renaming`). -/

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
    exiting, sortProcess, Option.map_map, Function.comp_def]
  rfl

theorem state_ofRenaming (ρ : Renaming) (s : State) :
    sortStateKey (Id.run (state (ofRenaming ρ) s.key)) = (ρ.state s).key := by
  simp [state, State.key, Renaming.state, timer, persistent, Renaming.persistent, sortStateKey,
    List.map_map, Function.comp_def, process_ofRenaming]
  exact ⟨rfl, rfl⟩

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
the search relates do (`Lynx.Concurrent.Renaming.renameChildren`). -/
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

theorem process_comp (first second : Names Id) (owner : PID) (p : ProcessState)
    (kept : p.children = 0 ∨ 2 ≤ Id.run (first.number owner (p.children + 1))) :
    Id.run (process second (first.pid owner) (Id.run (process first owner p))) =
      Id.run (process (first.comp second) owner p) := by
  have counters := children_comp first second owner p.children kept
  simp [process, entry, signal_comp, monitors, exiting] <;> simp [Id.run] at counters ⊢ <;> exact counters

theorem state_comp (first second : Names Id) (s : StateKey) (kept : CountersKept first s) :
    Id.run (state second (Id.run (state first s))) = Id.run (state (first.comp second) s) := by
  simp [state, timer, persistent] <;> simp [Id.run] <;> intro a b inside <;>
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
def _root_.Lynx.Concurrent.Renaming.comp (first second : Renaming) : Renaming where
  number parent n := second.number (first.name parent) (first.number parent n)
  injective _ _ _ same := first.injective _ _ _ (second.injective _ _ _ same)
  zero parent := by simp only [first.zero, second.zero]
  count owner n := second.count (first.name owner) (first.count owner n)
  countIncreasing _ _ _ lt := second.countIncreasing _ _ _ (first.countIncreasing _ _ _ lt)
  countZero owner := by simp only [first.countZero, second.countZero]

theorem _root_.Lynx.Concurrent.Renaming.comp_namesFrom (first second : Renaming) :
    ∀ (parent : PID) (names : List Nat),
      (first.comp second).namesFrom parent names = second.namesFrom (first.name parent) (first.namesFrom parent names)
  | _, [] => rfl
  | parent, n :: rest => by
    simp only [Renaming.namesFrom_cons]
    rw [Renaming.comp_namesFrom first second (parent ++ [n]) rest, Renaming.name_append]
    rfl

theorem _root_.Lynx.Concurrent.Renaming.comp_name (first second : Renaming) (names : List Nat) :
    (first.comp second).name names = second.name (first.name names) :=
  Renaming.comp_namesFrom first second [] names

theorem _root_.Lynx.Concurrent.Renaming.comp_ref (first second : Renaming) (reference : List Nat) :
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
  · simp only [sortTimers]
    exact SortBy.sort_map_sort refBefore_order _ (fun _ _ same => ρ.ref_injective (by simpa [timer] using same)) _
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

theorem state_pure (s : StateKey) : Id.run (state Names.unchanged s) = s := by
  simp [state, process, children_pure, entry, signal_pure, monitors, exiting, timer, persistent] <;> simp [Id.run]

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
  cases i <;> simp [input, eraseInput, environment_pure, wait_pure] <;> rfl

/-- A key with only its histories erased, which is all `erase` changes
(`erase_eq_eraseHistories`), without traversing the rest of it. -/
def eraseHistories (k : Key) : Key :=
  ⟨k.state, k.tasks.map fun (processId, history?) =>
    (processId, history?.map fun (origin, inputs) => (origin, (inputs.filter (· != .wait (.choose []))).map eraseInput)),
    k.finished, k.exhausted⟩

theorem erase_eq_eraseHistories (k : Key) : erase k = eraseHistories k := by
  rw [erase_eq, eraseHistories]
  simp only [input_pure]

end Lynx.Concurrent.Canonical
