module

public import Lynx.Term.DataTypes
public import Lynx.Term.Compare
public import Lynx.Concurrent.Kernel
public import Lynx.Concurrent.SortBy

/-! Interleaving semantics of local processes, as a labelled transition system.

`Lynx.Result.run` executes one interleaving chosen by its scheduler choices.
This module describes every interleaving instead: `Config.successors` lists the
steps of a configuration, a `Step` is one of them, and a `Run` collects the
`Event`s of consecutive steps as a trace. Concurrent laws are stated over the
outcomes and traces of these runs (`Lynx.Concurrent.Ends`, `Lynx.Concurrent.Trace`).

Parity with OTP's behaviour is fundamental: every run OTP can take must be a
run here, and every reply must be one OTP can give, as modeled from OTP's
source rather than its documentation. A law proven here only says something
about a program on OTP as far as this holds, so precision may be traded for
proof performance, but never parity.

Processes affect each other only through signals, modeled after OTP's (`erts`
in OTP 30): messages, exit signals, links, monitors, `DOWN` messages, and
`is_process_alive` requests and replies. A sender puts a signal in its
receiver's queue at once, so a process's queue holds the signals of all senders
in the order they were sent, its own included. The receiver handles them one at
a time, in that order, against its state at that time, at any point of its own
computation. A `receive` only sees messages already handled; it times out at
once only after handling everything queued. Queues are causal as OTP's are with
on-heap message queues: with `message_queue_data` `off_heap`, OTP may buffer
signals per sender and reorder signals from different senders, which is not
modeled.

A process ends in phases: it stops being alive, then sends exit signals to its
links in any order and `DOWN` messages to its watchers in order, one at a time,
then answers the requests still queued, one at a time. A process that owns ETS
tables first stops running, while signals still join its queue, deletes its
tables one at a time, and only then stops being alive
(`ProcessState.dying`). Monitor signals wait, as OTP's scheduler parks them,
until their sender is scheduled out or signals the same process again, except
by `is_process_alive/1` and `process_info/2`, which OTP may answer without a
signal. OTP schedules a process out after any reduction, as preemption may, and
sends the parked signal then (`schedule` in `erl_process.c`), so a parked
signal may be sent before any step of its sender (`Event.unpark`). Staging a
persistent term update schedules it out, sending the signal then
(`State.stage`), as does waiting for a positive receive timeout to expire
(`Task.own`). A parked monitor signal of a process that ends, or of a
monitor it removes, is dropped: its target would only remove the monitor
again, and a `DOWN` it answers with only reaches a process that drops it. A
monitor of another process
followed at once by a message to it is one step, sending both, as OTP sends a
parked monitor signal ahead of the next signal to the same process
(`State.fusedSend`).

Persistent terms are shared by every process (`State.persistent`). Lookups
read them at once. Updates take turns, as OTP's update permission does: a
process whose update changes the table stages it (`PersistentTerms.persistent.staged`) and is suspended
until a step of its own makes it visible (`State.commit`), even if the process
exits first, as OTP still makes it visible after thread progress.

Arrays of atomics are shared by every process holding their reference
(`State.atomics`), in the order of their references, and outlive the process that
created them. Each operation on one is a single step, which reads and writes the
array at once, as OTP's sequentially consistent atomics do. Each array is a
frame of its reference (`Field.referenced`), so steps on different arrays, and
reads of the same one, commute without being evaluated.

ETS tables are shared the same way (`State.tables`), in the order of their
references. Only `set`, `bag` and `duplicate_bag` tables keyed by their first
element, which `ets:new/2` creates with options that only tune their
performance or choose their access, are modeled: its owner reads and writes a
table, and other processes read and write a public one, read a protected one,
and neither read nor write a private one. Only its owner changes its access,
or gives it to another live process, which becomes its owner and is sent an
`ETS-TRANSFER` message in the same step, as `ets_give_away_3` does holding the
lock of the new owner. As OTP's `erts_continue_exit_process` does, a process
that owns tables marks itself exiting and cancels its timers, then gives each
of its tables to its heir or deletes it in the `USING_DB` phase, one at a time
and other processes running in between, and only then leaves the process table and signals its links and
monitors (`State.stop`, `State.releasePhase`). Meanwhile other processes find
it exiting (`State.running`), while their signals to it still wait in its queue
and `is_process_alive/1` waits for it to end. Each table is a frame of its
reference, as an array is, and the steps of a process that owns tables ending
are compared by evaluating them, as is giving a table away.

The scheduler owns the `State` of every process. A running process only
observes and replaces its own `Environment`: its identity, its process
dictionary, and the reference allocator. A process that does not return ends,
and the run's outcome is then `Exception.exhausted`. -/

public section

namespace Lynx.Concurrent.Kernel

open Lynx

attribute [local instance high] Kernel.pidBEq

/-- The sender of timer messages. Children are numbered from one, so no
process has this PID. -/
@[expose] def clock : PID := [0]

/-- Who sent a message from `source`, as its receiver sees it: `untracked`
unless the receiver keeps senders (`keeps`), and otherwise the process that
sent it, or a timer for a message from the clock. -/
@[expose] def _root_.Lynx.Sender.of (keeps : Bool) (source : PID) : Sender :=
  if keeps then (if Kernel.pidEq source clock then .timer else .process source) else .untracked

/-- A signal from one process to another. -/
inductive _root_.Lynx.Concurrent.Signal where
  | message (message : Term)
  /-- A message to an alias, dropped unless the alias is active when it is handled. -/
  | aliasMessage (alias : List Nat) (message : Term)
  /-- An exit signal, from a link or from `exit/2`. `normalKills`: the signal of
  an `exit/2` to the sender itself, which `normal` does not spare. -/
  | exit (reason : Term) (linked : Bool) (normalKills : Bool)
  | link
  /-- Remove a link; the receiver acknowledges with the same id. -/
  | unlink (id : Nat)
  | unlinkAck (id : Nat)
  /-- Start monitoring the receiver. -/
  | monitor (reference : List Nat)
  /-- The monitored process ended, so the monitor ends with a `DOWN` message. -/
  | down (reference : List Nat) (reason : Term)
  /-- An `is_process_alive` request, answered with a `reply`. -/
  | isAlive
  | reply (value : Term)
  /-- A marker a process sends itself to handle everything queued before it. -/
  | flush
deriving Repr

/-- A signal in a process's queue, with its sender. -/
structure _root_.Lynx.Concurrent.Entry where
  source : PID
  signal : Signal
deriving Repr

/-- What a process that ended has left to send: exit signals to its links,
then `DOWN` messages to its watchers, then answers to its queued requests. -/
structure Exiting where
  reason : Term
  links : List PID
  downs : List (List Nat × PID)
deriving Repr

/-- A handled message, with who sent it as its receiver sees it
(`Sender.of`). -/
abbrev Mail : Type := Sender × Term

/-- The scheduler's record of a process. Each process allocates its own
references and child PIDs, so allocation does not depend on how processes
interleave. -/
structure ProcessState where
  /-- Signals not handled yet, oldest first. -/
  queue : List Entry := []
  /-- Messages handled, which `receive` scans, each with who sent it, as the
  process sees it (`Sender.of`). -/
  mailbox : List Mail := []
  pdict : List (Term × Term) := []
  /-- The state a process of a law keeps for the law's checks, as its
  environment (`Environment.recorded`), published as it returns or raises
  (`Task.returned`). -/
  recorded : Option Term := none
  /-- Number of references the process allocated, forgotten once it ends. -/
  refCounter : Nat := 0
  /-- Number of processes the process spawned. -/
  children : Nat := 0
  /-- Linked processes; `some id` while this process unlinks with that id. -/
  links : List (PID × Option Nat) := []
  /-- Monitors on this process: each reference and the process that watches. -/
  monitors : List (List Nat × PID) := []
  /-- Monitors this process holds: each reference and the process it watches. -/
  monitoring : List (List Nat × PID) := []
  /-- Monitor references that are also destinations for this process. -/
  aliases : List (List Nat) := []
  /-- Whether exit signals arrive as messages. -/
  trapExit : Bool := false
  /-- Number of timers the process canceled before they fired. -/
  cancels : Nat := 0
  /-- Number of unlinks the process started. -/
  unlinks : Nat := 0
  /-- A monitor signal waiting for the process to be scheduled out: its target and reference. -/
  parked : Option (PID × List Nat) := none
  /-- The processes whose `normal` link exit removed a link when it was sent
  rather than handled, in PID order. This is only exact while the process does
  not start trapping exits, or link to the process again, before it would
  have handled the exit: before it handles the `normal` `DOWN` the same
  process sends after its link exits. A process that ended is gone before it
  sends its link exits (`ERTS_CONTINUE_EXIT_FREE` in OTP), so nothing else
  shows the exit was handled: a peer may see the process gone and time out a
  receive with the exit still on its way. -/
  eagerExits : List PID := []
  /-- Set once the process ended. -/
  exiting : Option Exiting := none
  /-- The reason of a process that ended owning ETS tables, until it has
  given them to their heirs or deleted them (`State.releasePhase`): it no longer runs (`State.running`), but
  signals still join its queue, which it answers once it ends
  (`State.terminate`), as OTP's process table still finds a process that is
  exiting until `ERTS_CONTINUE_EXIT_FREE`. -/
  dying : Option Term := none
  /-- Whether the process keeps the sender of each message it handles, set as
  it is spawned (`SpawnOptions.senders`): a server keeping its history does,
  and other processes see every sender as `untracked`, so that runs whose
  messages differ only by their senders are explored once. -/
  senders : Bool := false
deriving Repr, Inhabited

/-- A timer that sends a message to a process. It fires at any point, so its
duration is only what canceling it reports. -/
structure Timer where
  /-- The reference `send_after` replies, allocated by the process starting it. -/
  reference : List Nat
  destination : PID
  message : Term
  duration : Nat
deriving Repr

/-- An array of atomics, which every process holding its reference reaches
(`erl_bif_atomics.c`): whether its atomics read as signed, how many it has,
and those that are not `0`, by increasing index, as their 64-bit patterns, so
that arrays holding the same atomics are equal. -/
structure Atomics where
  /-- The reference `atomics:new/2` replies, allocated by the process creating it. -/
  reference : List Nat
  signed : Bool
  size : Nat
  cells : List (Nat × Nat) := []
deriving Repr

/-- An ETS table, keyed by its first element: the process that owns it, the
name it was given, its type, its access, its objects, each a tuple keyed by
its first element, and its heir. Objects with a key are kept in the order they
were first inserted, and the order of objects with different keys is not
observed. -/
structure Table where
  /-- The reference `ets:new/2` replies, allocated by the process creating it. -/
  reference : List Nat
  owner : PID
  name : String
  type : TableType
  access : TableAccess
  objects : List Term := []
  /-- The process the table goes to when its owner exits, with the data sent
  along, if any (`set_heir`). OTP keeps no heir that is not alive as it is
  set, which nothing tells apart from keeping it, as no process comes back to
  life: the heir is alive as its owner exits only if it was as it was set. -/
  heir : Option (PID × Option Term) := none
deriving Repr

/-- A table a process owns, given to its heir, another process. -/
@[expose] def Table.inherit (table : Table) (processId : PID) : Table :=
  match table.heir with
  | some (heir, _) => if table.owner == processId && heir != processId then { table with owner := heir } else table
  | none => table

/-- A table given to its heir keeps everything but its owner. -/
theorem Table.inherit_eq (table : Table) (processId : PID) :
    table.inherit processId = { table with owner := (table.inherit processId).owner } := by
  unfold Table.inherit
  split
  · split <;> rfl
  · rfl

/-- The message giving a table away, or leaving it to an heir, sends its new
owner, `{'ETS-TRANSFER', Tab, FromPid, GiftData}` (`send_ets_transfer_message`). -/
@[expose] def _root_.Lynx.Concurrent.Table.transfer (reference : List Nat) (giver : PID) (gift : Term) : Term :=
  .tuple #[.atom "ETS-TRANSFER", .reference reference, .pid giver, gift]

/-- A persistent term update waiting to become visible: the key, and the value
stored or `none` when erased. OTP makes it visible after thread progress,
while the process that started it is suspended. -/
structure Update where
  owner : PID
  key : Term
  value : Option Term
deriving Repr

/-- The persistent terms every process shares: those visible, each key once,
and the update in progress, which holds OTP's update permission. -/
@[ext] structure PersistentTerms where
  table : List (Term × Term) := []
  staged : Option Update := none
deriving Repr

/-- The runtime shared by all processes of a run. -/
@[ext] structure State where
  /-- The records of processes that are alive or still ending, in the order of their PIDs. -/
  processes : List (PID × ProcessState) := []
  /-- Timers yet to fire, in the order of their references. -/
  timers : List Timer := []
  persistent : PersistentTerms := {}
  /-- Arrays of atomics, in the order of their references. -/
  atomics : List Atomics := []
  /-- ETS tables, in the order of their references. -/
  tables : List Table := []
  /-- The milliseconds elapsed when a process cancels a timer, by how many
  timers it canceled before. A run starts with any of these, and nothing
  changes them. -/
  elapsed : PID → Nat → Nat := fun _ _ => 0
  /-- Whether a process canceled a timer yet to fire, whose reply depends on the
  time elapsed. -/
  timerCanceled : Bool := false
  /-- The states processes published for a law's properties, in the order of
  their PIDs, kept once the processes end. -/
  published : List (PID × Term) := []

/-- Whether one PID comes before another, comparing their paths. -/
@[expose] def pidBefore : PID → PID → Bool
  | [], _ :: _ => true
  | _, [] => false
  | first :: rest, first' :: rest' => first < first' || (first == first' && pidBefore rest rest')

/-- Insert an entry in PID order. -/
@[expose] def insertSorted {β : Type} (processId : PID) (process : β) :
    List (PID × β) → List (PID × β)
  | [] => [(processId, process)]
  | (other, record) :: rest =>
      if pidBefore processId other then (processId, process) :: (other, record) :: rest
      else (other, record) :: insertSorted processId process rest

/-- `pidBefore`, by `List.rec` for the kernel. -/
@[expose] noncomputable def kernelPidBefore (first : PID) : PID → Bool :=
  @List.rec Nat (fun _ => PID → Bool)
    (fun second => @List.casesOn Nat (fun _ => Bool) second false fun _ _ => true)
    (fun head _ rest second => @List.casesOn Nat (fun _ => Bool) second false
      fun head' rest' => decide (head < head') || (head == head' && rest rest')) first

@[csimp] theorem kernelPidBefore_eq : @Kernel.kernelPidBefore = @Lynx.Concurrent.Kernel.pidBefore := by
  funext first second
  induction first generalizing second with
  | nil => cases second <;> rfl
  | cons head rest ih => cases second <;> simp [Kernel.kernelPidBefore, Lynx.Concurrent.Kernel.pidBefore, ← ih]

/-- `insertSorted`, by `List.rec` for the kernel. -/
@[expose] noncomputable def kernelInsertSorted {β : Type} (processId : PID) (process : β)
    (records : List (PID × β)) : List (PID × β) :=
  @List.rec (PID × β) (fun _ => List (PID × β)) [(processId, process)]
    (fun record rest inserted =>
      cond (Kernel.kernelPidBefore processId record.1) ((processId, process) :: record :: rest) (record :: inserted))
    records

@[csimp] theorem kernelInsertSorted_eq : @Kernel.kernelInsertSorted = @Lynx.Concurrent.Kernel.insertSorted := by
  funext β processId process records
  induction records with
  | nil => rfl
  | cons record rest ih =>
    obtain ⟨other, value⟩ := record
    show cond (Kernel.kernelPidBefore processId other) _ (_ :: Kernel.kernelInsertSorted processId process rest) = _
    rw [ih, Kernel.kernelPidBefore_eq]
    cases before : Lynx.Concurrent.Kernel.pidBefore processId other <;> simp [Lynx.Concurrent.Kernel.insertSorted, before]

/-- Replace the entry of a process, keeping the entries in PID order, so the
state does not depend on the order in which processes were created or
published. -/
@[expose] def insertRecord {β : Type} (processId : PID) (process : β)
    (records : List (PID × β)) : List (PID × β) :=
  Kernel.kernelInsertSorted processId process (Kernel.filter (·.1 != processId) records)

/-- Replace the state a process published. -/
@[expose] def State.publish (state : State) (processId : PID) (published : Term) : State :=
  { state with published := insertRecord processId published state.published }

/-- The record of a process, if it is alive or still ending. -/
@[expose] def State.record (state : State) (processId : PID) : Option ProcessState :=
  Kernel.lookup processId state.processes

/-- The record of a process, empty when there is none. -/
@[expose] def State.process (state : State) (processId : PID) : ProcessState :=
  (state.record processId).getD {}

/-- Replace the record of a process. -/
@[expose] def State.set (state : State) (processId : PID) (process : ProcessState) : State :=
  { state with processes := insertRecord processId process state.processes }

/-- Remove the record of a process. -/
@[expose] def State.remove (state : State) (processId : PID) : State :=
  { state with processes := Kernel.filter (·.1 != processId) state.processes }

/-- Change the record of a process that has one. -/
@[expose] def State.modify (state : State) (processId : PID)
    (change : ProcessState → ProcessState) : State :=
  match state.record processId with
  | some process => state.set processId (change process)
  | none => state

/-- Whether a process is alive: it has a record and has not ended, or is
still deleting its ETS tables, so that signals join its queue. -/
@[expose] def State.alive (state : State) (processId : PID) : Bool :=
  match state.record processId with
  | some process => process.exiting.isNone
  | none => false

/-- Whether a process runs: it is alive and has not started ending, as OTP
finds a process that is not exiting (`erts_proc_lookup`, `erts_pid2proc`). -/
@[expose] def State.running (state : State) (processId : PID) : Bool :=
  match state.record processId with
  | some process => process.exiting.isNone && process.dying.isNone
  | none => false

/-- What the process observes when it runs, including in receive guards. -/
@[expose] def State.view (state : State) (processId : PID) : Environment :=
  let process := state.process processId
  { currentPid := processId, refCounter := process.refCounter, pdict := process.pdict
    recorded := process.recorded }

/-- Keep what the process left in its environment. Its identity is not stored,
and its reference counter never goes back, so references stay unique. -/
@[expose] def State.store (state : State) (processId : PID) (env : Environment) : State :=
  state.modify processId fun process =>
    { process with
      pdict := env.pdict
      recorded := env.recorded
      refCounter := max process.refCounter env.refCounter }

/-- A message a process handles, with who sent it, as the process sees it
(`Sender.of`). -/
@[expose, simp] def ProcessState.mail (process : ProcessState) (source : PID) (message : Term) : Mail :=
  (Sender.of process.senders source, message)

/-- Append a handled message to a mailbox, with who sent it, as the process
sees it (`Sender.of`). -/
@[expose] def State.append (state : State) (processId source : PID) (message : Term) : State :=
  state.modify processId fun process =>
    { process with mailbox := Kernel.append process.mailbox [process.mail source message] }

/-- Allocate the next reference of a process. -/
@[expose] def State.allocate (state : State) (processId : PID) : List Nat × State :=
  (Kernel.append processId [(state.process processId).refCounter + 1],
    state.modify processId fun process => { process with refCounter := process.refCounter + 1 })

/-- The reason a process exits with when it raises. Stack traces are not recorded. -/
@[expose] def exitReason : Exception → Term
  | .error reason => .tuple #[reason, .nil]
  | .throw value => .tuple #[.tuple #[.atom "nocatch", value], .nil]
  | .exit reason => reason
  | .exhausted => .atom "exhausted"

/-- Whether an exit reason is `normal`, which links ignore. -/
@[expose] def isNormal : Term → Bool
  | .atom "normal" => true
  | _ => false

/-- Whether an exit reason cannot be trapped. -/
@[expose] def isKill : Term → Bool
  | .atom "kill" => true
  | _ => false

/-- Whether a message has the shape `{_, Reference, _, _, _}` of a monitor's
`DOWN` message, which flushing a monitor removes. -/
@[expose] def isMonitorMessage (reference : List Nat) : Term → Bool
  | .tuple ⟨[_, .reference found _, _, _, _]⟩ => found == reference
  | _ => false

/-- Remove the oldest message of the shape of a monitor's `DOWN`,
`{_, Reference, _, _, _}`, from a process's mailbox, as flushing does. -/
@[expose] def removeMonitorMessage (reference : List Nat) : List Mail → List Mail
  | [] => []
  | message :: rest => if isMonitorMessage reference message.2 then rest
      else message :: removeMonitorMessage reference rest

/-- A record without a monitor: its alias ends, and its parked monitor signal,
if it is this monitor's, is never sent. -/
@[expose] def ProcessState.endMonitor (reference : List Nat) (process : ProcessState) : ProcessState :=
  { process with
    monitoring := Kernel.filter (·.1 != reference) process.monitoring
    aliases := Kernel.erase process.aliases reference
    parked := match process.parked with
      | some (_, parked) => if parked == reference then none else process.parked
      | none => none }

/-- Whether a queued signal delivers a message of the shape of a monitor's
`DOWN` once handled: a message, or a message to one of the record's aliases. -/
@[expose] def isMonitorEntry (reference : List Nat) (aliases : List (List Nat)) (entry : Entry) : Bool :=
  match entry.signal with
  | .message message => isMonitorMessage reference message
  | .aliasMessage alias message => Kernel.contains aliases alias && isMonitorMessage reference message
  | _ => false

/-- Remove the oldest queued signal delivering a message of the shape of a
monitor's `DOWN` (`isMonitorEntry`). -/
@[expose] def removeMonitorEntry (reference : List Nat) (aliases : List (List Nat)) : List Entry → List Entry
  | [] => []
  | entry :: rest => if isMonitorEntry reference aliases entry then rest
      else entry :: removeMonitorEntry reference aliases rest

/-- A record without the oldest message of the shape of a monitor's `DOWN`: the
first in its mailbox, or else the first queued, as a flush that handles the
queue first takes. -/
@[expose] def ProcessState.flushMonitor (reference : List Nat) (process : ProcessState) : ProcessState :=
  if Kernel.any process.mailbox (isMonitorMessage reference ·.2) then
    { process with mailbox := removeMonitorMessage reference process.mailbox }
  else { process with queue := removeMonitorEntry reference process.aliases process.queue }

/-- A record that handled a `DOWN` of `source`'s for one of its monitors: a
`normal` one follows its sender's link exits, so a link exit it applied when
sent would have been handled, and an active monitor ends with its alias,
delivering the message. -/
@[expose] def ProcessState.down (source : PID) (reference : List Nat) (reason : Term) (process : ProcessState) :
    ProcessState :=
  let cleared := if isNormal reason && Kernel.contains process.eagerExits source then
      { process with eagerExits := Kernel.filter (· != source) process.eagerExits }
    else process
  if Kernel.any process.monitoring (·.1 == reference) then
    { cleared with
      monitoring := Kernel.filter (·.1 != reference) cleared.monitoring
      aliases := Kernel.erase cleared.aliases reference
      mailbox := Kernel.append cleared.mailbox
        [cleared.mail source (.tuple #[.atom "DOWN", .reference reference, .atom "process", .pid source, reason])] }
  else cleared

/-- A process handles a `DOWN` (`ProcessState.down`). -/
@[expose] def State.down (state : State) (processId source : PID) (reference : List Nat) (reason : Term) :
    State :=
  state.modify processId (·.down source reference reason)

/-- A record that ended a monitor. A queued `DOWN` does nothing once the
monitor ends, and with `flush` a handled one is flushed. -/
@[expose] def ProcessState.demonitor (reference : List Nat) (flush _info : Bool) (process : ProcessState) :
    ProcessState :=
  if flush && !Kernel.any process.monitoring (·.1 == reference) then
    (process.endMonitor reference).flushMonitor reference
  else process.endMonitor reference

/-- Whether a record has its monitor's `DOWN` queued. -/
@[expose] def ProcessState.downQueued (reference : List Nat) (process : ProcessState) : Bool :=
  Kernel.any process.queue fun entry => match entry.signal with
    | .down down _ => down == reference
    | _ => false

/-- Handling a `DOWN` changes no queue, links, monitors, children, references
or ending. -/
theorem ProcessState.down_keeps (source : PID) (reference : List Nat) (reason : Term) (process : ProcessState) :
    (process.down source reference reason).queue = process.queue ∧
      (process.down source reference reason).links = process.links ∧
      (process.down source reference reason).monitors = process.monitors ∧
      (process.down source reference reason).children = process.children ∧
      (process.down source reference reason).refCounter = process.refCounter ∧
      (process.down source reference reason).exiting = process.exiting ∧
      (process.down source reference reason).trapExit = process.trapExit := by
  unfold ProcessState.down; dsimp only; (repeat' split) <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mem_removeMonitorEntry {reference : List Nat} {aliases : List (List Nat)} {entry : Entry} :
    ∀ {queue : List Entry}, entry ∈ removeMonitorEntry reference aliases queue → entry ∈ queue
  | [], mem => by simp [removeMonitorEntry] at mem
  | first :: rest, mem => by
    unfold removeMonitorEntry at mem
    split at mem
    · exact List.mem_cons_of_mem _ mem
    · rcases List.mem_cons.mp mem with same | inside
      · exact same ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_removeMonitorEntry inside)

/-- A demonitor at most handles the next signal, a `DOWN`, and flushes a
message, and otherwise changes no links, monitors, children, references or
ending. -/
theorem ProcessState.demonitor_keeps (reference : List Nat) (flush info : Bool) (process : ProcessState) :
    (∀ entry ∈ (process.demonitor reference flush info).queue, entry ∈ process.queue) ∧
      (process.demonitor reference flush info).links = process.links ∧
      (process.demonitor reference flush info).monitors = process.monitors ∧
      (process.demonitor reference flush info).children = process.children ∧
      (process.demonitor reference flush info).refCounter = process.refCounter ∧
      (process.demonitor reference flush info).exiting = process.exiting ∧
      (process.demonitor reference flush info).trapExit = process.trapExit := by
  unfold ProcessState.demonitor ProcessState.endMonitor ProcessState.flushMonitor
  dsimp only
  split
  · split
    · exact ⟨fun _ mem => mem, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨fun _ mem => mem_removeMonitorEntry mem, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨fun _ mem => mem, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem mem_removeMonitorMessage {reference : List Nat} {message : Mail} :
    ∀ {messages : List Mail}, message ∈ removeMonitorMessage reference messages → message ∈ messages
  | [], mem => by simp [removeMonitorMessage] at mem
  | first :: rest, mem => by
    unfold removeMonitorMessage at mem
    split at mem
    · exact List.mem_cons_of_mem _ mem
    · rcases List.mem_cons.mp mem with same | inside
      · exact same ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_removeMonitorMessage inside)

/-- A demonitor at most flushes a message, and keeps what the process recorded. -/
theorem ProcessState.demonitor_mailbox (reference : List Nat) (flush info : Bool) (process : ProcessState) :
    (∀ message ∈ (process.demonitor reference flush info).mailbox, message ∈ process.mailbox) ∧
      (process.demonitor reference flush info).recorded = process.recorded := by
  unfold ProcessState.demonitor ProcessState.flushMonitor ProcessState.endMonitor
  by_cases quiet : (flush && !Kernel.any process.monitoring (·.1 == reference)) = true
  · by_cases held : Kernel.any process.mailbox (isMonitorMessage reference ·.2) = true
    · simp only [quiet, held, ↓reduceIte]
      exact ⟨fun _ mem => mem_removeMonitorMessage mem, trivial⟩
    · simp only [quiet, held, ↓reduceIte, Bool.false_eq_true]
      exact ⟨fun _ mem => mem, trivial⟩
  · simp only [quiet, ↓reduceIte, Bool.false_eq_true]
    exact ⟨fun _ mem => mem, trivial⟩

/-- A demonitor removes its monitor and keeps the others. -/
theorem ProcessState.demonitor_monitoring (reference : List Nat) (flush info : Bool) (process : ProcessState) :
    (process.demonitor reference flush info).monitoring = Kernel.filter (·.1 != reference) process.monitoring := by
  unfold ProcessState.demonitor ProcessState.flushMonitor
  split
  · split <;> rfl
  · rfl

/-- Handling a `DOWN` removes its monitor, if active, and keeps the others. -/
theorem ProcessState.down_monitoring (source : PID) (reference : List Nat) (reason : Term) (process : ProcessState) :
    (process.down source reference reason).monitoring = process.monitoring ∨
      (process.down source reference reason).monitoring = Kernel.filter (·.1 != reference) process.monitoring := by
  unfold ProcessState.down
  dsimp only
  split
  · right; split <;> rfl
  · left; split <;> rfl

/-- Whether a process can never be alive again: it ended, or never existed. -/
@[expose] def State.gone (state : State) (processId : PID) : Bool := !state.alive processId

/-- Whether a reference was allocated by a process, which therefore holds every
monitor and alias it will ever hold with it. -/
@[expose] def State.allocated (state : State) (owner : PID) (reference : List Nat) : Bool :=
  reference.dropLast == owner && match reference.getLast? with
    | some count => 1 ≤ count && count ≤ (state.process owner).refCounter
    | none => false

/-- A queued signal that does nothing when handled, now or later: a `DOWN` of a
monitor or a message to an alias its receiver no longer holds, or a request
from a process that is gone. An acknowledgement of an unlink is handled even
when it no longer matches a link, which then does nothing. -/
@[expose] def State.inertEntry (state : State) (processId : PID) (entry : Entry) : Bool :=
  let process := state.process processId
  match entry.signal with
  | .down reference _ => state.allocated processId reference &&
      !Kernel.any process.monitoring (·.1 == reference)
  | .aliasMessage alias _ => state.allocated processId alias &&
      !Kernel.contains process.aliases alias && !Kernel.any process.monitoring (·.1 == alias)
  | .isAlive | .monitor _ => state.gone entry.source
  | _ => false

/-- Whether a receive with a timeout handles a queued signal before it can
time out: it is not inert, nor the message of a timer, which may still be on
its way after `cancel_timer/1` replied that the timer expired. -/
@[expose] def State.awaitedEntry (state : State) (processId : PID) (entry : Entry) : Bool :=
  !(state.inertEntry processId entry || entry.source == clock)

/-- A signal to a process that is gone: the sender falls back as OTP's senders
do. A link is answered with an exit signal `noproc`, a monitor with a `DOWN`
`noproc`, an unlink removes the link at once, and the rest are dropped. -/
@[expose] def State.fallback (state : State) (source target : PID) : Signal → State
  | .link => state.modify source fun process => { process with
      queue := Kernel.append process.queue [{ source := target, signal := .exit (.atom "noproc") true false }] }
  | .monitor reference => state.modify source fun process => { process with
      queue := Kernel.append process.queue [{ source := target, signal := .down reference (.atom "noproc") }] }
  | .unlink _ => state.modify source fun process =>
      { process with links := Kernel.filter (·.1 != target) process.links }
  | .isAlive => state.modify source fun process => { process with
      queue := Kernel.append process.queue [{ source := target, signal := .reply (.atom "false") }] }
  | _ => state

/-- Put a signal in its receiver's queue. -/
@[expose] def State.enqueue (state : State) (source target : PID) (signal : Signal) : State :=
  match state.record target with
  | some process =>
      if process.exiting.isNone then
        state.set target { process with queue := Kernel.append process.queue [{ source, signal }] }
      else state.fallback source target signal
  | none => state.fallback source target signal

/-- Send a parked monitor signal. -/
@[expose] def State.unpark (state : State) (processId : PID) : State :=
  match (state.process processId).parked with
  | some (target, reference) =>
      (state.modify processId fun process => { process with parked := none }).enqueue processId target
        (.monitor reference)
  | none => state

/-- Send a signal. A monitor signal parked for the same target goes first. -/
@[expose] def State.send (state : State) (source target : PID) (signal : Signal) : State :=
  let state := match (state.process source).parked with
    | some (parked, _) => if parked == target then state.unpark source else state
    | none => state
  state.enqueue source target signal

/-- Insert a PID in PID order. -/
@[expose] def insertPid (processId : PID) : List PID → List PID
  | [] => [processId]
  | other :: rest => if pidBefore processId other then processId :: other :: rest
      else other :: insertPid processId rest

/-- Whether the exit signal of a process that ended to a link only removes
the link: it is `normal`, to a live process not trapping exits, which has no
link from the process left to handle. -/
@[expose] def State.eagerLink (state : State) (processId target : PID) (reason : Term) : Bool :=
  isNormal reason && state.alive target && !(state.process target).trapExit &&
    !Kernel.any (state.process target).queue (fun entry => entry.source == processId && entry.signal matches .link)

/-- An exit signal from a link of a process that ended. A `normal` one to a
live process not trapping exits only removes its link, so it is applied when
sent, and the receiver may not start trapping exits before it would have
handled it (`ProcessState.eagerExits`). It is queued instead while the receiver
has yet to handle a link from the process, which would come back otherwise. -/
@[expose] def State.linkExit (state : State) (processId target : PID) (reason : Term) : State :=
  if state.eagerLink processId target reason then
    state.modify target fun process => { process with
      links := Kernel.filter (·.1 != processId) process.links
      eagerExits := insertPid processId process.eagerExits }
  else state.send processId target (.exit reason true false)

/-- A process ends: it is no longer alive, timers sending to it are canceled,
the ETS tables it owns are deleted, which, ending through `State.stop`, it owns
none of by then, its messages are dropped, and its queue keeps the requests it
still answers.
It applies at once the link exits that only remove a link (`State.eagerLink`),
which nothing observes being sent, and has its other links and its watchers
left to signal. -/
@[expose] def State.terminate (state : State) (processId : PID) (reason : Term) : State :=
  let process := state.process processId
  let links := Kernel.foldl (fun links (peer, unlinking) =>
    if unlinking.isNone then insertPid peer links else links) [] process.links
  let queue := Kernel.filter (fun entry => match entry.signal with
    | .link | .monitor _ | .isAlive => true
    | _ => false) process.queue
  let state := { state with timers := Kernel.filter (·.destination != processId) state.timers
                            tables := Kernel.filter (·.owner != processId) state.tables }
  let state := state.set processId { process with
    mailbox := [], queue, parked := none, exiting := some { reason, links, downs := process.monitors } }
  Kernel.foldl (fun state target => if state.eagerLink processId target reason then
      (state.modify processId fun process => { process with exiting := process.exiting.map fun exiting =>
        { exiting with links := Kernel.filter (· != target) exiting.links } }).linkExit processId target reason
    else state) state links

/-- Whether a process owns ETS tables. -/
@[expose] def State.ownsTables (state : State) (processId : PID) : Bool :=
  Kernel.any state.tables (·.owner == processId)

/-- The record of a process that starts ending while it owns ETS tables
(`State.die`). -/
@[expose] def ProcessState.ending (process : ProcessState) (reason : Term) : ProcessState :=
  { queue := Kernel.filter (fun entry => match entry.signal with
      | .link | .monitor _ | .isAlive => true
      | _ => false) process.queue
    refCounter := process.refCounter
    children := process.children
    links := Kernel.filter (·.2.isNone) process.links
    monitors := process.monitors
    monitoring := process.monitoring
    exiting := process.exiting
    dying := some reason }

/-- A process that owns ETS tables starts ending: it no longer runs, and
timers sending to it are canceled. Its record keeps only what it answers and
signals once it ends, as `State.terminate` does: the requests queued, its links
that it is not removing, its watchers, and how many references and children it
allocated and the monitors it holds, which tell what is queued to it apart.
Signals still join its queue. -/
@[expose] def State.die (state : State) (processId : PID) (reason : Term) : State :=
  { state with timers := Kernel.filter (·.destination != processId) state.timers }.modify processId
    (·.ending reason)

/-- A process ends with a reason: at once (`State.terminate`), or, when it owns
ETS tables, once it gave them to their heirs or deleted them (`State.die`), as
OTP's `erts_continue_exit_process` cancels its timers, then gives away or
deletes its tables in the `USING_DB` phase, then leaves the process table and signals its links and
monitors. -/
@[expose] def State.stop (state : State) (processId : PID) (reason : Term) : State :=
  if state.ownsTables processId then state.die processId reason else state.terminate processId reason

/-- Answer a request queued at a process that ended: a link with an exit
signal `noproc`, a monitor with a `DOWN` `noproc`, and `is_process_alive` with `false`. -/
@[expose] def State.answer (state : State) (processId : PID) (entry : Entry) : State :=
  match entry.signal with
  | .link => state.send processId entry.source (.exit (.atom "noproc") true false)
  | .monitor reference => state.send processId entry.source (.down reference (.atom "noproc"))
  | .isAlive => state.send processId entry.source (.reply (.atom "false"))
  | _ => state

/-- A phase of a process that ended sending an exit signal to one of its links,
in any order: OTP walks the links in an order it leaves undefined, and other
processes run in between. -/
@[expose] def State.linkPhase (state : State) (processId target : PID) : Option State :=
  match state.record processId with
  | some process =>
    match process.exiting with
    | some exiting =>
        if Kernel.contains exiting.links target then
          some ((state.set processId { process with exiting := some { exiting with
            links := Kernel.filter (· != target) exiting.links } }).linkExit processId target exiting.reason)
        else none
    | none => none
  | none => none

/-- The next phase of a process that ended once it signaled its links: a
`DOWN` to a watcher, or answering the oldest request still queued, or of a
process ending once it deleted its ETS tables (`ProcessState.dying`): ending
(`State.terminate`). Normalization removes the record once nothing is left. -/
@[expose] def State.phase (state : State) (processId : PID) : Option State :=
  match state.record processId with
  | some process =>
    match process.exiting with
    | some exiting =>
      match exiting.links, exiting.downs with
      | _ :: _, _ => none
      | [], (reference, watcher) :: rest =>
          some ((state.set processId { process with exiting := some { exiting with downs := rest } }).send
            processId watcher (.down reference exiting.reason))
      | [], [] =>
          match process.queue with
          | entry :: rest => some ((state.set processId { process with queue := rest }).answer processId entry)
          | [] => none
    | none =>
      match process.dying with
      | some reason => if state.ownsTables processId then none else some (state.terminate processId reason)
      | none => none
  | none => none

/-- Delete an ETS table a process that is ending owns. -/
@[expose] def State.release (state : State) (reference : List Nat) : State :=
  { state with tables := Kernel.filter (·.reference != reference) state.tables }

/-- A process ending gives a table it owns to its heir, an alive process other
than itself, which is sent `{'ETS-TRANSFER', Tab, FromPid, HeirData}` when
data was given, or else deletes it (`give_away_to_heir`). The heir keeps naming
the new owner, so the table is deleted as it ends, unless given away again. -/
@[expose] def State.bequeath (state : State) (processId : PID) (reference : List Nat) : State :=
  match Kernel.find? (·.reference == reference) state.tables with
  | some table =>
      match table.heir with
      | some (heir, gift) =>
          if table.owner == processId && heir != processId && state.running heir then
            let inherited := { state with tables := Kernel.map (fun other : Table =>
              if other.reference == reference then other.inherit processId else other) state.tables }
            match gift with
            | some gift => inherited.send processId heir (.message (Table.transfer reference processId gift))
            | none => inherited
          else state.release reference
      | none => state.release reference
  | none => state

/-- A phase of a process ending while it owns ETS tables
(`ProcessState.dying`): giving one of them to its heir, or deleting it
(`State.bequeath`). They go in any order, other processes running in between,
while OTP takes them in the order the process came to own them. -/
@[expose] def State.releasePhase (state : State) (processId : PID) (reference : List Nat) : Option State :=
  match state.record processId with
  | some process =>
      if process.exiting.isNone && process.dying.isSome &&
          Kernel.any state.tables (fun table => table.reference == reference && table.owner == processId) then
        some (state.bequeath processId reference)
      else none
  | none => none

/-- The ETS tables a process ending has left to give to their heirs or delete. -/
@[expose] def State.releases (state : State) (processId : PID) : List (List Nat) :=
  match state.record processId with
  | some process =>
      if process.exiting.isNone && process.dying.isSome then
        Kernel.map (·.reference) (Kernel.filter (·.owner == processId) state.tables)
      else []
  | none => []

/-- The links a process that ended has left to signal. -/
@[expose] def State.exitLinks (state : State) (processId : PID) : List PID :=
  match (state.process processId).exiting with
  | some exiting => exiting.links
  | none => []

/-- Every next phase of a process that ended. -/
@[expose] def State.phases (state : State) (processId : PID) : List State :=
  Kernel.append (Kernel.append (Kernel.filterMap (state.linkPhase processId) (state.exitLinks processId))
    (match state.phase processId with
      | some next => [next]
      | none => []))
    (Kernel.filterMap (state.releasePhase processId) (state.releases processId))

/-! ### Normalization

After every step, what nothing can observe any more is removed, so that steps
whose effects only differ there lead to the same configuration. -/

/-- Whether a queued signal can still be observed: it is not inert, and for a
process that ended its sender is not gone. A link exit from a process that is
gone is kept even without an active link, as linking again before handling it
makes it act. -/
@[expose] def State.keepEntry (state : State) (processId : PID) (process : ProcessState) (entry : Entry) :
    Bool :=
  !(state.inertEntry processId entry || (process.exiting.isSome && state.gone entry.source))

/-- Whether a signal queued at a process that ended is a request it still
answers: a link, a monitor or an `is_process_alive` request from a process
that is not gone. Only requests stay queued when a process ends, and no
signal joins its queue after. -/
@[expose] def State.answersEntry (state : State) (entry : Entry) : Bool :=
  (entry.signal matches .link | .monitor _ | .isAlive) && !state.gone entry.source

/-- A record without what nothing can observe: queued signals that do nothing,
links being removed from processes that are gone, monitors of watchers that are
gone, whose `DOWN` would be dropped, and, for a process that ended, everything
but what it still sends and answers. -/
@[expose] def State.normalizeRecord (state : State) (processId : PID) (process : ProcessState) :
    ProcessState :=
  match process.exiting with
  | some exiting =>
      { queue := Kernel.filter state.answersEntry process.queue
        children := process.children
        exiting := some { exiting with
          links := Kernel.filter (fun target => !state.gone target) exiting.links
          downs := Kernel.filter (fun down => !state.gone down.2) exiting.downs } }
  | none =>
      { process with
        queue := Kernel.filter (state.keepEntry processId process) process.queue
        links := Kernel.filter (fun link => !(link.2.isSome && state.gone link.1)) process.links
        monitors := Kernel.filter (fun monitor => !state.gone monitor.2) process.monitors }

/-- Whether a process that ended has nothing left to send or answer. -/
@[expose] def ProcessState.finished (process : ProcessState) : Bool :=
  match process.exiting with
  | some { links := [], downs := [], .. } => process.queue.isEmpty
  | _ => false

/-- Whether normalizing keeps a record as it is: a live process that keeps
every queued signal, link and monitor. -/
@[expose] def State.keepsRecord (state : State) (processId : PID) (process : ProcessState) : Bool :=
  process.exiting.isNone && Kernel.all process.queue (state.keepEntry processId process) &&
    Kernel.all process.links (fun link => !(link.2.isSome && state.gone link.1)) &&
    Kernel.all process.monitors (fun monitor => !state.gone monitor.2)

/-- Remove what nothing can observe any more. -/
@[expose] def State.normalize (state : State) : State :=
  { state with processes := Kernel.filterMap (fun record =>
      bif state.keepsRecord record.1 record.2 then some record else
      let process := state.normalizeRecord record.1 record.2
      bif process.finished then none else some (record.1, process)) state.processes }

/-- Normalizing, record by record. -/
theorem State.normalize_eq (state : State) : state.normalize =
    { state with processes := (Kernel.filter (fun record => !record.2.finished)
      (Kernel.map (fun record => (record.1, state.normalizeRecord record.1 record.2)) state.processes)) } := by
  unfold State.normalize
  congr 1
  simp only [Kernel.filterMap_eq, Kernel.filter_eq, Kernel.map_eq]
  induction state.processes with
  | nil => rfl
  | cons record rest ih =>
    simp only [List.filterMap_cons, List.map_cons, List.filter_cons]
    rw [ih]
    cases kept : state.keepsRecord record.1 record.2
    · simp only [Bool.cond_false]
      cases (state.normalizeRecord record.1 record.2).finished <;> rfl
    · have keeps := kept
      simp only [State.keepsRecord, Bool.and_eq_true, Option.isNone_iff_eq_none, Kernel.all_eq,
        List.all_eq_true] at keeps
      obtain ⟨⟨⟨live, queue⟩, links⟩, monitors⟩ := keeps
      have same : state.normalizeRecord record.1 record.2 = record.2 := by
        unfold State.normalizeRecord
        rw [live]
        dsimp only
        rw [Kernel.filter_eq, List.filter_eq_self.mpr queue, List.filter_eq_self.mpr links,
          List.filter_eq_self.mpr monitors]
        obtain ⟨processId, process⟩ := record
        cases process
        simp only at live ⊢
        subst live
        rfl
      simp [same, ProcessState.finished, live]

/-! ### Requests -/

/-- The order of references: by the PID of the process that allocated them
(`pidBefore`), then by their count. It never compares a reference's count with
a child's number, so renaming references and children apart keeps it. -/
@[expose] def refBefore : List Nat → List Nat → Bool
  | [], other => !other.isEmpty
  | _ :: _, [] => false
  | first :: rest, first' :: rest' =>
    -- Structural on `rest`, so that the kernel reduces it.
    match rest, rest' with
    | [], [] => first < first'
    | [], _ :: _ => true
    | _ :: _, [] => false
    | _ :: _, _ :: _ => first < first' || (first == first' && refBefore rest rest')

/-! Its equations, by the lengths of the references, which `simp` uses. -/

@[simp] theorem refBefore_nil_cons (count : Nat) (rest : List Nat) : refBefore [] (count :: rest) = true := rfl

@[simp] theorem refBefore_nil (reference : List Nat) : refBefore reference [] = false := by
  cases reference <;> rfl

@[simp] theorem refBefore_single (count count' : Nat) : refBefore [count] [count'] = decide (count < count') := rfl

@[simp] theorem refBefore_single_long (count first second : Nat) (rest : List Nat) :
    refBefore [count] (first :: second :: rest) = true := rfl

@[simp] theorem refBefore_long_single (first second count : Nat) (rest : List Nat) :
    refBefore (first :: second :: rest) [count] = false := rfl

@[simp] theorem refBefore_long (first second first' second' : Nat) (rest rest' : List Nat) :
    refBefore (first :: second :: rest) (first' :: second' :: rest') =
      (first < first' || (first == first' && refBefore (second :: rest) (second' :: rest'))) := rfl

namespace Atomics

/-- `2^64`, the number of 64-bit patterns. -/
@[expose] def modulus : Nat := 18446744073709551616

/-- The 64-bit pattern of an integer, wrapping around. -/
@[expose] def pattern : Int → Nat
  | .ofNat value => value % modulus
  | .negSucc value => modulus - 1 - value % modulus

/-- Whether a value is in the range of the array: from `-2^63` to `2^63 - 1`
when signed, and from `0` to `2^64 - 1` otherwise (`get_value`). -/
@[expose] def fits (array : Atomics) : Int → Bool
  | .ofNat value => if array.signed then value < 9223372036854775808 else value < modulus
  | .negSucc value => array.signed && value < 9223372036854775808

/-- A 64-bit pattern as the array reads it (`bld_atomic`). -/
@[expose] def read (array : Atomics) (pattern : Nat) : Int :=
  if array.signed && 9223372036854775808 ≤ pattern then .negSucc (modulus - 1 - pattern) else .ofNat pattern

/-- Whether an index is in the array, counting from 1. -/
@[expose] def has (array : Atomics) (index : Nat) : Bool := 1 ≤ index && index ≤ array.size

/-- The 64-bit pattern at an index. -/
@[expose] def cell (array : Atomics) (index : Nat) : Nat :=
  match Kernel.lookup index array.cells with
  | some pattern => pattern
  | none => 0

/-- Set the 64-bit pattern at an index, keeping the cells in order and
leaving out those that are `0`. -/
@[expose] def setCell : List (Nat × Nat) → Nat → Nat → List (Nat × Nat)
  | [], index, pattern => if pattern == 0 then [] else [(index, pattern)]
  | (other, stored) :: rest, index, pattern =>
      if other < index then (other, stored) :: setCell rest index pattern
      else if other == index then (if pattern == 0 then rest else (index, pattern) :: rest)
      else if pattern == 0 then (other, stored) :: rest
      else (index, pattern) :: (other, stored) :: rest

/-- Do an operation on the array (`erl_bif_atomics.c`): `none` when it raises
`badarg`, and otherwise the reply and the cells it writes, if any. -/
@[expose] def apply (array : Atomics) : AtomicsOp → Option (Term × Option (List (Nat × Nat)))
  | .get index =>
      if array.has index then some (.integer (array.read (array.cell index)), none) else none
  | .put index value =>
      if array.has index && array.fits value then
        some (.atom "ok", some (setCell array.cells index (pattern value)))
      else none
  | .add index increment result =>
      if array.has index then
        let sum := (array.cell index + pattern increment) % modulus
        some (if result then .integer (array.read sum) else .atom "ok", some (setCell array.cells index sum))
      else none
  | .exchange index value =>
      if array.has index && array.fits value then
        some (.integer (array.read (array.cell index)), some (setCell array.cells index (pattern value)))
      else none
  | .compareExchange index expected desired =>
      if array.has index && array.fits expected && array.fits desired then
        let was := array.cell index
        if was == pattern expected then some (.atom "ok", some (setCell array.cells index (pattern desired)))
        else some (.integer (array.read was), none)
      else none
  | .info =>
      some (.cons (.atom (if array.signed then "true" else "false")) (.cons (.integer array.size) .nil), none)

end Atomics

namespace Table

/-- The key of an object, its first element. -/
@[expose] def key : Term → Term
  | .tuple ⟨first :: _⟩ => first
  | object => object

/-- Whether an object has a key, compared exactly. -/
@[expose] def keyed (key : Term) (object : Term) : Bool :=
  let stored := Table.key object
  Term.equalExact (Term.fuel key stored) key stored

/-- Insert an object in place of the one with its key, or after every object. -/
@[expose] def put (object : Term) : List Term → List Term
  | [] => [object]
  | stored :: rest => if keyed (key object) stored then object :: rest else stored :: put object rest

/-- Insert an object after every object, unless one is exactly equal to it. -/
@[expose] def add (object : Term) : List Term → List Term
  | [] => [object]
  | stored :: rest =>
      if Term.equalExact (Term.fuel object stored) object stored then stored :: rest else stored :: add object rest

/-- Insert an object in a table of a type (`db_put_hash`): in a `set`, in place
of the object with its key, in a `bag`, unless one is exactly equal to it, and
in a `duplicate_bag`, after every object. -/
@[expose] def insert (type : TableType) (objects : List Term) (object : Term) : List Term :=
  match type with
  | .set => put object objects
  | .bag => add object objects
  | .duplicateBag => Kernel.append objects [object]

/-- The element at a position, from `1`, of an object, if it has one. -/
@[expose] def element (position : Nat) : Term → Option Term
  | .tuple elements => elements.toList[position - 1]?
  | _ => none

/-- The elements at a position of objects, if each has one. -/
@[expose] def elements (position : Nat) : List Term → Option (List Term)
  | [] => some []
  | object :: rest =>
      match element position object, elements position rest with
      | some element, some elements => some (element :: elements)
      | _, _ => none

/-- The number of elements of an object. -/
@[expose] def size : Term → Nat
  | .tuple elements => elements.size
  | _ => 0

/-- Whether a position is an integer from `2`, past the key, to a size. -/
@[expose] def within (size : Nat) : Term → Bool
  | .integer position => 2 ≤ position && position ≤ size
  | _ => false

/-- Replace the element at an integer position, from `1`, with a value. -/
@[expose] def change (elements : List Term) (replacement : Term × Term) : List Term :=
  match replacement.1 with
  | .integer position => elements.set (position.toNat - 1) replacement.2
  | _ => elements

/-- Replace elements of an object, each position with its value, in order. -/
@[expose] def update (updates : List (Term × Term)) : Term → Term
  | .tuple elements => .tuple ⟨Kernel.foldl change elements.toList updates⟩
  | object => object

/-- The value a counter takes (`do_update_counter`): its old value plus an
increment, or the value given with a threshold when it is past it, below it
for a negative increment and above it otherwise. -/
@[expose] def counted (old increment : Int) : Option (Int × Int) → Int
  | none => old + increment
  | some (threshold, value) =>
      if (if increment < 0 then old + increment < threshold else threshold < old + increment) then value
      else old + increment

/-- Update the integers of an object's elements, in order, each at a position
from `2` (`do_update_counter`): their new values and the elements, or `none`
when a position is the key's or beyond the elements, or holds no integer. -/
@[expose] def count (elements : List Term) : List (Nat × Int × Option (Int × Int)) → Option (List Term × List Term)
  | [] => some ([], elements)
  | (position, increment, threshold) :: rest =>
      match elements[position - 1]? with
      | some (.integer old) =>
          if 2 ≤ position then
            let value := Term.integer (counted old increment threshold)
            (count (elements.set (position - 1) value) rest).map fun (values, elements) => (value :: values, elements)
          else none
      | _ => none

/-- Replace each object exactly equal to an expected one with a proposal, in
place (`select_replace_on_match_res`): the number of objects replaced and the
objects. -/
@[expose] def replace (expected proposal : Term) : List Term → Nat × List Term
  | [] => (0, [])
  | stored :: rest =>
      let (count, rest) := replace expected proposal rest
      if Term.equalExact (Term.fuel expected stored) expected stored then (count + 1, proposal :: rest)
      else (count, stored :: rest)

/-- Whether a process reads a table (`DB_READ` in `db_get_table`): its owner
does, and so does any other unless the table is private. -/
@[expose] def reads (table : Table) (requester : PID) : Bool :=
  match table.access with
  | .«private» => table.owner == requester
  | _ => true

/-- Whether a process writes a table (`DB_WRITE` in `db_get_table`): its owner
does, and so does any other when the table is public. -/
@[expose] def writes (table : Table) (requester : PID) : Bool :=
  match table.access with
  | .«public» => true
  | _ => table.owner == requester

/-- Do an operation (`erl_db.c`): `none` when the table's access does not let
the requester read or write it as the operation does, which `db_get_table`
checks first, or the operation reads a position beyond an object, updates
elements or counters OTP rejects, replaces objects in a `bag`, or changes the
access of a table the requester does not own, which raises `badarg`, and
otherwise the reply and the objects it writes, if any, which deleting the table
or changing its access does not. -/
@[expose] def apply (table : Table) (requester : PID) : EtsOp → Option (Term × Option (List Term))
  | .lookup key =>
      if table.reads requester then some (Term.list (Kernel.filter (keyed key) table.objects), none) else none
  | .lookupElement key position =>
      if table.reads requester then
        match Kernel.filter (keyed key) table.objects, table.type with
        | [], _ => some (.nil, none)
        | object :: _, .set => (element position object).map fun element => (.cons element .nil, none)
        | found, _ => (elements position found).map fun elements => (.cons (Term.list elements) .nil, none)
      else none
  | .insert objects =>
      if table.writes requester then some (.atom "true", some (Kernel.foldl (insert table.type) table.objects objects))
      else none
  | .insertNew objects =>
      if table.writes requester then
        if Kernel.any objects fun object => Kernel.any table.objects (keyed (key object)) then
          some (.atom "false", none)
        else some (.atom "true", some (Kernel.foldl (insert table.type) table.objects objects))
      else none
  | .updateElement key updates =>
      if table.writes requester then
        match table.type, Kernel.find? (keyed key) table.objects, updates with
        | .set, none, _ => some (.atom "false", none)
        | .set, some object, some updates =>
            if Kernel.all updates (fun change => within (size object) change.1) then some (.atom "true", some (put (update updates object) table.objects))
            else none
        | _, _, _ => none
      else none
  | .updateCounter key counters default =>
      if table.writes requester then
        match table.type, Kernel.find? (keyed key) table.objects, default with
        | .set, some (.tuple elements), _ | .set, none, some (.tuple elements) =>
            (count elements.toList counters).map fun (values, elements) =>
              (Term.list values, some (put (.tuple ⟨elements⟩) table.objects))
        | _, _, _ => none
      else none
  | .replaceRow expected proposal =>
      if table.writes requester then
        match table.type with
        | .bag => none
        | _ =>
            let (count, objects) := replace expected proposal table.objects
            some (.integer count, some objects)
      else none
  | .delete key =>
      if table.writes requester then some (.atom "true", some (Kernel.filter (!keyed key ·) table.objects))
      else none
  | .deleteObject object =>
      if table.writes requester then
        some (.atom "true", some (Kernel.filter (fun stored => !Term.equalExact (Term.fuel object stored) object stored) table.objects))
      else none
  | .protect .. => if table.owner == requester then some (.atom "true", none) else none
  | .drop => if table.writes requester then some (.atom "true", none) else none

/-- Set the access and the heir of a table, each if given (`ets_setopts_2`). -/
@[expose] def setopts (table : Table) (access : Option TableAccess) (heir : Option (Option (PID × Option Term))) :
    Table :=
  { table with access := access.getD table.access, heir := heir.getD table.heir }

end Table

/-- What a process waits for inside a request: a marker behind the signals
queued before it, a reply from a process, the exit signal it sent itself, or
which value of a domain it continues with (`Task.choices`). -/
inductive Wait where
  | flush (reply : Term)
  | reply (source : PID)
  | exit
  | choose (domain : List Term)
deriving Repr

/-- How a request is answered: at once, by waiting, or by continuing with a
computation, or not yet, as the requester is suspended until another step. -/
inductive Answer (β : Type) : Type 1 where
  | reply (value : Term) (state : State)
  | wait (wait : Wait) (state : State)
  | continue (computation : Result β) (state : State)
  | suspended

/-- The persistent term stored under a key, compared exactly as OTP does. -/
@[expose] def PersistentTerms.lookup (terms : PersistentTerms) (key : Term) : Option Term :=
  (Kernel.find? (fun entry => Term.equalExact (Term.fuel key entry.1) key entry.1)
    terms.table).map (·.2)

/-- Stage a persistent term update, which holds the update permission until
it is visible, and continue once it is. The process is scheduled out until
then, which sends its parked monitor signal (`suspend_updater` in
erl_bif_persistent.c). -/
@[expose] def State.stage (state : State) (processId : PID) (key : Term) (value : Option Term)
    (next : Term → Result β) (reply : Term) : Answer β :=
  .continue (.request .persistentAwait fun _ => next reply)
    { state.unpark processId with persistent.staged := some { owner := processId, key, value } }

/-- Make the staged persistent term update visible, releasing the update permission. -/
@[expose] def State.commit (state : State) : State :=
  match state.persistent.staged with
  | some update =>
      let rest := Kernel.filter (fun entry =>
        !Term.equalExact (Term.fuel update.key entry.1) update.key entry.1) state.persistent.table
      { state with persistent := {
        table := match update.value with
          | some value => (update.key, value) :: rest
          | none => rest } }
  | none => state

/-- The process a process monitors with a reference, if any. -/
@[expose] def ProcessState.monitorTarget (process : ProcessState) (reference : List Nat) : Option PID :=
  (Kernel.find? (·.1 == reference) process.monitoring).map (·.2)

/-- Whether a signal starts the monitor with a reference. -/
@[expose] def Signal.starts (reference : List Nat) : Signal → Bool
  | .monitor reference' => reference' == reference
  | _ => false

end Lynx.Concurrent.Kernel

namespace Lynx.Concurrent.Signal
export Lynx.Concurrent.Kernel.Signal (starts)
end Lynx.Concurrent.Signal

namespace Lynx.Concurrent.Kernel
open Lynx
attribute [local instance high] Kernel.pidBEq

/-- A live target forgets a monitor its watcher ended: the monitor, or the
signal that would start it, if the target has not handled it yet. In OTP, the
demonitor signal follows the monitor signal, so the target ends without the
monitor either way, and a monitor only ever sends a `DOWN` the watcher drops. A
record that ended is left as it is (`forgetFrom` handles it). -/
@[expose] def ProcessState.forget (reference : List Nat) (process : ProcessState) : ProcessState :=
  match process.exiting with
  | none =>
      { process with
        queue := Kernel.filter (fun entry => !entry.signal.starts reference) process.queue
        monitors := Kernel.filter (·.1 != reference) process.monitors }
  | some _ => process

theorem ProcessState.forget_live {process : ProcessState} (live : process.exiting = none) (reference : List Nat) :
    process.forget reference = { process with
      queue := Kernel.filter (fun entry => !entry.signal.starts reference) process.queue
      monitors := Kernel.filter (·.1 != reference) process.monitors } := by
  unfold ProcessState.forget; rw [live]

theorem ProcessState.forget_ended {process : ProcessState} {exiting : Exiting} (ended : process.exiting = some exiting)
    (reference : List Nat) : process.forget reference = process := by
  unfold ProcessState.forget; rw [ended]

/-- Forgetting a monitor as a record update. -/
theorem ProcessState.forget_eq (reference : List Nat) (process : ProcessState) :
    process.forget reference = { process with
      queue := if process.exiting.isNone then Kernel.filter (fun entry => !entry.signal.starts reference) process.queue
        else process.queue
      monitors := if process.exiting.isNone then Kernel.filter (·.1 != reference) process.monitors
        else process.monitors } := by
  unfold ProcessState.forget
  split <;> rename_i exiting <;> simp only [exiting, Option.isNone_none, Option.isNone_some, ↓reduceIte,
    Bool.false_eq_true]
  rw [← exiting]

/-- Forgetting a monitor only drops queued signals and monitors. -/
theorem ProcessState.forget_keeps (reference : List Nat) (process : ProcessState) :
    (∀ entry ∈ (process.forget reference).queue, entry ∈ process.queue) ∧
      (process.forget reference).exiting = process.exiting ∧ (process.forget reference).links = process.links ∧
      (process.forget reference).children = process.children ∧
      (process.forget reference).monitoring = process.monitoring ∧
      (process.forget reference).refCounter = process.refCounter ∧
      (process.forget reference).trapExit = process.trapExit ∧ (process.forget reference).parked = process.parked := by
  cases exiting : process.exiting with
  | none =>
    rw [ProcessState.forget_live exiting]
    refine ⟨fun entry mem => ?_, exiting.symm ▸ rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [Kernel.filter_eq, List.mem_filter] at mem
    exact mem.1
  | some _ =>
    rw [ProcessState.forget_ended exiting]
    exact ⟨fun _ mem => mem, exiting, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A target forgets a monitor its watcher ended: a live target as `forget`
does, and a target that ended forgets the `DOWN` it would send for it, which
the watcher would drop. -/
@[expose] def ProcessState.forgetFrom (watcher : PID) (reference : List Nat) (process : ProcessState) :
    ProcessState :=
  match process.exiting with
  | none => process.forget reference
  | some exiting =>
      { process with exiting := some { exiting with
          downs := Kernel.filter (fun down => !(down.1 == reference && down.2 == watcher)) exiting.downs } }

theorem ProcessState.forgetFrom_live {process : ProcessState} (live : process.exiting = none) (watcher : PID)
    (reference : List Nat) : process.forgetFrom watcher reference = process.forget reference := by
  unfold ProcessState.forgetFrom; rw [live]

/-- Forgetting a monitor only drops queued signals, monitors and `DOWN`s to send. -/
theorem ProcessState.forgetFrom_keeps (watcher : PID) (reference : List Nat) (process : ProcessState) :
    (∀ entry ∈ (process.forgetFrom watcher reference).queue, entry ∈ process.queue) ∧
      (process.forgetFrom watcher reference).exiting.isSome = process.exiting.isSome ∧
      (process.forgetFrom watcher reference).links = process.links ∧
      (process.forgetFrom watcher reference).children = process.children ∧
      (process.forgetFrom watcher reference).monitoring = process.monitoring ∧
      (process.forgetFrom watcher reference).refCounter = process.refCounter ∧
      (process.forgetFrom watcher reference).trapExit = process.trapExit ∧
      (process.forgetFrom watcher reference).parked = process.parked ∧
      (process.forgetFrom watcher reference).mailbox = process.mailbox ∧
      (process.forgetFrom watcher reference).recorded = process.recorded := by
  cases exiting : process.exiting with
  | none =>
    rw [ProcessState.forgetFrom_live exiting, ProcessState.forget_live exiting]
    refine ⟨fun entry mem => ?_, by simp [exiting], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [Kernel.filter_eq, List.mem_filter] at mem
    exact mem.1
  | some _ =>
    unfold ProcessState.forgetFrom; rw [exiting]
    exact ⟨fun _ mem => mem, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ProcessState.forgetFrom_exiting_none (watcher : PID) (reference : List Nat) (process : ProcessState) :
    (process.forgetFrom watcher reference).exiting = none ↔ process.exiting = none := by
  unfold ProcessState.forgetFrom
  split <;> rename_i exiting
  · rw [ProcessState.forget_live exiting]
  · simp [exiting]

/-- The target of a monitor forgets it, once its watcher demonitors it. -/
@[expose] def State.forgetMonitor (state : State) (watcher : PID) (target : Option PID) (reference : List Nat) :
    State :=
  match target with
  | some target => if target == watcher then state else state.modify target (·.forgetFrom watcher reference)
  | none => state

/-- What holds of a state, and of it with any record forgetting a monitor,
holds after a target forgets a monitor. -/
theorem State.forgetMonitor_cases {holds : State → Prop} {state : State} (watcher : PID)
    (target : Option PID) (reference : List Nat) (base : holds state)
    (modified : ∀ target, holds (state.modify target (·.forgetFrom watcher reference))) :
    holds (state.forgetMonitor watcher target reference) := by
  unfold State.forgetMonitor
  cases target with
  | none => exact base
  | some target =>
    dsimp only
    split
    · exact base
    · exact modified target

/-- Answer a request from a process. -/
@[expose] def State.request (state : State) (processId : PID) (next : Term → Result β) :
    Request → Answer β
  | .monitor target alias =>
      let (reference, state) := state.allocate processId
      if target = processId then .reply (.reference reference) state else
      let state := (state.unpark processId).modify processId fun process =>
        { process with
          monitoring := Kernel.append process.monitoring [(reference, target)]
          aliases := if alias then Kernel.append process.aliases [reference] else process.aliases
          parked := some (target, reference) }
      .reply (.reference reference) state
  | .demonitor reference flush info =>
      -- The target only sends a `DOWN` that this process drops, so no signal is
      -- needed, and the target forgets the monitor at once
      -- (`ProcessState.forgetFrom`), as it would once OTP's demonitor signal
      -- reaches it: a live target the monitor, or the signal starting it, and a
      -- target that ended the `DOWN` it would send, which this process drops. A
      -- parked monitor signal is never sent. An
      -- inactive monitor may have delivered its `DOWN`
      -- (`ProcessState.demonitor`). While the monitor's `DOWN` is queued, OTP may
      -- handle it at any time, which a reply telling whether the monitor was
      -- active, or a `DOWN` left in the mailbox without `flush`, tells.
      let process := state.process processId
      let active := Kernel.any process.monitoring (·.1 == reference)
      let state' := (state.modify processId (·.demonitor reference flush info)).forgetMonitor processId
        (process.monitorTarget reference) reference
      if (info || !flush) && process.downQueued reference then
        .continue (.error (Exception.exhaustedBy
          "a demonitor that tells whether its monitor's DOWN was handled, while it may be, is not modeled")) state'
      else .reply (.atom (if info && !active then "false" else "true")) state'
  | .link target =>
      if target = processId then .reply (.atom "true") state else
      let process := state.process processId
      -- OTP finds no exiting target before looking at the links (link_opt in
      -- bif.c), so this also covers a link whose exit was applied as it was sent.
      if !state.running target && !process.trapExit then .reply (.atom "noproc") state else
      match Kernel.lookup target process.links with
      | some none => .reply (.atom "true") state
      | _ =>
          let state := state.modify processId fun process =>
            { process with links := Kernel.append (Kernel.filter (·.1 != target) process.links) [(target, none)] }
          .reply (.atom "true") (state.send processId target .link)
  | .unlink target =>
      if target = processId then .reply (.atom "true") state else
      let process := state.process processId
      match Kernel.lookup target process.links with
      | some none =>
          let id := process.unlinks + 1
          let state := state.modify processId fun process =>
            { process with
              unlinks := id
              links := Kernel.map (fun link => if link.1 == target then (link.1, some id) else link) process.links }
          .reply (.atom "true") (state.send processId target (.unlink id))
      | _ => .reply (.atom "true") state
  | .exit target reason quirk =>
      if target != processId then .reply (.atom "true") (state.send processId target (.exit reason false false))
      else if quirk && (isKill reason || !(state.process processId).trapExit) then
        .wait .exit (state.send processId processId (.exit reason false true))
      else .reply (.atom "true") (state.send processId processId (.exit reason false false))
  | .trapExit enabled =>
      let process := state.process processId
      if enabled && !process.eagerExits.isEmpty then .continue (.error .exhausted) state else
      .reply (.atom (if process.trapExit then "true" else "false"))
        (state.modify processId fun process => { process with trapExit := enabled })
  | .alive target =>
      -- OTP replies `true` at once, leaving a monitor parked for the target,
      -- when the target has no signals queued, and otherwise sends the request
      -- after the parked monitor (is_process_alive_1 in erl_bif_info.c). Here
      -- the target always handles the request, ahead of a parked monitor: the
      -- target may handle its queue first, and the parked monitor may be sent
      -- before the request, so no step reads whether a queue is empty.
      if target = processId then .reply (.atom "true") state
      else if state.alive target then .wait (.reply target) (state.enqueue processId target .isAlive)
      else .wait (.flush (.atom "false")) (state.enqueue processId processId .flush)
  | .processInfo target =>
      -- OTP reads an idle target without signaling it, then handles the
      -- signals from it, and otherwise sends the request after a monitor
      -- parked for it, as `is_process_alive/1` does; it finds no dead target
      -- without handling any signal (process_info_bif in erl_bif_info.c).
      if target = processId then .reply (.atom "true") state
      else if state.alive target then .wait (.reply target) (state.enqueue processId target .isAlive)
      else .reply (.atom "false") state
  | .sendAlias alias message =>
      .reply message (state.send processId alias.dropLast (.aliasMessage alias message))
  | .startTimer destination message duration =>
      -- OTP destroys a timer for a process that is exiting at once.
      let (reference, state) := state.allocate processId
      .reply (.reference reference) (if state.running destination then
        { state with timers := SortBy.insert (·.reference) refBefore { reference, destination, message, duration } state.timers }
        else state)
  | .cancelTimer reference =>
      -- Only a timer yet to fire is canceled. It reports the milliseconds left,
      -- from the time elapsed when it is canceled. Once it fired, its message
      -- may still be queued.
      match Kernel.find? (·.reference == reference) state.timers with
      | some timer =>
          let process := state.process processId
          .reply (.integer (timer.duration - state.elapsed processId process.cancels))
            ({ state with timers := Kernel.filter (·.reference != reference) state.timers
                          timerCanceled := true }.modify
              processId fun process => { process with cancels := process.cancels + 1 })
      | none => .reply (.atom "false") state
  | .dropTimer reference =>
      .reply (.atom "ok") { state with timers := Kernel.filter (·.reference != reference) state.timers }
  | .persistentGet key =>
      .reply (match state.persistent.lookup key with
        | some value => .cons value .nil
        | none => .nil) state
  | .persistentPut key value new =>
      -- OTP's updates take turns (try_seize_update_permission in
      -- erl_bif_persistent.c). Storing the same value, or failing `put_new`,
      -- returns without staging.
      if state.persistent.staged.isSome then .suspended else
      match state.persistent.lookup key with
      | some stored =>
          if Term.equalExact (Term.fuel value stored) value stored then .reply (.atom "ok") state
          else if new then .reply (.atom "badarg") state
          else state.stage processId key (some value) next (.atom "ok")
      | none => state.stage processId key (some value) next (.atom "ok")
  | .persistentErase key =>
      if state.persistent.staged.isSome then .suspended else
      match state.persistent.lookup key with
      | some _ => state.stage processId key none next (.atom "true")
      | none => .reply (.atom "false") state
  | .persistentAwait =>
      match state.persistent.staged with
      | some update => if update.owner == processId then .suspended else .reply (.atom "ok") state
      | none => .reply (.atom "ok") state
  | .atomicsNew signed size =>
      let (reference, state) := state.allocate processId
      .reply (.reference reference)
        { state with atomics := SortBy.insert (·.reference) refBefore { reference, signed, size } state.atomics }
  | .atomics reference op =>
      match Kernel.find? (·.reference == reference) state.atomics with
      | some array =>
          match array.apply op with
          | some (reply, some cells) =>
              .reply (.cons reply .nil) { state with atomics := Kernel.map (fun other =>
                if other.reference == reference then { other with cells } else other) state.atomics }
          | some (reply, none) => .reply (.cons reply .nil) state
          | none => .reply .nil state
      | none => .reply .nil state
  | .etsNew name type access heir =>
      let (reference, state) := state.allocate processId
      .reply (.reference reference) { state with
        tables := SortBy.insert (·.reference) refBefore { reference, owner := processId, name, type, access, heir }
          state.tables }
  | .ets reference op =>
      match Kernel.find? (·.reference == reference) state.tables with
      | some table =>
          match table.apply processId op with
          | some (reply, some objects) =>
              .reply (.cons reply .nil) { state with tables := Kernel.map (fun other =>
                if other.reference == reference then { other with objects } else other) state.tables }
          | some (reply, none) =>
              match op with
              | .drop =>
                  .reply (.cons reply .nil) { state with tables := Kernel.filter (·.reference != reference) state.tables }
              | .protect access heir =>
                  .reply (.cons reply .nil) { state with tables := Kernel.map (fun other =>
                    if other.reference == reference then other.setopts access heir else other) state.tables }
              | _ => .reply (.cons reply .nil) state
          | none => .reply .nil state
      | none => .reply .nil state
  | .etsGiveAway reference target gift =>
      -- OTP finds no target that is exiting (`erts_pid2proc`), changes the
      -- owner and queues the message while it holds the target's lock, and
      -- sends the message as any other from the requester, after a monitor
      -- signal parked for the target (`send_ets_transfer_message`).
      match Kernel.find? (·.reference == reference) state.tables with
      | some table =>
          if table.owner == processId && target != processId && state.running target then
            .reply (.cons (.atom "true") .nil)
              ({ state with tables := Kernel.map (fun other : Table =>
                  if other.reference == reference then { other with owner := target } else other) state.tables }.send
                processId target (.message (Table.transfer reference processId gift)))
          else .reply .nil state
      | none => .reply .nil state
  | .record recorded =>
      .reply (.atom "ok") (state.modify processId fun process => { process with recorded := some recorded })
  -- The process then continues with each value as a step of its own (`Task.choices`).
  | .choose domain => .wait (.choose domain) state
  | .iterate _ argument => .reply argument state

/-- The runtime of a single process continuing from its environment, with the
time elapsed when timers are canceled. -/
@[expose] def State.initial (env : Environment) (elapsed : PID → Nat → Nat := fun _ _ => 0) :
    State :=
  { processes := [(env.currentPid, { pdict := env.pdict, recorded := env.recorded, refCounter := env.refCounter })],
    elapsed }

/-- Spawn a child, linking or monitoring it in the same step. The link replaces
any entry the parent has for the child's PID, which only a program naming that
PID before it exists can have made. -/
@[expose] def State.spawnWith (state : State) (processId : PID) (options : SpawnOptions) :
    PID × State :=
  let process := state.process processId
  let child := Kernel.append processId [process.children + 1]
  let state := (state.set processId { process with children := process.children + 1 }).set child
    { senders := options.senders }
  let state := if options.link then
      (state.modify processId fun process =>
        { process with links := Kernel.append (Kernel.filter (·.1 != child) process.links) [(child, none)] }).modify
          child fun other =>
          { other with links := [(processId, none)] }
    else state
  let state := if options.monitor then
      let (reference, state) := state.allocate processId
      (state.modify processId fun process =>
        { process with monitoring := Kernel.append process.monitoring [(reference, child)] }).modify child
          fun other => { other with monitors := [(reference, processId)] }
    else state
  (child, state)

/-- The first timer of each reference, skipping references already seen. -/
@[expose] def firstOfEach (seen : List (List Nat)) : List Timer → List Timer
  | [] => []
  | timer :: rest =>
      if Kernel.contains seen timer.reference then firstOfEach seen rest
      else timer :: firstOfEach (timer.reference :: seen) rest

/-- The timers that can fire: the first of each reference. -/
@[expose] def State.firing (state : State) : List Timer := firstOfEach [] state.timers

/-- Fire a timer: its message is queued from `clock`. -/
@[expose] def State.fire (state : State) (timer : Timer) : State :=
  { state with timers := Kernel.filter (·.reference != timer.reference) state.timers }.enqueue clock
    timer.destination (.message timer.message)

/-- Select the oldest matching message, preserving all unmatched messages.
Returns the message, the selector's bindings, and the remaining mailbox. -/
@[expose] def selectMessage (select : Sender → Term → Option β) :
    List Mail → Option (Mail × β × List Mail)
  | [] => none
  | message :: rest =>
      match select message.1 message.2 with
      | some value => some (message, value, rest)
      | none => (selectMessage select rest).map fun (selected, value, remaining) =>
          (selected, value, message :: remaining)

/-! ### Steps -/

/-- The loop a process repeats (`Request.iterate`). A process may start one
(`top`), with as many turns as its request's fuel gives, or as the run sets.
Laws over any number of turns set them for each number, as the run
holds them and the program does not. Once started, each turn continues with the
loop's first continuation, counting the turns left down (`turns`), which a
check compares as data, with the argument the turn started from, which a law
reads as the process's state. A process spawned while another loops continues each
turn with its request's continuation (`within`), so that runs still end however
processes spawn while looping, and its turns are those of its request's fuel. -/
inductive Loop (β : Type) : Type 1 where
  | top (turns : Option Nat := none)
  | turns (remaining : Nat) (body : Term → Result β) (argument : Term)
  | within (remaining : Option Nat)

/-- A live process. The root returns the run's value; spawned children return
terms nobody observes. `finish` reports how a result reaches the run's outcome.
A process inside a request that waits has no steps of its own until a signal
it handles resumes it, or, waiting for a value to choose, until it continues
with one (`Task.choices`). -/
structure Task (α : Type) : Type 1 where
  {β : Type}
  computation : Result β
  finish : Except Exception β → Option (Except Exception α)
  wait : Option (Wait × (Term → Result β)) := none
  /-- The loop the process repeats, as `Request.iterate` starts and continues it. -/
  loop : Loop β := .top

/-- The process that started the run. -/
@[expose] def Task.root (computation : Result α) (turns : Option Nat := none) : Task α :=
  ⟨computation, some, none, .top turns⟩

/-- A spawned process, whose result is discarded, and which may start a loop
unless its parent loops. -/
@[expose] def Task.child (computation : Result Term) (loop : Loop Term := .top) : Task α :=
  ⟨computation, fun _ => none, none, loop⟩

/-- What a loop that ran out of turns continues with: it waits forever, for a
choice from no values. Running out of turns does not fail a run: the run is a
prefix of one with more turns, in which the process has not taken its next turn
yet, so exhaustion keeps meaning that a process failed to return. -/
@[expose] def Loop.idle : Result β := .request (.choose []) fun _ => .error .exhausted

/-- Whether a process waits forever, as a loop out of turns does
(`Loop.idle`): it waits for a choice from no values. -/
@[expose] def Task.idle (task : Task α) : Bool :=
  match task.wait with
  | some (.choose [], _) => true
  | _ => false

/-- Whether a server waits in its loop: for its next message, in the receive
its loop waits in between messages (`ReceiveTimeout.loop`), or, its loop out of
turns, forever (`Loop.idle`), including as it is about to start waiting, which
a process below one in its loop may be (`Lynx.Concurrent.Kernel.TaskBelow`). A server
waiting anywhere else, as in a callback, is stuck outside its loop. -/
@[expose] def Task.inLoop (task : Task α) : Bool :=
  match task.wait, task.computation with
  | none, .receive .loop _ _ => true
  | none, .request (.choose []) _ => true
  | some (.choose [], _), _ => true
  | _, _ => false

/-- What a process continues with once a request returns a value: its
continuation, or for `Request.iterate`, its loop's next turn, with the
request's argument, counting turns down, until a turn past the last waits
forever (`Loop.idle`). Turns never see the count, so a loop with more turns
left goes on as one with fewer does. A process spawned in a loop continues with
its continuation each turn, counting turns as well. -/
@[expose] def Loop.continue (loop : Loop β) (query : Request) (next : Term → Result β) (value : Term) :
    Result β × Loop β :=
  match query with
  | .iterate fuel argument =>
    match loop with
    | .top chosen => (next argument, .turns (chosen.getD fuel) next argument)
    | .turns (remaining + 1) body _ => (body argument, .turns remaining body argument)
    | .turns 0 body _ => (Loop.idle, .turns 0 body argument)
    | .within none => (next argument, .within (some fuel))
    | .within (some (remaining + 1)) => (next argument, .within (some remaining))
    | .within (some 0) => (Loop.idle, .within (some 0))
  | _ => (next value, loop)

/-- The argument the turn a loop is in started from (`Loop.turns`), if it
started one. -/
@[expose] def Loop.argument : Loop β → Option Term
  | .turns _ _ argument => some argument
  | _ => none

/-- Whether a process spawned in another's turn takes its last turn, after
which it waits forever (`Loop.idle`). Such a process counts its turns from the
fuel its request gives, whatever turns the run sets (`Loop.top`), so laws over
any number of turns reject it rather than let it wait forever. -/
@[expose] def Loop.spent : Loop β → Bool
  | .within (some 0) => true
  | _ => false

/-- The loop state of a process spawned by a process in a loop state. -/
@[expose] def Loop.child : Loop β → Loop Term
  | .top chosen => .top chosen
  | _ => .within none

/-- What a step does, as observed in a trace. -/
inductive _root_.Lynx.Concurrent.Event where
  /-- Read or replace the environment without a process request. -/
  | internal : PID → Event
  /-- The parent spawns a child with the given PID. -/
  | spawn (parent child : PID) : Event
  /-- Send a message to the receiver's queue. -/
  | send (sender receiver : PID) (message : Term) : Event
  /-- Consume a message from the process's own mailbox, with who sent it, as
  the process sees it. -/
  | receive (receiver : PID) (sender : Sender) (message : Term) : Event
  /-- A receive with a zero or positive timeout resumes without a message. -/
  | timeout : PID → Event
  /-- The process returns, raises, acts on an exit signal, or does not
  return, with its exit reason. -/
  | exit (processId : PID) (reason : Term) : Event
  /-- The scheduler answers a request about other processes, or the process
  starts waiting (`reply` is `none`), or continues with the value it chose
  (`Request.choose`). -/
  | request (processId : PID) (query : Request) (reply : Option Term) : Event
  /-- A process handles the oldest signal of its queue. -/
  | handle (receiver : PID) (entry : Entry) : Event
  /-- A process that ended sends its next exit signal or `DOWN`, or answers
  its queued requests and leaves. -/
  | phase : PID → Event
  /-- A parked monitor signal is sent. -/
  | unpark : PID → Event
  /-- A process monitors a process, with an alias or not, getting the
  monitor's reference, and sends it a message right after, as one step
  (`State.fusedSend`). -/
  | monitorSend (sender receiver : PID) (alias : Bool) (reference message : Term) : Event
  /-- A timer fires, so its message is queued. -/
  | fire (reference : List Nat) : Event
  /-- The persistent term update a process staged becomes visible. -/
  | commit (owner : PID) : Event
deriving Repr

/-- One possible step of one process, and the processes that replace it. -/
structure Transition (α : Type) : Type 1 where
  event : Event
  state : State
  /-- Empty when the process ends; otherwise its continuation, followed by
  any process it spawned. -/
  tasks : List (PID × Task α)
  /-- The root's result, when the root ends. -/
  finished : Option (Except Exception α) := none
  /-- The process did not return, so the run's outcome is `Exception.exhausted`. -/
  exhausted : Bool := false

/-- Publish the state a process recorded (`ProcessState.recorded`), if any. -/
@[expose] def State.publishRecorded (state : State) (processId : PID) (recorded : Option Term) : State :=
  match recorded with
  | some recorded => state.publish processId recorded
  | none => state

/-- A process ends with a reason, which reaches the run's outcome when it is
the root. -/
@[expose] def Task.ended {γ : Type} (finish : Except Exception γ → Option (Except Exception α))
    (event : Event) (state : State) (processId : PID) (reason : Term) (result : Except Exception γ) :
    Transition α :=
  { event, state := state.stop processId reason, tasks := [], finished := finish result }

/-- A process returns or raises, ending with a reason (`Task.ended`). The state
it recorded is published as it ends, as its record does not outlive it. A
process an exit signal ends publishes nothing: its own steps, such as
recording a state, could otherwise race with the signal. -/
@[expose] def Task.returned {γ : Type} (finish : Except Exception γ → Option (Except Exception α))
    (event : Event) (state : State) (processId : PID) (reason : Term) (result : Except Exception γ) :
    Transition α :=
  { Task.ended finish event state processId reason result with
    state := (state.stop processId reason).publishRecorded processId (state.process processId).recorded }

/-- What a process's read of its own environment continues with: a write of
its environment right after the read is taken with it, as one step
(`Task.own`), and anything else is left for a step of its own. -/
@[expose] def State.read (state : State) (processId : PID) : Result β → State × Result β
  | .set updated next => (state.store processId updated, next)
  | continued => (state, continued)

/-- What a read continues with past the write right after it, if any
(`State.read`), whatever the state. -/
@[expose] def pastWrite : Result β → Result β
  | .set _ next => next
  | continued => continued

/-- A read continues past the write right after it. -/
theorem State.read_snd_eq (state : State) (processId : PID) (computation : Result β) :
    (state.read processId computation).2 = pastWrite computation := by
  cases computation <;> rfl

/-- A read takes a write right after it, or continues as it is from every state. -/
theorem State.read_cases (computation : Result β) :
    (∃ updated next, computation = .set updated next) ∨
    ∀ (state : State) processId, state.read processId computation = (state, computation) := by
  cases computation <;> first | exact .inl ⟨_, _, rfl⟩ | exact .inr fun _ _ => rfl

/-- What holds of a state, and of it with any environment stored, holds of it
after a read. -/
theorem State.read_fst {P : State → Prop} {state : State} {processId : PID} (computation : Result β)
    (kept : P state) (stored : ∀ env, P (state.store processId env)) : P (state.read processId computation).1 := by
  cases computation <;> first | exact kept | exact stored _

/-- What a monitor request continues with when the process sends a message to
the monitored process right after: whether the monitor has an alias, the
target, the message, and the computation after the send. The monitor and the
send are then one step (`Task.own`), as OTP flushes the monitor signal it
parks with the next signal to the same process (`prepend_pending_sig_maybe` in
`erl_message.c`), so that both arrive together.

This loses no run. While its signal is parked, the monitor only changes the
process's own record, which no step of another process reads, so every such
step commutes with it. A step of the process itself in between handles a
signal: ending the process drops the parked signal and forgets the monitor, as
if it had ended before monitoring, and answering the target (`is_process_alive`,
`unlink`) sends the monitor signal first. Sending the parked signal alone in
between (`Event.unpark`), as OTP does when it schedules the process out, only
lets the target handle it ahead of signals other processes send it before the
message, which is observed only once the target ends, as below. Any run where
the target handles the monitor signal before the message is matched by one
taking both just before the target handles the message, or before the step or
signal that ends it if it never does: queues are handled in order, a timeout
needs no awaited signal queued, and the target's handling of the monitor signal
is observed only once it ends. A monitor signal parked before is sent as the monitor
is requested, so a process with one does not fuse its monitor: another process
may signal its target, and the target of the new monitor, between the two
signals. A monitor of the process itself parks nothing, so there is nothing to
take along. -/
@[expose] def State.fusedSend (state : State) (processId : PID) :
    Request → Result β → Option (Bool × PID × Term × Result β)
  | .monitor target alias, .send destination message next =>
      if destination == target && !(target == processId) && (state.process processId).parked.isNone then
        some (alias, target, message, next)
      else none
  | _, _ => none

/-- Whether a monitor is taken with the send after it reads of the state only
whether the process has a monitor signal parked. -/
theorem State.fusedSend_congr {state state' : State} {processId : PID}
    (parked : (state.process processId).parked.isNone = (state'.process processId).parked.isNone)
    (query : Request) (computation : Result β) :
    state.fusedSend processId query computation = state'.fusedSend processId query computation := by
  unfold State.fusedSend
  split <;> simp only [parked]

/-- A monitor taken with the send after it, to a process other than its own,
while it has no monitor signal parked. -/
theorem State.fusedSend_eq_some {state : State} {processId : PID} {query : Request}
    {computation : Result β} {alias : Bool} {target : PID} {message : Term} {rest : Result β}
    (fused : state.fusedSend processId query computation = some (alias, target, message, rest)) :
    query = .monitor target alias ∧ computation = .send target message rest ∧ target ≠ processId ∧
      (state.process processId).parked = none := by
  unfold State.fusedSend at fused
  split at fused
  · split at fused
    · rename_i holds
      simp only [Option.some.injEq, Prod.mk.injEq] at fused
      obtain ⟨rfl, rfl, rfl, rfl⟩ := fused
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne,
        Option.isNone_iff_eq_none] at holds
      obtain ⟨⟨rfl, other⟩, parked⟩ := holds
      exact ⟨rfl, rfl, other, parked⟩
    · simp at fused
  · simp at fused

/-- A monitor replies the reference its process allocates next. -/
theorem State.request_monitor (state : State) (processId : PID) (next : Term → Result β) (target : PID)
    (alias : Bool) : ∃ replied, state.request processId next (.monitor target alias) =
      .reply (.reference (Kernel.append processId [(state.process processId).refCounter + 1])) replied := by
  simp only [State.request, State.allocate]
  split <;> exact ⟨_, rfl⟩

/-- Whether a request is taken with the send after it reads its reply only
through the reference a monitor allocates. -/
theorem State.fusedSend_reply {state replied : State} {processId : PID} {next : Term → Result β}
    {query : Request} {value : Term} (found : state.request processId next query = .reply value replied)
    (computation : Term → Result γ) :
    state.fusedSend processId query
        (computation (.reference (Kernel.append processId [(state.process processId).refCounter + 1]))) =
      state.fusedSend processId query (computation value) := by
  cases query
  case monitor target alias =>
    obtain ⟨replied', found'⟩ := State.request_monitor state processId next target alias
    rw [found] at found'
    cases found'
    rfl
  all_goals rfl

/-- Whether a request is taken with the send after it does not depend on the
loop the process continues, as only a monitor is, which takes no turn. -/
theorem State.fusedSend_continue (state : State) (processId : PID) (query : Request) (loop : Loop β)
    (next : Term → Result β) (value : Term) :
    state.fusedSend processId query (loop.continue query next value).1 =
      state.fusedSend processId query (next value) := by
  cases query <;> rfl

/-- What a computation continues with past a send it starts with. -/
@[expose] def pastSend : Result β → Result β
  | .send _ _ next => next
  | continued => continued

/-- The steps of a process itself: none while blocked, waiting, including for
the value it chooses (`Task.choices`), or suspended, one otherwise. A receive
without a match and with a timeout steps by timing out,
only with nothing left to handle (`State.awaitedEntry`), which it handles
first. A positive timeout starts once the process waits after handling its
queue, and what is queued after it starts can be taken as queued after it
expires, as sending to a process does not observe whether its timer expired.
Waiting schedules the process out, which sends its parked monitor signal
(`wait` in msg_instrs.tab), so a positive timeout sends it as it expires,
while `after 0` returns without waiting.
A read of the process's own environment takes the write right after it along
(`State.read`), as nothing else observes the environment in between, and a
monitor takes the message to its target right after it along
(`State.fusedSend`). -/
@[expose] def Task.own (state : State) (processId : PID) : Task α → List (Transition α)
  | ⟨_, _, some _, _⟩ => []
  | ⟨computation, finish, none, loop⟩ =>
    let view := state.view processId
    let process := state.process processId
    let proceed (event : Event) (state : State) (next : Result _) : Transition α :=
      { event, state, tasks := [(processId, ⟨next, finish, none, loop⟩)] }
    match computation with
    | .error .exhausted =>
        [{ event := .exit processId (.atom "exhausted"), state := state.remove processId
           tasks := [], exhausted := true }]
    | .ok value => [Task.returned finish (.exit processId (.atom "normal")) state processId
        (.atom "normal") (.ok value)]
    | .error exception => [Task.returned finish (.exit processId (exitReason exception)) state processId
        (exitReason exception) (.error exception)]
    | .get next =>
        let read := state.read processId (next view)
        [proceed (.internal processId) read.1 read.2]
    | .set updated next => [proceed (.internal processId) (state.store processId updated) next]
    | Result.schedule options child next =>
        let (childPid, spawned) := state.spawnWith processId options
        [{ event := .spawn processId childPid, state := spawned
           tasks := [(processId, ⟨next childPid, finish, none, loop⟩), (childPid, Task.child child loop.child)] }]
    | .send destination message next =>
        [proceed (.send processId destination message) (state.send processId destination (.message message))
          next]
    | .receive timeout select next =>
        match selectMessage (select view) process.mailbox with
        | some (message, value, remaining) =>
            [proceed (.receive processId message.1 message.2)
              (state.modify processId fun process => { process with mailbox := remaining })
              (next (some value))]
        | none =>
            let timedOut (state : State) := proceed (.timeout processId) state (next none)
            match timeout with
            | .infinity | .loop => []
            | .immediate => if Kernel.any process.queue (state.awaitedEntry processId) then [] else [timedOut state]
            | .finite => if Kernel.any process.queue (state.awaitedEntry processId) then []
                else [timedOut (state.unpark processId)]
    | .request query next =>
        match state.request processId next query with
        | .reply value replied =>
            let continued := loop.continue query next value
            match state.fusedSend processId query continued.1 with
            | some (alias, target, message, rest) =>
                [{ event := .monitorSend processId target alias value message
                   state := replied.send processId target (.message message)
                   tasks := [(processId, ⟨rest, finish, none, continued.2⟩)] }]
            | none =>
                [{ event := .request processId query (some value), state := replied,
                   tasks := [(processId, ⟨continued.1, finish, none, continued.2⟩)] }]
        | .continue computation state => [proceed (.request processId query none) state computation]
        | .wait wait state =>
            [{ event := .request processId query none, state
               tasks := [(processId, ⟨computation, finish, some (wait, next), loop⟩)] }]
        | .suspended => []

/-- How a process acts on an exit signal: the state, and the reason it exits
with, if any. A link exit signal only acts while the link exists and is not
being removed. A process trapping exits receives the signal as an `EXIT`
message, unless it cannot be trapped. Otherwise it exits, ignoring the reason
`normal` unless the signal is its own `exit/2`. -/
@[expose] def State.exitSignal (state : State) (target source : PID) (reason : Term) (linked : Bool)
    (normalKills : Bool) : State × Option Term :=
  let process := state.process target
  let link := Kernel.lookup source process.links
  if linked && link.isNone then (state, none) else
  let state := if linked then
      state.modify target fun process => { process with links := Kernel.filter (·.1 != source) process.links }
    else state
  if linked && link != some none then (state, none)
  else if process.trapExit && !(!linked && isKill reason) then
    (state.append target source (.tuple #[.atom "EXIT", .pid source, reason]), none)
  else if isNormal reason && !normalKills then (state, none)
  else (state, some (if !linked && isKill reason then .atom "killed" else reason))

/-- The process handles the oldest signal of its queue: its new state, the
value it resumes with if it was waiting for it, and the reason it exits with, if any. -/
@[expose] def State.handle (state : State) (processId : PID) (waiting : Option Wait) (entry : Entry) :
    State × Option Term × Option Term :=
  let process := state.process processId
  let source := entry.source
  match entry.signal with
  | .message message => (state.append processId source message, none, none)
  | .aliasMessage alias message =>
      (if Kernel.contains process.aliases alias then state.append processId source message else state,
        none, none)
  | .exit reason linked normalKills =>
      let (state, exits) := state.exitSignal processId source reason linked normalKills
      (state, none, exits)
  | .link =>
      (if (Kernel.lookup source process.links).isSome then state
        else state.modify processId fun process =>
          { process with links := Kernel.append process.links [(source, none)] }, none, none)
  | .unlink id =>
      let state := if Kernel.lookup source process.links == some none then
          state.modify processId fun process =>
            { process with links := Kernel.filter (·.1 != source) process.links }
        else state
      (state.send processId source (.unlinkAck id), none, none)
  | .unlinkAck id =>
      -- Only the link being removed goes, which a link made again since keeps.
      (if Kernel.lookup source process.links == some (some id) then
        state.modify processId fun process =>
          { process with links := Kernel.filter (fun link => !(link.1 == source && link.2 == some id)) process.links }
        else state, none, none)
  | .monitor reference =>
      (state.modify processId fun process =>
        { process with monitors := Kernel.append process.monitors [(reference, source)] }, none, none)
  | .down reference reason => (state.down processId source reference reason, none, none)
  | .isAlive => (state.send processId source (.reply (.atom "true")), none, none)
  | .reply value =>
      match waiting with
      | some (.reply expected) => (state, if expected == source then some value else none, none)
      | _ => (state, none, none)
  | .flush =>
      match waiting with
      | some (.flush value) => (state, some value, none)
      | _ => (state, none, none)

/-- The process handles the oldest signal of its queue. -/
@[expose] def Task.handle (state : State) (processId : PID) (task : Task α) : List (Transition α) :=
  let process := state.process processId
  match process.queue with
  | [] => []
  | entry :: rest =>
    let (handled, resumed, exits) :=
      (state.set processId { process with queue := rest }).handle processId (task.wait.map (·.1)) entry
    let event := Event.handle processId entry
    match exits with
    | some reason => [Task.ended task.finish event handled processId reason (.error (.exit reason))]
    | none =>
      match resumed, task with
      | some value, ⟨_, finish, some (_, next), loop⟩ =>
          [{ event, state := handled, tasks := [(processId, ⟨next value, finish, none, loop⟩)] }]
      | _, _ => [{ event, state := handled, tasks := [(processId, task)] }]

/-- The steps of a process choosing a value (`Request.choose`), one for each
value of the domain, in order. Choosing changes no state. They are read from
what the process waits for, which evaluating its computation is not needed for. -/
@[expose] def Task.choices (state : State) (processId : PID) : Task α → List (Transition α)
  | ⟨_, finish, some (.choose domain, next), loop⟩ =>
      Kernel.map (fun value => { event := .request processId (.choose domain) (some value), state
                                 tasks := [(processId, ⟨next value, finish, none, loop⟩)] }) domain
  | _ => []

/-- Whether a process waits for a signal: for anything but the value it chooses. -/
@[expose] def Task.waits (task : Task α) : Bool :=
  match task.wait with
  | some (.choose _, _) => false
  | some _ => true
  | none => false

/-- Every step of a process: its own, handling its oldest signal, and choosing a value. -/
@[expose] def Task.transitions (state : State) (processId : PID) (task : Task α) :
    List (Transition α) :=
  Kernel.append (Kernel.append (task.own state processId) (task.handle state processId))
    (task.choices state processId)

/-- Whether a computation starts with a process request, which hands it to the scheduler. -/
@[expose] def isRequest : Result α → Bool
  | Result.schedule .. | .send .. | .receive .. | .request .. => true
  | _ => false

/-- A state of a run. -/
inductive Config (α : Type) : Type 1 where
  /-- Before its first process request, a computation reads and replaces its
  environment directly. The run then starts with the time elapsed when timers
  are canceled, which can be any, and the turns of the loops processes start
  outside another's turn, if the run sets them (`Loop.top`). -/
  | start (env : Environment) (computation : Result α)
      (elapsed : PID → Nat → Nat := fun _ _ => 0) (turns : Option Nat := none)
  /-- Live processes in tree order, the root's result once it ends, and whether
  some process did not return. -/
  | running (state : State) (tasks : List (PID × Task α))
      (finished : Option (Except Exception α)) (exhausted : Bool)

/-- The configuration a process step leads to. A process that does not return
ends the run, which keeps no records, timers, persistent terms or result, as
nothing observes them. -/
@[expose] def Transition.apply (transition : Transition α) (before after : List (PID × Task α))
    (finished : Option (Except Exception α)) (exhausted : Bool) : Config α :=
  if transition.exhausted then .running { elapsed := transition.state.elapsed } [] none true
  else .running transition.state.normalize (Kernel.append (Kernel.append before transition.tasks) after)
    (transition.finished.orElse fun _ => finished) exhausted

/-- Every way to split a list around one element. -/
@[expose] def splits : List γ → List (List γ × γ × List γ)
  | [] => []
  | head :: rest => ([], head, rest) :: Kernel.map (fun (before, item, after) =>
      (head :: before, item, after)) (splits rest)

theorem mem_splits {before after : List γ} {item : γ} :
    (before, item, after) ∈ splits (before ++ item :: after) := by
  induction before with
  | nil => simp [splits]
  | cons head rest ih =>
    simp only [List.cons_append, splits, List.mem_cons, List.mem_map, Kernel.map_eq]
    exact .inr ⟨_, ih, rfl⟩

theorem eq_of_mem_splits {tasks before after : List γ} {item : γ}
    (mem : (before, item, after) ∈ splits tasks) : tasks = before ++ item :: after := by
  induction tasks generalizing before with
  | nil => simp [splits] at mem
  | cons head rest ih =>
    simp only [splits, List.mem_cons, Prod.mk.injEq, List.mem_map, Prod.exists,
        Kernel.map_eq] at mem
    rcases mem with ⟨rfl, rfl, rfl⟩ | ⟨before', item', after', mem, rfl, rfl, rfl⟩
    · rfl
    · simp [ih mem]

/-- Every step of a configuration, with its event: a step of a process, a
phase of a process that ended, a parked monitor signal sent, a timer firing,
or a staged persistent term update becoming visible, whether or not the
process that staged it is still alive. A run that a process did not return
from has none. -/
@[expose] def Config.successors : Config α → List (Event × Config α)
  | .start env computation elapsed turns =>
      match computation with
      | .get next => [(.internal env.currentPid, .start env (next env) elapsed turns)]
      | .set updated next => [(.internal env.currentPid, .start updated next elapsed turns)]
      | computation =>
          if isRequest computation then
            [(.internal env.currentPid, .running (State.initial env elapsed)
              [(env.currentPid, Task.root computation turns)] none false)]
          else []
  | .running _ _ _ true => []
  | .running state tasks finished false =>
      Kernel.append (Kernel.append (Kernel.append (Kernel.append
        (Kernel.flatMap (fun (before, (processId, task), after) =>
          Kernel.map (fun transition => (transition.event, transition.apply before after finished false))
            (task.transitions state processId)) (splits tasks))
        (Kernel.flatMap (fun (processId, _) =>
          Kernel.map (fun next => (.phase processId, .running next.normalize tasks finished false))
            (state.phases processId))
          state.processes))
        (Kernel.filterMap (fun (processId, _) =>
          (state.process processId).parked.map fun _ =>
            (.unpark processId, .running (state.unpark processId).normalize tasks finished false))
          tasks))
        (Kernel.map (fun timer =>
          (.fire timer.reference, .running (state.fire timer).normalize tasks finished false)) state.firing))
        (Kernel.map (fun update => (.commit update.owner, .running state.commit.normalize tasks finished false))
          state.persistent.staged.toList)

/-- A step of a configuration. -/
@[expose] def Step (first : Config α) (event : Event) (next : Config α) : Prop :=
  (event, next) ∈ first.successors

/-- Consecutive steps and the trace of their events. -/
inductive Run {α : Type} : Config α → List Event → Config α → Prop where
  | refl : Run config [] config
  | step : Step first event next → Run next events last → Run first (event :: events) last

/-- The outcome of a configuration without steps. -/
@[expose] def Config.outcome : Config α → Outcome α
  | .start _ (.ok value) _ _ => .ok value
  | .start _ (.error exception) _ _ => .error exception
  | .start .. => .deadlock
  | .running _ _ _ true => .error .exhausted
  | .running _ [] (some (.ok value)) false => .ok value
  | .running _ [] (some (.error exception)) false => .error exception
  | .running .. => .deadlock

/-- A configuration without steps, and its outcome: the root's result once
every process ended, `Exception.exhausted` once some process did not return,
and a deadlock otherwise. -/
inductive Terminal {α : Type} : Config α → Outcome α → Prop where
  | stuck (none : config.successors = []) : Terminal config config.outcome

theorem Terminal.successors_eq_nil {config : Config α} {outcome : Outcome α}
    (terminal : Terminal config outcome) : config.successors = [] := by
  cases terminal with
  | stuck none => exact none

theorem Terminal.outcome_eq {config : Config α} {outcome : Outcome α}
    (terminal : Terminal config outcome) : config.outcome = outcome := by
  cases terminal; rfl

/-- The events of some run of a computation from a fresh runtime, oldest
first, for some time elapsed before timers are canceled. Laws over every
point of every run (`Lynx.Servers.always`) are stated over them. -/
@[expose] def _root_.Lynx.Concurrent.Trace (computation : Result α) (events : List Event) : Prop :=
  ∃ elapsed last, Run (.start {} computation elapsed) events last

/-- An outcome some run of a computation from a fresh runtime ends with, for
some time elapsed before timers are canceled. Concurrent laws are stated over
them (`Lynx.concurrent`). -/
@[expose] def _root_.Lynx.Concurrent.Ends (computation : Result α) (outcome : Outcome α) : Prop :=
  ∃ elapsed events last, Run (.start {} computation elapsed) events last ∧ Terminal last outcome

/-- A property preserved by every step holds after every run. -/
theorem Run.invariant {invariant : Config α → Prop}
    (preserved : ∀ first event next, invariant first → Step first event next → invariant next)
    {first last : Config α} {events : List Event} (run : Run first events last)
    (initial : invariant first) : invariant last := by
  induction run with
  | refl => exact initial
  | step step _ ih => exact ih (preserved _ _ _ initial step)

/-- A configuration that ran out has no step. -/
theorem Step.not_exhausted {state : State} {tasks : List (PID × Task α)} {finished : Option (Except Exception α)}
    {event : Event} {next : Config α} : ¬Step (.running state tasks finished true) event next := by
  simp [Step, Config.successors]

/-- A step of a running configuration: a transition of one of its tasks, a
phase of a process that ended, a parked signal sent, a timer firing, or a
staged update made visible, with its event and the configuration it reaches. -/
theorem Step.running_cases {state : State} {tasks : List (PID × Task α)} {finished : Option (Except Exception α)}
    {event : Event} {next : Config α} (step : Step (.running state tasks finished false) event next) :
    (∃ before processId task after transition, (before, (processId, task), after) ∈ splits tasks ∧
      transition ∈ task.transitions state processId ∧ event = transition.event ∧
      next = transition.apply before after finished false) ∨
    (∃ processId process next', (processId, process) ∈ state.processes ∧ next' ∈ state.phases processId ∧
      event = .phase processId ∧ next = .running next'.normalize tasks finished false) ∨
    (∃ processId task parked, (processId, task) ∈ tasks ∧ (state.process processId).parked = some parked ∧
      event = .unpark processId ∧ next = .running (state.unpark processId).normalize tasks finished false) ∨
    (∃ timer, timer ∈ state.firing ∧ event = .fire timer.reference ∧
      next = .running (state.fire timer).normalize tasks finished false) ∨
    ∃ update, update ∈ state.persistent.staged.toList ∧ event = .commit update.owner ∧
      next = .running state.commit.normalize tasks finished false := by
  simp only [Step, Config.successors, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
    List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap, Prod.mk.injEq] at step
  rcases step with (((⟨⟨before, ⟨processId, task⟩, after⟩, inside, transition, mine, rfl, rfl⟩ |
    ⟨⟨processId, process⟩, found, next', phased, rfl, rfl⟩) | ⟨⟨processId, task⟩, found, unparked⟩) |
    ⟨timer, firing, rfl, rfl⟩) | ⟨update, staged, rfl, rfl⟩
  · exact .inl ⟨before, processId, task, after, transition, inside, mine, rfl, rfl⟩
  · exact .inr (.inl ⟨processId, process, next', found, phased, rfl, rfl⟩)
  · cases parked : (state.process processId).parked with
    | none => simp [parked] at unparked
    | some parked' =>
      simp only [parked, Option.map_some, Option.some.injEq, Prod.mk.injEq] at unparked
      obtain ⟨rfl, rfl⟩ := unparked
      exact .inr (.inr (.inl ⟨processId, task, parked', found, parked, rfl, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨timer, firing, rfl, rfl⟩)))
  · exact .inr (.inr (.inr (.inr ⟨update, staged, rfl, rfl⟩)))

private theorem Run.prefix {first last : Config α} {events extra : List Event}
    (run : Run first (events ++ extra) last) : ∃ middle, Run first events middle := by
  induction events generalizing first with
  | nil => exact ⟨_, .refl⟩
  | cons _ _ ih =>
    cases run with
    | step step rest =>
      obtain ⟨middle, before⟩ := ih rest
      exact ⟨middle, .step step before⟩

/-- The events of a trace up to any point are a trace too. -/
theorem _root_.Lynx.Concurrent.Trace.prefix {computation : Result α} {events extra : List Event}
    (trace : Trace computation (events ++ extra)) : Trace computation events :=
  let ⟨elapsed, _, run⟩ := trace
  let ⟨middle, before⟩ := Run.prefix run
  ⟨elapsed, middle, before⟩

end Lynx.Concurrent.Kernel
