module

public import Lynx.Concurrent.Traced
import all Lynx.Concurrent.Publishes

public section

/-! How many times a process receives a message: never more than events
delivered it. A step that sends a message delivers it once (`Event.Delivers`),
handling it moves it from a queue to a mailbox, and receiving it takes it from
the mailbox, so every copy received was delivered by an event of its own.
Messages the runtime makes rather than a process sends, `EXIT`, `DOWN` and
the `ETS-TRANSFER` of a table to its heir, are left out. -/

namespace Lynx.Concurrent.Always

open Lynx.Concurrent.Kernel

open Lynx

attribute [local instance high] Kernel.pidBEq

/-- Whether a message has the shape of one the runtime makes: an `EXIT` or
`DOWN` message, or the `ETS-TRANSFER` of a table, whose events are not the
sender's, or the acknowledgement `GenServer` sends a server's starter,
`{ack, Tag, Return}` or `{nack, Tag, Return}`, which the server's own code
does not send. A program's own messages of these shapes count as the
runtime's too. -/
@[expose] def RuntimeMade (message : Term) : Prop :=
  (∃ source reason, message = .tuple #[.atom "EXIT", .pid source, reason]) ∨
  (∃ reference source reason,
    message = .tuple #[.atom "DOWN", .reference reference, .atom "process", .pid source, reason]) ∨
  (∃ reference giver gift, message = Table.transfer reference giver gift) ∨
  ∃ kind tag returned, (kind = "ack" ∨ kind = "nack") ∧ message = .tuple #[.atom kind, tag, returned]

/-- Whether an event delivers to `target` a message `p` holds of: a send, a
monitor taken with a send, or a request that sends through an alias or
starts a timer. -/
@[expose] def _root_.Lynx.Concurrent.Event.delivering (p : Term → Bool) (target : PID) : Event → Bool
  | .send _ receiver message => decide (receiver = target) && p message
  | .monitorSend _ receiver _ _ message => decide (receiver = target) && p message
  | .request _ (.sendAlias alias message) (some _) => decide (alias.dropLast = target) && p message
  | .request _ (.startTimer destination message _) (some _) => decide (destination = target) && p message
  | _ => false

/-- Whether an event is `target` receiving a message `p` holds of. -/
@[expose] def _root_.Lynx.Concurrent.Event.receiving (p : Term → Bool) (target : PID) : Event → Bool
  | .receive receiver _ message => decide (receiver = target) && p message
  | _ => false

/-- How many messages `p` holds of a history delivers to `target`. -/
@[expose] def deliveredCount (p : Term → Bool) (target : PID) (history : List Event) : Nat :=
  history.countP (Event.delivering p target)

/-- How many messages `p` holds of `target` receives in a history. -/
@[expose] def receivedCount (p : Term → Bool) (target : PID) (history : List Event) : Nat :=
  history.countP (Event.receiving p target)

/-- Whether a signal carries a message `p` holds of. -/
private def _root_.Lynx.Concurrent.Signal.carries (p : Term → Bool) : Signal → Bool
  | .message sent => p sent
  | .aliasMessage _ sent => p sent
  | _ => false

/-- The copies of messages `p` holds of that a record keeps, queued or handled. -/
private def _root_.Lynx.Concurrent.Kernel.ProcessState.held (p : Term → Bool) (process : ProcessState) : Nat :=
  process.queue.countP (fun entry => entry.signal.carries p) + process.mailbox.countP (fun mail => p mail.2)

/-- The copies of messages `p` holds of that the records of `target` keep. -/
private def recordsHeld (p : Term → Bool) (records : List (PID × ProcessState)) (target : PID) : Nat :=
  ((records.filter (fun record => decide (record.1 = target))).map (·.2.held p)).sum

/-- The copies of messages `p` holds of on their way to `target`: kept by its
records, or by timers yet to fire. -/
private def _root_.Lynx.Concurrent.Kernel.State.pending (p : Term → Bool) (state : State) (target : PID) : Nat :=
  recordsHeld p state.processes target +
    state.timers.countP (fun timer => decide (timer.destination = target) && p timer.message)

/-! ### Records -/

variable {p : Term → Bool}

private theorem perm_insertSorted {β : Type} (processId : PID) (process : β) :
    ∀ records : List (PID × β), (insertSorted processId process records).Perm ((processId, process) :: records)
  | [] => .refl _
  | (other, record) :: rest => by
    unfold insertSorted
    split
    · exact .refl _
    · exact ((perm_insertSorted processId process rest).cons _).trans (.swap _ _ _)

private theorem recordsHeld_perm {records records' : List (PID × ProcessState)} (perm : records.Perm records')
    (target : PID) : recordsHeld p records target = recordsHeld p records' target := by
  unfold recordsHeld
  exact ((perm.filter _).map _).sum_nat

private theorem recordsHeld_cons (processId : PID) (process : ProcessState) (records : List (PID × ProcessState))
    (target : PID) : recordsHeld p ((processId, process) :: records) target =
      (if processId = target then process.held p else 0) + recordsHeld p records target := by
  unfold recordsHeld
  by_cases same : processId = target <;> simp [same]

private theorem recordsHeld_filter_ne (processId : PID) (records : List (PID × ProcessState)) (target : PID) :
    recordsHeld p (records.filter (fun record => record.1 != processId)) target =
      if processId = target then 0 else recordsHeld p records target := by
  unfold recordsHeld
  rw [List.filter_filter]
  by_cases same : processId = target
  · subst same
    have : ∀ record : PID × ProcessState, (decide (record.1 = processId) && record.1 != processId) = false := by
      intro record; by_cases equal : record.1 = processId <;> simp [equal]
    simp only [this, ↓reduceIte]
    induction records <;> simp_all
  · simp only [same, ↓reduceIte]
    congr 2
    apply List.filter_congr
    intro record _
    by_cases equal : record.1 = target
    · subst equal; simp [Ne.symm same]
    · simp [equal]

private theorem recordsHeld_insertRecord (processId : PID) (process : ProcessState)
    (records : List (PID × ProcessState)) (target : PID) :
    recordsHeld p (insertRecord processId process records) target =
      if processId = target then process.held p else recordsHeld p records target := by
  unfold insertRecord
  rw [Kernel.kernelInsertSorted_eq, recordsHeld_perm (perm_insertSorted _ _ _), recordsHeld_cons, Kernel.filter_eq,
    recordsHeld_filter_ne]
  by_cases same : processId = target <;> simp [same]

private theorem held_le_recordsHeld {records : List (PID × ProcessState)} {target : PID} {process : ProcessState}
    (found : records.lookup target = some process) : process.held p ≤ recordsHeld p records target := by
  induction records with
  | nil => cases found
  | cons record rest ih =>
    obtain ⟨processId, process'⟩ := record
    rw [recordsHeld_cons]
    simp only [List.lookup_cons] at found
    by_cases same : target = processId
    · subst same
      simp only [beq_self_eq_true] at found
      cases found
      simp
    · have differ : (target == processId) = false := by simp [same]
      rw [differ] at found
      exact Nat.le_add_left_of_le (ih found)


private theorem recordsHeld_filter_le (keep : PID × ProcessState → Bool) (records : List (PID × ProcessState))
    (target : PID) : recordsHeld p (records.filter keep) target ≤ recordsHeld p records target := by
  induction records with
  | nil => simp [recordsHeld]
  | cons record rest ih =>
    obtain ⟨processId, process⟩ := record
    rw [List.filter_cons]
    split
    · rw [recordsHeld_cons, recordsHeld_cons]; omega
    · rw [recordsHeld_cons]; omega

private theorem held_le_of_sublist {process process' : ProcessState} (queue : process'.queue.Sublist process.queue)
    (mailbox : process'.mailbox.Sublist process.mailbox) : process'.held p ≤ process.held p := by
  unfold ProcessState.held
  exact Nat.add_le_add queue.countP_le mailbox.countP_le

/-! ### States -/

/-- How many more copies of messages `p` holds of a state keeps on their way
to each target than another: at most `extra target`. -/
private def _root_.Lynx.Concurrent.Kernel.State.Grows (p : Term → Bool) (state next : State) (extra : PID → Nat) : Prop :=
  ∀ target, next.pending p target ≤ state.pending p target + extra target

private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.refl (state : State) : state.Grows p state fun _ => 0 := fun _ => by simp

private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.trans {state middle next : State} {first second : PID → Nat}
    (grows : state.Grows p middle first) (grows' : middle.Grows p next second) :
    state.Grows p next fun target => first target + second target := fun target => by
  have := grows target; have := grows' target; dsimp only; omega

private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.weaken {state next : State} {extra extra' : PID → Nat} (grows : state.Grows p next extra)
    (less : ∀ target, extra target ≤ extra' target) : state.Grows p next extra' := fun target => by
  have := grows target; have := less target; omega

private theorem _root_.Lynx.Concurrent.Kernel.State.pending_set (state : State) (processId : PID) (process : ProcessState) (target : PID) :
    (state.set processId process).pending p target =
      (if processId = target then process.held p else recordsHeld p state.processes target) +
        state.timers.countP (fun timer => decide (timer.destination = target) && p timer.message) := by
  simp only [State.pending, State.set, recordsHeld_insertRecord]

private theorem _root_.Lynx.Concurrent.Kernel.State.held_le_pending {state : State} {processId : PID} {process : ProcessState}
    (found : state.record processId = some process) : process.held p ≤ recordsHeld p state.processes processId := by
  simp only [State.record, Kernel.lookup_eq] at found
  exact held_le_recordsHeld found

/-- Replacing a record with one keeping at most `more` more copies than the
one it had, or than none. -/
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.set {state : State} {processId : PID} {process : ProcessState} {more : Nat}
    (fewer : process.held p ≤ (state.process processId).held p + more) :
    state.Grows p (state.set processId process) fun target => if processId = target then more else 0 := by
  intro target
  rw [State.pending_set]
  unfold State.pending
  have bound : (state.process processId).held p ≤ recordsHeld p state.processes processId := by
    unfold State.process
    cases found : state.record processId with
    | none => simp [ProcessState.held]
    | some before => exact State.held_le_pending found
  by_cases same : processId = target
  · subst same; dsimp only; simp only [↓reduceIte]; omega
  · simp [same]

/-- Changing a record so that it keeps at most `more` more copies. -/
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.modify (state : State) (processId : PID) {change : ProcessState → ProcessState} {more : Nat}
    (fewer : ∀ process, (change process).held p ≤ process.held p + more) :
    state.Grows p (state.modify processId change) fun target => if processId = target then more else 0 := by
  unfold State.modify
  split
  · rename_i process found
    refine State.Grows.set ?_
    simp only [State.process, found, Option.getD_some]
    exact fewer process
  · exact (State.Grows.refl state).weaken fun _ => Nat.zero_le _

/-- Changing a record so that it keeps no more copies. -/
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.modify' (state : State) (processId : PID) {change : ProcessState → ProcessState}
    (fewer : ∀ process, (change process).held p ≤ process.held p) :
    state.Grows p (state.modify processId change) fun _ => 0 :=
  (State.Grows.modify state processId (more := 0) fun process => by have := fewer process; omega).weaken
    fun target => by split <;> simp

/-- Changing a record but its queue and mailbox. -/
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.modify_keeps (state : State) (processId : PID) {change : ProcessState → ProcessState}
    (queue : ∀ process, (change process).queue = process.queue := by intros; rfl)
    (mailbox : ∀ process, (change process).mailbox = process.mailbox := by intros; rfl) :
    state.Grows p (state.modify processId change) fun _ => 0 :=
  State.Grows.modify' state processId fun process => by unfold ProcessState.held; rw [queue, mailbox]; exact Nat.le_refl _

private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.remove (state : State) (processId : PID) :
    state.Grows p (state.remove processId) fun _ => 0 := fun target => by
  unfold State.pending State.remove
  simp only [Kernel.filter_eq]
  have := recordsHeld_filter_le (p := p) (fun record => record.1 != processId) state.processes target
  omega

private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.timers (state : State) (keep : Timer → Bool) :
    state.Grows p { state with timers := state.timers.filter keep } fun _ => 0 := fun target => by
  have := (List.filter_sublist (p := keep) (l := state.timers)).countP_le
    (p := fun timer => decide (timer.destination = target) && p timer.message)
  simp only [State.pending]; omega

/-- A queue that keeps its messages, with a signal put at its end. -/
private theorem held_enqueue (process : ProcessState) (entry : Entry) :
    { process with queue := process.queue ++ [entry] }.held p = process.held p + if entry.signal.carries p then 1 else 0 := by
  simp only [ProcessState.held, List.countP_append, List.countP_singleton]
  split <;> omega

private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.fallback (state : State) (source target : PID) (signal : Signal) :
    state.Grows p (state.fallback source target signal) fun _ => 0 := by
  unfold State.fallback
  split
  all_goals first
    | exact State.Grows.refl state
    | exact State.Grows.modify' _ _ fun process => by
        simp only [Kernel.append_eq, held_enqueue, Signal.carries]; simp
    | exact State.Grows.modify' _ _ fun process => Nat.le_of_eq rfl

/-- Queuing a signal adds at most the copy it carries to its receiver. -/
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.enqueue (state : State) (source target : PID) (signal : Signal) :
    state.Grows p (state.enqueue source target signal)
      fun other => if target = other ∧ signal.carries p then 1 else 0 := by
  unfold State.enqueue
  split
  · rename_i process found
    split
    · refine (State.Grows.set (more := if signal.carries p then 1 else 0) ?_).weaken fun other => ?_
      · simp only [Kernel.append_eq, held_enqueue, State.process, found, Option.getD_some]; exact Nat.le_refl _
      · by_cases same : target = other <;> by_cases carried : signal.carries p <;> simp [same, carried]
    · exact (State.Grows.fallback _ _ _ _).weaken fun _ => Nat.zero_le _
  · exact (State.Grows.fallback _ _ _ _).weaken fun _ => Nat.zero_le _

private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.unpark (state : State) (processId : PID) :
    state.Grows p (state.unpark processId) fun _ => 0 := by
  unfold State.unpark
  split
  · refine ((State.Grows.modify' state processId (change := fun process => { process with parked := none })
      fun process => Nat.le_of_eq rfl).trans (State.Grows.enqueue _ processId _ _)).weaken fun other => ?_
    simp [Signal.carries]
  · exact State.Grows.refl state

/-- Sending a signal adds at most the copy it carries to its receiver. -/
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.send (state : State) (source target : PID) (signal : Signal) :
    state.Grows p (state.send source target signal)
      fun other => if target = other ∧ signal.carries p then 1 else 0 := by
  unfold State.send
  have : ∀ middle : State, state.Grows p middle (fun _ => 0) → state.Grows p (middle.enqueue source target signal)
      fun other => if target = other ∧ signal.carries p then 1 else 0 :=
    fun middle grows => (grows.trans (State.Grows.enqueue _ _ _ _)).weaken fun _ => by simp
  split
  · split
    · exact this _ (State.Grows.unpark _ _)
    · exact this _ (State.Grows.refl _)
  · exact this _ (State.Grows.refl _)

/-- Handling a message puts it in the mailbox. -/
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.append (state : State) (processId source : PID) (message : Term) :
    state.Grows p (state.append processId source message)
      fun other => if processId = other ∧ p message then 1 else 0 := by
  unfold State.append
  refine (State.Grows.modify (more := if p message then 1 else 0) state processId fun process => ?_).weaken
    fun other => ?_
  · simp only [ProcessState.held, Kernel.append_eq, List.countP_append, List.countP_singleton, ProcessState.mail]
    split <;> omega
  · by_cases same : processId = other <;> by_cases carried : p message <;> simp [same, carried]

/-- Replacing a record with one keeping no copies. -/
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.set_empty (state : State) (processId : PID) {process : ProcessState}
    (empty : process.held p = 0) : state.Grows p (state.set processId process) fun _ => 0 :=
  (State.Grows.set (more := 0) (by omega)).weaken fun _ => by split <;> simp

/-- A state that changes neither records nor timers. -/
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.same {state next : State} (processes : next.processes = state.processes)
    (timers : next.timers = state.timers) : state.Grows p next fun _ => 0 := fun target => by
  simp [State.pending, processes, timers]

/-! ### Records -/

variable (plain : ∀ message, p message = true → ¬RuntimeMade message)
include plain

private theorem plain_exit (source : PID) (reason : Term) : p (.tuple #[.atom "EXIT", .pid source, reason]) = false := by
  cases found : p (.tuple #[.atom "EXIT", .pid source, reason])
  · rfl
  · exact absurd (.inl ⟨_, _, rfl⟩) (plain _ found)

private theorem plain_down (reference : List Nat) (source : PID) (reason : Term) :
    p (.tuple #[.atom "DOWN", .reference reference, .atom "process", .pid source, reason]) = false := by
  cases found : p (.tuple #[.atom "DOWN", .reference reference, .atom "process", .pid source, reason])
  · rfl
  · exact absurd (.inr (.inl ⟨_, _, _, rfl⟩)) (plain _ found)

private theorem plain_transfer (reference : List Nat) (giver : PID) (gift : Term) :
    p (Table.transfer reference giver gift) = false := by
  cases found : p (Table.transfer reference giver gift)
  · rfl
  · exact absurd (.inr (.inr (.inl ⟨_, _, _, rfl⟩))) (plain _ found)

omit plain in
private theorem removeMonitorMessage_sublist (reference : List Nat) :
    ∀ mailbox : List Mail, (removeMonitorMessage reference mailbox).Sublist mailbox
  | [] => .slnil
  | message :: rest => by
    unfold removeMonitorMessage
    split
    · exact .cons _ (.refl _)
    · exact (removeMonitorMessage_sublist reference rest).cons_cons _

omit plain in
private theorem removeMonitorEntry_sublist (reference : List Nat) (aliases : List (List Nat)) :
    ∀ queue : List Entry, (removeMonitorEntry reference aliases queue).Sublist queue
  | [] => .slnil
  | entry :: rest => by
    unfold removeMonitorEntry
    split
    · exact .cons _ (.refl _)
    · exact (removeMonitorEntry_sublist reference aliases rest).cons_cons _

omit plain in
private theorem held_forgetFrom (watcher : PID) (reference : List Nat) (process : ProcessState) :
    (process.forgetFrom watcher reference).held p ≤ process.held p := by
  unfold ProcessState.forgetFrom
  split
  · unfold ProcessState.forget
    split
    · exact held_le_of_sublist (by simp only [Kernel.filter_eq]; exact List.filter_sublist) (.refl _)
    · exact Nat.le_refl _
  · exact Nat.le_refl _

omit plain in
private theorem held_demonitor (reference : List Nat) (flush info : Bool) (process : ProcessState) :
    (process.demonitor reference flush info).held p ≤ process.held p := by
  unfold ProcessState.demonitor ProcessState.flushMonitor
  split
  · split
    · exact held_le_of_sublist (.refl _) (removeMonitorMessage_sublist _ _)
    · exact held_le_of_sublist (removeMonitorEntry_sublist _ _ _) (.refl _)
  · exact Nat.le_refl _

private theorem held_down (source : PID) (reference : List Nat) (reason : Term) (process : ProcessState) :
    (process.down source reference reason).held p ≤ process.held p := by
  unfold ProcessState.down
  dsimp only
  split <;> split <;> simp [ProcessState.held, Kernel.append_eq, List.countP_append, plain_down plain]

omit plain in
private theorem held_ending (reason : Term) (process : ProcessState) : (process.ending reason).held p = 0 := by
  simp only [ProcessState.ending, ProcessState.held, Kernel.filter_eq, List.countP_filter]
  simp only [List.countP_nil, Nat.add_zero, List.countP_eq_zero]
  intro entry _
  cases entry.signal <;> simp [Signal.carries]

/-! ### States -/

omit plain in
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.allocate (state : State) (processId : PID) :
    state.Grows p (state.allocate processId).2 fun _ => 0 :=
  State.Grows.modify' _ _ fun _ => Nat.le_refl _

omit plain in
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.linkExit (state : State) (processId target : PID) (reason : Term) :
    state.Grows p (state.linkExit processId target reason) fun _ => 0 := by
  unfold State.linkExit
  split
  · exact State.Grows.modify' _ _ fun _ => Nat.le_refl _
  · exact (State.Grows.send _ _ _ _).weaken fun _ => by simp [Signal.carries]

omit plain in
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.store (state : State) (processId : PID) (env : Environment) :
    state.Grows p (state.store processId env) fun _ => 0 :=
  State.Grows.modify' _ _ fun _ => Nat.le_refl _

omit plain in
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.read {β : Type} (state : State) (processId : PID) (computation : Result β) :
    state.Grows p (state.read processId computation).1 fun _ => 0 := by
  unfold State.read
  split
  · exact State.Grows.store _ _ _
  · exact State.Grows.refl _

omit plain in
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.foldl {γ : Type} (step : State → γ → State)
    (grows : ∀ (state : State) (item : γ), state.Grows p (step state item) fun _ => 0) :
    ∀ (items : List γ) (state : State), state.Grows p (items.foldl step state) fun _ => 0 := by
  intro items
  induction items with
  | nil => exact fun state => State.Grows.refl state
  | cons item rest ih => exact fun state => ((grows state item).trans (ih _)).weaken fun _ => by simp

omit plain in
/-- A link exit of a process ending, applied as it is sent (`State.terminate`). -/
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.endLink (state : State) (processId target : PID) (reason : Term) :
    state.Grows p ((state.modify processId fun process => { process with exiting := process.exiting.map fun exiting =>
      { exiting with links := List.filter (· != target) exiting.links } }).linkExit processId target reason)
      fun _ => 0 :=
  ((State.Grows.modify_keeps state processId (change := fun process => { process with
    exiting := process.exiting.map fun exiting => { exiting with links := List.filter (· != target) exiting.links } })
    (fun _ => rfl) fun _ => rfl).trans (State.Grows.linkExit _ _ _ _)).weaken fun _ => by simp

omit plain in
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.terminate (state : State) (processId : PID) (reason : Term) :
    state.Grows p (state.terminate processId reason) fun _ => 0 := by
  unfold State.terminate
  simp only [Kernel.foldl_eq, Kernel.filter_eq]
  have cleared := State.Grows.timers (p := p) state (fun timer => timer.destination != processId)
  have tables : ∀ tables, ({ state with timers := state.timers.filter fun timer => timer.destination != processId } :
      State).Grows p { state with timers := state.timers.filter fun timer => timer.destination != processId, tables }
      fun _ => 0 := fun _ => State.Grows.same rfl rfl
  refine ((cleared.trans (tables _)).trans ((State.Grows.set_empty _ processId ?_).trans
    (State.Grows.foldl _ (fun state target => ?_) _ _))).weaken fun _ => by simp
  · simp only [ProcessState.held, List.countP_filter, List.countP_nil, Nat.add_zero, List.countP_eq_zero]
    intro entry _
    cases entry.signal <;> simp [Signal.carries]
  · by_cases eager : state.eagerLink processId target reason = true
    · simp only [eager, ↓reduceIte]; exact State.Grows.endLink _ _ _ _
    · simp only [eager, ↓reduceIte, Bool.false_eq_true]; exact State.Grows.refl _

omit plain in
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.die (state : State) (processId : PID) (reason : Term) :
    state.Grows p (state.die processId reason) fun _ => 0 := by
  unfold State.die
  simp only [Kernel.filter_eq]
  have ending := State.Grows.modify' (p := p) { state with timers := state.timers.filter fun timer =>
    timer.destination != processId } processId (change := (·.ending reason))
    fun process => (held_ending (p := p) reason process) ▸ Nat.zero_le _
  exact ((State.Grows.timers state _).trans ending).weaken fun _ => by simp

omit plain in
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.stop (state : State) (processId : PID) (reason : Term) :
    state.Grows p (state.stop processId reason) fun _ => 0 := by
  unfold State.stop
  split
  · exact State.Grows.die _ _ _
  · exact State.Grows.terminate _ _ _

omit plain in
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.answer (state : State) (processId : PID) (entry : Entry) :
    state.Grows p (state.answer processId entry) fun _ => 0 := by
  unfold State.answer
  split
  all_goals first
    | exact State.Grows.refl _
    | exact (State.Grows.send _ _ _ _).weaken fun _ => by simp [Signal.carries]

omit plain in
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.linkPhase {state next : State} {processId target : PID}
    (found : state.linkPhase processId target = some next) : state.Grows p next fun _ => 0 := by
  unfold State.linkPhase at found
  split at found
  · rename_i process record
    split at found
    · split at found
      · cases found
        refine ((State.Grows.set (more := 0) ?_).trans (State.Grows.linkExit _ _ _ _)).weaken fun _ => by
          split <;> simp
        simp [State.process, record, ProcessState.held]
      · cases found
    · cases found
  · cases found

omit plain in
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.phase {state next : State} {processId : PID}
    (found : state.phase processId = some next) : state.Grows p next fun _ => 0 := by
  unfold State.phase at found
  split at found
  · rename_i process record
    split at found
    · split at found
      · cases found
      · cases found
        refine ((State.Grows.set (more := 0) ?_).trans (State.Grows.send _ _ _ _)).weaken fun _ => by
          split <;> simp [Signal.carries]
        simp [State.process, record, ProcessState.held]
      · split at found
        · cases found
          rename_i entry rest queue
          refine ((State.Grows.set (more := 0) ?_).trans (State.Grows.answer _ _ _)).weaken fun _ => by
            split <;> simp
          simp only [State.process, record, Option.getD_some, ProcessState.held, queue]
          simp only [List.countP_cons]
          omega
        · cases found
    · split at found
      · split at found
        · cases found
        · cases found
          exact State.Grows.terminate _ _ _
      · cases found
  · cases found

omit plain in
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.release (state : State) (reference : List Nat) :
    state.Grows p (state.release reference) fun _ => 0 :=
  State.Grows.same rfl rfl

private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.bequeath (state : State) (processId : PID) (reference : List Nat) :
    state.Grows p (state.bequeath processId reference) fun _ => 0 := by
  unfold State.bequeath
  split
  · split
    · split
      · dsimp only
        split
        · exact ((State.Grows.same rfl rfl).trans (State.Grows.send _ _ _ _)).weaken fun _ => by
            simp [Signal.carries, plain_transfer plain]
        · exact State.Grows.same rfl rfl
      · exact State.Grows.release _ _
    · exact State.Grows.release _ _
  · exact State.Grows.refl _

private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.releasePhase {state next : State} {processId : PID} {reference : List Nat}
    (found : state.releasePhase processId reference = some next) : state.Grows p next fun _ => 0 := by
  unfold State.releasePhase at found
  split at found
  · split at found
    · cases found
      exact State.Grows.bequeath plain _ _ _
    · cases found
  · cases found

private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.phases {state next : State} {processId : PID} (mem : next ∈ state.phases processId) :
    state.Grows p next fun _ => 0 := by
  simp only [State.phases, Kernel.append_eq, Kernel.filterMap_eq, List.mem_append, List.mem_filterMap] at mem
  rcases mem with (⟨target, -, found⟩ | mem) | ⟨reference, -, found⟩
  · exact State.Grows.linkPhase found
  · split at mem
    · rename_i found
      simp only [List.mem_singleton] at mem
      subst mem
      exact State.Grows.phase found
    · cases mem
  · exact State.Grows.releasePhase plain found

private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.down (state : State) (processId source : PID) (reference : List Nat) (reason : Term) :
    state.Grows p (state.down processId source reference reason) fun _ => 0 :=
  State.Grows.modify' _ _ fun process => held_down plain source reference reason process

omit plain in
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.forgetMonitor (state : State) (watcher : PID) (target : Option PID) (reference : List Nat) :
    state.Grows p (state.forgetMonitor watcher target reference) fun _ => 0 := by
  unfold State.forgetMonitor
  split
  · split
    · exact State.Grows.refl _
    · exact State.Grows.modify' _ _ fun process => held_forgetFrom _ _ _
  · exact State.Grows.refl _

private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.exitSignal (state : State) (target source : PID) (reason : Term) (linked normalKills : Bool) :
    state.Grows p (state.exitSignal target source reason linked normalKills).1 fun _ => 0 := by
  unfold State.exitSignal
  dsimp only
  have links : ∀ next : State, next = state ∨
      next = state.modify target (fun process => { process with links := Kernel.filter (·.1 != source) process.links }) →
      state.Grows p next fun _ => 0 := by
    rintro next (rfl | rfl)
    · exact State.Grows.refl _
    · exact State.Grows.modify' _ _ fun _ => Nat.le_refl _
  split
  · exact State.Grows.refl _
  · split
    · exact links _ (by split <;> simp)
    · split
      · refine ((links _ (by split <;> simp)).trans (State.Grows.append _ _ _ _)).weaken fun _ => ?_
        simp [plain_exit plain]
      · split
        · exact links _ (by split <;> simp)
        · exact links _ (by split <;> simp)

omit plain in
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.publishRecorded (state : State) (processId : PID) (recorded : Option Term) :
    state.Grows p (state.publishRecorded processId recorded) fun _ => 0 := by
  unfold State.publishRecorded
  split
  · exact State.Grows.same rfl rfl
  · exact State.Grows.refl _

omit plain in
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.commit (state : State) : state.Grows p state.commit fun _ => 0 := by
  unfold State.commit
  split
  · exact State.Grows.same rfl rfl
  · exact State.Grows.refl _

omit plain in
private theorem recordsHeld_map_le (change : PID → ProcessState → ProcessState)
    (fewer : ∀ processId process, (change processId process).held p ≤ process.held p) :
    ∀ (records : List (PID × ProcessState)) (target : PID),
      recordsHeld p (records.map fun record => (record.1, change record.1 record.2)) target ≤
        recordsHeld p records target
  | [], _ => by simp [recordsHeld]
  | (processId, process) :: rest, target => by
    simp only [List.map_cons]
    rw [recordsHeld_cons, recordsHeld_cons]
    have := recordsHeld_map_le change fewer rest target
    have := fewer processId process
    split <;> omega

omit plain in
private theorem held_normalizeRecord (state : State) (processId : PID) (process : ProcessState) :
    (state.normalizeRecord processId process).held p ≤ process.held p := by
  unfold State.normalizeRecord
  split
  · simp only [ProcessState.held, Kernel.filter_eq, List.countP_filter, List.countP_nil, Nat.add_zero]
    have : List.countP (fun entry => Signal.carries p entry.signal && state.answersEntry entry) process.queue = 0 := by
      rw [List.countP_eq_zero]
      intro entry _
      simp only [State.answersEntry, Bool.and_eq_true, not_and]
      intro carried
      cases signal : entry.signal <;> simp_all [Signal.carries]
    omega
  · exact held_le_of_sublist (by simp only [Kernel.filter_eq]; exact List.filter_sublist) (.refl _)

omit plain in
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.normalize (state : State) : state.Grows p state.normalize fun _ => 0 := fun target => by
  rw [State.normalize_eq]
  unfold State.pending
  simp only [Kernel.filter_eq, Kernel.map_eq]
  have := recordsHeld_filter_le (p := p) (fun record => !record.2.finished)
    (state.processes.map fun record => (record.1, state.normalizeRecord record.1 record.2)) target
  have := recordsHeld_map_le (p := p) (fun processId process => state.normalizeRecord processId process)
    (held_normalizeRecord state) state.processes target
  omega

omit plain in
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.twice {state middle : State} (grows : state.Grows p middle fun _ => 0) (first second : PID)
    {change change' : ProcessState → ProcessState} (queue : ∀ process, (change process).queue = process.queue)
    (mailbox : ∀ process, (change process).mailbox = process.mailbox)
    (queue' : ∀ process, (change' process).queue = process.queue)
    (mailbox' : ∀ process, (change' process).mailbox = process.mailbox) :
    state.Grows p ((middle.modify first change).modify second change') fun _ => 0 :=
  (grows.trans ((State.Grows.modify_keeps _ _ queue mailbox).trans
    (State.Grows.modify_keeps _ _ queue' mailbox'))).weaken fun _ => by simp

omit plain in
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.spawnWith (state : State) (processId : PID) (options : SpawnOptions) :
    state.Grows p (state.spawnWith processId options).2 fun _ => 0 := by
  unfold State.spawnWith
  dsimp only
  have first := State.Grows.set (p := p) (state := state) (processId := processId) (more := 0)
    (process := { state.process processId with children := (state.process processId).children + 1 })
    (Nat.le_of_eq rfl)
  have spawned := (first.trans (State.Grows.set_empty (p := p) _
    (Kernel.append processId [(state.process processId).children + 1])
    (process := { senders := options.senders }) (by simp [ProcessState.held]))).weaken (extra' := fun _ => 0)
    fun _ => by split <;> simp
  by_cases link : options.link = true <;> by_cases monitor : options.monitor = true <;>
    simp only [link, monitor, ↓reduceIte, Bool.false_eq_true]
  · refine State.Grows.twice (((State.Grows.twice spawned _ _ ?_ ?_ ?_ ?_).trans (State.Grows.allocate _ _)).weaken
      fun _ => by simp) _ _ ?_ ?_ ?_ ?_ <;> intro <;> rfl
  · refine State.Grows.twice spawned _ _ ?_ ?_ ?_ ?_ <;> intro <;> rfl
  · refine State.Grows.twice ((spawned.trans (State.Grows.allocate _ _)).weaken fun _ => by simp) _ _ ?_ ?_ ?_ ?_ <;>
      intro <;> rfl
  · exact spawned

omit plain in
/-- Firing a timer moves its copy from the timers to the queue of its destination. -/
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.fire {state : State} {timer : Timer} (mem : timer ∈ state.timers) :
    state.Grows p (state.fire timer) fun _ => 0 := fun target => by
  unfold State.fire
  have enqueued := State.Grows.enqueue (p := p)
    { state with timers := Kernel.filter (fun other => other.reference != timer.reference) state.timers }
    clock timer.destination (.message timer.message) target
  refine Nat.le_trans enqueued ?_
  simp only [State.pending, Kernel.filter_eq, Signal.carries]
  have split : ∀ (keep : Timer → Bool) (count : Timer → Bool),
      (state.timers.filter keep).countP count + (state.timers.filter fun other => !keep other).countP count =
        state.timers.countP count := by
    intro keep count
    simp only [List.countP_filter]
    induction state.timers with
    | nil => rfl
    | cons head rest ih => simp only [List.countP_cons]; cases keep head <;> cases count head <;> simp_all <;> omega
  have removed := split (fun other => other.reference != timer.reference)
    (fun other => decide (other.destination = target) && p other.message)
  have inside : timer ∈ state.timers.filter fun other => !(other.reference != timer.reference) := by
    simp [mem]
  by_cases matched : timer.destination = target ∧ p timer.message = true
  · have : 0 < (state.timers.filter fun other => !(other.reference != timer.reference)).countP
        (fun other => decide (other.destination = target) && p other.message) :=
      List.countP_pos_iff.mpr ⟨timer, inside, by simp [matched.1, matched.2]⟩
    simp only [matched, and_self, ↓reduceIte]
    omega
  · have : ¬(timer.destination = target ∧ p timer.message = true) := matched
    simp only [this, ↓reduceIte]
    omega

omit plain in
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.unparked {state next : State} {processId : PID} {key : Term} {value : Option Term}
    (same : next = { state.unpark processId with persistent.staged := some { owner := processId, key, value } }) :
    state.Grows p next fun _ => 0 := by
  subst same
  exact ((State.Grows.unpark state processId).trans (State.Grows.same rfl rfl)).weaken fun _ => by simp

omit plain in
/-- Canceling timers, as `cancel_timer` does. -/
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.canceled (state : State) (keep : Timer → Bool) (processId : PID)
    (change : ProcessState → ProcessState) (queue : ∀ process, (change process).queue = process.queue)
    (mailbox : ∀ process, (change process).mailbox = process.mailbox) :
    state.Grows p ({ state with timers := state.timers.filter keep, timerCanceled := true }.modify processId change)
      fun _ => 0 :=
  (((State.Grows.timers state keep).trans
    (State.Grows.same (next := { state with timers := state.timers.filter keep, timerCanceled := true }) rfl rfl)).trans
    (State.Grows.modify_keeps _ _ queue mailbox)).weaken fun _ => by simp

omit plain in
private theorem perm_sortInsert {α κ : Type} (key : α → κ) (before : κ → κ → Bool) (item : α) :
    ∀ items : List α, (SortBy.insert key before item items).Perm (item :: items)
  | [] => .refl _
  | head :: rest => by
    unfold SortBy.insert
    split
    · exact .refl _
    · exact ((perm_sortInsert key before item rest).cons _).trans (.swap _ _ _)

/-- What an answer to a request keeps on its way to each target: at most the
copies its event delivers, when it replies. -/
private def _root_.Lynx.Concurrent.Kernel.Answer.Grows {β : Type} (p : Term → Bool) (state : State) (processId : PID) (query : Request) :
    Answer β → Prop
  | .reply value next => state.Grows p next fun target =>
      if (Event.request processId query (some value)).delivering p target then 1 else 0
  | .wait _ next => state.Grows p next fun _ => 0
  | .continue _ next => state.Grows p next fun _ => 0
  | .suspended => True

omit plain in
private theorem _root_.Lynx.Concurrent.Kernel.Answer.Grows.reply {β : Type} {state next : State} {processId : PID} {query : Request} {value : Term}
    (grows : state.Grows p next fun _ => 0) : Answer.Grows (β := β) p state processId query (.reply value next) :=
  grows.weaken fun _ => Nat.zero_le _

private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.request {β : Type} (state : State) (processId : PID) (next : Term → Result β)
    (query : Request) : Answer.Grows p state processId query (state.request processId next query) := by
  cases query with
  | monitor target alias =>
    unfold State.request; dsimp only
    split
    · exact .reply (State.Grows.allocate _ _)
    · exact .reply ((((State.Grows.allocate _ _).trans (State.Grows.unpark _ _)).trans
        (State.Grows.modify_keeps _ _)).weaken fun _ => by simp)
  | demonitor reference flush info =>
    unfold State.request; dsimp only
    have grows : state.Grows p ((state.modify processId (·.demonitor reference flush info)).forgetMonitor processId
        ((state.process processId).monitorTarget reference) reference) fun _ => 0 :=
      ((State.Grows.modify' _ _ fun process => held_demonitor _ _ _ process).trans
        (State.Grows.forgetMonitor _ _ _ _)).weaken fun _ => by simp
    split
    · exact grows
    · exact .reply grows
  | link target =>
    unfold State.request; dsimp only
    split
    · exact .reply (State.Grows.refl _)
    · split
      · exact .reply (State.Grows.refl _)
      · split
        · exact .reply (State.Grows.refl _)
        · exact .reply (((State.Grows.modify_keeps _ _).trans
            (State.Grows.send _ _ _ _)).weaken fun _ => by simp [Signal.carries])
  | unlink target =>
    unfold State.request; dsimp only
    split
    · exact .reply (State.Grows.refl _)
    · split
      · exact .reply (((State.Grows.modify_keeps _ _).trans
          (State.Grows.send _ _ _ _)).weaken fun _ => by simp [Signal.carries])
      · exact .reply (State.Grows.refl _)
  | exit target reason quirk =>
    unfold State.request; dsimp only
    have sent : ∀ signal : Signal, signal.carries p = false → ∀ to, state.Grows p (state.send processId to signal)
        fun _ => 0 := fun _ carried _ => (State.Grows.send _ _ _ _).weaken fun _ => by simp [carried]
    split
    · exact .reply (sent _ rfl _)
    · split
      · exact sent _ rfl _
      · exact .reply (sent _ rfl _)
  | trapExit enabled =>
    unfold State.request; dsimp only
    split
    · exact State.Grows.refl _
    · exact .reply (State.Grows.modify_keeps _ _)
  | alive target =>
    unfold State.request; dsimp only
    split
    · exact .reply (State.Grows.refl _)
    · split
      · exact (State.Grows.enqueue _ _ _ _).weaken fun _ => by simp [Signal.carries]
      · exact (State.Grows.enqueue _ _ _ _).weaken fun _ => by simp [Signal.carries]
  | processInfo target =>
    unfold State.request; dsimp only
    split
    · exact .reply (State.Grows.refl _)
    · split
      · exact (State.Grows.enqueue _ _ _ _).weaken fun _ => by simp [Signal.carries]
      · exact .reply (State.Grows.refl _)
  | sendAlias alias message =>
    unfold State.request
    exact (State.Grows.send _ _ _ _).weaken fun other => by
      simp only [Signal.carries, Event.delivering]
      by_cases same : alias.dropLast = other <;> by_cases carried : p message <;> simp [same, carried]
  | startTimer destination message duration =>
    unfold State.request Answer.Grows State.Grows
    dsimp only
    intro other
    have allocated := State.Grows.allocate (p := p) state processId other
    simp only [Event.delivering]
    split
    · simp only [State.pending] at allocated ⊢
      rw [(perm_sortInsert _ _ _ _).countP_eq, List.countP_cons]
      have : (state.allocate processId).2.timers = state.timers := by
        unfold State.allocate State.modify; split <;> rfl
      rw [this] at allocated ⊢
      by_cases matched : destination = other ∧ p message = true
      · simp only [matched, decide_true, Bool.and_self, ↓reduceIte] at allocated ⊢
        omega
      · have : (decide (destination = other) && p message) = false := by
          cases same : decide (destination = other) <;> cases carried : p message <;> simp_all
        simp only [this, ↓reduceIte, Bool.false_eq_true] at allocated ⊢
        omega
    · simp only at allocated ⊢; omega
  | cancelTimer reference =>
    unfold State.request; dsimp only
    simp only [Kernel.filter_eq]
    split
    · exact .reply (State.Grows.canceled _ _ _ _ (fun _ => rfl) fun _ => rfl)
    · exact .reply (State.Grows.refl _)
  | dropTimer reference =>
    unfold State.request
    simp only [Kernel.filter_eq]
    exact .reply (State.Grows.timers _ _)
  | persistentGet key =>
    unfold State.request
    exact .reply (State.Grows.refl _)
  | persistentPut key value new =>
    unfold State.request; dsimp only
    split
    · trivial
    · split
      · split
        · exact .reply (State.Grows.refl _)
        · split
          · exact .reply (State.Grows.refl _)
          · exact State.Grows.unparked rfl
      · exact State.Grows.unparked rfl
  | persistentErase key =>
    unfold State.request; dsimp only
    split
    · trivial
    · split
      · exact State.Grows.unparked rfl
      · exact .reply (State.Grows.refl _)
  | persistentAwait =>
    unfold State.request; dsimp only
    split
    · split
      · trivial
      · exact .reply (State.Grows.refl _)
    · exact .reply (State.Grows.refl _)
  | atomicsNew signed size =>
    unfold State.request; dsimp only
    exact .reply (((State.Grows.allocate _ _).trans (State.Grows.same rfl rfl)).weaken fun _ => by simp)
  | atomics reference op =>
    unfold State.request; dsimp only
    split
    · split
      · exact .reply (State.Grows.same rfl rfl)
      · exact .reply (State.Grows.refl _)
      · exact .reply (State.Grows.refl _)
    · exact .reply (State.Grows.refl _)
  | etsNew name type access heir =>
    unfold State.request; dsimp only
    exact .reply (((State.Grows.allocate _ _).trans (State.Grows.same rfl rfl)).weaken fun _ => by simp)
  | ets reference op =>
    unfold State.request; dsimp only
    split
    · split
      · exact .reply (State.Grows.same rfl rfl)
      · split
        · exact .reply (State.Grows.same rfl rfl)
        · exact .reply (State.Grows.same rfl rfl)
        · exact .reply (State.Grows.refl _)
      · exact .reply (State.Grows.refl _)
    · exact .reply (State.Grows.refl _)
  | etsGiveAway reference target gift =>
    unfold State.request; dsimp only
    split
    · split
      · exact .reply (((State.Grows.same rfl rfl).trans (State.Grows.send _ _ _ _)).weaken fun _ => by
          simp [Signal.carries, plain_transfer plain])
      · exact .reply (State.Grows.refl _)
    · exact .reply (State.Grows.refl _)
  | record recorded =>
    unfold State.request
    exact .reply (State.Grows.modify_keeps _ _)
  | choose domain =>
    unfold State.request
    exact State.Grows.refl _
  | iterate fuel argument =>
    unfold State.request
    exact .reply (State.Grows.refl _)

/-! ### Steps -/

/-- A step to `next` with its event: what it keeps on the way to each target,
and the copy it receives, if any, are at most what `state` kept and the copy
the event delivers, if any. -/
private def _root_.Lynx.Concurrent.Kernel.State.Moves (p : Term → Bool) (state next : State) (event : Event) : Prop :=
  ∀ target, next.pending p target + (if event.receiving p target then 1 else 0) ≤
    state.pending p target + (if event.delivering p target then 1 else 0)

omit plain in
private theorem _root_.Lynx.Concurrent.Kernel.State.Moves.of_grows {state next : State} {event : Event} (grows : state.Grows p next fun _ => 0)
    (quiet : ∀ target, event.receiving p target = false) : state.Moves p next event := fun target => by
  have := grows target; rw [quiet target]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at this ⊢
  omega

omit plain in
private theorem _root_.Lynx.Concurrent.Kernel.State.Moves.of_delivers {state next : State} {event : Event}
    (grows : state.Grows p next fun target => if event.delivering p target then 1 else 0)
    (quiet : ∀ target, event.receiving p target = false) : state.Moves p next event := fun target => by
  have := grows target; rw [quiet target]
  by_cases delivered : event.delivering p target = true <;> simp [delivered] at this ⊢ <;> omega

omit plain in
private theorem selectMessage_countP {β : Type} {select : Sender → Term → Option β} (count : Mail → Bool) :
    ∀ {mailbox : List Mail} {message : Mail} {value : β} {remaining : List Mail},
    selectMessage select mailbox = some (message, value, remaining) →
      mailbox.countP count = remaining.countP count + if count message then 1 else 0
  | [], _, _, _, selected => by simp [selectMessage] at selected
  | head :: rest, message, value, remaining, selected => by
    simp only [selectMessage] at selected
    split at selected
    · simp only [Option.some.injEq, Prod.mk.injEq] at selected
      obtain ⟨rfl, rfl, rfl⟩ := selected
      rw [List.countP_cons]
    · cases found : selectMessage select rest with
      | none => rw [found] at selected; cases selected
      | some selected' =>
        obtain ⟨message', value', remaining'⟩ := selected'
        rw [found] at selected
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at selected
        obtain ⟨rfl, rfl, rfl⟩ := selected
        have := selectMessage_countP count found
        rw [List.countP_cons, List.countP_cons, this]
        omega

omit plain in
/-- Receiving a message takes its copy from the mailbox. -/
private theorem _root_.Lynx.Concurrent.Kernel.State.Moves.receive {β : Type} {state : State} {processId : PID} {select : Sender → Term → Option β}
    {message : Mail} {value : β} {remaining : List Mail}
    (selected : selectMessage select (state.process processId).mailbox = some (message, value, remaining)) :
    state.Moves p (state.modify processId fun process => { process with mailbox := remaining })
      (.receive processId message.1 message.2) := fun target => by
  simp only [Event.receiving, Event.delivering, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  unfold State.modify
  split
  · rename_i process found
    have counted := selectMessage_countP (fun mail => p mail.2) (by
      simpa [State.process, found] using selected)
    rw [State.pending_set]
    unfold State.pending
    have bound := State.held_le_pending (p := p) found
    by_cases same : processId = target
    · subst same
      simp only [↓reduceIte, decide_true, Bool.true_and]
      unfold ProcessState.held at bound ⊢
      simp only at counted ⊢
      split <;> simp_all <;> omega
    · simp [same]
  · rename_i found
    simp [State.process, found, selectMessage] at selected

/-- Handling a signal puts the copy it carries, if any, in the mailbox. -/
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.handle (state : State) (processId : PID) (waiting : Option Wait) (entry : Entry) :
    state.Grows p (state.handle processId waiting entry).1
      fun target => if processId = target ∧ entry.signal.carries p then 1 else 0 := by
  unfold State.handle
  dsimp only
  have none' : ∀ next : State, state.Grows p next (fun _ => 0) →
      state.Grows p next fun target => if processId = target ∧ entry.signal.carries p then 1 else 0 :=
    fun _ grows => grows.weaken fun _ => Nat.zero_le _
  split
  · rename_i message same
    exact (State.Grows.append _ _ _ _).weaken fun _ => by simp [same, Signal.carries]
  · rename_i alias message same
    split
    · exact (State.Grows.append _ _ _ _).weaken fun _ => by simp [same, Signal.carries]
    · exact none' _ (State.Grows.refl _)
  · exact none' _ (State.Grows.exitSignal plain _ _ _ _ _ _)
  · exact none' _ (by split; exact State.Grows.refl _; exact State.Grows.modify_keeps _ _)
  · exact none' _ (((by split; exact State.Grows.modify_keeps _ _; exact State.Grows.refl _) :
      state.Grows p _ fun _ => 0).trans (State.Grows.send _ _ _ _) |>.weaken fun _ => by simp [Signal.carries])
  · exact none' _ (by split; exact State.Grows.modify_keeps _ _; exact State.Grows.refl _)
  · exact none' _ (State.Grows.modify_keeps _ _)
  · exact none' _ (State.Grows.down plain _ _ _ _ _)
  · exact none' _ ((State.Grows.send _ _ _ _).weaken fun _ => by simp [Signal.carries])
  · split <;> exact none' _ (State.Grows.refl _)
  · split <;> exact none' _ (State.Grows.refl _)

omit plain in
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.popped {state : State} {processId : PID} {entry : Entry} {rest : List Entry}
    (queue : (state.process processId).queue = entry :: rest) (target : PID) :
    (state.set processId { state.process processId with queue := rest }).pending p target +
      (if processId = target ∧ entry.signal.carries p then 1 else 0) ≤ state.pending p target := by
  rw [State.pending_set]
  unfold State.pending
  by_cases same : processId = target
  · subst same
    have bound : (state.process processId).held p ≤ recordsHeld p state.processes processId := by
      unfold State.process
      cases found : state.record processId with
      | none => simp [ProcessState.held]
      | some before => exact State.held_le_pending found
    unfold ProcessState.held at bound ⊢
    rw [queue, List.countP_cons] at bound
    simp only [↓reduceIte, true_and]
    split <;> simp_all <;> omega
  · simp [same]

private theorem _root_.Lynx.Concurrent.Kernel.Task.moves_handle {α : Type} {state : State} {processId : PID} {task : Kernel.Task α}
    {transition : Transition α} (mem : transition ∈ task.handle state processId) :
    state.Moves p transition.state transition.event := by
  unfold Task.handle at mem
  dsimp only at mem
  split at mem
  · cases mem
  · rename_i entry rest queue
    have handled := State.Grows.handle plain (state.set processId { state.process processId with queue := rest })
      processId (task.wait.map (·.1)) entry
    generalize (state.set processId { state.process processId with queue := rest }).handle processId
      (task.wait.map (·.1)) entry = result at handled mem
    obtain ⟨next, resumed, exits⟩ := result
    have moved : state.Moves p next (.handle processId entry) := by
      intro target
      have := handled target
      have := State.Grows.popped (p := p) queue target
      simp only [Event.receiving, Event.delivering, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at *
      omega
    dsimp only at mem
    split at mem
    · simp only [List.mem_singleton] at mem
      subst mem
      unfold Task.ended
      intro target
      have := moved target
      refine Nat.le_trans (Nat.add_le_add_right (State.Grows.stop (p := p) next processId _ target) _) ?_
      simp only [Event.receiving, Event.delivering, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at *
      omega
    · split at mem <;> (simp only [List.mem_singleton] at mem; subst mem; exact moved)

omit plain in
private theorem _root_.Lynx.Concurrent.Kernel.Task.moves_choices {α : Type} {state : State} {processId : PID} {task : Kernel.Task α}
    {transition : Transition α} (mem : transition ∈ task.choices state processId) :
    state.Moves p transition.state transition.event := by
  unfold Task.choices at mem
  split at mem
  · simp only [Kernel.map_eq, List.mem_map] at mem
    obtain ⟨value, -, rfl⟩ := mem
    exact State.Moves.of_grows (State.Grows.refl _) fun _ => rfl
  · cases mem

omit plain in
/-- A message sent to `destination` delivers what its send adds. -/
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.sent {state next : State} {destination : PID} {message : Term} {event : Event}
    (grows : state.Grows p next fun other => if destination = other ∧ Signal.carries p (.message message) then 1 else 0)
    (delivering : ∀ target, event.delivering p target = (decide (destination = target) && p message)) :
    state.Grows p next fun target => if event.delivering p target then 1 else 0 :=
  grows.weaken fun target => by
    rw [delivering]
    by_cases same : destination = target <;> by_cases carried : p message <;> simp [same, carried, Signal.carries]

omit plain in
private theorem _root_.Lynx.Concurrent.Kernel.State.Moves.quiet_of {state next : State} {event : Event}
    (grows : state.Grows p next fun target => if event.delivering p target then 1 else 0)
    (quiet : ∀ target, event.receiving p target = false) : state.Moves p next event :=
  State.Moves.of_delivers grows quiet

omit plain in
private theorem _root_.Lynx.Concurrent.Kernel.State.Grows.returned {γ α : Type} (finish : Except Exception γ → Option (Except Exception α))
    (event : Event) (state : State) (processId : PID) (reason : Term) (result : Except Exception γ) :
    state.Grows p (Task.returned finish event state processId reason result).state fun _ => 0 :=
  ((State.Grows.stop _ _ _).trans (State.Grows.publishRecorded _ _ _)).weaken fun _ => by simp

private theorem _root_.Lynx.Concurrent.Kernel.Task.moves_own {α : Type} {state : State} {processId : PID} {task : Kernel.Task α}
    {transition : Transition α} (mem : transition ∈ task.own state processId) :
    state.Moves p transition.state transition.event := by
  obtain ⟨computation, finish, wait, loop⟩ := task
  cases wait with
  | some _ => cases mem
  | none =>
  unfold Task.own at mem
  dsimp only at mem
  have quiet : ∀ {next : State} {event : Event}, state.Grows p next (fun _ => 0) →
      (∀ target, event.receiving p target = false) → state.Moves p next event :=
    fun grows quiet => State.Moves.of_grows grows quiet
  split at mem
  · simp only [List.mem_singleton] at mem; subst mem
    exact quiet (State.Grows.remove _ _) fun _ => rfl
  · simp only [List.mem_singleton] at mem; subst mem
    exact quiet (State.Grows.returned _ _ _ _ _ _) fun _ => rfl
  · simp only [List.mem_singleton] at mem; subst mem
    exact quiet (State.Grows.returned _ _ _ _ _ _) fun _ => rfl
  · simp only [List.mem_singleton] at mem; subst mem
    exact quiet (State.Grows.read _ _ _) fun _ => rfl
  · simp only [List.mem_singleton] at mem; subst mem
    exact quiet (State.Grows.store _ _ _) fun _ => rfl
  · simp only [List.mem_singleton] at mem; subst mem
    exact quiet (State.Grows.spawnWith _ _ _) fun _ => rfl
  · rename_i destination message next
    simp only [List.mem_singleton] at mem; subst mem
    exact State.Moves.of_delivers (State.Grows.sent (State.Grows.send _ _ _ _) fun _ => rfl) fun _ => rfl
  · split at mem
    · rename_i selected
      simp only [List.mem_singleton] at mem; subst mem
      exact State.Moves.receive selected
    · split at mem
      · cases mem
      · cases mem
      · split at mem
        · cases mem
        · simp only [List.mem_singleton] at mem; subst mem
          exact quiet (State.Grows.refl _) fun _ => rfl
      · split at mem
        · cases mem
        · simp only [List.mem_singleton] at mem; subst mem
          exact quiet (State.Grows.unpark _ _) fun _ => rfl
  · rename_i query next
    have answer := State.Grows.request plain state processId next query
    revert mem answer
    generalize state.request processId next query = result
    intro mem answer
    cases result with
    | reply value replied =>
      dsimp only at mem
      split at mem
      · rename_i alias target message rest fused
        simp only [List.mem_singleton] at mem; subst mem
        obtain ⟨rfl, -, -, -⟩ := State.fusedSend_eq_some fused
        have grows : state.Grows p replied fun _ => 0 :=
          answer.weaken fun _ => by simp [Event.delivering]
        exact State.Moves.of_delivers (State.Grows.sent ((grows.trans (State.Grows.send _ _ _ _)).weaken
          fun _ => by simp) fun _ => rfl) fun _ => rfl
      · simp only [List.mem_singleton] at mem; subst mem
        exact State.Moves.of_delivers answer fun _ => rfl
    | wait wait next' =>
      simp only [List.mem_singleton] at mem; subst mem
      exact quiet answer fun _ => rfl
    | «continue» computation next' =>
      simp only [List.mem_singleton] at mem; subst mem
      exact quiet answer fun _ => rfl
    | suspended => cases mem

/-- A step of a configuration with its event: the copies on their way to
`target` after it, and the one it receives, if any, are at most those before
it and the one it delivers, if any. -/
private def _root_.Lynx.Concurrent.Kernel.Config.pending {α : Type} (p : Term → Bool) (target : PID) : Config α → Nat
  | .start .. => 0
  | .running state .. => state.pending p target

omit plain in
private theorem _root_.Lynx.Concurrent.Kernel.State.pending_fresh (elapsed : PID → Nat → Nat) (target : PID) :
    ({ elapsed } : State).pending p target = 0 := by
  simp [State.pending, recordsHeld]

omit plain in
private theorem _root_.Lynx.Concurrent.Kernel.State.pending_initial (env : Environment) (elapsed : PID → Nat → Nat) (target : PID) :
    (State.initial env elapsed).pending p target = 0 := by
  simp only [State.initial, State.pending, recordsHeld, List.countP_nil, Nat.add_zero]
  by_cases same : env.currentPid = target <;> simp [same, ProcessState.held]

private theorem _root_.Lynx.Concurrent.Kernel.Task.moves {α : Type} {state : State} {processId : PID} {task : Kernel.Task α}
    {transition : Transition α} (mem : transition ∈ task.transitions state processId) :
    state.Moves p transition.state transition.event := by
  simp only [Task.transitions, Kernel.append_eq, List.mem_append] at mem
  rcases mem with (mem | mem) | mem
  · exact Task.moves_own plain mem
  · exact Task.moves_handle plain mem
  · exact Task.moves_choices mem

private theorem _root_.Lynx.Concurrent.Kernel.Config.moves {α : Type} {first next : Config α} {event : Event} (step : Step first event next)
    (target : PID) : next.pending p target + (if event.receiving p target then 1 else 0) ≤
      first.pending p target + (if event.delivering p target then 1 else 0) := by
  have normal : ∀ {state next : State}, state.Grows p next (fun _ => 0) →
      next.normalize.pending p target ≤ state.pending p target := fun grows => by
    have := (grows.trans (State.Grows.normalize _)) target; simpa using this
  unfold Step Config.successors at step
  split at step
  · split at step
    · simp only [List.mem_singleton, Prod.mk.injEq] at step
      obtain ⟨rfl, rfl⟩ := step; simp [Config.pending, Event.receiving, Event.delivering]
    · simp only [List.mem_singleton, Prod.mk.injEq] at step
      obtain ⟨rfl, rfl⟩ := step; simp [Config.pending, Event.receiving, Event.delivering]
    · split at step
      · simp only [List.mem_singleton, Prod.mk.injEq] at step
        obtain ⟨rfl, rfl⟩ := step
        simp [Config.pending, Event.receiving, Event.delivering, State.pending_initial]
      · cases step
  · cases step
  · rename_i state tasks finished
    simp only [Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq, List.mem_append,
      List.mem_flatMap, List.mem_map, List.mem_filterMap, Prod.mk.injEq, Prod.exists] at step
    rcases step with (((⟨before, processId, task, after, -, transition, mem, rfl, rfl⟩ | ⟨processId, _, -, next, mem,
      rfl, rfl⟩) | ⟨processId, task, -, unparked⟩) | ⟨timer, firing, rfl, rfl⟩) | ⟨update, -, rfl, rfl⟩
    · have moved := Task.moves plain mem target
      unfold Transition.apply
      split
      · simp only [Config.pending, State.pending_fresh]; omega
      · have := (State.Grows.normalize (p := p) transition.state) target
        simp only [Config.pending] at this ⊢; omega
    · have := normal (State.Grows.phases plain mem)
      simp [Config.pending, Event.receiving, Event.delivering, this]
    · cases parked : (state.process processId).parked with
      | none => simp [parked] at unparked
      | some _ =>
        simp only [parked, Option.map_some, Option.some.injEq, Prod.mk.injEq] at unparked
        obtain ⟨rfl, rfl⟩ := unparked
        have := normal (State.Grows.unpark (p := p) state processId)
        simp [Config.pending, Event.receiving, Event.delivering, this]
    · have := normal (State.Grows.fire (p := p) (firstOfEach_mem firing))
      simp [Config.pending, Event.receiving, Event.delivering, this]
    · have := normal (State.Grows.commit (p := p) state)
      simp [Config.pending, Event.receiving, Event.delivering, this]

private theorem _root_.Lynx.Concurrent.Kernel.Run.moves {α : Type} {first last : Config α} {events : List Event} (run : Run first events last)
    (target : PID) : last.pending p target + receivedCount p target events ≤
      first.pending p target + deliveredCount p target events := by
  induction run with
  | refl => simp [receivedCount, deliveredCount]
  | step step _ ih =>
    have := Config.moves plain step target
    simp only [receivedCount, deliveredCount, List.countP_cons] at ih ⊢
    split <;> split <;> simp_all <;> omega

omit plain in
private theorem _root_.Lynx.Concurrent.Kernel.Run.received_le_delivered {α : Type} {env : Environment} {computation : Result α}
    {elapsed : PID → Nat → Nat} {turns : Option Nat} {events : List Event} {last : Config α}
    (run : Run (.start env computation elapsed turns) events last) (plain : ∀ message, p message = true → ¬RuntimeMade message)
    (target : PID) : receivedCount p target events ≤ deliveredCount p target events := by
  have := Run.moves plain run target
  simp only [Config.pending] at this
  omega

omit plain

/-- A history in which every process received at most as many messages of any
kind as events delivered to it, for messages the runtime does not make. -/
@[expose] def Counted (history : List Event) : Prop :=
  ∀ p : Term → Bool, (∀ message, p message = true → ¬RuntimeMade message) →
    ∀ target, receivedCount p target history ≤ deliveredCount p target history

/-- Counting causality: every run from a start is counted. That no message is
received before it was sent (`Lynx.Concurrent.Always.Causal`) does not give this
alone, which also rules out receiving a message sent once twice. -/
theorem _root_.Lynx.Concurrent.Kernel.Run.counted {α : Type} {env : Environment} {computation : Result α}
    {elapsed : PID → Nat → Nat} {turns : Option Nat} {events : List Event} {last : Config α}
    (run : Run (.start env computation elapsed turns) events last) : Counted events.reverse :=
  fun _ plain target => by
    simpa [receivedCount, deliveredCount, List.countP_reverse] using Run.received_le_delivered run plain target

/-- An event delivers to one target at most. -/
theorem _root_.Lynx.Concurrent.Event.delivering_target {p p' : Term → Bool} {target target' : PID} {event : Event}
    (first : event.delivering p target = true) (second : event.delivering p' target' = true) : target = target' := by
  cases event with
  | request processId query reply =>
    cases query <;> cases reply <;> simp_all [Event.delivering]
  | _ => simp_all [Event.delivering]

/-- The history of a trace up to any point, most recent first, is counted. -/
theorem _root_.Lynx.Concurrent.Trace.counted {α : Type} {computation : Result α} {events : List Event}
    (trace : Trace computation events) {past : List Event} (earlier : past <:+ events.reverse) : Counted past := by
  obtain ⟨later, same⟩ := earlier
  have : events = past.reverse ++ later.reverse := by
    rw [← List.reverse_append, same, List.reverse_reverse]
  subst this
  obtain ⟨_, _, run⟩ := trace.prefix
  simpa using Run.counted run

private theorem own_receiving (p : Term → Bool) (self : PID) (event : Event) :
    (event.own self).countP (Event.receiving p self) = if event.receiving p self then 1 else 0 := by
  cases event with
  | receive receiver sender message =>
    by_cases same : receiver = self <;> simp [Event.own, Event.receiving, same]
  | send sender receiver message => simp only [Event.own]; split <;> simp [Event.receiving]
  | monitorSend sender receiver alias reference message =>
    simp only [Event.own]; split <;> simp [Event.receiving]
  | timeout processId => simp only [Event.own]; split <;> simp [Event.receiving]
  | spawn parent child => simp only [Event.own]; split <;> simp [Event.receiving]
  | request processId query reply =>
    cases reply with
    | none => simp [Event.own, Event.receiving]
    | some reply => simp only [Event.own]; split <;> simp [Event.receiving]
  | _ => simp [Event.own, Event.receiving]

/-- What a process receives is in its own history. -/
theorem receivedCount_ownHistory (p : Term → Bool) (self : PID) :
    ∀ past, receivedCount p self (ownHistory self past) = receivedCount p self past
  | [] => rfl
  | event :: past => by
    have := receivedCount_ownHistory p self past
    simp only [receivedCount, ownHistory, ownAfter, List.countP_append, List.countP_reverse, List.countP_cons,
      own_receiving] at this ⊢
    omega

/-- An event that delivers is an own event of its sender, which delivers the same. -/
private theorem own_delivering (p : Term → Bool) (target : PID) {event : Event}
    (delivering : event.delivering p target = true) :
    ∃ sender, (event.own sender).countP (Event.delivering p target) = 1 := by
  cases event with
  | send sender receiver message =>
    exact ⟨sender, by simpa [Event.own] using delivering⟩
  | monitorSend sender receiver alias reference message =>
    exact ⟨sender, by simpa [Event.own, Event.delivering] using delivering⟩
  | request processId query reply =>
    cases reply with
    | none => simp [Event.delivering] at delivering
    | some reply =>
      have awaits : query.isPersistentAwait = false := by
        cases query <;> first | rfl | simp [Event.delivering] at delivering
      exact ⟨processId, by simpa [Event.own, awaits] using delivering⟩
  | _ => simp [Event.delivering] at delivering

private theorem sum_map_add {α : Type} (f g : α → Nat) :
    ∀ items : List α, (items.map fun item => f item + g item).sum = (items.map f).sum + (items.map g).sum
  | [] => rfl
  | item :: items => by simp only [List.map_cons, List.sum_cons, sum_map_add f g items]; omega

private theorem le_sum_map {α : Type} (f : α → Nat) {item : α} :
    ∀ {items : List α}, item ∈ items → f item ≤ (items.map f).sum
  | _ :: items, .head _ => by simp only [List.map_cons, List.sum_cons]; omega
  | _ :: items, .tail _ mem => by have := le_sum_map f mem; simp only [List.map_cons, List.sum_cons]; omega

/-- When only `senders` deliver messages `p` holds of to `target`, those
they deliver in their own histories, summed, are all. -/
theorem deliveredCount_le_ownHistories {p : Term → Bool} {target : PID} {senders : List PID} :
    ∀ {past : List Event}, (∀ other, ∀ event ∈ ownHistory other past, event.delivering p target = true → other ∈ senders) →
      deliveredCount p target past ≤ (senders.map fun sender => deliveredCount p target (ownHistory sender past)).sum
  | [], _ => Nat.zero_le _
  | event :: past, only => by
    have rest := deliveredCount_le_ownHistories (past := past) fun other found mem delivering =>
      only other found (by simp only [ownHistory, ownAfter, List.mem_append]; exact .inr mem) delivering
    have step : ∀ sender, deliveredCount p target (ownHistory sender (event :: past)) =
        (event.own sender).countP (Event.delivering p target) + deliveredCount p target (ownHistory sender past) := by
      intro sender
      simp only [deliveredCount, ownHistory, ownAfter, List.countP_append, List.countP_reverse]
    simp only [step, sum_map_add]
    have now : deliveredCount p target [event] ≤
        (senders.map fun sender => (event.own sender).countP (Event.delivering p target)).sum := by
      simp only [deliveredCount, List.countP_cons, List.countP_nil, Nat.zero_add]
      split
      · rename_i delivering
        obtain ⟨actor, once⟩ := own_delivering p target delivering
        have member : actor ∈ senders := by
          obtain ⟨found, mem, holds⟩ :=
            List.countP_pos_iff.mp (by rw [once]; decide : 0 < (event.own actor).countP (Event.delivering p target))
          exact only actor found (by simp only [ownHistory, ownAfter, List.mem_append, List.mem_reverse]; exact .inl mem)
            holds
        rw [← once]
        exact le_sum_map (fun sender => (event.own sender).countP (Event.delivering p target)) member
      · exact Nat.zero_le _
    have split : deliveredCount p target (event :: past) = deliveredCount p target [event] + deliveredCount p target past := by
      simp only [deliveredCount, List.countP_cons, List.countP_nil]
      omega
    omega

/-- When only `sender` delivers messages `p` holds of to `target`, as the
guarantees of processes' own events can say, those it delivers are all. -/
theorem deliveredCount_le_ownHistory {p : Term → Bool} {target sender : PID} {past : List Event}
    (only : ∀ other, ∀ event ∈ ownHistory other past, event.delivering p target = true → other = sender) :
    deliveredCount p target past ≤ deliveredCount p target (ownHistory sender past) := by
  simpa using deliveredCount_le_ownHistories (senders := [sender]) fun other event mem delivering =>
    List.mem_singleton.mpr (only other event mem delivering)

/-- An event that delivers to `target` a message `p` holds of delivers one
(`Event.Delivers`). -/
theorem delivers_of_delivering {p : Term → Bool} {target : PID} {event : Event}
    (delivering : event.delivering p target = true) : ∃ message, p message = true ∧ event.Delivers target message := by
  cases event with
  | send _ receiver message =>
    simp only [Event.delivering, Bool.and_eq_true, decide_eq_true_eq] at delivering
    exact ⟨message, delivering.2, delivering.1, rfl⟩
  | monitorSend _ receiver _ _ message =>
    simp only [Event.delivering, Bool.and_eq_true, decide_eq_true_eq] at delivering
    exact ⟨message, delivering.2, delivering.1, rfl⟩
  | request processId query reply =>
    cases query <;> cases reply <;> simp only [Event.delivering, Bool.false_eq_true] at delivering
    all_goals
      simp only [Bool.and_eq_true, decide_eq_true_eq] at delivering
      exact ⟨_, delivering.2, delivering.1.symm, rfl⟩
  | _ => simp [Event.delivering] at delivering

/-- An event sends at most one message other than one the runtime makes: the
one it names, or a timer's or an alias's. -/
theorem Sends.unique {self : PID} {event : Event} {message message' : Term} (first : Sends self event message)
    (second : Sends self event message') (plain : ¬RuntimeMade message) : message = message' := by
  rcases first with ⟨target, rfl⟩ | ⟨query, reply, target, rfl, delivers⟩
  · rcases second with ⟨_, same⟩ | ⟨_, _, _, same, -⟩ <;> cases same
    rfl
  · rcases second with ⟨_, same⟩ | ⟨query', reply', target', same, delivers'⟩
    · cases same
    · cases same
      rcases messages_shape delivers with ⟨alias, rfl⟩ | ⟨destination, duration, rfl⟩ | ⟨reference, giver, gift, rfl⟩
      · exact delivers.2.trans delivers'.2.symm
      · exact delivers.2.trans delivers'.2.symm
      · exact (plain (.inr (.inr (.inl ⟨_, _, _, rfl⟩)))).elim

end Lynx.Concurrent.Always

/-- A list without duplicates within another, and at least as long, holds
every element of it, as a quorum of distinct members holds every member. -/
theorem List.Nodup.mem_of_subset {α : Type} {l₁ l₂ : List α} (nodup : l₁.Nodup) (inside : l₁ ⊆ l₂)
    (long : l₂.length ≤ l₁.length) {a : α} (mem : a ∈ l₂) : a ∈ l₁ := by
  classical
  refine Classical.byContradiction fun missing => ?_
  have shorter := nodup.length_le_of_subset (l₂ := l₂.erase a) fun x found =>
    (List.mem_erase_of_ne fun (same : x = a) => missing (same ▸ found)).2 (inside found)
  rw [List.length_erase_of_mem mem] at shorter
  have : 0 < l₂.length := List.length_pos_of_mem mem
  omega

namespace Lynx.Concurrent.Always
end Lynx.Concurrent.Always
