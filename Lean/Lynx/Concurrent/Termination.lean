module

public import Lynx.Concurrent

/-! Every run ends. Each step of a process replaces its computation by what
follows it, possibly with a spawned child, starts waiting inside a request, or
ends the process. Every other step lowers the weight of the state: handling a
signal sends at most a lighter one, a phase of a process that ended sends at
most one signal, sending a parked monitor signal and firing a timer queue one
signal, and normalization only removes. So statements about the runs that can
no longer step cover every run. -/

public section

namespace Lynx.Concurrent.Kernel

open Lynx

attribute [local instance high] Kernel.pidBEq

/-- The steps a signal has left: requests are answered with one more signal,
and a link or a monitor handled adds what a process ending signals. -/
@[expose] def Signal.weight : Signal → Nat
  | .link | .monitor _ => 3
  | .isAlive | .unlink _ => 2
  | _ => 1

end Lynx.Concurrent.Kernel

namespace Lynx.Concurrent.Signal
export Lynx.Concurrent.Kernel.Signal (weight)
end Lynx.Concurrent.Signal

namespace Lynx.Concurrent.Kernel
open Lynx
attribute [local instance high] Kernel.pidBEq

/-- The phases a process ending will take once it deleted its ETS tables: its
links and watchers to signal. -/
@[expose] def ProcessState.dyingWeight (process : ProcessState) : Nat :=
  match process.dying with
  | some _ => 2 * (process.links.length + process.monitors.length) + 2
  | none => 0

/-- The steps a record has left outside its process's own steps: its queued
signals, its parked monitor signal, and the phases of a process that ended. -/
@[expose] def ProcessState.weight (process : ProcessState) : Nat :=
  (process.queue.map (·.signal.weight)).sum + (if process.parked.isSome then 4 else 0) +
    match process.exiting with
    | some exiting => 2 * (exiting.links.length + exiting.downs.length) + 1
    | none => process.dyingWeight

/-- The steps a table has left: its owner may still end and leave it to its
heir, which then owns it. -/
@[expose] def Table.weight (table : Table) : Nat :=
  match table.heir with
  | some (heir, _) => if heir == table.owner then 1 else 3
  | none => 1

/-- The weight of a list of tables. -/
@[expose] def tablesWeight (tables : List Table) : Nat := (tables.map Table.weight).sum

/-- The weight of a list of records. -/
@[expose] def recordsWeight (records : List (PID × ProcessState)) : Nat := (records.map (·.2.weight)).sum

/-- The steps the records, the timers and the staged persistent term update
have left: a timer fires and its message is then handled, and an update
becomes visible. -/
@[expose] def State.weight (state : State) : Nat :=
  recordsWeight state.processes + 2 * state.timers.length + (if state.persistent.staged.isSome then 1 else 0) +
    tablesWeight state.tables

/-! ### Records -/

theorem recordsWeight_cons (record : PID × ProcessState) (rest : List (PID × ProcessState)) :
    recordsWeight (record :: rest) = record.2.weight + recordsWeight rest := by
  simp [recordsWeight]

theorem recordsWeight_insertSorted (processId : PID) (process : ProcessState)
    (records : List (PID × ProcessState)) :
    recordsWeight (insertSorted processId process records) = process.weight + recordsWeight records := by
  induction records with
  | nil => simp [insertSorted, recordsWeight]
  | cons head rest ih =>
    simp only [insertSorted]
    split <;> simp only [recordsWeight_cons, ih] <;> omega

/-- Removing the records of a process removes at least the weight of the one it finds. -/
theorem recordsWeight_filter (processId : PID) (records : List (PID × ProcessState)) :
    recordsWeight (records.filter (·.1 != processId)) +
      ((records.lookup processId).map ProcessState.weight).getD 0 ≤ recordsWeight records := by
  induction records with
  | nil => simp [recordsWeight]
  | cons head rest ih =>
    obtain ⟨other, record⟩ := head
    by_cases same : other = processId
    · subst same
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.lookup_cons,
        beq_self_eq_true, Option.map_some, Option.getD_some, recordsWeight_cons]
      have : recordsWeight (rest.filter (·.1 != other)) ≤ recordsWeight rest := by
        have := ih; omega
      omega
    · have differ : (other != processId) = true := by simp [same]
      have differ' : (processId == other) = false := by simp [Ne.symm same]
      simp only [List.filter_cons, differ, ↓reduceIte, List.lookup_cons, differ', recordsWeight_cons]
      omega

/-- Replacing a record changes the weight by at most the difference of the two records. -/
theorem State.weight_set (state : State) (processId : PID) (process : ProcessState) :
    (state.set processId process).weight + (state.process processId).weight ≤
      state.weight + process.weight := by
  have filtered := recordsWeight_filter processId state.processes
  simp only [State.weight, State.set, insertRecord, Kernel.kernelInsertSorted_eq, recordsWeight_insertSorted, Kernel.filter_eq]
  simp only [State.process, State.record, Kernel.lookup_eq]
  cases found : state.processes.lookup processId with
  | none => simp only [found, Option.map_none, Option.getD_none] at filtered; simp [ProcessState.weight, ProcessState.dyingWeight]; omega
  | some record => simp only [found, Option.map_some, Option.getD_some] at filtered; simp; omega


/-- Replacing a record by a lighter one lowers the weight. -/
private theorem State.weight_set_lt {state : State} {processId : PID} {process : ProcessState}
    (lighter : process.weight < (state.process processId).weight) : (state.set processId process).weight < state.weight := by
  have := state.weight_set processId process
  omega

/-- A change that adds at most `extra` to a record adds at most that to the state. -/
theorem State.weight_modify (state : State) (processId : PID) (change : ProcessState → ProcessState)
    (lighter : ∀ process, (change process).weight ≤ process.weight + extra) :
    (state.modify processId change).weight ≤ state.weight + extra := by
  unfold State.modify
  split
  · rename_i process found
    have set := state.weight_set processId (change process)
    rw [show state.process processId = process by simp [State.process, found]] at set
    have := lighter process
    omega
  · omega

/-- A change that keeps a record's queue, parked signal and phases keeps the weight. -/
theorem State.weight_modify_same (state : State) (processId : PID) (change : ProcessState → ProcessState)
    (same : ∀ process, (change process).queue = process.queue ∧ (change process).parked = process.parked ∧
      (change process).exiting = process.exiting ∧ (change process).dyingWeight ≤ process.dyingWeight) :
    (state.modify processId change).weight ≤ state.weight := by
  have := state.weight_modify (extra := 0) processId change fun process => by
    obtain ⟨queue, parked, exiting, dying⟩ := same process
    unfold ProcessState.weight
    rw [queue, parked, exiting]
    cases process.exiting <;> dsimp only <;> omega
  simpa using this

/-- Removing links keeps a record's dying weight or lowers it. -/
private theorem ProcessState.dyingWeight_links (process : ProcessState) (keep : PID × Option Nat → Bool) (eager : List PID) :
    ({ process with links := Kernel.filter keep process.links, eagerExits := eager } : ProcessState).dyingWeight ≤
      process.dyingWeight := by
  have := List.length_filter_le keep process.links
  simp only [ProcessState.dyingWeight, Kernel.filter_eq]
  split <;> omega

/-- Removing links keeps a record's dying weight or lowers it. -/
private theorem ProcessState.dyingWeight_filter (process : ProcessState) (keep : PID × Option Nat → Bool) :
    ({ process with links := Kernel.filter keep process.links } : ProcessState).dyingWeight ≤
      process.dyingWeight :=
  process.dyingWeight_links keep process.eagerExits

/-- Adding a link or a monitor adds at most two to a record's dying weight. -/
private theorem ProcessState.dyingWeight_add (process : ProcessState) (links : List (PID × Option Nat))
    (monitors : List (List Nat × PID)) (grows : links.length + monitors.length ≤ process.links.length + process.monitors.length + 1) :
    ({ process with links, monitors } : ProcessState).dyingWeight ≤ process.dyingWeight + 2 := by
  simp only [ProcessState.dyingWeight]
  split <;> omega


theorem State.weight_append (state : State) (processId source : PID) (message : Term) :
    (state.append processId source message).weight ≤ state.weight :=
  state.weight_modify_same processId _ fun _ => ⟨rfl, rfl, rfl, Nat.le_of_eq rfl⟩

/-- The weight of a queue. -/
@[expose] def queueWeight (queue : List Entry) : Nat := (queue.map (·.signal.weight)).sum

theorem ProcessState.weight_eq (process : ProcessState) :
    process.weight = queueWeight process.queue + (if process.parked.isSome then 4 else 0) +
      match process.exiting with
      | some exiting => 2 * (exiting.links.length + exiting.downs.length) + 1
      | none => process.dyingWeight := rfl

/-- Adding a signal to a record's queue adds its weight. -/
theorem State.weight_push (state : State) (processId : PID) (entry : Entry) :
    (state.modify processId fun process => { process with queue := Kernel.append process.queue [entry] }).weight ≤
      state.weight + entry.signal.weight :=
  state.weight_modify processId _ fun process => by
    simp [ProcessState.weight_eq, queueWeight, Kernel.append_eq, ProcessState.dyingWeight]; omega

/-- Queueing a signal adds at most its weight, as does falling back. -/
theorem State.weight_fallback (state : State) (source target : PID) (signal : Signal) :
    (state.fallback source target signal).weight ≤ state.weight + signal.weight := by
  unfold State.fallback
  split
  · refine Nat.le_trans (state.weight_push source _) ?_; simp [Signal.weight]
  · refine Nat.le_trans (state.weight_push source _) ?_; simp [Signal.weight]
  · have := state.weight_modify_same source
      (fun process => { process with links := Kernel.filter (·.1 != target) process.links })
      fun process => ⟨rfl, rfl, rfl, process.dyingWeight_filter _⟩
    omega
  · refine Nat.le_trans (state.weight_push source _) ?_; simp [Signal.weight]
  · omega

theorem State.weight_enqueue (state : State) (source target : PID) (signal : Signal) :
    (state.enqueue source target signal).weight ≤ state.weight + signal.weight := by
  unfold State.enqueue
  split
  · rename_i process found
    split
    · have set := state.weight_set target { process with queue := Kernel.append process.queue [{ source, signal }] }
      rw [show state.process target = process by simp [State.process, found]] at set
      have heavier : ({ process with queue := Kernel.append process.queue [{ source, signal }] } : ProcessState).weight =
          process.weight + signal.weight := by
        simp only [ProcessState.weight_eq, queueWeight, Kernel.append_eq, List.map_append, List.map_cons,
          List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, ProcessState.dyingWeight]
        omega
      omega
    · exact state.weight_fallback source target signal
  · exact state.weight_fallback source target signal

theorem State.weight_unpark (state : State) (processId : PID) :
    (state.unpark processId).weight + (if (state.process processId).parked.isSome then 1 else 0) ≤
      state.weight := by
  cases parked : (state.process processId).parked with
  | none => simp [State.unpark, parked]
  | some found =>
    obtain ⟨target, reference⟩ := found
    simp only [State.unpark, parked, Option.isSome_some, ↓reduceIte]
    have modified : (state.modify processId fun process => { process with parked := none }).weight + 4 ≤
        state.weight := by
      unfold State.modify
      split
      · rename_i process found
        have set := state.weight_set processId { process with parked := none }
        have equal : state.process processId = process := by simp [State.process, found]
        rw [equal] at set parked
        have lighter : ({ process with parked := none } : ProcessState).weight + 4 = process.weight := by
          simp only [ProcessState.weight_eq, parked, Option.isSome_some, ↓reduceIte, Option.isSome_none,
            Bool.false_eq_true, ProcessState.dyingWeight]
          omega
        dsimp only
        omega
      · rename_i none
        simp only [State.record, Kernel.lookup_eq] at none
        simp [State.process, State.record, Kernel.lookup_eq, none] at parked
    have queued := (state.modify processId fun process => { process with parked := none }).weight_enqueue
      processId target (.monitor reference)
    simp only [Signal.weight] at queued
    omega

theorem State.weight_send (state : State) (source target : PID) (signal : Signal) :
    (state.send source target signal).weight ≤ state.weight + signal.weight := by
  have unparked := state.weight_unpark source
  have queued := state.weight_enqueue source target signal
  have queued' := (state.unpark source).weight_enqueue source target signal
  cases parked : (state.process source).parked with
  | none => simpa [State.send, parked] using queued
  | some found =>
    obtain ⟨other, reference⟩ := found
    by_cases same : other = target
    · simp only [State.send, parked, same, beq_self_eq_true, ↓reduceIte]; omega
    · have differ : (other == target) = false := by simp [same]
      simp only [State.send, parked, differ, Bool.false_eq_true, ↓reduceIte]; omega

/-! ### Normalization -/

theorem sum_filter_le (weight : γ → Nat) (keep : γ → Bool) (items : List γ) :
    ((items.filter keep).map weight).sum ≤ (items.map weight).sum := by
  induction items with
  | nil => simp
  | cons head rest ih => simp only [List.filter_cons]; split <;> simp <;> omega

theorem sum_map_le {first second : γ → Nat} (items : List γ) (le : ∀ item ∈ items, first item ≤ second item) :
    (items.map first).sum ≤ (items.map second).sum := by
  induction items with
  | nil => simp
  | cons head rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have := le head (by simp)
    have := ih fun item mem => le item (by simp [mem])
    omega

theorem ProcessState.weight_normalizeRecord (state : State) (processId : PID) (process : ProcessState) :
    (state.normalizeRecord processId process).weight ≤ process.weight := by
  have queue := sum_filter_le (·.signal.weight) (state.keepEntry processId process) process.queue
  have answers := sum_filter_le (·.signal.weight) state.answersEntry process.queue
  unfold State.normalizeRecord
  simp only [Kernel.filter_eq]
  split
  · rename_i exiting found
    have := List.length_filter_le (fun target => !state.gone target) exiting.links
    have := List.length_filter_le (fun down : List Nat × PID => !state.gone down.2) exiting.downs
    simp only [ProcessState.weight_eq, queueWeight, found]
    split <;> simp_all <;> omega
  · rename_i none
    have := List.length_filter_le (fun link : PID × Option Nat => !(link.2.isSome && state.gone link.1)) process.links
    have := List.length_filter_le (fun monitor : List Nat × PID => !state.gone monitor.2) process.monitors
    simp only [ProcessState.weight_eq, queueWeight, none, ProcessState.dyingWeight]
    cases process.dying <;> dsimp only <;> omega

theorem State.weight_normalize (state : State) : state.normalize.weight ≤ state.weight := by
  simp only [State.normalize_eq, State.weight, recordsWeight, Kernel.map_eq, Kernel.filter_eq]
  have filtered := sum_filter_le (·.2.weight) (fun record : PID × ProcessState => !record.2.finished)
    (state.processes.map fun record => (record.1, state.normalizeRecord record.1 record.2))
  have mapped : ((state.processes.map fun record => (record.1, state.normalizeRecord record.1 record.2)).map
      (·.2.weight)).sum ≤ (state.processes.map (·.2.weight)).sum := by
    simp only [List.map_map]
    exact sum_map_le _ fun record _ => ProcessState.weight_normalizeRecord state record.1 record.2
  omega

/-! ### Steps -/

theorem State.weight_exitSignal (state : State) (target source : PID) (reason : Term) (linked normalKills : Bool) :
    (state.exitSignal target source reason linked normalKills).1.weight ≤ state.weight := by
  have links := state.weight_modify_same target
    (fun process => { process with links := Kernel.filter (·.1 != source) process.links })
    fun process => ⟨rfl, rfl, rfl, process.dyingWeight_filter _⟩
  have appended := State.weight_append (state.modify target fun process =>
    { process with links := Kernel.filter (·.1 != source) process.links }) target source
    (.tuple #[.atom "EXIT", .pid source, reason])
  have appended' := State.weight_append state target source (.tuple #[.atom "EXIT", .pid source, reason])
  unfold State.exitSignal
  dsimp only
  repeat' split
  all_goals (dsimp only; omega)

/-- Handling a signal sends at most a lighter one. -/
theorem State.weight_handle (state : State) (processId : PID) (waiting : Option Wait) (entry : Entry) :
    (state.handle processId waiting entry).1.weight + 1 ≤ state.weight + entry.signal.weight := by
  obtain ⟨source, signal⟩ := entry
  have same := fun (change : ProcessState → ProcessState) (keeps : ∀ process, (change process).queue = process.queue ∧
      (change process).parked = process.parked ∧ (change process).exiting = process.exiting ∧
      (change process).dyingWeight ≤ process.dyingWeight) =>
    state.weight_modify_same processId change keeps
  have grows := fun (change : ProcessState → ProcessState) (keeps : ∀ process, (change process).queue = process.queue ∧
      (change process).parked = process.parked ∧ (change process).exiting = process.exiting ∧
      (change process).dyingWeight ≤ process.dyingWeight + 2) =>
    state.weight_modify (extra := 2) processId change fun process => by
      obtain ⟨queue, parked, exiting, dying⟩ := keeps process
      unfold ProcessState.weight
      rw [queue, parked, exiting]
      cases process.exiting <;> dsimp only <;> omega
  cases signal with
  | message message => have := state.weight_append processId source message; simp [State.handle, Signal.weight]; omega
  | aliasMessage alias message =>
    have := state.weight_append processId source message
    simp only [State.handle, Signal.weight]; split <;> (try dsimp only) <;> omega
  | exit reason linked normalKills =>
    have := state.weight_exitSignal processId source reason linked normalKills
    simp only [State.handle, Signal.weight]; omega
  | link =>
    have := grows (fun process => { process with links := Kernel.append process.links [(source, none)] })
      fun process => ⟨rfl, rfl, rfl, process.dyingWeight_add _ _ (by simp [Kernel.append_eq]; omega)⟩
    simp only [State.handle, Signal.weight]; split <;> (try dsimp only) <;> omega
  | unlink id =>
    have removed := same (fun process => { process with links := Kernel.filter (·.1 != source) process.links })
      fun process => ⟨rfl, rfl, rfl, process.dyingWeight_filter _⟩
    have sent := state.weight_send processId source (.unlinkAck id)
    have sent' := (state.modify processId fun process =>
      { process with links := Kernel.filter (·.1 != source) process.links }).weight_send processId source (.unlinkAck id)
    simp only [State.handle, Signal.weight] at *; split <;> (try dsimp only) <;> omega
  | unlinkAck id =>
    have := same (fun process => { process with links := Kernel.filter (fun link => !(link.1 == source && link.2 == some id)) process.links })
      fun process => ⟨rfl, rfl, rfl, process.dyingWeight_filter _⟩
    simp only [State.handle, Signal.weight]; split <;> (try dsimp only) <;> omega
  | monitor reference =>
    have := grows (fun process => { process with monitors := Kernel.append process.monitors [(reference, source)] })
      fun process => ⟨rfl, rfl, rfl, process.dyingWeight_add _ _ (by simp [Kernel.append_eq]; omega)⟩
    simp only [State.handle, Signal.weight]; omega
  | down reference reason =>
    have := same (·.down source reference reason) fun process => by
      unfold ProcessState.down; dsimp only; split <;> (try split) <;> exact ⟨rfl, rfl, rfl, Nat.le_of_eq rfl⟩
    simp only [State.handle, State.down, Signal.weight]; omega
  | isAlive =>
    have := state.weight_send processId source (.reply (.atom "true"))
    simp only [State.handle, Signal.weight] at *; omega
  | reply value => simp only [State.handle, Signal.weight]; split <;> (try dsimp only) <;> omega
  | flush => simp only [State.handle, Signal.weight]; split <;> (try dsimp only) <;> omega

theorem State.weight_answer (state : State) (processId : PID) (entry : Entry) :
    (state.answer processId entry).weight + 1 ≤ state.weight + entry.signal.weight := by
  obtain ⟨source, signal⟩ := entry
  cases signal with
  | link => have := state.weight_send processId source (.exit (.atom "noproc") true false)
            simp only [State.answer, Signal.weight] at *; omega
  | monitor reference => have := state.weight_send processId source (.down reference (.atom "noproc"))
                         simp only [State.answer, Signal.weight] at *; omega
  | isAlive => have := state.weight_send processId source (.reply (.atom "false"))
               simp only [State.answer, Signal.weight] at *; omega
  | _ => simp [State.answer, Signal.weight]

/-- A link exit sends at most one light signal. -/
theorem State.weight_linkExit (state : State) (processId target : PID) (reason : Term) :
    (state.linkExit processId target reason).weight ≤ state.weight + 1 := by
  have eager := fun (base : State) => base.weight_modify_same target
    (fun other => { other with
      links := Kernel.filter (·.1 != processId) other.links
      eagerExits := insertPid processId other.eagerExits })
    fun other => ⟨rfl, rfl, rfl, other.dyingWeight_links _ _⟩
  have sent := state.weight_send processId target (.exit reason true false)
  simp only [Signal.weight] at sent
  unfold State.linkExit
  split
  · have := eager state; omega
  · omega

/-- A link exit that only removes a link keeps the weight or lowers it. -/
private theorem State.weight_linkExit_eager (state : State) (processId target : PID) (reason : Term)
    (eager : state.eagerLink processId target reason = true) :
    (state.linkExit processId target reason).weight ≤ state.weight := by
  unfold State.linkExit
  simp only [eager, ↓reduceIte]
  exact state.weight_modify_same target _ fun other => ⟨rfl, rfl, rfl, other.dyingWeight_links _ _⟩

/-- A phase signaling a link lowers the weight. -/
theorem State.weight_linkPhase {state next : State} {processId target : PID}
    (phase : state.linkPhase processId target = some next) : next.weight < state.weight := by
  unfold State.linkPhase at phase
  split at phase
  · rename_i process found
    have equal : state.process processId = process := by simp [State.process, found]
    split at phase
    · rename_i exiting exits
      split at phase
      · rename_i mem
        simp only [Option.some.injEq] at phase; subst phase
        simp only [Kernel.contains_eq, List.elem_eq_mem, decide_eq_true_eq] at mem
        have shorter : (exiting.links.filter (· != target)).length < exiting.links.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨target, mem, by simp⟩
        have set := state.weight_set processId
          { process with exiting := some { exiting with links := Kernel.filter (· != target) exiting.links } }
        rw [equal] at set
        have lighter : ({ process with exiting := some { exiting with
            links := Kernel.filter (· != target) exiting.links } } : ProcessState).weight + 2 ≤ process.weight := by
          simp only [ProcessState.weight_eq, exits, Kernel.filter_eq]; omega
        have sent := (state.set processId { process with exiting := some { exiting with
          links := Kernel.filter (· != target) exiting.links } }).weight_linkExit processId target exiting.reason
        omega
      · simp at phase
    · simp at phase
  · simp at phase

/-- Removing a table lowers the weight of a list of tables. -/
private theorem tablesWeight_filter_lt {tables : List Table} {table : Table} (mem : table ∈ tables)
    (keep : Table → Bool) (dropped : keep table = false) :
    tablesWeight (tables.filter keep) < tablesWeight tables := by
  induction tables with
  | nil => cases mem
  | cons first rest ih =>
    have positive : ∀ table : Table, 0 < table.weight := by
      intro table; unfold Table.weight; split
      · split <;> omega
      · omega
    have le := sum_filter_le Table.weight keep rest
    simp only [tablesWeight, List.filter_cons, List.map_cons, List.sum_cons] at ih le ⊢
    rcases List.mem_cons.mp mem with rfl | inside
    · simp only [dropped, Bool.false_eq_true, ↓reduceIte]; have := positive table; omega
    · have := ih inside
      split <;> (try simp only [List.map_cons, List.sum_cons]) <;> omega

/-- Changing tables without raising any table's weight keeps their weight or lowers it. -/
private theorem tablesWeight_map_le (tables : List Table) (change : Table → Table)
    (lighter : ∀ table, (change table).weight ≤ table.weight) :
    tablesWeight (tables.map change) ≤ tablesWeight tables := by
  induction tables with
  | nil => simp [tablesWeight]
  | cons first rest ih =>
    have := lighter first
    simp only [tablesWeight, List.map_map, List.map_cons, List.sum_cons] at ih ⊢
    simp only [Function.comp_def] at ih ⊢
    omega

/-- Changing tables, one of them to a lighter one and none to a heavier one,
lowers their weight by the difference. -/
private theorem tablesWeight_map_lt {tables : List Table} {table : Table} (mem : table ∈ tables)
    (change : Table → Table) (lighter : ∀ table, (change table).weight ≤ table.weight)
    (lower : (change table).weight + 2 ≤ table.weight) :
    tablesWeight (tables.map change) + 2 ≤ tablesWeight tables := by
  induction tables with
  | nil => cases mem
  | cons first rest ih =>
    have rest' := tablesWeight_map_le rest change lighter
    simp only [tablesWeight, List.map_map, List.map_cons, List.sum_cons, Function.comp_def] at ih rest' ⊢
    rcases List.mem_cons.mp mem with rfl | inside
    · omega
    · have := ih inside; have := lighter first; omega

/-- Deleting a table lowers the weight. -/
private theorem State.weight_release {state : State} {table : Table} (mem : table ∈ state.tables) :
    (state.release table.reference).weight < state.weight := by
  have shorter := tablesWeight_filter_lt mem (·.reference != table.reference) (by simp)
  simp only [State.release, State.weight, Kernel.filter_eq]
  omega

/-- A table given to its heir is lighter, and no other is heavier. -/
private theorem Table.weight_inherit (table : Table) (processId : PID) :
    (table.inherit processId).weight ≤ table.weight ∧
      (∀ heir gift, table.heir = some (heir, gift) → table.owner = processId → heir ≠ processId →
        (table.inherit processId).weight + 2 ≤ table.weight) := by
  unfold Table.inherit
  cases found : table.heir with
  | none => simp
  | some pair =>
    obtain ⟨heir, gift⟩ := pair
    simp only
    split
    · rename_i changes
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at changes
      have differ : (heir == processId) = false := by simp [changes.2]
      simp only [Table.weight, found, beq_self_eq_true, ↓reduceIte, changes.1, differ, Bool.false_eq_true]
      refine ⟨by omega, fun heir' gift' same _ _ => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      omega
    · rename_i keeps
      refine ⟨Nat.le_refl _, fun heir' gift' same owner differ => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      simp [owner, differ] at keeps

/-- A process ending gives a table it owns to its heir, or deletes it,
lowering the weight. -/
private theorem State.weight_bequeath {state : State} {processId : PID} {reference : List Nat}
    (owned : Kernel.any state.tables (fun table => table.reference == reference && table.owner == processId) = true) :
    (state.bequeath processId reference).weight < state.weight := by
  have found : ∃ table, Kernel.find? (·.reference == reference) state.tables = some table := by
    simp only [Kernel.find?_eq, Kernel.any_eq, List.any_eq_true, Bool.and_eq_true] at owned ⊢
    obtain ⟨table, mem, same, _⟩ := owned
    exact Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨table, mem, same⟩)
  obtain ⟨table, found⟩ := found
  have mem := List.mem_of_find?_eq_some (by simpa [Kernel.find?_eq] using found)
  have same := List.find?_some (by simpa [Kernel.find?_eq] using found)
  simp only [beq_iff_eq] at same
  subst same
  have released := State.weight_release mem
  unfold State.bequeath
  rw [found]
  dsimp only
  split
  · rename_i heir gift heirOf
    split
    · rename_i inherits
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at inherits
      obtain ⟨⟨owner, inherits⟩, running⟩ := inherits
      have lighter := tablesWeight_map_lt mem (fun other : Table =>
        if other.reference == table.reference then other.inherit processId else other)
        (fun other => by
          split
          · exact (Table.weight_inherit other processId).1
          · exact Nat.le_refl _)
        (by simp only [beq_self_eq_true, ↓reduceIte]
            exact (Table.weight_inherit table processId).2 heir gift heirOf owner inherits)
      have inherited : ({ state with tables := Kernel.map (fun other : Table =>
          if other.reference == table.reference then other.inherit processId else other) state.tables } : State).weight + 2
            ≤ state.weight := by
        simp only [State.weight, Kernel.map_eq]; omega
      split
      · rename_i gift'
        have sent := ({ state with tables := Kernel.map (fun other : Table =>
          if other.reference == table.reference then other.inherit processId else other) state.tables } : State).weight_send
          processId heir (.message (Table.transfer table.reference processId gift'))
        simp only [Signal.weight] at sent
        omega
      · omega
    · exact released
  · exact released

/-- Inserting a PID adds one. -/
private theorem length_insertPid (processId : PID) : ∀ pids : List PID, (insertPid processId pids).length = pids.length + 1
  | [] => rfl
  | other :: rest => by
    simp only [insertPid]
    split
    · simp
    · simp [length_insertPid processId rest]

/-- Folding a list with a step that adds at most one adds at most its length. -/
private theorem length_foldl_le (insert : List PID → PID × Option Nat → List PID)
    (grows : ∀ links link, (insert links link).length ≤ links.length + 1) :
    ∀ (links : List (PID × Option Nat)) (start : List PID),
      (links.foldl insert start).length ≤ start.length + links.length
  | [], _ => by simp
  | link :: rest, start => by
    simp only [List.foldl_cons, List.length_cons]
    have := length_foldl_le insert grows rest (insert start link)
    have := grows start link
    omega

/-- Looking up another process past inserting a record. -/
private theorem lookup_insertSorted_other {β : Type} {processId other : PID} (differ : other ≠ processId) (process : β) :
    ∀ records : List (PID × β), (insertSorted processId process records).lookup other = records.lookup other
  | [] => by
    have ne : (other == processId) = false := beq_eq_false_iff_ne.mpr differ
    simp [insertSorted, List.lookup, ne]
  | (first, record) :: rest => by
    have ne : (other == processId) = false := beq_eq_false_iff_ne.mpr differ
    simp only [insertSorted]
    split
    · simp [List.lookup, ne]
    · simp only [List.lookup]
      split
      · rfl
      · exact lookup_insertSorted_other differ process rest

/-- Looking up the process past inserting its record, once no other has its PID. -/
private theorem lookup_insertSorted_self {β : Type} (processId : PID) (process : β) :
    ∀ records : List (PID × β), (insertSorted processId process (records.filter (·.1 != processId))).lookup
      processId = some process
  | [] => by simp [insertSorted]
  | (first, record) :: rest => by
    by_cases same : first = processId
    · subst same
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact lookup_insertSorted_self first process rest
    · simp only [List.filter_cons, show (first != processId) = true by simp [same], ↓reduceIte, insertSorted]
      have ne : (processId == first) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
      split
      · simp [List.lookup]
      · simp only [List.lookup, ne]
        exact lookup_insertSorted_self processId process rest

/-- Looking up another process past removing a record. -/
private theorem lookup_filter_other {β : Type} {processId other : PID} (differ : other ≠ processId) :
    ∀ records : List (PID × β), (records.filter (·.1 != processId)).lookup other = records.lookup other
  | [] => rfl
  | (first, record) :: rest => by
    simp only [List.filter_cons]
    by_cases same : first = processId
    · subst same
      have : (other == first) = false := by simp [differ]
      simp [List.lookup, this, lookup_filter_other differ rest]
    · simp only [show (first != processId) = true by simp [same], ↓reduceIte, List.lookup]
      split
      · rfl
      · exact lookup_filter_other differ rest

/-- Changing a record keeps the others. -/
private theorem State.record_modify_other (state : State) {processId other : PID} (differ : other ≠ processId)
    (change : ProcessState → ProcessState) : (state.modify processId change).record other = state.record other := by
  unfold State.modify
  split
  · simp only [State.record, State.set, insertRecord, Kernel.kernelInsertSorted_eq, Kernel.filter_eq, Kernel.lookup_eq,
      lookup_insertSorted_other differ, lookup_filter_other differ]
  · rfl

/-- Applying the link exits that only remove a link keeps the weight or lowers it. -/
private theorem State.weight_eagerLinks (processId : PID) (reason : Term) :
    ∀ (links : List PID) (state : State), (links.foldl (fun state target =>
      if state.eagerLink processId target reason then
        (state.modify processId fun process => { process with exiting := process.exiting.map fun exiting =>
          { exiting with links := Kernel.filter (· != target) exiting.links } }).linkExit processId target reason
      else state) state).weight ≤ state.weight
  | [], _ => Nat.le_refl _
  | target :: rest, state => by
    simp only [List.foldl_cons]
    refine Nat.le_trans (State.weight_eagerLinks processId reason rest _) ?_
    split
    · rename_i eager
      have removed := state.weight_modify processId (extra := 0) (fun process => { process with
          exiting := process.exiting.map fun exiting =>
            { exiting with links := Kernel.filter (· != target) exiting.links } }) fun process => by
        cases found : process.exiting with
        | none => simp [ProcessState.weight_eq, found, ProcessState.dyingWeight]
        | some exiting =>
          have := List.length_filter_le (· != target) exiting.links
          simp only [ProcessState.weight_eq, found, Option.map_some, Kernel.filter_eq]
          omega
      have eager' : (state.modify processId fun process => { process with
          exiting := process.exiting.map fun exiting =>
            { exiting with links := Kernel.filter (· != target) exiting.links } }).eagerLink processId target
            reason = true := by
        rw [← eager]
        by_cases same : target = processId
        · subst same
          unfold State.modify
          split
          · rename_i process found
            have set : ∀ change : ProcessState, (state.set target change).record target = some change := by
              intro change
              simp only [State.record, State.set, insertRecord, Kernel.kernelInsertSorted_eq, Kernel.filter_eq,
                Kernel.lookup_eq]
              exact lookup_insertSorted_self target change _
            simp only [State.eagerLink, State.alive, State.process, set, found, Option.isNone_map,
              Option.getD_some]
          · rfl
        · have keeps := state.record_modify_other same (fun process => { process with
              exiting := process.exiting.map fun exiting =>
                { exiting with links := Kernel.filter (· != target) exiting.links } })
          simp only [State.eagerLink, State.alive, State.process, keeps]
      have := (state.modify processId _).weight_linkExit_eager processId target reason eager'
      simp only [Nat.add_zero] at removed
      omega
    · exact Nat.le_refl _

/-- The record of a process ending once its tables are gone is lighter. -/
private theorem ProcessState.weight_terminated (process : ProcessState) (keep : Entry → Bool) (reason : Term)
    (insert : List PID → PID × Option Nat → List PID) (grows : ∀ links link, (insert links link).length ≤ links.length + 1)
    (dying : process.dying.isSome) (live : process.exiting = none) :
    ({ process with
        mailbox := [], queue := Kernel.filter keep process.queue, parked := none
        exiting := some { reason, links := List.foldl insert [] process.links, downs := process.monitors } } :
      ProcessState).weight < process.weight := by
  have queue := sum_filter_le (·.signal.weight) keep process.queue
  have links := length_foldl_le insert grows process.links []
  obtain ⟨reason', dying⟩ := Option.isSome_iff_exists.mp dying
  simp only [ProcessState.weight_eq, queueWeight, live, ProcessState.dyingWeight, dying, Kernel.filter_eq,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.zero_add] at queue links ⊢
  split <;> omega

/-- A process ending once its tables are gone lowers the weight. -/
private theorem State.weight_terminate_dying {state : State} {processId : PID} {process : ProcessState} {reason : Term}
    (found : state.record processId = some process) (dying : process.dying.isSome)
    (live : process.exiting = none) :
    (state.terminate processId reason).weight < state.weight := by
  unfold State.terminate
  dsimp only
  have equal : state.process processId = process := by simp [State.process, found]
  rw [equal, Kernel.foldl_eq]
  refine Nat.lt_of_le_of_lt (State.weight_eagerLinks processId reason _ _) ?_
  refine Nat.lt_of_lt_of_le (State.weight_set_lt ?_) ?_
  · show _ < (state.process processId).weight
    rw [equal]
    refine ProcessState.weight_terminated process _ reason _ ?_ dying live
    intro links ⟨peer, unlinking⟩
    dsimp only
    split
    · rw [length_insertPid]; exact Nat.le_refl _
    · omega
  · have timers := List.length_filter_le (·.destination != processId) state.timers
    have tables := sum_filter_le Table.weight (·.owner != processId) state.tables
    simp only [State.weight, tablesWeight, Kernel.filter_eq] at timers tables ⊢
    omega

/-- A phase sending a `DOWN` or answering a request lowers the weight. -/
theorem State.weight_phase {state next : State} {processId : PID} (phase : state.phase processId = some next) :
    next.weight < state.weight := by
  unfold State.phase at phase
  split at phase
  · rename_i process found
    have equal : state.process processId = process := by simp [State.process, found]
    split at phase
    · rename_i exiting exits
      have weight : process.weight = queueWeight process.queue + (if process.parked.isSome then 4 else 0) +
          (2 * (exiting.links.length + exiting.downs.length) + 1) := by
        simp [ProcessState.weight_eq, exits]
      split at phase
      · simp at phase
      · rename_i reference watcher rest links downs
        simp only [Option.some.injEq] at phase; subst phase
        have set := state.weight_set processId { process with exiting := some { exiting with downs := rest } }
        rw [equal] at set
        have lighter : ({ process with exiting := some { exiting with downs := rest } } : ProcessState).weight + 2 =
            process.weight := by
          simp [ProcessState.weight_eq, links, downs] at weight ⊢; omega
        have sent := (state.set processId { process with exiting := some { exiting with downs := rest } }).weight_send
          processId watcher (.down reference exiting.reason)
        simp only [Signal.weight] at sent; omega
      · split at phase
        · rename_i entry rest queue
          simp only [Option.some.injEq] at phase; subst phase
          have set := state.weight_set processId { process with queue := rest }
          rw [equal] at set
          have lighter : ({ process with queue := rest } : ProcessState).weight + entry.signal.weight =
              process.weight := by
            simp only [ProcessState.weight_eq, queueWeight, queue, List.map_cons, List.sum_cons,
              ProcessState.dyingWeight]; omega
          have answered := (state.set processId { process with queue := rest }).weight_answer processId entry
          omega
        · simp at phase
    · rename_i live
      split at phase
      · rename_i reason dying
        split at phase
        · simp at phase
        · simp only [Option.some.injEq] at phase; subst phase
          exact State.weight_terminate_dying found (by simp [dying]) live
      · simp at phase
  · simp at phase

/-- Deleting a table of a process ending lowers the weight. -/
private theorem State.weight_releasePhase {state next : State} {processId : PID} {reference : List Nat}
    (phase : state.releasePhase processId reference = some next) : next.weight < state.weight := by
  unfold State.releasePhase at phase
  split at phase
  · split at phase
    · rename_i owned
      simp only [Option.some.injEq] at phase; subst phase
      simp only [Bool.and_eq_true] at owned
      exact State.weight_bequeath owned.2
    · simp at phase
  · simp at phase

/-- Every phase of a process that ended lowers the weight. -/
theorem State.weight_phases {state next : State} {processId : PID} (mem : next ∈ state.phases processId) :
    next.weight < state.weight := by
  simp only [State.phases, Kernel.append_eq, Kernel.filterMap_eq, List.mem_append, List.mem_filterMap] at mem
  rcases mem with (⟨target, -, phase⟩ | mem) | ⟨reference, -, phase⟩
  · exact state.weight_linkPhase phase
  · split at mem
    · rename_i found
      simp only [List.mem_singleton] at mem; subst mem
      exact state.weight_phase found
    · simp at mem
  · exact state.weight_releasePhase phase

theorem mem_firstOfEach {seen : List (List Nat)} {timers : List Timer} {timer : Timer}
    (mem : timer ∈ firstOfEach seen timers) : timer ∈ timers := by
  induction timers generalizing seen with
  | nil => simp [firstOfEach] at mem
  | cons head rest ih =>
    simp only [firstOfEach, Kernel.contains_eq] at mem
    split at mem
    · exact List.mem_cons_of_mem _ (ih mem)
    · simp only [List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih mem)

/-- A timer firing lowers the weight. -/
theorem State.weight_fire {state : State} {timer : Timer} (mem : timer ∈ state.timers) :
    (state.fire timer).weight < state.weight := by
  have shorter : (state.timers.filter (·.reference != timer.reference)).length <
      state.timers.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨timer, mem, by simp⟩
  have queued := ({ state with timers := Kernel.filter (·.reference != timer.reference) state.timers } : State).weight_enqueue
    clock timer.destination (.message timer.message)
  simp only [State.fire, State.weight, Kernel.filter_eq, Signal.weight] at queued ⊢
  omega

/-- A staged persistent term update becoming visible lowers the weight. -/
theorem State.weight_commit {state : State} {update : Update} (staged : state.persistent.staged = some update) :
    state.commit.weight < state.weight := by
  simp only [State.commit, staged, State.weight, Option.isSome_some, Option.isSome_none, ↓reduceIte,
    Bool.false_eq_true]
  omega

/-! ### Processes -/

/-- A computation and what follows it: the continuation of its request, or a
child it spawns. A request may also continue with a receive that then
continues with it, or with an error. -/
private inductive Follows : (Σ β, Result β) → (Σ β, Result β) → Prop where
  | get : Follows ⟨β, next env⟩ ⟨β, .get next⟩
  | set : Follows ⟨β, next⟩ ⟨β, .set env next⟩
  /-- A read taken with the write right after it (`State.read`). -/
  | getSet {β : Type} {next : Environment → Result β} {env updated : Environment} {next' : Result β}
      (set : next env = .set updated next') : Follows ⟨β, next'⟩ ⟨β, .get next⟩
  | spawned : Follows ⟨β, next child⟩ ⟨β, Result.schedule options computation next⟩
  | child : Follows ⟨Term, computation⟩ ⟨β, Result.schedule options computation next⟩
  | send : Follows ⟨β, next⟩ ⟨β, .send destination message next⟩
  | receive : Follows ⟨β, next value⟩ ⟨β, .receive timeout select next⟩
  | request : Follows ⟨β, next reply⟩ ⟨β, .request query next⟩
  /-- A monitor taken with the send right after it (`State.fusedSend`). -/
  | requestSend {β : Type} {query : Request} {next : Term → Result β} {reply message : Term}
      {destination : PID} {rest : Result β} (sent : next reply = .send destination message rest) :
      Follows ⟨β, rest⟩ ⟨β, .request query next⟩
  | requestReceive {γ : Type} {select : Environment → Sender → Term → Option γ} :
      Follows ⟨β, .receive timeout select fun _ => next reply⟩ ⟨β, .request query next⟩
  | requestError : Follows ⟨β, .error exception⟩ ⟨β, .request query next⟩
  /-- A loop out of turns waits forever. -/
  | requestIdle : Follows ⟨β, Loop.idle⟩ ⟨β, .request (.iterate fuel argument) next⟩
  /-- A persistent term update continues by waiting for it to become visible. -/
  | requestAwait (staging : query ≠ .persistentAwait) :
      Follows ⟨β, .request .persistentAwait fun _ => next reply⟩ ⟨β, .request query next⟩

/-- What follows a request does not depend on the request. -/
private theorem Follows.request_any {item : Σ β, Result β} {query : Request} {next : Term → Result β}
    (staging : query ≠ .persistentAwait) (follows : Follows item ⟨β, .request (.alive []) next⟩) :
    Follows item ⟨β, .request query next⟩ := by
  cases follows with
  | request => exact .request
  | requestSend sent => exact .requestSend sent
  | requestReceive => exact .requestReceive
  | requestError => exact .requestError
  | requestAwait => exact .requestAwait staging

/-- Waiting forever is followed only by what its request leads to, which ends. -/
private theorem idle_acc {β : Type} : Acc Follows ⟨β, (Loop.idle : Result β)⟩ := by
  have error : ∀ exception, Acc Follows ⟨β, (.error exception : Result β)⟩ :=
    fun _ => ⟨_, fun _ follows => by cases follows⟩
  have receives : ∀ {γ : Type} timeout (select : Environment → Sender → Term → Option γ) exception,
      Acc Follows ⟨β, (.receive timeout select fun _ => .error exception : Result β)⟩ :=
    fun _ _ _ => ⟨_, fun _ follows => by cases follows; exact error _⟩
  refine ⟨_, fun _ follows => ?_⟩
  cases follows with
  | request => exact error _
  | requestSend sent => cases sent
  | requestReceive => exact receives _ _ _
  | requestError => exact error _
  | requestAwait =>
    refine ⟨_, fun _ follows => ?_⟩
    cases follows with
    | request => exact error _
    | requestSend sent => cases sent
    | requestReceive => exact receives _ _ _
    | requestError => exact error _
    | requestAwait staging => exact absurd rfl staging

private theorem follows_acc {β : Type} (computation : Result β) :
    Acc Follows ⟨β, computation⟩ := by
  induction computation with
  | ok | error => exact ⟨_, fun _ follows => by cases follows⟩
  | get next ih =>
    exact ⟨_, fun _ follows => by
      cases follows with
      | get => exact ih _
      | @getSet _ _ env _ _ set =>
        have acc := ih env
        rw [set] at acc
        exact acc.inv .set⟩
  | set env next ih => exact ⟨_, fun _ follows => by cases follows; exact ih⟩
  | schedule options child next childIh nextIh =>
    exact ⟨_, fun _ follows => by cases follows <;> first | exact nextIh _ | exact childIh⟩
  | send destination message next ih => exact ⟨_, fun _ follows => by cases follows; exact ih⟩
  | receive timeout select next ih => exact ⟨_, fun _ follows => by cases follows; exact ih _⟩
  | request query next ih =>
    refine ⟨_, fun _ follows => ?_⟩
    cases follows with
    | request => exact ih _
    | @requestSend _ _ _ reply _ _ _ sent =>
      have acc := ih reply
      rw [sent] at acc
      exact acc.inv .send
    | requestReceive => exact ⟨_, fun _ follows => by cases follows; exact ih _⟩
    | requestError => exact ⟨_, fun _ follows => by cases follows⟩
    | requestIdle => exact idle_acc
    | requestAwait =>
      refine ⟨_, fun _ follows => ?_⟩
      cases follows with
      | request => exact ih _
      | @requestSend _ _ _ reply _ _ _ sent =>
        simp only at sent
        rename_i outer _ _ _ _
        have acc := ih outer
        rw [sent] at acc
        exact acc.inv .send
      | requestReceive => exact ⟨_, fun _ follows => by cases follows; exact ih _⟩
      | requestError => exact ⟨_, fun _ follows => by cases follows⟩
      | requestAwait staging => exact absurd rfl staging

/-- A process's computation, and whether it waits inside a request. A waiting
process continues with its request's continuation. -/
private inductive Below : (Σ β, Result β × Bool) → (Σ β, Result β × Bool) → Prop where
  | step {β β' : Type} {next : Result β'} {current : Result β} {waiting : Bool}
      (follows : Follows ⟨β', next⟩ ⟨β, current⟩) : Below ⟨β', (next, false)⟩ ⟨β, (current, waiting)⟩
  | waits {β : Type} {query : Request} {next : Term → Result β} {current : Result β}
      (request : current = .request query next) (staging : query ≠ .persistentAwait) :
      Below ⟨β, (.request (.alive []) next, true)⟩ ⟨β, (current, false)⟩

private theorem below_acc : ∀ (β : Type) (computation : Result β), Acc Follows ⟨β, computation⟩ →
    ∀ waiting, Acc Below ⟨β, (computation, waiting)⟩ := by
  intro β computation accessible
  generalize equal : (⟨β, computation⟩ : Σ β, Result β) = item at accessible
  induction accessible generalizing β computation with
  | intro item _ ih =>
    subst equal
    have below : ∀ {γ : Type} {next : Result γ}, Follows ⟨γ, next⟩ ⟨β, computation⟩ →
        ∀ waiting, Acc Below ⟨γ, (next, waiting)⟩ :=
      fun follows waiting => ih _ follows _ _ rfl waiting
    have waitingAcc : Acc Below ⟨β, (computation, true)⟩ := ⟨_, fun other below' => by
      cases below' with
      | step follows => exact below follows false⟩
    intro waiting
    cases waiting
    · refine ⟨_, fun other below' => ?_⟩
      cases below' with
      | step follows => exact below follows false
      | @waits _ query next _ request staging =>
        subst request
        exact ⟨_, fun other below' => by
          cases below' with
          | step follows => exact below (Follows.request_any (query := query) staging follows) false⟩
    · exact waitingAcc

/-- How far a process's loop is: one it may start is above every count of
turns left, each turn lowers the count, and a process spawned in a loop is
below every count. -/
private def Loop.rank : Loop β → Nat × Nat
  | .top _ => (1, 0)
  | .turns remaining .. => (0, remaining + 1)
  | .within _ => (0, 0)

private abbrev rank (task : Task α) : Nat × Nat := task.loop.rank

/-- A process's loop, its computation, and whether it waits. -/
private def entry (item : PID × Task α) : (Nat × Nat) × Σ β, Result β × Bool :=
  (rank item.2, ⟨item.2.β, match item.2.wait with
    | none => (item.2.computation, false)
    | some (_, next) => (.request (.alive []) next, true)⟩)

/-- A process below another: with fewer turns of its loop left, or as many and
what follows its computation. -/
private abbrev Down : (Nat × Nat) × (Σ β, Result β × Bool) → (Nat × Nat) × (Σ β, Result β × Bool) → Prop :=
  Prod.Lex (Prod.Lex (· < ·) (· < ·)) Below

/-- A process with its loop as far as another, below it. -/
private theorem down_of_below {task task' : Task α} {processId processId' : PID}
    (same : rank task = rank task') (below : Below (entry (processId, task)).2 (entry (processId', task')).2) :
    Down (entry (processId, task)) (entry (processId', task')) := by
  unfold entry at *
  rw [same]
  exact Prod.Lex.right _ below

/-- A process with fewer turns of its loop left than another, below it. -/
private theorem down_of_rank {task task' : Task α} {processId processId' : PID}
    (lower : Prod.Lex (· < ·) (· < ·) (rank task) (rank task')) :
    Down (entry (processId, task)) (entry (processId', task')) :=
  Prod.Lex.left _ _ lower

/-- A request continuing with a computation continues with what follows it. -/
private theorem request_continue {state answered : State} {processId : PID} {next : Term → Result β}
    {query : Request} {computation : Result β}
    (continued : state.request processId next query = .continue computation answered) :
    Follows ⟨β, computation⟩ ⟨β, .request query next⟩ := by
  cases query <;> simp only [State.request, State.stage] at continued <;> (repeat' split at continued) <;>
    first
      | (simp only [Answer.continue.injEq] at continued; obtain ⟨rfl, -⟩ := continued
         first
           | exact .requestReceive
           | exact .requestError
           | exact .requestAwait (by simp))
      | simp at continued

/-- A process continuing once its request returns a value is below it: with
its continuation, or a turn of its loop, which lowers the loop's count or follows
the request. -/
private theorem continue_down {processId : PID} {loop : Loop β} {query : Request} {next : Term → Result β}
    {value : Term} {finish : Except Exception β → Option (Except Exception α)} :
    Down (entry (processId, (⟨(loop.continue query next value).1, finish, none, (loop.continue query next value).2⟩ : Task α)))
      (entry (processId, (⟨.request query next, finish, none, loop⟩ : Task α))) := by
  cases query
  case iterate fuel argument =>
    cases loop with
    | top => exact down_of_rank (by simp only [rank, Loop.continue, Loop.rank]; exact .left _ _ (by omega))
    | turns remaining body =>
      cases remaining with
      | zero => exact down_of_below (by rfl) (by simp only [entry, Loop.continue]; exact Below.step .requestIdle)
      | succ remaining =>
        exact down_of_rank (by simp only [rank, Loop.continue, Loop.rank]; exact .right _ (by omega))
    | within remaining =>
      rcases remaining with _ | _ | remaining
      · exact down_of_below (by rfl) (by simp only [entry, Loop.continue]; exact Below.step .request)
      · exact down_of_below (by rfl) (by simp only [entry, Loop.continue]; exact Below.step .requestIdle)
      · exact down_of_below (by rfl) (by simp only [entry, Loop.continue]; exact Below.step .request)
  all_goals exact down_of_below (by rfl) (by simp only [entry, Loop.continue]; exact Below.step .request)

/-- What a read continues with follows it. -/
private theorem Follows.read {state : State} {processId : PID} {next : Environment → Result β}
    {env : Environment} : Follows ⟨β, (state.read processId (next env)).2⟩ ⟨β, .get next⟩ := by
  generalize continued : next env = computation
  cases computation with
  | set => exact .getSet continued
  | _ => simp only [State.read]; rw [← continued]; exact .get

/-- What a step of a process itself leaves follows it. -/
private theorem own_below {state : State} {processId : PID} {task : Task α} {transition : Transition α}
    (possible : transition ∈ task.own state processId) :
    ∀ item ∈ transition.tasks, Down (entry item) (entry (processId, task)) := by
  obtain ⟨computation, finish, wait, loop⟩ := task
  cases wait with
  | some => simp [Task.own] at possible
  | none =>
    cases computation with
    | ok | error =>
      intro item mem
      simp only [Task.own] at possible
      (try split at possible) <;> simp_all [Task.returned, Task.ended]
    | get =>
      simp only [Task.own, List.mem_singleton] at possible; subst possible
      simp only [List.mem_singleton, forall_eq]; refine down_of_below (by rfl) ?_; simp only [entry]; exact Below.step .read
    | set =>
      simp only [Task.own, List.mem_singleton] at possible; subst possible
      simp only [List.mem_singleton, forall_eq]; refine down_of_below (by rfl) ?_; simp only [entry]; exact Below.step .set
    | send =>
      simp only [Task.own, List.mem_singleton] at possible; subst possible
      simp only [List.mem_singleton, forall_eq]; refine down_of_below (by rfl) ?_; simp only [entry]; exact Below.step .send
    | schedule options child next =>
      simp only [Task.own, List.mem_singleton] at possible; subst possible
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨down_of_below (by rfl) (by simp only [entry]; exact Below.step .spawned), ?_⟩
      cases loop
      · exact down_of_below (by rfl) (by simp only [entry, Task.child]; exact Below.step .child)
      · exact down_of_rank (by simp only [rank, Task.child, Loop.child, Loop.rank]; exact .right _ (by omega))
      · exact down_of_below (by rfl) (by simp only [entry, Task.child]; exact Below.step .child)
    | receive timeout select next =>
      simp only [Task.own] at possible
      split at possible
      · simp only [List.mem_singleton] at possible; subst possible
        simp only [List.mem_singleton, forall_eq]; refine down_of_below (by rfl) ?_; simp only [entry]; exact Below.step .receive
      · split at possible <;> (try split at possible) <;> simp only [List.mem_singleton, List.not_mem_nil] at possible <;>
          subst possible <;> simp only [List.mem_singleton, forall_eq] <;>
          exact down_of_below (by rfl) (by simp only [entry]; exact Below.step .receive)
    | request query next =>
      simp only [Task.own] at possible
      split at possible
      · split at possible <;> simp only [List.mem_singleton] at possible <;> subst possible <;>
          simp only [List.mem_singleton, forall_eq]
        · rename_i alias target message rest fused
          obtain ⟨rfl, sent, -, -⟩ := State.fusedSend_eq_some fused
          exact down_of_below (by rfl) (by simp only [entry]; exact Below.step (.requestSend sent))
        · exact continue_down
      · rename_i computation answered continued
        simp only [List.mem_singleton] at possible; subst possible
        simp only [List.mem_singleton, forall_eq]
        exact down_of_below (by rfl) (by simp only [entry]; exact Below.step (request_continue continued))
      · rename_i waiting answered waited
        simp only [List.mem_singleton] at possible; subst possible
        simp only [List.mem_singleton, forall_eq]
        refine down_of_below (by rfl) ?_
        simp only [entry]
        refine Below.waits rfl ?_
        rintro rfl
        simp only [State.request] at waited
        repeat' split at waited
        all_goals simp at waited
      · simp at possible

/-- Handling a signal leaves the process as it is, resumes it, or ends it. -/
private theorem handle_tasks {state : State} {processId : PID} {task : Task α} {transition : Transition α}
    (possible : transition ∈ task.handle state processId) :
    (transition.tasks = [(processId, task)] ∧ transition.state.weight < state.weight) ∨
      (∀ item ∈ transition.tasks, Down (entry item) (entry (processId, task))) := by
  simp only [Task.handle] at possible
  split at possible
  · simp at possible
  · rename_i entry' rest queue
    have set := state.weight_set processId { state.process processId with queue := rest }
    have weighed := (state.set processId { state.process processId with queue := rest }).weight_handle
      processId (Option.map (·.1) task.wait) entry'
    have lighter : ({ state.process processId with queue := rest } : ProcessState).weight + entry'.signal.weight =
        (state.process processId).weight := by
      simp only [ProcessState.weight_eq, queueWeight, queue, List.map_cons, List.sum_cons,
        ProcessState.dyingWeight]; omega
    generalize handled : (state.set processId { state.process processId with queue := rest }).handle processId
      (Option.map (·.1) task.wait) entry' = result at possible weighed
    obtain ⟨handledState, resumed, exits⟩ := result
    dsimp only at weighed set lighter
    split at possible
    · simp only [List.mem_singleton] at possible; subst possible
      exact .inr (by simp [Task.ended])
    · split at possible
      · rename_i value _ finish wait next
        simp only [List.mem_singleton] at possible; subst possible
        exact .inr (by simp only [List.mem_singleton, forall_eq]; refine down_of_below (by rfl) ?_; simp only [entry]; exact Below.step .request)
      · simp only [List.mem_singleton] at possible; subst possible
        refine .inl ⟨rfl, ?_⟩
        dsimp only
        omega

/-! ### Runs -/

/-- One item of a list replaced by any number of items below it. -/
private def Replaces (below : γ → γ → Prop) (next current : List γ) : Prop :=
  ∃ before item after replacement, current = before ++ item :: after ∧
    next = before ++ replacement ++ after ∧ ∀ new ∈ replacement, below new item

private theorem replaces_cons {below : γ → γ → Prop} {next rest : List γ} {head : γ}
    (replaces : Replaces below next (head :: rest)) :
    (∃ replacement, next = replacement ++ rest ∧ ∀ new ∈ replacement, below new head) ∨
      ∃ next', next = head :: next' ∧ Replaces below next' rest := by
  obtain ⟨before, item, after, replacement, current, rfl, smaller⟩ := replaces
  cases before with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at current
    obtain ⟨rfl, rfl⟩ := current
    exact .inl ⟨replacement, by simp, smaller⟩
  | cons first before =>
    simp only [List.cons_append, List.cons.injEq] at current
    obtain ⟨rfl, rfl⟩ := current
    exact .inr ⟨before ++ replacement ++ after, by simp, before, item, after, replacement, rfl, rfl,
      smaller⟩

/-- Replacing items by items below them, where nothing descends forever, ends. -/
private theorem replaces_acc {below : γ → γ → Prop} :
    ∀ items : List γ, (∀ item ∈ items, Acc below item) → Acc (Replaces below) items := by
  intro items
  induction items with
  | nil =>
    intro _
    refine ⟨_, fun next replaces => ?_⟩
    obtain ⟨before, item, after, -, current, -⟩ := replaces
    simp at current
  | cons head rest ih =>
    intro accessible
    have restAcc := ih fun item mem => accessible item (by simp [mem])
    suffices prepend : ∀ head, Acc below head → ∀ rest, Acc (Replaces below) rest →
        Acc (Replaces below) (head :: rest) from
      prepend head (accessible head (by simp)) rest restAcc
    intro head headAcc
    induction headAcc with
    | intro head _ headIh =>
      intro rest restAcc
      induction restAcc with
      | intro rest restSmaller restIh =>
        refine ⟨_, fun next replaces => ?_⟩
        rcases replaces_cons replaces with ⟨replacement, rfl, smaller⟩ | ⟨next', rfl, replaces'⟩
        · have : ∀ replacement : List γ, (∀ new ∈ replacement, below new head) →
              Acc (Replaces below) (replacement ++ rest) := by
            intro replacement smaller
            induction replacement with
            | nil => exact ⟨_, restSmaller⟩
            | cons new others ih =>
              exact headIh new (smaller new (by simp)) _
                (ih fun item mem => smaller item (by simp [mem]))
          exact this replacement smaller
        · exact restIh next' replaces'

private theorem choices_below {state : State} {processId : PID} {task : Task α} {transition : Transition α}
    (possible : transition ∈ task.choices state processId) :
    ∀ item ∈ transition.tasks, Down (entry item) (entry (processId, task)) := by
  unfold Task.choices at possible
  split at possible
  · simp only [Kernel.map_eq, List.mem_map] at possible
    obtain ⟨value, -, rfl⟩ := possible
    simp only [List.mem_singleton, forall_eq]; refine down_of_below (by rfl) ?_; simp only [entry]; exact Below.step .request
  · simp at possible

/-- The processes' computations, and the weight of the state. -/
private def measure (state : State) (tasks : List (PID × Task α)) :
    List ((Nat × Nat) × Σ β, Result β × Bool) × Nat :=
  (tasks.map entry, state.weight)

private abbrev Lower : List ((Nat × Nat) × Σ β, Result β × Bool) × Nat →
    List ((Nat × Nat) × Σ β, Result β × Bool) × Nat → Prop :=
  Prod.Lex (Replaces Down) (· < ·)

/-- A step of a process replaces it by what follows it, or keeps it and lowers the weight. -/
private theorem process_step {state : State} {tasks before after : List (PID × Task α)}
    {processId : PID} {task : Task α} (split : tasks = before ++ (processId, task) :: after)
    {transition : Transition α} (possible : transition ∈ task.transitions state processId) :
    Lower (measure transition.state.normalize (Kernel.append (Kernel.append before transition.tasks) after))
      (measure state tasks) := by
  simp only [Task.transitions, Kernel.append_eq, List.mem_append] at possible
  have normalized := transition.state.weight_normalize
  rcases possible with (possible | possible) | possible
  · exact .left _ _ ⟨before.map entry, entry (processId, task), after.map entry,
      transition.tasks.map entry, by simp [split], by simp, fun new mem => by
        simp only [List.mem_map] at mem
        obtain ⟨item, mem, rfl⟩ := mem
        exact own_below possible item mem⟩
  · rcases handle_tasks possible with ⟨same, lighter⟩ | below
    · have : (Kernel.append (Kernel.append before transition.tasks) after).map entry = tasks.map entry := by
        simp [split, same]
      simp only [measure, this]
      exact .right _ (by omega)
    · exact .left _ _ ⟨before.map entry, entry (processId, task), after.map entry,
        transition.tasks.map entry, by simp [split], by simp, fun new mem => by
          simp only [List.mem_map] at mem
          obtain ⟨item, mem, rfl⟩ := mem
          exact below item mem⟩
  · exact .left _ _ ⟨before.map entry, entry (processId, task), after.map entry,
      transition.tasks.map entry, by simp [split], by simp, fun new mem => by
        simp only [List.mem_map] at mem
        obtain ⟨item, mem, rfl⟩ := mem
        exact choices_below possible item mem⟩

private theorem exhausted_acc (state : State) (tasks : List (PID × Task α)) (finished : Option (Except Exception α)) :
    Acc (fun next first => ∃ event, Step first event next) (Config.running state tasks finished true) :=
  ⟨_, fun _ ⟨_, step⟩ => by simp [Step, Config.successors] at step⟩

private theorem running_acc :
    ∀ (state : State) (tasks : List (PID × Task α)) (finished : Option (Except Exception α)) (exhausted : Bool),
      Acc (fun next first => ∃ event, Step first event next) (Config.running state tasks finished exhausted) := by
  intro state tasks finished exhausted
  cases exhausted
  case true => exact exhausted_acc state tasks finished
  have accessible : Acc Lower (measure state tasks) :=
    Prod.lexAccessible (replaces_acc _ fun (item : (Nat × Nat) × Σ β, Result β × Bool) _ =>
        Prod.lexAccessible (Prod.lexAccessible (Nat.lt_wfRel.wf.apply _) (fun _ => Nat.lt_wfRel.wf.apply _) _)
          (fun inner => below_acc inner.1 inner.2.1 (follows_acc _) inner.2.2) _)
      (fun _ => Nat.lt_wfRel.wf.apply _) _
  generalize equal : measure state tasks = current at accessible
  induction accessible generalizing state tasks finished with
  | intro current _ ih =>
    refine ⟨_, fun next ⟨event, step⟩ => ?_⟩
    simp only [Step, Config.successors, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
      List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap, Prod.exists] at step
    rcases step with (((⟨before, processId, task, after, split, transition, possible, same⟩ |
      ⟨processId, process, mem, phased⟩) | ⟨processId, process, mem, unparked⟩) | ⟨timer, mem, fired⟩) |
      ⟨update, staged, committed⟩
    · simp only [Prod.mk.injEq] at same
      obtain ⟨-, rfl⟩ := same
      unfold Transition.apply
      split
      · exact exhausted_acc _ _ _
      · exact ih _ (equal ▸ process_step (eq_of_mem_splits split) possible) _ _ _ rfl
    · obtain ⟨next', phase, same⟩ := phased
      simp only [Prod.mk.injEq] at same
      obtain ⟨-, rfl⟩ := same
      have := state.weight_phases phase
      have := next'.weight_normalize
      exact ih _ (equal ▸ .right _ (by omega)) _ _ _ rfl
    · cases parked : (state.process processId).parked with
      | none => simp [parked] at unparked
      | some _ =>
        simp only [parked, Option.map_some, Option.some.injEq, Prod.mk.injEq] at unparked
        obtain ⟨-, rfl⟩ := unparked
        have unparks := state.weight_unpark processId
        have := (state.unpark processId).weight_normalize
        simp only [parked, Option.isSome_some, ↓reduceIte] at unparks
        exact ih _ (equal ▸ .right _ (by omega)) _ _ _ rfl
    · simp only [Prod.mk.injEq] at fired
      obtain ⟨-, rfl⟩ := fired
      have := State.weight_fire (mem_firstOfEach mem)
      have := (state.fire timer).weight_normalize
      exact ih _ (equal ▸ .right _ (by omega)) _ _ _ rfl
    · simp only [Prod.mk.injEq] at committed
      obtain ⟨-, rfl⟩ := committed
      have := State.weight_commit (Option.mem_toList.mp staged)
      have := state.commit.weight_normalize
      exact ih _ (equal ▸ .right _ (by omega)) _ _ _ rfl

/-- No run goes on forever: steps are well-founded. -/
theorem Config.terminates :
    WellFounded (fun next first : Config α => ∃ event, Step first event next) := by
  refine ⟨fun config => ?_⟩
  cases config with
  | running state tasks finished exhausted => exact running_acc state tasks finished exhausted
  | start env computation =>
    have accessible := follows_acc computation
    generalize equal : (⟨α, computation⟩ : Σ β, Result β) = current at accessible
    induction accessible generalizing env computation with
    | intro current _ ih =>
      refine ⟨_, fun next ⟨event, step⟩ => ?_⟩
      simp only [Step, Config.successors] at step
      cases computation with
      | get next =>
        simp only [List.mem_singleton, Prod.mk.injEq] at step
        obtain ⟨-, rfl⟩ := step
        exact ih _ (equal ▸ .get) _ _ rfl
      | set env' next =>
        simp only [List.mem_singleton, Prod.mk.injEq] at step
        obtain ⟨-, rfl⟩ := step
        exact ih _ (equal ▸ .set) _ _ rfl
      | _ =>
        simp [isRequest] at step <;> obtain ⟨-, rfl⟩ := step <;> exact running_acc _ _ _ _

end Lynx.Concurrent.Kernel
