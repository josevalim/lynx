module

public import Lynx.Concurrent.Diamond
import all Lynx.Concurrent.Diamond
import Lynx.Term.Induction

/-! Steps that `Config.apart` lets commute without evaluating them. Each step
does an effect on the records it changes (`Effect`), a function of their old
records decided at the configuration. Frames describe the effects: what each
writes, and what its decisions and changes read. -/

public section

namespace Lynx.Concurrent.Kernel

open Lynx

attribute [local instance high] Kernel.pidBEq

/-! ### Effects -/

/-- What a step does to records, timers, persistent terms and arrays of
atomics: the change of each record it touches (the first entry of a process
counts), and the timers, persistent terms and arrays, if it changes them. -/
private structure Effect where
  records : List (PID × (Option ProcessState → Option ProcessState)) := []
  timers : Option (List Timer → List Timer) := none
  persistent : Option (PersistentTerms → PersistentTerms) := none
  atomics : Option (List Atomics → List Atomics) := none
  tables : Option (List Table → List Table) := none
  /-- Whether it cancels a timer yet to fire, whose reply reads the time elapsed. -/
  timerCanceled : Bool := false
  published : Option (List (PID × Term) → List (PID × Term)) := none

/-- What a step may change outside records. -/
private inductive Shared where
  | timers | persistent | atomics | tables | published
  deriving DecidableEq

/-- An effect leaving a component as it is. -/
private def Effect.Leaves (effect : Effect) : Shared → Prop
  | .timers => effect.timers = none
  | .persistent => effect.persistent = none
  | .atomics => effect.atomics = none
  | .tables => effect.tables = none
  | .published => effect.published = none


/-- How a step changes a list kept in the order of references, as the arrays
of atomics and the ETS tables are: adding an entry with its reference, changing
the one with a reference but not its reference, or removing it. -/
private inductive KeyedChange {α : Type} (key : α → List Nat) : List Nat → (List α → List α) → Prop
  | insert (entry : α) : KeyedChange key (key entry) (SortBy.insert key refBefore entry)
  | update (reference : List Nat) (change : α → α) (keeps : ∀ entry, key (change entry) = key entry) :
      KeyedChange key reference (Kernel.map fun other => if key other == reference then change other else other)
  | remove (reference : List Nat) : KeyedChange key reference (Kernel.filter (key · != reference))

/-- The entry with a reference, as requests find it. -/
private abbrev entryOf {α : Type} (key : α → List Nat) (reference : List Nat) (entries : List α) : Option α :=
  Kernel.find? (key · == reference) entries

/-- The first change of a process in a list of changes. -/
private def changeOf : List (PID × (Option ProcessState → Option ProcessState)) → PID →
    Option ProcessState → Option ProcessState
  | [], _ => id
  | (other, change) :: rest, processId => if other = processId then change else changeOf rest processId

/-- How an effect changes the record of a process. -/
private def Effect.record (effect : Effect) (processId : PID) : Option ProcessState → Option ProcessState :=
  changeOf effect.records processId

private theorem changeOf_of_missing {changes : List (PID × (Option ProcessState → Option ProcessState))}
    {processId : PID} (missing : processId ∉ changes.map (·.1)) : changeOf changes processId = id := by
  induction changes with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨other, change⟩ := head
    simp only [List.map_cons, List.mem_cons, not_or] at missing
    simp [changeOf, Ne.symm missing.1, ih missing.2]

/-- Replace or remove the record of a process. -/
private def State.put (state : State) (processId : PID) : Option ProcessState → State
  | some process => state.set processId process
  | none => state.remove processId

private theorem State.record_put (state : State) (processId other : PID) (record : Option ProcessState) :
    (state.put processId record).record other = if other = processId then record else state.record other := by
  cases record <;> simp [State.put, State.record_set, State.record_remove]

/-- The state after an effect. -/
private def Effect.apply (effect : Effect) (state : State) : State :=
  (effect.records.map (·.1)).foldl (fun changed processId =>
      changed.put processId (effect.record processId (state.record processId)))
    { state with
      timers := (effect.timers.getD id) state.timers
      persistent := (effect.persistent.getD id) state.persistent
      atomics := (effect.atomics.getD id) state.atomics
      tables := (effect.tables.getD id) state.tables
      timerCanceled := effect.timerCanceled || state.timerCanceled
      published := (effect.published.getD id) state.published }

private theorem foldl_put_record (change : PID → Option ProcessState) (processId : PID) :
    ∀ (processes : List PID) (start : State),
      (processes.foldl (fun changed other => changed.put other (change other)) start).record processId =
        if processId ∈ processes then change processId else start.record processId
  | [], start => by simp
  | head :: rest, start => by
      simp only [List.foldl_cons, foldl_put_record change processId rest, State.record_put, List.mem_cons]
      by_cases inside : processId ∈ rest
      · simp [inside]
      · by_cases equal : processId = head
        · subst equal; simp [inside]
        · simp [inside, equal]

private theorem Effect.record_apply (effect : Effect) (state : State) (processId : PID) :
    (effect.apply state).record processId = effect.record processId (state.record processId) := by
  simp only [Effect.apply, foldl_put_record]
  split
  · rfl
  · rename_i missing
    simp only [Effect.record, changeOf_of_missing missing]
    rfl



/-- One effect after another. -/
private def Effect.andThen (first second : Effect) : Effect where
  records := (first.records.map fun (processId, change) => (processId, second.record processId ∘ change)) ++
    second.records
  timers := match first.timers, second.timers with
    | some change, some change' => some (change' ∘ change)
    | some change, none => some change
    | none, change' => change'
  persistent := match first.persistent, second.persistent with
    | some change, some change' => some (change' ∘ change)
    | some change, none => some change
    | none, change' => change'
  atomics := match first.atomics, second.atomics with
    | some change, some change' => some (change' ∘ change)
    | some change, none => some change
    | none, change' => change'
  tables := match first.tables, second.tables with
    | some change, some change' => some (change' ∘ change)
    | some change, none => some change
    | none, change' => change'
  timerCanceled := first.timerCanceled || second.timerCanceled
  published := match first.published, second.published with
    | some change, some change' => some (change' ∘ change)
    | some change, none => some change
    | none, change' => change'

private theorem changeOf_append (first second : List (PID × (Option ProcessState → Option ProcessState)))
    (outer : PID → Option ProcessState → Option ProcessState) (processId : PID)
    (outer_eq : ∀ processId, outer processId = changeOf second processId) :
    changeOf ((first.map fun (other, change) => (other, outer other ∘ change)) ++ second) processId =
      changeOf second processId ∘ changeOf first processId := by
  induction first with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨other, change⟩ := head
    by_cases equal : other = processId
    · subst equal; simp [changeOf, outer_eq]
    · simp [changeOf, equal, ih]

private theorem Effect.record_andThen (first second : Effect) (processId : PID) :
    (first.andThen second).record processId = second.record processId ∘ first.record processId := by
  simp only [Effect.record, Effect.andThen]
  exact changeOf_append _ _ _ _ fun _ => rfl

private theorem Effect.timers_andThen (first second : Effect) :
    ((first.andThen second).timers.getD id) = (second.timers.getD id) ∘ (first.timers.getD id) := by
  simp only [Effect.andThen]
  cases first.timers <;> cases second.timers <;> rfl

private theorem Effect.persistent_andThen (first second : Effect) :
    ((first.andThen second).persistent.getD id) = (second.persistent.getD id) ∘ (first.persistent.getD id) := by
  simp only [Effect.andThen]
  cases first.persistent <;> cases second.persistent <;> rfl

private theorem Effect.atomics_andThen (first second : Effect) :
    ((first.andThen second).atomics.getD id) = (second.atomics.getD id) ∘ (first.atomics.getD id) := by
  simp only [Effect.andThen]
  cases first.atomics <;> cases second.atomics <;> rfl

private theorem Effect.tables_andThen (first second : Effect) :
    ((first.andThen second).tables.getD id) = (second.tables.getD id) ∘ (first.tables.getD id) := by
  simp only [Effect.andThen]
  cases first.tables <;> cases second.tables <;> rfl

private theorem Effect.published_andThen (first second : Effect) :
    ((first.andThen second).published.getD id) = (second.published.getD id) ∘ (first.published.getD id) := by
  simp only [Effect.andThen]
  cases first.published <;> cases second.published <;> rfl

/-- Change the record of a process that has one. -/
private def Effect.modify (processId : PID) (change : ProcessState → ProcessState) : Effect :=
  { records := [(processId, Option.map change)] }

private theorem Effect.record_modify (processId other : PID) (change : ProcessState → ProcessState) :
    (Effect.modify processId change).record other = if other = processId then Option.map change else id := by
  by_cases equal : other = processId
  · subst equal; simp [Effect.record, Effect.modify, changeOf]
  · simp [Effect.record, Effect.modify, changeOf, Ne.symm equal, equal]

/-! ### Fields -/

/-- Which fields of a record a frame has, by bit: `Field.mailbox` is `2 ^ Part.mailbox.bit`, and so on. -/
private abbrev Mask := Nat → Bool

/-- The bits of the queue's ends and of liveness. -/
private def headBit : Nat := 0
private def tailBit : Nat := 1
private def liveBit : Nat := 16

/-- A field of a record other than its queue. -/
private inductive Part where
  | mailbox | pdict | refCounter | children | links | monitors | monitoring | aliases | trapExit
  | cancels | unlinks | parked | eagerExits | exiting

/-- The bit of a field in frames: `Field.mailbox` is `2 ^ Part.mailbox.bit`, and so on. -/
private def Part.bit : Part → Nat
  | .mailbox => 2 | .pdict => 3 | .refCounter => 4 | .children => 5 | .links => 6 | .monitors => 7
  | .monitoring => 8 | .aliases => 9 | .trapExit => 10 | .cancels => 11 | .unlinks => 12 | .parked => 13
  | .eagerExits => 14 | .exiting => 15

private def Part.type : Part → Type
  | .mailbox => List Mail × Bool | .pdict => List (Term × Term) × Option Term | .refCounter | .children | .cancels | .unlinks => Nat
  | .links => List (PID × Option Nat) | .monitors | .monitoring => List (List Nat × PID)
  | .aliases => List (List Nat) | .trapExit => Bool | .parked => Option (PID × List Nat)
  | .eagerExits => List PID | .exiting => Option Exiting × Option Term

/-- A field of a record. Whether the process keeps senders, which only
spawning sets, is part of its mailbox, as appending to the mailbox reads it,
and the reason of a process ending once its tables are gone is part of how
it ends. -/
private def ProcessState.get (process : ProcessState) : (part : Part) → part.type
  | .mailbox => (process.mailbox, process.senders) | .pdict => (process.pdict, process.recorded)
  | .refCounter => process.refCounter
  | .children => process.children | .links => process.links | .monitors => process.monitors
  | .monitoring => process.monitoring | .aliases => process.aliases | .trapExit => process.trapExit
  | .cancels => process.cancels | .unlinks => process.unlinks | .parked => process.parked
  | .eagerExits => process.eagerExits | .exiting => (process.exiting, process.dying)

private theorem ProcessState.ext_get {first second : ProcessState} (queue : first.queue = second.queue)
    (same : ∀ part, first.get part = second.get part) : first = second := by
  cases first; cases second
  have := congrArg Prod.fst (same .mailbox); have := congrArg Prod.snd (same .mailbox)
  have := congrArg Prod.fst (same .pdict); have := congrArg Prod.snd (same .pdict)
  have := same .refCounter; have := same .children
  have := same .links; have := same .monitors; have := same .monitoring; have := same .aliases
  have := same .trapExit; have := same .cancels; have := same .unlinks; have := same .parked
  have := same .eagerExits
  have := congrArg Prod.fst (same .exiting); have := congrArg Prod.snd (same .exiting)
  simp_all [ProcessState.get]

/-- Two records agree on the fields of a mask. Reading the head of a queue
without its tail reads only its oldest signal. -/
private def ProcessState.Same (mask : Mask) (first second : ProcessState) : Prop :=
  (mask tailBit → first.queue = second.queue) ∧
  (mask headBit → first.queue.head? = second.queue.head?) ∧
  (∀ part, mask part.bit → first.get part = second.get part)

private theorem ProcessState.Same.refl (mask : Mask) (process : ProcessState) : process.Same mask process :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

private theorem ProcessState.Same.symm {mask : Mask} {first second : ProcessState}
    (same : first.Same mask second) : second.Same mask first :=
  ⟨fun x => (same.1 x).symm, fun x => (same.2.1 x).symm, fun part x => (same.2.2 part x).symm⟩


/-! ### Tactics for frame masks

Declared ahead of most proofs: Lean waits for every earlier proof before it adds
a tactic's syntax. -/

/-- The fields of a frame mask, by bit. -/
private def bitsOf (mask : Nat) : Mask := mask.testBit

/-- The fields of frames as powers of two. -/
private theorem fields_pow : Field.queueHead = 2 ^ 0 ∧ Field.queueTail = 2 ^ 1 ∧ Field.mailbox = 2 ^ 2 ∧
    Field.pdict = 2 ^ 3 ∧ Field.refCounter = 2 ^ 4 ∧ Field.children = 2 ^ 5 ∧ Field.links = 2 ^ 6 ∧
    Field.monitors = 2 ^ 7 ∧ Field.monitoring = 2 ^ 8 ∧ Field.aliases = 2 ^ 9 ∧ Field.trapExit = 2 ^ 10 ∧
    Field.cancels = 2 ^ 11 ∧ Field.unlinks = 2 ^ 12 ∧ Field.parked = 2 ^ 13 ∧ Field.eagerExits = 2 ^ 14 ∧
    Field.exiting = 2 ^ 15 ∧ Field.live = 2 ^ 16 := by decide

/-- Prove that a change updating some fields of a record, as functions of the
fields its frame reads and of themselves, is within its frame, for masks given
as numbers. The queue is kept. -/
local syntax "framed_update" : tactic
macro_rules
  | `(tactic| framed_update) => `(tactic|
      refine ⟨fun process _ part none => ?_, fun process process' same same' part written equal => ?_,
        ⟨0, [], by decide, fun _ => rfl, fun _ => rfl, fun process _ => by simp⟩,
        fun read => ?_, fun read => ?_, fun written => ?_, fun _ process _ => ?_⟩ <;>
      first
        | (cases part <;> first | rfl | (simp (config := { decide := true }) [bitsOf] at none; done))
        | (cases part <;> first
            | ((simp_all [ProcessState.get] <;> rfl); done)
            | ((have mailbox := congrArg (fun pair : List Mail × Bool => pair.1) equal
                have senders := congrArg (fun pair : List Mail × Bool => pair.2) equal
                simp only [ProcessState.get] at mailbox senders ⊢
                (try simp only [ProcessState.mail, mailbox, senders]) <;> rfl); done)
            | ((have exiting := congrArg (fun pair : Option Exiting × Option Term => pair.1) equal
                have dying := congrArg (fun pair : Option Exiting × Option Term => pair.2) equal
                simp only [ProcessState.get] at exiting dying ⊢
                (try simp only [exiting, dying]) <;> rfl); done)
            | (simp (config := { decide := true }) [bitsOf] at written; done))
        | (simp (config := { decide := true }) [bitsOf, tailBit, headBit] at read)
        | (simp (config := { decide := true }) [bitsOf, headBit] at written)
        | simp)

/-- Read off the fields of a mask built from fields. -/
local syntax "mask_bits" : tactic
macro_rules
  | `(tactic| mask_bits) => `(tactic|
      (obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := fields_pow
       simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, Nat.testBit_or,
         Nat.testBit_two_pow, Nat.zero_testBit, Bool.or_eq_true, decide_eq_true_eq, Bool.false_eq_true] at *
       try omega))

/-- Frames, listed, that read and remove no queue. -/
local syntax "quiet_frames" : tactic
macro_rules
  | `(tactic| quiet_frames) => `(tactic|
      (intro entry mem
       simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_singleton] at mem
       repeat' (first | (subst mem) | (rcases mem with mem | mem))
       all_goals (dsimp only; decide)))

/-- Read off that every field of frames for one process is a field of an entry. -/
local syntax "covered_single" : tactic
macro_rules
  | `(tactic| covered_single) => `(tactic|
      (intro entry mem
       simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_singleton] at mem
       repeat' (first | (subst mem) | (rcases mem with mem | mem))
       all_goals exact ⟨rfl, fun bit => ⟨fun set => by dsimp only at set ⊢; mask_bits,
         fun set => by dsimp only at set ⊢; mask_bits⟩⟩))

/-! ### Changes within frames -/

/-- How a change may change a queue, given which ends its frame writes: it
removes at most the oldest signal, only when it writes the head, and appends
signals, only when it writes the tail. -/
private def QueueChange (head tail : Bool) (reads : Mask) (base : ProcessState)
    (change : ProcessState → ProcessState) : Prop :=
  ∃ dropped added, dropped ≤ 1 ∧ (head = false → dropped = 0) ∧ (tail = false → added = []) ∧
    ∀ process, process.Same reads base → (change process).queue = process.queue.drop dropped ++ added

/-- A change of records agreeing with `base` on `reads`: it keeps the fields
outside `writes`, what it writes of a field depends only on `reads` and the
field, and it changes the queue as its frame says. Reading the tail of a queue
reads its head, and reading its head reads a queue that has one. -/
private def Framed (reads writes : Mask) (base : ProcessState) (change : ProcessState → ProcessState) : Prop :=
  (∀ process, process.Same reads base → ∀ part, writes part.bit = false →
    (change process).get part = process.get part) ∧
  (∀ process process', process.Same reads base → process'.Same reads base → ∀ part, writes part.bit →
    process.get part = process'.get part → (change process).get part = (change process').get part) ∧
  QueueChange (writes headBit) (writes tailBit) reads base change ∧
  (reads tailBit → reads headBit) ∧
  (reads headBit → reads tailBit ∨ base.queue ≠ []) ∧
  (writes headBit → base.queue ≠ []) ∧
  (writes liveBit = false → ∀ process, process.Same reads base →
    (change process).exiting.isSome = process.exiting.isSome)

/-- A change within its frame keeps what a frame it writes nothing of reads. -/
private theorem Framed.keeps {reads writes reads' : Mask} {base : ProcessState} {change : ProcessState → ProcessState}
    (framed : Framed reads writes base change) (apart : ∀ bit, writes bit → reads' bit → False)
    (nonempty : reads' headBit → reads' tailBit ∨ base.queue ≠ []) (tail : reads' tailBit → reads' headBit) :
    (change base).Same reads' base := by
  obtain ⟨keeps, -, ⟨dropped, added, -, noHead, noTail, queue⟩, -, -, -, -⟩ := framed
  have self := ProcessState.Same.refl reads base
  refine ⟨fun inside => ?_, fun inside => ?_, fun part inside => ?_⟩
  · have head := tail inside
    cases written : writes headBit
    · cases written' : writes tailBit
      · rw [queue base self, noHead written, noTail written']; simp
      · exact (apart _ written' inside).elim
    · exact (apart _ written head).elim
  · cases written : writes headBit
    · rw [queue base self, noHead written]
      cases written' : writes tailBit
      · rw [noTail written']; simp
      · cases equal : base.queue with
        | nil => exact absurd equal ((nonempty inside).resolve_left fun read => apart _ written' read)
        | cons _ _ => rfl
    · exact (apart _ written inside).elim
  · cases written : writes part.bit
    · exact keeps base self part written
    · exact (apart _ written inside).elim

/-- Removing at most one oldest signal and appending commute, when at most one
of them removes and at most one appends. -/
private theorem drop_append_comm {queue added added' : List Entry} {dropped dropped' : Nat}
    (one : dropped ≤ 1) (one' : dropped' ≤ 1) (drops : dropped = 0 ∨ dropped' = 0)
    (adds : added = [] ∨ added' = []) (nonempty : dropped = 1 → queue ≠ [])
    (nonempty' : dropped' = 1 → queue ≠ []) :
    (queue.drop dropped' ++ added').drop dropped ++ added = (queue.drop dropped ++ added).drop dropped' ++ added' := by
  rcases (by omega : dropped = 0 ∨ dropped = 1) with rfl | rfl <;>
    rcases (by omega : dropped' = 0 ∨ dropped' = 1) with rfl | rfl
  · rcases adds with rfl | rfl <;> simp
  · obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil (nonempty' rfl)
    rcases adds with rfl | rfl <;> simp
  · obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil (nonempty rfl)
    rcases adds with rfl | rfl <;> simp
  · simp at drops

/-- Two changes within frames apart commute. -/
private theorem Framed.comm {reads writes reads' writes' : Mask} {base : ProcessState}
    {change change' : ProcessState → ProcessState}
    (framed : Framed reads writes base change) (framed' : Framed reads' writes' base change')
    (apart : ∀ bit, writes bit → reads' bit ∨ writes' bit → False) (apart' : ∀ bit, writes' bit → reads bit → False) :
    change (change' base) = change' (change base) := by
  have disjoint : ∀ bit, writes bit → writes' bit → False := fun bit one two => apart bit one (.inr two)
  have apartReads : ∀ bit, writes bit → reads' bit → False := fun bit one two => apart bit one (.inl two)
  have same : (change' base).Same reads base := framed'.keeps apart' framed.2.2.2.2.1 framed.2.2.2.1
  have same' : (change base).Same reads' base := framed.keeps apartReads framed'.2.2.2.2.1 framed'.2.2.2.1
  have self := ProcessState.Same.refl reads base
  have self' := ProcessState.Same.refl reads' base
  obtain ⟨keeps, depends, ⟨dropped, added, one, noHead, noTail, queue⟩, -, nonempty, pops, -⟩ := framed
  obtain ⟨keeps', depends', ⟨dropped', added', one', noHead', noTail', queue'⟩, -, nonempty', pops', -⟩ := framed'
  refine ProcessState.ext_get ?_ fun part => ?_
  · rw [queue _ same, queue' _ self', queue' _ same', queue _ self]
    have drops : dropped = 0 ∨ dropped' = 0 := by
      cases head : writes headBit
      · exact .inl (noHead head)
      · cases head' : writes' headBit
        · exact .inr (noHead' head')
        · exact (disjoint _ head head').elim
    have adds : added = [] ∨ added' = [] := by
      cases tail : writes tailBit
      · exact .inl (noTail tail)
      · cases tail' : writes' tailBit
        · exact .inr (noTail' tail')
        · exact (disjoint _ tail tail').elim
    have popsNonempty : dropped = 1 → base.queue ≠ [] := fun is => by
      cases head : writes headBit
      · rw [noHead head] at is; simp at is
      · exact pops head
    have popsNonempty' : dropped' = 1 → base.queue ≠ [] := fun is => by
      cases head : writes' headBit
      · rw [noHead' head] at is; simp at is
      · exact pops' head
    exact drop_append_comm one one' drops adds popsNonempty popsNonempty'
  · cases written : writes part.bit
    · cases written' : writes' part.bit
      · rw [keeps _ same part written, keeps' _ self' part written', keeps' _ same' part written',
          keeps _ self part written]
      · rw [keeps _ same part written, depends' _ _ same' self' part written' (keeps _ self part written)]
    · cases written' : writes' part.bit
      · rw [depends _ _ same self part written (keeps' _ self' part written'), keeps' _ same' part written']
      · exact (disjoint _ written written').elim

/-! ### Frames of a step, per process -/

/-- The fields a step reads of a process's record, over all its frames. -/
private def readsOf (frames : List Frame) (processId : PID) : Mask :=
  fun bit => frames.any fun entry => entry.1 == processId && entry.2.1.testBit bit

/-- Frames whose first entry reads a field of a record read it. -/
private theorem readsOf_head (rest : List Frame) (processId : PID) (reads writes bit : Nat)
    (set : reads.testBit bit = true) : readsOf ((processId, reads, writes) :: rest) processId bit = true := by
  simp [readsOf, set]

/-- The fields a step writes of a process's record, over all its frames. -/
private def writesOf (frames : List Frame) (processId : PID) : Mask :=
  fun bit => frames.any fun entry => entry.1 == processId && entry.2.2.testBit bit

private theorem testBit_and_zero {first second : Nat} (zero : first &&& second = 0) {bit : Nat}
    (one : first.testBit bit = true) (two : second.testBit bit = true) : False := by
  have := congrArg (Nat.testBit · bit) zero
  simp [Nat.testBit_and, one, two] at this

/-- Frames that `framesApart` accepts are apart for every process, over all their frames. -/
private theorem apart_of_framesApart {frames frames' : List Frame} (apart : framesApart frames frames' = true)
    (processId : PID) :
    (∀ bit, writesOf frames processId bit → readsOf frames' processId bit ∨ writesOf frames' processId bit → False) ∧
    (∀ bit, writesOf frames' processId bit → readsOf frames processId bit → False) := by
  simp only [framesApart, Kernel.all_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    Bool.and_eq_true, beq_iff_eq] at apart
  constructor
  · intro bit written read
    simp only [writesOf, readsOf, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at written read
    obtain ⟨entry, mem, same, bitWritten⟩ := written
    rcases read with ⟨entry', mem', same', bitRead⟩ | ⟨entry', mem', same', bitRead⟩
    · rcases apart entry mem entry' mem' with differ | ⟨zero, -⟩
      · exact differ (same.trans same'.symm)
      · exact testBit_and_zero zero bitWritten (by simp [Nat.testBit_or, bitRead])
    · rcases apart entry mem entry' mem' with differ | ⟨zero, -⟩
      · exact differ (same.trans same'.symm)
      · exact testBit_and_zero zero bitWritten (by simp [Nat.testBit_or, bitRead])
  · intro bit written read
    simp only [writesOf, readsOf, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at written read
    obtain ⟨entry', mem', same', bitWritten⟩ := written
    obtain ⟨entry, mem, same, bitRead⟩ := read
    rcases apart entry mem entry' mem' with differ | ⟨-, zero⟩
    · exact differ (same.trans same'.symm)
    · exact testBit_and_zero zero bitWritten bitRead

/-! ### Effects within frames -/

/-- Whether a record, or its absence, is of a live process, as `State.alive` reads it. -/
private def liveOf : Option ProcessState → Bool
  | some process => process.exiting.isNone
  | none => false

/-- Two records, or their absence, agree on a mask: alike live, when it reads
liveness, and agreeing on its fields when both exist. -/
private def RecordSame (mask : Mask) (record record' : Option ProcessState) : Prop :=
  (mask liveBit → liveOf record = liveOf record') ∧
  ∀ process process', record = some process → record' = some process' → process.Same mask process'

private theorem RecordSame.refl (mask : Mask) (record : Option ProcessState) : RecordSame mask record record :=
  ⟨fun _ => rfl, fun process process' found found' => by
    rw [found] at found'; simp only [Option.some.injEq] at found'; subst found'
    exact ProcessState.Same.refl _ _⟩

private theorem Part.bit_lt (part : Part) : part.bit < 17 := by cases part <;> decide

/-- An effect within the frames of a step at a state: it changes only records
the frames name, and each within its frame, unless the frames write every
field of the record, as when the step ends or starts the process. -/
private def Effect.InFrames (effect : Effect) (frames : List Frame) (state : State) : Prop :=
  ∀ processId, effect.record processId = id ∨
    (∀ bit, bit < 17 → writesOf frames processId bit) ∨
    ∃ change, effect.record processId = Option.map change ∧
      (∃ bit, bit < 17 ∧ (readsOf frames processId bit ∨ writesOf frames processId bit)) ∧
      ∀ process, state.record processId = some process →
        Framed (readsOf frames processId) (writesOf frames processId) process change

/-- An effect keeps what frames it writes nothing of read. -/
private theorem Effect.InFrames.keeps {effect : Effect} {frames frames' : List Frame} {state : State}
    (framed : effect.InFrames frames state)
    (apart : ∀ processId bit, writesOf frames processId bit → readsOf frames' processId bit → False)
    (nonempty : ∀ processId process, state.record processId = some process →
      readsOf frames' processId headBit → readsOf frames' processId tailBit ∨ process.queue ≠ [])
    (tail : ∀ processId, readsOf frames' processId tailBit → readsOf frames' processId headBit)
    (processId : PID) :
    RecordSame (readsOf frames' processId) (state.record processId) ((effect.apply state).record processId) := by
  rw [Effect.record_apply]
  rcases framed processId with same | all | ⟨change, equal, -, framed⟩
  · rw [same]; exact RecordSame.refl _ _
  · refine ⟨fun read => (apart processId liveBit (all liveBit (by decide)) read).elim,
      fun process process' _ _ => ⟨fun read => ?_, fun read => ?_, fun part read => ?_⟩⟩
    · exact (apart processId tailBit (all tailBit (by decide)) read).elim
    · exact (apart processId headBit (all headBit (by decide)) read).elim
    · exact (apart processId part.bit (all part.bit part.bit_lt) read).elim
  · rw [equal]
    cases found : state.record processId with
    | none => exact ⟨fun _ => rfl, fun _ _ none => by simp at none⟩
    | some process =>
      have keeps := (framed process found).keeps (apart processId)
        (fun read => nonempty processId process found read) (tail processId)
      refine ⟨fun read => ?_, fun process₁ process₂ found₁ found₂ => ?_⟩
      · simp only [Option.map_some, liveOf]
        cases written : writesOf frames processId liveBit
        · have := (framed process found).2.2.2.2.2.2 written process (ProcessState.Same.refl _ _)
          cases equal : process.exiting <;> cases equal' : (change process).exiting <;> simp_all
        · exact (apart processId liveBit written read).elim
      · simp only [Option.some.injEq, Option.map_some] at found₁ found₂; subst found₁; subst found₂
        exact keeps.symm

/-- Two effects within frames apart change every record alike in either order. -/
private theorem Effect.record_comm {effect effect' : Effect} {frames frames' : List Frame} {state : State}
    (framed : effect.InFrames frames state) (framed' : effect'.InFrames frames' state)
    (apart : ∀ processId bit, writesOf frames processId bit →
      readsOf frames' processId bit ∨ writesOf frames' processId bit → False)
    (apart' : ∀ processId bit, writesOf frames' processId bit → readsOf frames processId bit → False)
    (processId : PID) :
    effect.record processId (effect'.record processId (state.record processId)) =
      effect'.record processId (effect.record processId (state.record processId)) := by
  rcases framed processId with same | all | ⟨change, equal, used, inside⟩ <;>
    rcases framed' processId with same' | all' | ⟨change', equal', used', inside'⟩
  all_goals first
    | (rw [same]; rfl)
    | (rw [same']; rfl)
    | exact (apart processId 0 (all 0 (by decide)) (.inr (all' 0 (by decide)))).elim
    | skip
  · obtain ⟨bit, lower, used'⟩ := used'
    exact (apart processId bit (all bit lower) used').elim
  · obtain ⟨bit, lower, read | written⟩ := used
    · exact (apart' processId bit (all' bit lower) read).elim
    · exact (apart processId bit written (.inr (all' bit lower))).elim
  · rw [equal, equal']
    cases found : state.record processId with
    | none => rfl
    | some process =>
      simp only [Option.map_some]
      exact congrArg some ((inside process found).comm (inside' process found) (apart processId)
        (apart' processId))

/-! ### Operations as effects -/

/-- A state is an effect applied to another: the same records by PID, timers,
persistent terms and arrays of atomics. -/
private structure Realizes (effect : Effect) (before after : State) : Prop where
  record : ∀ processId, after.record processId = effect.record processId (before.record processId)
  timers : after.timers = (effect.timers.getD id) before.timers
  elapsed : after.elapsed = before.elapsed
  persistent : after.persistent = (effect.persistent.getD id) before.persistent
  timerCanceled : after.timerCanceled = (effect.timerCanceled || before.timerCanceled)
  published : after.published = (effect.published.getD id) before.published
  atomics : after.atomics = (effect.atomics.getD id) before.atomics
  tables : after.tables = (effect.tables.getD id) before.tables

private theorem Realizes.refl (state : State) : Realizes {} state state :=
  ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem Realizes.andThen {first second : Effect} {before middle after : State}
    (one : Realizes first before middle) (two : Realizes second middle after) :
    Realizes (first.andThen second) before after :=
  ⟨fun processId => by rw [two.record, one.record, Effect.record_andThen]; rfl,
    by rw [two.timers, one.timers, Effect.timers_andThen]; rfl, two.elapsed.trans one.elapsed,
    by rw [two.persistent, one.persistent, Effect.persistent_andThen]; rfl,
    by rw [two.timerCanceled, one.timerCanceled]; simp only [Effect.andThen]
       cases first.timerCanceled <;> cases second.timerCanceled <;> rfl,
    by rw [two.published, one.published, Effect.published_andThen]; rfl,
    by rw [two.atomics, one.atomics, Effect.atomics_andThen]; rfl,
    by rw [two.tables, one.tables, Effect.tables_andThen]; rfl⟩

private theorem Realizes.modify (state : State) (processId : PID) (change : ProcessState → ProcessState) :
    Realizes (Effect.modify processId change) state (state.modify processId change) := by
  refine ⟨fun other => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Effect.record_modify]
    unfold State.modify
    split
    · rename_i process found
      rw [State.record_set]
      by_cases same : other = processId
      · subst same; simp [found]
      · simp [same]
    · rename_i missing
      by_cases same : other = processId
      · subst same; simp [missing]
      · simp [same]
  · unfold State.modify; split <;> rfl
  · unfold State.modify; split <;> rfl
  · unfold State.modify; split <;> rfl
  · unfold State.modify; split <;> rfl
  · unfold State.modify; split <;> rfl
  · unfold State.modify; split <;> rfl
  · unfold State.modify; split <;> rfl

/-- Replacing an existing record by a change of it. -/
private theorem Realizes.set {state : State} {processId : PID} {process : ProcessState}
    (found : state.record processId = some process) (change : ProcessState → ProcessState) :
    Realizes (Effect.modify processId change) state (state.set processId (change process)) := by
  have := Realizes.modify state processId change
  unfold State.modify at this
  rw [found] at this
  exact this

/-- Changing only the timers. -/
private def Effect.retime (change : List Timer → List Timer) : Effect := { timers := some change }

private theorem Realizes.retime (state : State) (change : List Timer → List Timer) :
    Realizes (Effect.retime change) state { state with timers := change state.timers } :=
  ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Canceling a timer yet to fire: changing the timers, whose reply reads the time elapsed. -/
private def Effect.cancelTimer (change : List Timer → List Timer) : Effect :=
  { timers := some change, timerCanceled := true }

private theorem Realizes.cancelTimer (state : State) (change : List Timer → List Timer) :
    Realizes (Effect.cancelTimer change) state
      { state with timers := change state.timers, timerCanceled := true } :=
  ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Publishing a state: changing only the published states. -/
private def Effect.publish (processId : PID) (published : Term) : Effect :=
  { published := some fun states =>
      insertRecord processId published states }

private theorem Realizes.publish (state : State) (processId : PID) (published : Term) :
    Realizes (Effect.publish processId published) state (state.publish processId published) :=
  ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Changing only the persistent terms. -/
private def Effect.reshare (change : PersistentTerms → PersistentTerms) : Effect := { persistent := some change }

private theorem Realizes.reshare (state : State) (change : PersistentTerms → PersistentTerms) :
    Realizes (Effect.reshare change) state { state with persistent := change state.persistent } :=
  ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Changing only the arrays of atomics. -/
private def Effect.reatomize (change : List Atomics → List Atomics) : Effect := { atomics := some change }

private theorem Realizes.reatomize (state : State) (change : List Atomics → List Atomics) :
    Realizes (Effect.reatomize change) state { state with atomics := change state.atomics } :=
  ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Keyed changes: a change of one entry -/

/-- A change keeps the entry of every other reference. -/
private theorem KeyedChange.entryOf_other {α : Type} {key : α → List Nat} {reference other : List Nat}
    {change : List α → List α} (changes : KeyedChange key reference change) (differ : other ≠ reference)
    (entries : List α) : entryOf key other (change entries) = entryOf key other entries := by
  cases changes with
  | insert entry =>
    simp only [entryOf, Kernel.find?_eq]
    exact SortBy.find?_insert_of_false (p := fun entry => key entry == other)
      (beq_false_of_ne (Ne.symm differ)) entries
  | update reference change keeps =>
    simp only [entryOf, Kernel.find?_eq, Kernel.map_eq]
    refine SortBy.find?_map_of_fixed (fun entry => by split <;> simp [keeps]) (fun entry found => ?_) entries
    have same : key entry = other := by simpa using found
    have : (key entry == reference) = false := beq_false_of_ne (same ▸ differ)
    simp [this]
  | remove reference =>
    simp only [entryOf, Kernel.find?_eq, Kernel.filter_eq]
    induction entries with
    | nil => rfl
    | cons head rest ih =>
      by_cases same : key head = other
      · have keep : (key head != reference) = true := by rw [same]; simpa using differ
        rw [List.filter_cons_of_pos (p := fun entry => key entry != reference) keep]
        have found : (key head == other) = true := by simp [same]
        simp only [List.find?_cons, found]
      · have skip : (key head == other) = false := beq_false_of_ne same
        simp only [List.filter_cons]
        split <;> simp only [List.find?_cons, skip, ih]

/-- Changes of entries with different references commute. -/
private theorem KeyedChange.comm {α : Type} {key : α → List Nat} {reference reference' : List Nat}
    {change change' : List α → List α} (changes : KeyedChange key reference change)
    (changes' : KeyedChange key reference' change') (differ : reference ≠ reference') {entries : List α}
    (sorted : SortBy.Sorted key refBefore entries) :
    change' (change entries) = change (change' entries) := by
  have keepsOther : ∀ {reference : List Nat} {change : α → α}, (∀ entry, key (change entry) = key entry) →
      ∀ entry, key ((fun other => if key other == reference then change other else other) entry) = key entry :=
    fun keeps entry => by dsimp only; split <;> simp [keeps]
  cases changes with
  | insert entry =>
    cases changes' with
    | insert entry' => exact SortBy.insert_comm refBefore_order (.inl (Ne.symm differ)) entries
    | update reference' change keeps =>
      simp only [Kernel.map_eq]
      rw [SortBy.map_insert (key' := key) _ (keepsOther keeps)]
      congr 1
      simp [differ]
    | remove reference' =>
      simp only [Kernel.filter_eq]
      rw [SortBy.filter_insert refBefore_order _ _ sorted]
      simp [differ]
  | update reference change keeps =>
    cases changes' with
    | insert entry' =>
      simp only [Kernel.map_eq]
      rw [SortBy.map_insert (key' := key) _ (keepsOther keeps)]
      congr 1
      simp [Ne.symm differ]
    | update reference' change' keeps' =>
      simp only [Kernel.map_eq, List.map_map]
      refine List.map_congr_left fun entry _ => ?_
      simp only [Function.comp_def]
      by_cases first : key entry = reference
      · have second : key entry ≠ reference' := first ▸ differ
        simp [first, differ, keeps]
      · by_cases second : key entry = reference'
        · simp [second, Ne.symm differ, keeps']
        · simp [first, second]
    | remove reference' =>
      simp only [Kernel.map_eq, Kernel.filter_eq, List.filter_map]
      congr 1
      apply List.filter_congr
      intro entry _
      simp only [Function.comp_def]
      split <;> simp [keeps]
  | remove reference =>
    cases changes' with
    | insert entry' =>
      simp only [Kernel.filter_eq]
      rw [SortBy.filter_insert refBefore_order _ _ sorted]
      simp [Ne.symm differ]
    | update reference' change' keeps' =>
      simp only [Kernel.map_eq, Kernel.filter_eq, List.filter_map]
      congr 1
      apply List.filter_congr
      intro entry _
      simp only [Function.comp_def]
      split <;> simp [keeps']
    | remove reference' =>
      simp only [Kernel.filter_eq, List.filter_filter]
      apply List.filter_congr
      intro entry _
      rw [Bool.and_comm]

/-- Changing only the ETS tables. -/
private def Effect.retable (change : List Table → List Table) : Effect := { tables := some change }

private theorem Realizes.retable (state : State) (change : List Table → List Table) :
    Realizes (Effect.retable change) state { state with tables := change state.tables } :=
  ⟨fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Queue a signal at a record. -/
private def queueAt (source : PID) (signal : Signal) (process : ProcessState) : ProcessState :=
  { process with queue := Kernel.append process.queue [{ source, signal }] }

/-- The effect of a sender's fallback for a signal to a process that is gone. -/
private def State.fallbackEffect (_state : State) (source target : PID) : Signal → Effect
  | .link => .modify source (queueAt target (.exit (.atom "noproc") true false))
  | .monitor reference => .modify source (queueAt target (.down reference (.atom "noproc")))
  | .unlink _ => .modify source fun process => { process with links := Kernel.filter (·.1 != target) process.links }
  | .isAlive => .modify source (queueAt target (.reply (.atom "false")))
  | _ => {}

private theorem Realizes.fallback (state : State) (source target : PID) (signal : Signal) :
    Realizes (state.fallbackEffect source target signal) state (state.fallback source target signal) := by
  cases signal <;> simp only [State.fallbackEffect, State.fallback] <;>
    first
      | exact Realizes.modify _ _ _
      | exact Realizes.refl _

/-- The effect of `State.enqueue`. -/
private def State.enqueueEffect (state : State) (source target : PID) (signal : Signal) : Effect :=
  match state.record target with
  | some process =>
      if process.exiting.isNone then .modify target (queueAt source signal)
      else state.fallbackEffect source target signal
  | none => state.fallbackEffect source target signal

private theorem Realizes.enqueue (state : State) (source target : PID) (signal : Signal) :
    Realizes (state.enqueueEffect source target signal) state (state.enqueue source target signal) := by
  unfold State.enqueueEffect State.enqueue
  cases found : state.record target with
  | none => exact Realizes.fallback _ _ _ _
  | some process =>
    simp only
    split
    · exact Realizes.set found (queueAt source signal)
    · exact Realizes.fallback _ _ _ _

/-- The effect of `State.unpark`. -/
private def State.unparkEffect (state : State) (processId : PID) : Effect :=
  match (state.process processId).parked with
  | some (target, reference) =>
      (Effect.modify processId fun process => { process with parked := none }).andThen
        ((state.modify processId fun process => { process with parked := none }).enqueueEffect processId target
          (.monitor reference))
  | none => {}

private theorem Realizes.unpark (state : State) (processId : PID) :
    Realizes (state.unparkEffect processId) state (state.unpark processId) := by
  unfold State.unparkEffect State.unpark
  cases parked : (state.process processId).parked with
  | none => exact Realizes.refl _
  | some found =>
    obtain ⟨target, reference⟩ := found
    exact (Realizes.modify _ _ _).andThen (Realizes.enqueue _ _ _ _)

/-- The effect of `State.send`. -/
private def State.sendEffect (state : State) (source target : PID) (signal : Signal) : Effect :=
  match (state.process source).parked with
  | some (parked, _) =>
      if parked == target then (state.unparkEffect source).andThen ((state.unpark source).enqueueEffect source target signal)
      else state.enqueueEffect source target signal
  | none => state.enqueueEffect source target signal

private theorem Realizes.send (state : State) (source target : PID) (signal : Signal) :
    Realizes (state.sendEffect source target signal) state (state.send source target signal) := by
  unfold State.sendEffect State.send
  cases parked : (state.process source).parked with
  | none => exact Realizes.enqueue _ _ _ _
  | some found =>
    obtain ⟨other, reference⟩ := found
    simp only
    split
    · exact (Realizes.unpark _ _).andThen (Realizes.enqueue _ _ _ _)
    · exact Realizes.enqueue _ _ _ _

/-! ### Normalizing a record by which processes are gone -/

/-- `State.inertEntry` for a record, given which processes are gone. -/
private def inert (gone : PID → Bool) (processId : PID) (process : ProcessState) (entry : Entry) : Bool :=
  let allocated (reference : List Nat) : Bool := reference.dropLast == processId && match reference.getLast? with
    | some count => 1 ≤ count && count ≤ process.refCounter
    | none => false
  match entry.signal with
  | .down reference _ => allocated reference && !Kernel.any process.monitoring (·.1 == reference)
  | .aliasMessage alias _ => allocated alias &&
      !Kernel.contains process.aliases alias && !Kernel.any process.monitoring (·.1 == alias)
  | .isAlive | .monitor _ => gone entry.source
  | _ => false

/-- `State.normalizeRecord` for a record, given which processes are gone. -/
private def normRecord (gone : PID → Bool) (processId : PID) (process : ProcessState) : ProcessState :=
  match process.exiting with
  | some exiting =>
      { queue := Kernel.filter (fun entry => (entry.signal matches .link | .monitor _ | .isAlive) &&
          !gone entry.source) process.queue
        children := process.children
        exiting := some { exiting with
          links := Kernel.filter (fun target => !gone target) exiting.links
          downs := Kernel.filter (fun down => !gone down.2) exiting.downs } }
  | none =>
      { process with
        queue := Kernel.filter (fun entry => !inert gone processId process entry) process.queue
        links := Kernel.filter (fun link => !(link.2.isSome && gone link.1)) process.links
        monitors := Kernel.filter (fun monitor => !gone monitor.2) process.monitors }

private theorem State.normalizeRecord_eq {state : State} {processId : PID} {process : ProcessState}
    (found : state.record processId = some process) :
    state.normalizeRecord processId process = normRecord state.gone processId process := by
  have same : state.process processId = process := by simp [State.process, found]
  unfold State.normalizeRecord normRecord
  cases exiting : process.exiting with
  | some exiting' => rfl
  | none =>
    simp only
    congr 2
    funext entry
    obtain ⟨source, signal⟩ := entry
    cases signal <;> simp only [State.keepEntry, State.inertEntry, State.allocated, same, inert, exiting,
      Option.isSome_none, Bool.false_and, Bool.or_false] <;> rfl

private theorem inert_mono {gone gone' : PID → Bool} (more : ∀ processId, gone processId → gone' processId)
    {processId : PID} {process : ProcessState} {entry : Entry}
    (inside : inert gone processId process entry = true) : inert gone' processId process entry = true := by
  obtain ⟨source, signal⟩ := entry
  cases signal <;> simp only [inert] at inside ⊢ <;> first | exact inside | exact more _ inside

/-- Normalizing again, with more processes gone, is normalizing once. -/
private theorem normRecord_normRecord {gone gone' : PID → Bool} (more : ∀ processId, gone processId → gone' processId)
    (processId : PID) (process : ProcessState) :
    normRecord gone' processId (normRecord gone processId process) = normRecord gone' processId process := by
  have keep : ∀ target, (!gone' target && !gone target) = !gone' target := by
    intro target
    cases going : gone' target <;> cases going' : gone target <;> simp
    exact absurd (more _ going') (by simp [going])
  unfold normRecord
  cases exiting : process.exiting with
  | some exiting' =>
    simp only [Kernel.filter_eq, List.filter_filter]
    have queue : ∀ entry : Entry, ((match entry.signal with
          | .link | .monitor _ | .isAlive => true
          | _ => false) && !gone' entry.source &&
        ((match entry.signal with
          | .link | .monitor _ | .isAlive => true
          | _ => false) && !gone entry.source)) =
        ((match entry.signal with
          | .link | .monitor _ | .isAlive => true
          | _ => false) && !gone' entry.source) := by
      intro entry
      have := keep entry.source
      cases entry.signal <;> simp_all
    simp only [queue, keep]
  | none =>
    simp only [Kernel.filter_eq, List.filter_filter]
    congr 1
    · refine List.filter_congr fun entry _ => ?_
      cases inside : inert gone processId process entry
      · simp only [Bool.not_false, Bool.and_true]
        obtain ⟨source, signal⟩ := entry
        cases signal <;> simp only [inert] at inside ⊢
      · simp [inert_mono more inside]
    · refine List.filter_congr fun link _ => ?_
      cases unlinking : link.2.isSome
      · simp
      · simp only [Bool.true_and]; exact keep link.1
    · exact List.filter_congr fun monitor _ => keep monitor.2

/-- Replace the record of a process by a given one. -/
private def Effect.put (processId : PID) (process : ProcessState) : Effect :=
  { records := [(processId, fun _ => some process)] }

private theorem Realizes.put (state : State) (processId : PID) (process : ProcessState) :
    Realizes (Effect.put processId process) state (state.set processId process) := by
  refine ⟨fun other => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [State.record_set]
  by_cases same : other = processId
  · subst same; simp [Effect.put, Effect.record, changeOf]
  · simp [Effect.put, Effect.record, changeOf, Ne.symm same, same]

/-- The effect of `State.linkExit`. -/
private def State.linkExitEffect (state : State) (processId target : PID) (reason : Term) : Effect :=
  if state.eagerLink processId target reason then
    Effect.modify target fun process => { process with
      links := Kernel.filter (·.1 != processId) process.links
      eagerExits := insertPid processId process.eagerExits }
  else state.sendEffect processId target (.exit reason true false)

private theorem Realizes.linkExit (state : State) (processId target : PID) (reason : Term) :
    Realizes (state.linkExitEffect processId target reason) state (state.linkExit processId target reason) := by
  unfold State.linkExitEffect State.linkExit
  split
  · exact Realizes.modify _ _ _
  · exact Realizes.send _ _ _ _

/-- The effect of `State.answer`. -/
private def State.answerEffect (state : State) (processId : PID) (entry : Entry) : Effect :=
  match entry.signal with
  | .link => state.sendEffect processId entry.source (.exit (.atom "noproc") true false)
  | .monitor reference => state.sendEffect processId entry.source (.down reference (.atom "noproc"))
  | .isAlive => state.sendEffect processId entry.source (.reply (.atom "false"))
  | _ => {}

private theorem Realizes.answer (state : State) (processId : PID) (entry : Entry) :
    Realizes (state.answerEffect processId entry) state (state.answer processId entry) := by
  unfold State.answerEffect State.answer
  obtain ⟨source, signal⟩ := entry
  cases signal <;> first | exact Realizes.send _ _ _ _ | exact Realizes.refl _

/-- The effect of a fold of operations, each realizing an effect. -/
private def chainEffect (step : State → γ → State) (effect : State → γ → Effect) : State → List γ → Effect
  | _, [] => {}
  | state, item :: rest => (effect state item).andThen (chainEffect step effect (step state item) rest)

private theorem Realizes.foldl {step : State → γ → State} {effect : State → γ → Effect}
    (each : ∀ state item, Realizes (effect state item) state (step state item)) :
    ∀ (items : List γ) (state : State), Realizes (chainEffect step effect state items) state (items.foldl step state)
  | [], state => Realizes.refl state
  | item :: rest, state => (each state item).andThen (Realizes.foldl each rest (step state item))

/-- The effect of a link exit of a process that ended, applied as it is sent. -/
private def State.eagerExitEffect (processId : PID) (reason : Term) (state : State) (target : PID) : Effect :=
  if state.eagerLink processId target reason then
    (Effect.modify processId fun process => { process with exiting := process.exiting.map fun exiting =>
      { exiting with links := Kernel.filter (· != target) exiting.links } }).andThen
      ((state.modify processId fun process => { process with exiting := process.exiting.map fun exiting =>
        { exiting with links := Kernel.filter (· != target) exiting.links } }).linkExitEffect processId target reason)
  else {}

/-- What a process drops as it ends: the timers to it, changing them only when
one is to it, as its frames say, and the ETS tables it owns. -/
private def State.dropOwnedEffect (state : State) (processId : PID) : Effect :=
  (if Kernel.any state.timers (·.destination == processId) then
      Effect.retime (Kernel.filter (·.destination != processId)) else {}).andThen
    (.retable (Kernel.filter (·.owner != processId)))

private theorem State.dropOwnedEffect_record (state : State) (processId other : PID) :
    (state.dropOwnedEffect processId).record other = id := by
  unfold State.dropOwnedEffect
  rw [Effect.record_andThen]
  split <;> rfl

/-- The effect of `State.terminate`. -/
private def State.terminateEffect (state : State) (processId : PID) (reason : Term) : Effect :=
  let process := state.process processId
  let links := Kernel.foldl (fun links (peer, unlinking) =>
    if unlinking.isNone then insertPid peer links else links) [] process.links
  let queue := Kernel.filter (fun entry => match entry.signal with
    | .link | .monitor _ | .isAlive => true
    | _ => false) process.queue
  let retimed : State := { state with timers := Kernel.filter (·.destination != processId) state.timers }
  let retimed : State := { retimed with tables := Kernel.filter (·.owner != processId) state.tables }
  let ended := retimed.set processId { process with
    mailbox := [], queue, parked := none, exiting := some { reason, links, downs := process.monitors } }
  let exit (state : State) (target : PID) : State := if state.eagerLink processId target reason then
      (state.modify processId fun process => { process with exiting := process.exiting.map fun exiting =>
        { exiting with links := Kernel.filter (· != target) exiting.links } }).linkExit processId target reason
    else state
  ((state.dropOwnedEffect processId).andThen (Effect.put processId { process with
    mailbox := [], queue, parked := none, exiting := some { reason, links, downs := process.monitors } })).andThen
    (chainEffect exit (State.eagerExitEffect processId reason) ended links)

private theorem Realizes.terminate (state : State) (processId : PID) (reason : Term) :
    Realizes (state.terminateEffect processId reason) state (state.terminate processId reason) := by
  unfold State.terminateEffect State.dropOwnedEffect State.terminate
  simp only [Kernel.foldl_eq]
  have retimed : Realizes (if Kernel.any state.timers (·.destination == processId) then
      Effect.retime (Kernel.filter (·.destination != processId)) else {}) state
      { state with timers := Kernel.filter (·.destination != processId) state.timers } := by
    split
    · exact Realizes.retime _ _
    · rename_i none
      have kept : Kernel.filter (·.destination != processId) state.timers = state.timers := by
        simp only [Kernel.filter_eq, Kernel.any_eq, Bool.not_eq_true, List.any_eq_false] at none ⊢
        exact List.filter_eq_self.mpr fun timer mem => by simpa using none timer mem
      rw [kept]; exact Realizes.refl _
  refine ((retimed.andThen (Realizes.retable _ _)).andThen (Realizes.put _ _ _)).andThen
    (Realizes.foldl (fun state target => ?_) _ _)
  unfold State.eagerExitEffect
  split
  · exact (Realizes.modify _ _ _).andThen (Realizes.linkExit _ _ _ _)
  · exact Realizes.refl _

/-- The effect of `State.die`: dropping the timers to the process, changing
them only when one is to it, as `State.dropOwnedEffect` does. -/
private def State.dieEffect (state : State) (processId : PID) (reason : Term) : Effect :=
  (if Kernel.any state.timers (·.destination == processId) then
      Effect.retime (Kernel.filter (·.destination != processId)) else {}).andThen
    (Effect.modify processId (·.ending reason))

private theorem Realizes.die (state : State) (processId : PID) (reason : Term) :
    Realizes (state.dieEffect processId reason) state (state.die processId reason) := by
  unfold State.dieEffect State.die
  have retimed : Realizes (if Kernel.any state.timers (·.destination == processId) then
      Effect.retime (Kernel.filter (·.destination != processId)) else {}) state
      { state with timers := Kernel.filter (·.destination != processId) state.timers } := by
    split
    · exact Realizes.retime _ _
    · rename_i none
      have kept : Kernel.filter (·.destination != processId) state.timers = state.timers := by
        simp only [Kernel.filter_eq, Kernel.any_eq, Bool.not_eq_true, List.any_eq_false] at none ⊢
        exact List.filter_eq_self.mpr fun timer mem => by simpa using none timer mem
      rw [kept]; exact Realizes.refl _
  exact retimed.andThen (Realizes.modify _ _ _)

/-- The effect of `State.stop`. -/
private def State.stopEffect (state : State) (processId : PID) (reason : Term) : Effect :=
  if state.ownsTables processId then state.dieEffect processId reason else state.terminateEffect processId reason

private theorem Realizes.stop (state : State) (processId : PID) (reason : Term) :
    Realizes (state.stopEffect processId reason) state (state.stop processId reason) := by
  unfold State.stopEffect State.stop
  split
  · exact Realizes.die _ _ _
  · exact Realizes.terminate _ _ _

/-- A process that owns no table ends at once. -/
private theorem State.stopEffect_unowned {state : State} {processId : PID} (reason : Term)
    (unowned : Kernel.any state.tables (·.owner == processId) = false) :
    state.stopEffect processId reason = state.terminateEffect processId reason := by
  unfold State.stopEffect State.ownsTables
  rw [unowned]
  rfl

/-- Allocate a reference. -/
private def allocateEffect (processId : PID) : Effect :=
  .modify processId fun process => { process with refCounter := process.refCounter + 1 }

private theorem Realizes.allocate (state : State) (processId : PID) :
    Realizes (allocateEffect processId) state (state.allocate processId).2 :=
  Realizes.modify _ _ _

/-- Stage a persistent term update. -/
private def stageEffect (state : State) (processId : PID) (key : Term) (value : Option Term) : Effect :=
  (state.unparkEffect processId).andThen
    (.reshare fun shared => { shared with staged := some { owner := processId, key, value } })

private theorem Realizes.stage (state : State) (processId : PID) (key : Term) (value : Option Term) :
    Realizes (stageEffect state processId key value) state
      { state.unpark processId with persistent.staged := some { owner := processId, key, value } } :=
  (Realizes.unpark state processId).andThen (Realizes.reshare _ _)

/-- A target forgetting a monitor. -/
private abbrev forgetChange (watcher : PID) (reference : List Nat) (process : ProcessState) : ProcessState :=
  process.forgetFrom watcher reference

/-- The effect of a target forgetting a monitor (`State.forgetMonitor`). -/
private def forgetEffect (watcher : PID) (target : Option PID) (reference : List Nat) : Effect :=
  match target with
  | some target => if target == watcher then {} else .modify target (forgetChange watcher reference)
  | none => {}

/-- What holds of the empty effect, and of a target forgetting a monitor, holds
of `forgetEffect`. -/
private theorem forgetEffect_cases {holds : Effect → Prop} {watcher : PID} (empty : holds {})
    (forget : ∀ target, holds (.modify target (forgetChange watcher reference))) (target : Option PID) :
    holds (forgetEffect watcher target reference) := by
  unfold forgetEffect
  cases target with
  | none => exact empty
  | some target =>
    dsimp only
    split
    · exact empty
    · exact forget target

/-- The effect of `State.request`. -/
private def State.requestEffect (state : State) (processId : PID) : Request → Effect
  | .monitor target alias =>
      let (reference, allocated) := state.allocate processId
      (allocateEffect processId).andThen (if target = processId then {} else
        (allocated.unparkEffect processId).andThen (.modify processId fun process =>
          { process with
            monitoring := Kernel.append process.monitoring [(reference, target)]
            aliases := if alias then Kernel.append process.aliases [reference] else process.aliases
            parked := some (target, reference) }))
  | .demonitor reference flush info =>
      (Effect.modify processId (·.demonitor reference flush info)).andThen
        (forgetEffect processId ((state.process processId).monitorTarget reference) reference)
  | .link target =>
      if target = processId then {} else
      let process := state.process processId
      if !state.running target && !process.trapExit then {} else
      match Kernel.lookup target process.links with
      | some none => {}
      | _ =>
          let change := fun process : ProcessState =>
            { process with links := Kernel.append (Kernel.filter (·.1 != target) process.links) [(target, none)] }
          (Effect.modify processId change).andThen ((state.modify processId change).sendEffect processId target .link)
  | .unlink target =>
      if target = processId then {} else
      let process := state.process processId
      match Kernel.lookup target process.links with
      | some none =>
          let id := process.unlinks + 1
          let change := fun process : ProcessState =>
            { process with
              unlinks := id
              links := Kernel.map (fun link => if link.1 == target then (link.1, some id) else link) process.links }
          (Effect.modify processId change).andThen ((state.modify processId change).sendEffect processId target (.unlink id))
      | _ => {}
  | .exit target reason quirk =>
      if target != processId then state.sendEffect processId target (.exit reason false false)
      else if quirk && (isKill reason || !(state.process processId).trapExit) then
        state.sendEffect processId processId (.exit reason false true)
      else state.sendEffect processId processId (.exit reason false false)
  | .trapExit enabled =>
      let process := state.process processId
      if enabled && !process.eagerExits.isEmpty then {} else
      .modify processId fun process => { process with trapExit := enabled }
  | .alive target =>
      if target = processId then {}
      else if state.alive target then state.enqueueEffect processId target .isAlive
      else state.enqueueEffect processId processId .flush
  | .processInfo target =>
      if target = processId then {}
      else if state.alive target then state.enqueueEffect processId target .isAlive
      else {}
  | .sendAlias alias message => state.sendEffect processId alias.dropLast (.aliasMessage alias message)
  | .startTimer destination message duration =>
      let (reference, allocated) := state.allocate processId
      (allocateEffect processId).andThen (if allocated.running destination then
        .retime (SortBy.insert (·.reference) refBefore { reference, destination, message, duration }) else {})
  | .cancelTimer reference =>
      match Kernel.find? (·.reference == reference) state.timers with
      | some _ =>
          (Effect.cancelTimer (Kernel.filter (·.reference != reference))).andThen
            (.modify processId fun process => { process with cancels := process.cancels + 1 })
      | none => {}
  | .dropTimer reference | .dropTimerStatus reference => .retime (Kernel.filter (·.reference != reference))
  | .persistentGet _ | .persistentAwait => {}
  | .persistentPut key value new =>
      if state.persistent.staged.isSome then {} else
      match state.persistent.lookup key with
      | some stored =>
          if Term.equalExact (Term.fuel value stored) value stored then {}
          else if new then {} else stageEffect state processId key (some value)
      | none => stageEffect state processId key (some value)
  | .persistentErase key =>
      if state.persistent.staged.isSome then {} else
      match state.persistent.lookup key with
      | some _ => stageEffect state processId key none
      | none => {}
  | .atomicsNew signed size =>
      let (reference, _) := state.allocate processId
      (allocateEffect processId).andThen
        (.reatomize (SortBy.insert (·.reference) refBefore { reference, signed, size }))
  | .atomics reference op =>
      match Kernel.find? (·.reference == reference) state.atomics with
      | some array =>
          match array.apply op with
          | some (_, some cells) => .reatomize (Kernel.map fun other =>
              if other.reference == reference then { other with cells } else other)
          | _ => {}
      | none => {}
  | .etsNew name type access heir =>
      let (reference, _) := state.allocate processId
      (allocateEffect processId).andThen
        (.retable (SortBy.insert (·.reference) refBefore { reference, owner := processId, name, type, access, heir }))
  | .ets reference op =>
      match Kernel.find? (·.reference == reference) state.tables with
      | some table =>
          match table.apply processId op with
          | some (_, some objects) => .retable (Kernel.map fun other =>
              if other.reference == reference then { other with objects } else other)
          | some (_, none) =>
              match op with
              | .drop => .retable (Kernel.filter (·.reference != reference))
              | .protect access heir => .retable (Kernel.map fun other =>
                  if other.reference == reference then other.setopts access heir else other)
              | _ => {}
          | none => {}
      | none => {}
  | .etsGiveAway reference target gift =>
      match Kernel.find? (·.reference == reference) state.tables with
      | some table =>
          if table.owner == processId && target != processId && state.running target then
            let change := Kernel.map fun other : Table =>
              if other.reference == reference then { other with owner := target } else other
            (Effect.retable change).andThen ({ state with tables := change state.tables }.sendEffect processId target
              (.message (Table.transfer reference processId gift)))
          else {}
      | none => {}
  | .record recorded => .modify processId fun process => { process with recorded := some recorded }
  | .choose _ => {}
  | .iterate .. => {}

private theorem Realizes.request (state : State) (processId : PID) (next : Term → Result β) (query : Request) :
    Realizes (state.requestEffect processId query) state ((state.request processId next query).state state) := by
  cases query with
  | monitor target alias =>
    simp only [State.requestEffect, State.request]
    split
    · exact (Realizes.allocate _ _).andThen (Realizes.refl _)
    · exact (Realizes.allocate _ _).andThen ((Realizes.unpark _ _).andThen (Realizes.modify _ _ _))
  | demonitor reference flush info =>
    simp only [State.requestEffect, State.request]
    have forgets : ∀ before : State, Realizes (forgetEffect processId ((state.process processId).monitorTarget reference)
        reference) before (before.forgetMonitor processId ((state.process processId).monitorTarget reference) reference) := by
      intro before
      unfold forgetEffect State.forgetMonitor
      cases (state.process processId).monitorTarget reference with
      | none => exact Realizes.refl _
      | some target =>
        dsimp only
        by_cases same : (target == processId) = true
        · simp only [same, ↓reduceIte]; exact Realizes.refl _
        · simp only [same, Bool.false_eq_true, ↓reduceIte]; exact Realizes.modify _ _ _
    repeat' split
    all_goals exact (Realizes.modify _ _ _).andThen (forgets _)
  | link target =>
    simp only [State.requestEffect, State.request]
    by_cases self : target = processId
    · simp only [self, ↓reduceIte]; exact Realizes.refl _
    · simp only [self, ↓reduceIte]
      by_cases dead : (!state.running target && !(state.process processId).trapExit) = true
      · simp only [dead, ↓reduceIte]; exact Realizes.refl _
      · simp only [dead, Bool.false_eq_true, ↓reduceIte]
        cases found : Kernel.lookup target (state.process processId).links with
        | none => exact (Realizes.modify _ _ _).andThen (Realizes.send _ _ _ _)
        | some unlinking =>
          cases unlinking with
          | none => exact Realizes.refl _
          | some _ => exact (Realizes.modify _ _ _).andThen (Realizes.send _ _ _ _)
  | unlink target =>
    simp only [State.requestEffect, State.request]
    by_cases self : target = processId
    · simp only [self, ↓reduceIte]; exact Realizes.refl _
    · simp only [self, ↓reduceIte]
      cases found : Kernel.lookup target (state.process processId).links with
      | none => exact Realizes.refl _
      | some unlinking =>
        cases unlinking with
        | none => exact (Realizes.modify _ _ _).andThen (Realizes.send _ _ _ _)
        | some _ => exact Realizes.refl _
  | exit target reason quirk =>
    simp only [State.requestEffect, State.request]
    repeat' split
    all_goals exact Realizes.send _ _ _ _
  | trapExit enabled =>
    simp only [State.requestEffect, State.request]
    split
    · exact Realizes.refl _
    · exact Realizes.modify _ _ _
  | alive target | processInfo target =>
    simp only [State.requestEffect, State.request]
    repeat' split
    all_goals first | exact Realizes.refl _ | exact Realizes.enqueue _ _ _ _
  | sendAlias alias message => exact Realizes.send _ _ _ _
  | startTimer destination message duration =>
    simp only [State.requestEffect, State.request]
    split
    · exact (Realizes.allocate _ _).andThen (Realizes.retime _ _)
    · exact (Realizes.allocate _ _).andThen (Realizes.refl _)
  | cancelTimer reference =>
    simp only [State.requestEffect, State.request]
    cases found : Kernel.find? (·.reference == reference) state.timers with
    | none => exact Realizes.refl _
    | some timer => exact (Realizes.cancelTimer _ _).andThen (Realizes.modify _ _ _)
  | dropTimer reference | dropTimerStatus reference =>
    simp only [State.requestEffect, State.request]
    exact Realizes.retime _ _
  | persistentGet _ | persistentAwait =>
    simp only [State.requestEffect, State.request]
    repeat' split
    all_goals exact Realizes.refl _
  | atomicsNew signed size =>
    simp only [State.requestEffect, State.request]
    exact (Realizes.allocate _ _).andThen (Realizes.reatomize _ _)
  | etsNew name type access heir =>
    simp only [State.requestEffect, State.request]
    exact (Realizes.allocate _ _).andThen (Realizes.retable _ _)
  | ets reference op =>
    simp only [State.requestEffect, State.request]
    cases Kernel.find? (·.reference == reference) state.tables with
    | none => exact Realizes.refl _
    | some table =>
      simp only
      rcases table.apply processId op with _ | ⟨reply, _ | objects⟩
      · exact Realizes.refl _
      · cases op
        all_goals dsimp only; first | exact Realizes.retable _ _ | exact Realizes.refl _
      · exact Realizes.retable _ _
  | etsGiveAway reference target gift =>
    simp only [State.requestEffect, State.request]
    cases Kernel.find? (·.reference == reference) state.tables with
    | none => exact Realizes.refl _
    | some table =>
      dsimp only
      split
      · exact (Realizes.retable _ _).andThen (Realizes.send _ _ _ _)
      · exact Realizes.refl _
  | atomics reference op =>
    simp only [State.requestEffect, State.request]
    cases Kernel.find? (·.reference == reference) state.atomics with
    | none => exact Realizes.refl _
    | some array =>
      simp only
      rcases array.apply op with _ | ⟨reply, _ | cells⟩
      · exact Realizes.refl _
      · exact Realizes.refl _
      · exact Realizes.reatomize _ _
  | persistentPut key value new =>
    simp only [State.requestEffect, State.request, State.stage]
    cases staged : state.persistent.staged.isSome
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases found : state.persistent.lookup key with
      | none => exact Realizes.stage _ _ _ _
      | some stored =>
        simp only
        cases Term.equalExact (Term.fuel value stored) value stored
        · cases new
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact Realizes.stage _ _ _ _
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact Realizes.refl _
        · simp only [↓reduceIte]; exact Realizes.refl _
    · simp only [↓reduceIte, Answer.state]; exact Realizes.refl _
  | persistentErase key =>
    simp only [State.requestEffect, State.request, State.stage]
    cases staged : state.persistent.staged.isSome
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases found : state.persistent.lookup key with
      | none => exact Realizes.refl _
      | some stored => exact Realizes.stage _ _ _ _
    · simp only [↓reduceIte, Answer.state]; exact Realizes.refl _
  | record recorded =>
    simp only [State.requestEffect, State.request, Answer.state]
    exact Realizes.modify _ _ _
  | choose domain =>
    simp only [State.requestEffect, State.request, Answer.state]
    exact Realizes.refl _
  | iterate fuel argument =>
    simp only [State.requestEffect, State.request, Answer.state]
    exact Realizes.refl _

/-- A request about persistent terms or an array of atomics changes neither
records nor timers. -/
private theorem State.requestEffect_recordless (state : State) (processId : PID) {query : Request}
    (shared : (query matches .persistentGet _ | .persistentPut .. | .persistentErase _ | .persistentAwait |
      .atomics .. | .ets ..) = true)
    (unparked : (query matches .persistentPut .. | .persistentErase _) = true →
      (state.process processId).parked = none) :
    (state.requestEffect processId query).records = [] ∧ (state.requestEffect processId query).timers = none := by
  cases query <;> simp at shared <;> simp at unparked <;> refine ⟨?_, ?_⟩ <;>
    simp only [State.requestEffect, stageEffect, State.unparkEffect, unparked] <;> (repeat' split) <;> rfl

/-- The effect of `State.spawnWith`: the parent's record changes and the child's starts. -/
private def State.spawnEffect (state : State) (processId : PID) (options : SpawnOptions) : Effect :=
  let process := state.process processId
  let child := Kernel.append processId [process.children + 1]
  let started := (state.set processId { process with children := process.children + 1 }).set child
    { senders := options.senders }
  let linked := if options.link then
      (started.modify processId fun process =>
        { process with links := Kernel.append (Kernel.filter (·.1 != child) process.links) [(child, none)] }).modify child fun other =>
          { other with links := [(processId, none)] }
    else started
  let linkedEffect : Effect := if options.link then
      (Effect.modify processId fun process =>
        { process with links := Kernel.append (Kernel.filter (·.1 != child) process.links) [(child, none)] }).andThen
        (Effect.modify child fun other => { other with links := [(processId, none)] })
    else {}
  let monitoredEffect : Effect := if options.monitor then
      let (reference, _) := linked.allocate processId
      (allocateEffect processId).andThen ((Effect.modify processId fun process =>
        { process with monitoring := Kernel.append process.monitoring [(reference, child)] }).andThen
        (Effect.modify child fun other => { other with monitors := [(reference, processId)] }))
    else {}
  (((Effect.put processId { process with children := process.children + 1 }).andThen
    (Effect.put child { senders := options.senders })).andThen
    linkedEffect).andThen monitoredEffect

private theorem Realizes.spawn (state : State) (processId : PID) (options : SpawnOptions) :
    Realizes (state.spawnEffect processId options) state (state.spawnWith processId options).2 := by
  unfold State.spawnEffect State.spawnWith
  dsimp only
  have base := (Realizes.put state processId { state.process processId with
    children := (state.process processId).children + 1 }).andThen (Realizes.put _ (Kernel.append processId
    [(state.process processId).children + 1]) { senders := options.senders })
  split <;> split
  · exact (base.andThen ((Realizes.modify _ _ _).andThen (Realizes.modify _ _ _))).andThen
      ((Realizes.allocate _ _).andThen ((Realizes.modify _ _ _).andThen (Realizes.modify _ _ _)))
  · exact (base.andThen ((Realizes.modify _ _ _).andThen (Realizes.modify _ _ _))).andThen (Realizes.refl _)
  · exact (base.andThen (Realizes.refl _)).andThen
      ((Realizes.allocate _ _).andThen ((Realizes.modify _ _ _).andThen (Realizes.modify _ _ _)))
  · exact (base.andThen (Realizes.refl _)).andThen (Realizes.refl _)

/-- The effect of `State.exitSignal`. -/
private def State.exitSignalEffect (state : State) (target source : PID) (reason : Term) (linked : Bool)
    (_normalKills : Bool) : Effect :=
  let process := state.process target
  let link := Kernel.lookup source process.links
  if linked && link.isNone then {} else
  let unlinked : Effect := if linked then
      .modify target fun process => { process with links := Kernel.filter (·.1 != source) process.links }
    else {}
  if linked && link != some none then unlinked
  else if process.trapExit && !(!linked && isKill reason) then
    unlinked.andThen (.modify target fun process =>
      { process with mailbox := Kernel.append process.mailbox [process.mail source (.tuple #[.atom "EXIT", .pid source, reason])] })
  else unlinked

private theorem Realizes.exitSignal (state : State) (target source : PID) (reason : Term) (linked normalKills : Bool) :
    Realizes (state.exitSignalEffect target source reason linked normalKills) state
      (state.exitSignal target source reason linked normalKills).1 := by
  unfold State.exitSignalEffect State.exitSignal
  dsimp only
  split
  · exact Realizes.refl _
  · split
    · split
      · exact Realizes.modify _ _ _
      · simp_all
    · cases linked
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
        split
        · exact (Realizes.refl _).andThen (Realizes.modify _ _ _)
        · split <;> exact Realizes.refl _
      · simp only [↓reduceIte, Bool.not_true]
        split
        · exact (Realizes.modify _ _ _).andThen (Realizes.modify _ _ _)
        · split <;> exact Realizes.modify _ _ _

/-- Append a handled message to a mailbox, with its sender. -/
private def appendEffect (processId source : PID) (message : Term) : Effect :=
  .modify processId fun process => { process with mailbox := Kernel.append process.mailbox [process.mail source message] }

private theorem Realizes.append (state : State) (processId source : PID) (message : Term) :
    Realizes (appendEffect processId source message) state (state.append processId source message) :=
  Realizes.modify _ _ _

/-- The effect of `State.handle`. -/
private def State.handleEffect (state : State) (processId : PID) (entry : Entry) : Effect :=
  let process := state.process processId
  let source := entry.source
  match entry.signal with
  | .message message => appendEffect processId entry.source message
  | .aliasMessage alias message =>
      if Kernel.contains process.aliases alias then appendEffect processId entry.source message else {}
  | .exit reason linked normalKills => state.exitSignalEffect processId source reason linked normalKills
  | .link =>
      if (Kernel.lookup source process.links).isSome then {}
      else .modify processId fun process => { process with links := Kernel.append process.links [(source, none)] }
  | .unlink id =>
      let change := fun process : ProcessState => { process with links := Kernel.filter (·.1 != source) process.links }
      if Kernel.lookup source process.links == some none then
        (Effect.modify processId change).andThen ((state.modify processId change).sendEffect processId source (.unlinkAck id))
      else state.sendEffect processId source (.unlinkAck id)
  | .unlinkAck id =>
      if Kernel.lookup source process.links == some (some id) then
        .modify processId fun process => { process with links := Kernel.filter (fun link => !(link.1 == source && link.2 == some id)) process.links }
      else {}
  | .monitor reference =>
      .modify processId fun process => { process with monitors := Kernel.append process.monitors [(reference, source)] }
  | .down reference reason => .modify processId (·.down source reference reason)
  | .isAlive => state.sendEffect processId source (.reply (.atom "true"))
  | .reply _ | .flush => {}

private theorem Realizes.handle (state : State) (processId : PID) (waiting : Option Wait) (entry : Entry) :
    Realizes (state.handleEffect processId entry) state (state.handle processId waiting entry).1 := by
  obtain ⟨source, signal⟩ := entry
  cases signal <;> simp only [State.handleEffect, State.handle]
  · exact Realizes.append _ _ _ _
  · split
    · exact Realizes.append _ _ _ _
    · exact Realizes.refl _
  · exact Realizes.exitSignal _ _ _ _ _ _
  · split
    · exact Realizes.refl _
    · exact Realizes.modify _ _ _
  · split
    · exact (Realizes.modify _ _ _).andThen (Realizes.send _ _ _ _)
    · exact Realizes.send _ _ _ _
  · split
    · exact Realizes.modify _ _ _
    · exact Realizes.refl _
  · exact Realizes.modify _ _ _
  · exact Realizes.modify _ _ _
  · exact Realizes.send _ _ _ _
  · split <;> exact Realizes.refl _
  · split <;> exact Realizes.refl _




/-- Replace the `DOWN`s a process that ended has left to send. -/
private def setDowns (rest : List (List Nat × PID)) (process : ProcessState) : ProcessState :=
  { process with exiting := process.exiting.map fun exiting => { exiting with downs := rest } }

/-- The effect of `State.phase`. -/
private def State.phaseEffect (state : State) (processId : PID) : Effect :=
  let process := state.process processId
  match process.exiting with
  | some exiting =>
    match exiting.downs with
    | (reference, watcher) :: rest =>
        (Effect.modify processId (setDowns rest)).andThen
          ((state.modify processId (setDowns rest)).sendEffect processId watcher (.down reference exiting.reason))
    | [] =>
      match process.queue with
      | entry :: _ =>
          let change := fun process : ProcessState => { process with queue := process.queue.drop 1 }
          (Effect.modify processId change).andThen ((state.modify processId change).answerEffect processId entry)
      | [] => {}
  | none =>
    match process.dying with
    | some reason => if state.ownsTables processId then {} else state.terminateEffect processId reason
    | none => {}

private theorem Realizes.phase {state next : State} {processId : PID} (phase : state.phase processId = some next) :
    Realizes (state.phaseEffect processId) state next := by
  unfold State.phase at phase
  split at phase
  · rename_i process found
    have same : state.process processId = process := by simp [State.process, found]
    split at phase
    · rename_i exiting exits
      split at phase
      · simp at phase
      · rename_i reference watcher rest links downs
        simp only [Option.some.injEq] at phase; subst phase
        have equal : setDowns rest process = { process with exiting := some { exiting with downs := rest } } := by
          simp [setDowns, exits]
        have modified : state.modify processId (setDowns rest) =
            state.set processId { process with exiting := some { exiting with downs := rest } } := by
          simp [State.modify, found, equal]
        simp only [State.phaseEffect, same, exits, downs]
        rw [modified]
        have set := Realizes.set found (setDowns rest)
        rw [equal] at set
        exact set.andThen (Realizes.send _ _ _ _)
      · rename_i links downs
        split at phase
        · rename_i entry rest queue
          simp only [Option.some.injEq] at phase; subst phase
          have modified : state.modify processId (fun process => { process with queue := process.queue.drop 1 }) =
              state.set processId { process with queue := rest } := by simp [State.modify, found, queue]
          simp only [State.phaseEffect, same, exits, downs, queue]
          rw [modified]
          have set := Realizes.set found (fun process => { process with queue := process.queue.drop 1 })
          simp only [exits, queue, List.drop_succ_cons, List.drop_zero] at set ⊢
          exact set.andThen (Realizes.answer _ _ _)
        · simp at phase
    · rename_i live
      split at phase
      · rename_i reason dying
        split at phase
        · simp at phase
        · rename_i unowned
          simp only [Option.some.injEq] at phase; subst phase
          simp only [State.phaseEffect, same, live, dying, unowned]
          exact Realizes.terminate _ _ _
      · simp at phase
  · simp at phase

/-- The effect of `State.fire`. -/
private def State.fireEffect (state : State) (timer : Timer) : Effect :=
  (Effect.retime (Kernel.filter (·.reference != timer.reference))).andThen
    ({ state with timers := Kernel.filter (·.reference != timer.reference) state.timers }.enqueueEffect clock
      timer.destination (.message timer.message))

private theorem Realizes.fire (state : State) (timer : Timer) :
    Realizes (state.fireEffect timer) state (state.fire timer) :=
  (Realizes.retime _ _).andThen (Realizes.enqueue _ _ _ _)

/-- The effect of `State.commit`. -/
private def State.commitEffect (state : State) : Effect := .reshare fun _ => state.commit.persistent

private theorem Realizes.commit (state : State) : Realizes state.commitEffect state state.commit := by
  refine ⟨fun _ => ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩ <;> unfold State.commit <;> split <;> rfl

/-- Committing reads only the persistent terms. -/
private theorem State.commitEffect_congr {state other : State} (table : other.persistent.table = state.persistent.table)
    (staged : other.persistent.staged = state.persistent.staged) : other.commitEffect = state.commitEffect := by
  have shared : other.commit.persistent = state.commit.persistent := by
    unfold State.commit
    rw [staged]
    split
    · rw [table]
    · exact PersistentTerms.ext table staged
  simp only [State.commitEffect, shared]

/-- Publishing the state a process recorded, if any. -/
private def Effect.publishRecorded (processId : PID) : Option Term → Effect
  | some recorded => Effect.publish processId recorded
  | none => {}

private theorem Realizes.publishRecorded (state : State) (processId : PID) (recorded : Option Term) :
    Realizes (Effect.publishRecorded processId recorded) state (state.publishRecorded processId recorded) := by
  cases recorded
  · exact Realizes.refl _
  · exact Realizes.publish _ _ _

/-- The effect of a process ending: terminating it, then publishing the state
it recorded. -/
private def State.endEffect (state : State) (processId : PID) (reason : Term) : Effect :=
  (state.stopEffect processId reason).andThen
    (Effect.publishRecorded processId (state.process processId).recorded)

/-- Publishing what a process recorded changes no record. -/
private theorem Effect.record_publishRecorded (processId other : PID) (recorded : Option Term) :
    (Effect.publishRecorded processId recorded).record other = id := by
  cases recorded <;> rfl

private theorem Realizes.ended {γ : Type} (finish : Except Exception γ → Option (Except Exception α))
    (event : Event) (state : State) (processId : PID) (reason : Term) (result : Except Exception γ) :
    Realizes (state.endEffect processId reason) state (Task.returned finish event state processId reason result).state :=
  (Realizes.stop _ _ _).andThen (Realizes.publishRecorded _ _ _)

/-- The effect of a process's own step, given its computation. -/
private def Task.ownEffect (state : State) (processId : PID) : Task α → Effect
  | ⟨_, _, some _, _⟩ => {}
  | ⟨computation, _, none, loop⟩ =>
    match computation with
    | .error .exhausted => { records := [(processId, fun _ => none)] }
    | .ok _ => state.endEffect processId (.atom "normal")
    | .error exception => state.endEffect processId (exitReason exception)
    | .get next =>
        -- A read takes the write right after it along (`State.read`).
        match next (state.view processId) with
        | .set updated _ => .modify processId fun process =>
            { process with
              pdict := updated.pdict
              recorded := updated.recorded
              refCounter := max process.refCounter updated.refCounter }
        | _ => {}
    | .set updated _ => .modify processId fun process =>
        { process with
          pdict := updated.pdict
          recorded := updated.recorded
          refCounter := max process.refCounter updated.refCounter }
    | Result.schedule options _ _ => state.spawnEffect processId options
    | .send destination message _ => state.sendEffect processId destination (.message message)
    | .receive timeout select _ =>
        match selectMessage (select (state.view processId)) (state.process processId).mailbox with
        | some (_, _, remaining) => .modify processId fun process => { process with mailbox := remaining }
        | none => if timeout matches .finite then state.unparkEffect processId else {}
    | .request query next =>
        -- A monitor taken with the send right after (`State.fusedSend`).
        let reference := Kernel.append processId [(state.process processId).refCounter + 1]
        match state.fusedSend processId query (loop.continue query next (.reference reference)).1,
          state.request processId next query with
        | some (_, target, message, _), .reply _ replied =>
            (state.requestEffect processId query).andThen (replied.sendEffect processId target (.message message))
        | _, _ => state.requestEffect processId query

private theorem Realizes.remove (state : State) (processId : PID) :
    Realizes { records := [(processId, fun _ => none)] } state (state.remove processId) := by
  refine ⟨fun other => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [State.record_remove]
  by_cases same : other = processId
  · subst same; simp [Effect.record, changeOf]
  · simp [Effect.record, changeOf, Ne.symm same, same]

private theorem Realizes.own {state : State} {processId : PID} {task : Task α} {transition : Transition α}
    (mem : transition ∈ task.own state processId) :
    Realizes (task.ownEffect state processId) state transition.state := by
  obtain ⟨computation, finish, wait, loop⟩ := task
  cases wait with
  | some => simp [Task.own] at mem
  | none =>
    cases computation with
    | ok =>
      simp only [Task.own, List.mem_singleton] at mem; subst mem
      exact Realizes.ended _ _ _ _ _ _
    | error exception =>
      cases exception <;> simp only [Task.own, List.mem_singleton] at mem <;> subst mem <;>
        first | exact Realizes.remove _ _ | exact Realizes.ended _ _ _ _ _ _
    | get next =>
      simp only [Task.own, List.mem_singleton] at mem; subst mem
      simp only [Task.ownEffect]
      cases next (state.view processId) <;> dsimp only [State.read] <;>
        first | exact Realizes.refl _ | exact Realizes.modify _ _ _
    | set =>
      simp only [Task.own, List.mem_singleton] at mem; subst mem
      exact Realizes.modify _ _ _
    | schedule =>
      simp only [Task.own, List.mem_singleton] at mem; subst mem
      exact Realizes.spawn _ _ _
    | send =>
      simp only [Task.own, List.mem_singleton] at mem; subst mem
      exact Realizes.send _ _ _ _
    | receive timeout select next =>
      simp only [Task.own] at mem
      simp only [Task.ownEffect]
      split at mem
      · rename_i found
        simp only [List.mem_singleton] at mem; subst mem
        simp only [found]
        exact Realizes.modify _ _ _
      · rename_i found
        simp only [found]
        repeat' split at mem
        all_goals first
          | simp at mem; done
          | (simp only [List.mem_singleton] at mem; subst mem; exact Realizes.refl _)
          | (simp only [List.mem_singleton] at mem; subst mem; exact Realizes.unpark _ _)
    | request query next =>
      have := Realizes.request state processId next query
      simp only [Task.own] at mem
      split at mem
      · rename_i value replied found
        have requested : Realizes (state.requestEffect processId query) state replied := by
          simpa [found, Answer.state] using this
        have same := State.fusedSend_reply found fun value => (loop.continue query next value).1
        simp only [Task.ownEffect, same, found]
        split at mem <;> rename_i fused <;> simp only [fused] <;> simp only [List.mem_singleton] at mem <;> subst mem
        · exact requested.andThen (Realizes.send _ _ _ _)
        · exact requested
      all_goals simp only [List.mem_singleton, List.not_mem_nil] at mem <;> subst mem <;> rename_i found <;>
        simpa [Task.ownEffect, found, Answer.state, State.fusedSend_reply] using this

/-- The effect of handling the oldest queued signal. -/
private def Task.handleEffect (state : State) (processId : PID) (task : Task α) : Effect :=
  let process := state.process processId
  match process.queue with
  | [] => {}
  | entry :: rest =>
    let popped := state.set processId { process with queue := rest }
    let (_, _, exits) := popped.handle processId (task.wait.map (·.1)) entry
    let handled := (Effect.modify processId fun process => { process with queue := process.queue.drop 1 }).andThen
      (popped.handleEffect processId entry)
    match exits with
    | some reason => handled.andThen
        ((popped.handle processId (task.wait.map (·.1)) entry).1.stopEffect processId reason)
    | none => handled

private theorem Realizes.handleStep {state : State} {processId : PID} {task : Task α} {transition : Transition α}
    (mem : transition ∈ task.handle state processId) :
    Realizes (task.handleEffect state processId) state transition.state := by
  simp only [Task.handle] at mem
  simp only [Task.handleEffect]
  cases queue : (state.process processId).queue with
  | nil => simp [queue] at mem
  | cons entry rest =>
    simp only [queue] at mem ⊢
    have found : state.record processId = some (state.process processId) := by
      cases record : state.record processId with
      | none => simp [State.process, record] at queue
      | some process => simp [State.process, record]
    have popped := Realizes.set found (fun process => { process with queue := process.queue.drop 1 })
    simp only [queue, List.drop_succ_cons, List.drop_zero] at popped
    have handled := popped.andThen (Realizes.handle (state.set processId { state.process processId with queue := rest })
      processId (task.wait.map (·.1)) entry)
    generalize (State.set _ _ _).handle _ _ _ = result at mem handled ⊢
    obtain ⟨handledState, resumed, exits⟩ := result
    dsimp only at mem handled ⊢
    cases exits with
    | some reason =>
      simp only [List.mem_singleton] at mem; subst mem
      exact handled.andThen (Realizes.stop _ _ _)
    | none =>
      simp only at mem ⊢
      split at mem <;> simp only [List.mem_singleton] at mem <;> subst mem <;> exact handled

/-! ### Composing changes within frames -/

/-- The union of two masks. -/
private def Mask.union (first second : Mask) : Mask := fun bit => first bit || second bit

private theorem ProcessState.Same.left {first second : Mask} {process base : ProcessState}
    (same : process.Same (first.union second) base) : process.Same first base :=
  ⟨fun read => same.1 (by simp [Mask.union, read]), fun read => same.2.1 (by simp [Mask.union, read]),
    fun part read => same.2.2 part (by simp [Mask.union, read])⟩

private theorem ProcessState.Same.right {first second : Mask} {process base : ProcessState}
    (same : process.Same (first.union second) base) : process.Same second base :=
  ⟨fun read => same.1 (by simp [Mask.union, read]), fun read => same.2.1 (by simp [Mask.union, read]),
    fun part read => same.2.2 part (by simp [Mask.union, read])⟩

/-- A change within its frame takes records agreeing with the base on its reads
and another frame's reads to records agreeing with its image on the other's
reads, when the other's reads of its writes are read by it too. -/
private theorem Framed.same {reads writes reads' : Mask} {base process : ProcessState}
    {change : ProcessState → ProcessState} (framed : Framed reads writes base change)
    (same : process.Same (reads.union reads') base)
    (popped : reads' headBit → writes headBit → reads tailBit) :
    (change process).Same reads' (change base) := by
  obtain ⟨keeps, depends, ⟨dropped, added, -, noHead, -, queue⟩, -, -, -, -⟩ := framed
  have mine := same.left
  have self := ProcessState.Same.refl reads base
  refine ⟨fun read => ?_, fun read => ?_, fun part read => ?_⟩
  · rw [queue _ mine, queue _ self, same.1 (by simp [Mask.union, read])]
  · rw [queue _ mine, queue _ self]
    cases head : writes headBit
    · rw [noHead head]
      have first : process.queue.head? = base.queue.head? := same.2.1 (by simp [Mask.union, read])
      cases equal : process.queue <;> cases equal' : base.queue <;> simp_all
    · rw [same.1 (by simp [Mask.union, popped read head])]
  · cases written : writes part.bit
    · rw [keeps _ mine part written, keeps _ self part written]
      exact same.right.2.2 part read
    · exact depends _ _ mine self part written (same.2.2 part (by simp [Mask.union, read]))

/-- Two changes within frames, one after the other, are within the union of
their frames, when the second reads of what the first writes only what the
first reads too, they do not both remove a queue's head, and what the second
reads of a queue is there before the first. -/
private theorem Framed.comp {reads writes reads' writes' : Mask} {base : ProcessState}
    {change change' : ProcessState → ProcessState}
    (framed : Framed reads writes base change) (framed' : Framed reads' writes' (change base) change')
    (popped : reads' headBit → writes headBit → reads tailBit)
    (once : writes headBit → writes' headBit → False)
    (appended : writes tailBit → writes' headBit → False)
    (nonempty : reads' headBit → (reads.union reads') tailBit ∨ base.queue ≠ []) :
    Framed (reads.union reads') (writes.union writes') base (change' ∘ change) := by
  -- The second removes a head only from a queue the first appended nothing to.
  have pops'' : writes' headBit → base.queue ≠ [] := fun popping empty => by
    obtain ⟨-, -, ⟨dropped, added, -, -, noTail, queue⟩, -⟩ := framed
    have none : added = [] := by
      cases tail : writes tailBit
      · exact noTail tail
      · exact (appended tail popping).elim
    have := framed'.2.2.2.2.2.1 popping
    rw [queue base (ProcessState.Same.refl _ _), empty, none] at this
    simp at this
  have through : ∀ process, process.Same (reads.union reads') base →
      (change process).Same reads' (change base) := fun process same => framed.same same popped
  obtain ⟨keeps, depends, queue, tail, head, pops, live⟩ := framed
  obtain ⟨keeps', depends', queue', tail', head', pops', live'⟩ := framed'
  have self := ProcessState.Same.refl reads base
  have self' := ProcessState.Same.refl reads' (change base)
  refine ⟨fun process same part written => ?_, fun process process' same same' part written equal => ?_,
    ?_, fun read => ?_, fun read => ?_, fun written => ?_, fun written process same => ?_⟩
  · simp only [Mask.union, Bool.or_eq_false_iff] at written
    simp only [Function.comp]
    rw [keeps' _ (through _ same) part written.2, keeps _ same.left part written.1]
  · simp only [Function.comp]
    have first : (change process).get part = (change process').get part := by
      cases mine : writes part.bit
      · rw [keeps _ same.left part mine, keeps _ same'.left part mine, equal]
      · exact depends _ _ same.left same'.left part mine equal
    cases theirs : writes' part.bit
    · rw [keeps' _ (through _ same) part theirs, keeps' _ (through _ same') part theirs, first]
    · exact depends' _ _ (through _ same) (through _ same') part theirs first
  · obtain ⟨dropped, added, one, noHead, noTail, queue⟩ := queue
    obtain ⟨dropped', added', one', noHead', noTail', queue'⟩ := queue'
    by_cases popping : writes' headBit = true
    · have empty : added = [] := by
        cases tail : writes tailBit
        · exact noTail tail
        · exact (appended tail popping).elim
      have first : dropped = 0 := by
        cases head : writes headBit
        · exact noHead head
        · exact (once head popping).elim
      refine ⟨dropped', added', one', fun none => ?_, fun none => ?_, fun process same => ?_⟩
      · simp [Mask.union, popping] at none
      · simp only [Mask.union, Bool.or_eq_false_iff] at none; exact noTail' none.2
      · simp only [Function.comp]
        rw [queue' _ (through _ same), queue _ same.left, empty, first]; simp
    · have second : dropped' = 0 := noHead' (by simpa using popping)
      refine ⟨dropped, added ++ added', one, fun none => ?_, fun none => ?_, fun process same => ?_⟩
      · simp only [Mask.union, Bool.or_eq_false_iff] at none; exact noHead none.1
      · simp only [Mask.union, Bool.or_eq_false_iff] at none; rw [noTail none.1, noTail' none.2]; rfl
      · simp only [Function.comp]
        rw [queue' _ (through _ same), queue _ same.left, second]; simp
  · simp only [Mask.union, Bool.or_eq_true] at read ⊢
    rcases read with read | read
    · exact .inl (tail read)
    · exact .inr (tail' read)
  · rcases (by simpa [Mask.union] using read : reads headBit ∨ reads' headBit) with read | read
    · rcases head read with tail | nonempty
      · exact .inl (by simp [Mask.union, tail])
      · exact .inr nonempty
    · exact nonempty read
  · simp only [Mask.union, Bool.or_eq_true] at written
    rcases written with written | written
    · exact pops written
    · exact pops'' written
  · simp only [Mask.union, Bool.or_eq_false_iff] at written
    simp only [Function.comp]
    rw [live' written.2 _ (through _ same), live written.1 _ same.left]

private theorem ProcessState.Same.mono {mask mask' : Mask} {process base : ProcessState}
    (same : process.Same mask' base) (fewer : ∀ bit, mask bit → mask' bit) : process.Same mask base :=
  ⟨fun read => same.1 (fewer _ read), fun read => same.2.1 (fewer _ read),
    fun part read => same.2.2 part (fewer _ read)⟩

/-- A change within a frame is within a larger one. -/
private theorem Framed.mono {reads writes reads' writes' : Mask} {base : ProcessState}
    {change : ProcessState → ProcessState} (framed : Framed reads writes base change)
    (moreReads : ∀ bit, reads bit → reads' bit) (moreWrites : ∀ bit, writes bit → writes' bit)
    (tail : reads' tailBit → reads' headBit) (nonempty : reads' headBit → reads' tailBit ∨ base.queue ≠ [])
    (pops : writes' headBit → base.queue ≠ []) :
    Framed reads' writes' base change := by
  obtain ⟨keeps, depends, ⟨dropped, added, one, noHead, noTail, queue⟩, -, -, -, live⟩ := framed
  have fewer : ∀ {process : ProcessState}, process.Same reads' base → process.Same reads base :=
    fun same => same.mono moreReads
  have unwritten : ∀ {bit}, writes' bit = false → writes bit = false := fun {bit} none => by
    cases written : writes bit
    · rfl
    · simp [moreWrites bit written] at none
  refine ⟨fun process same part none => keeps process (fewer same) part (unwritten none),
    fun process process' same same' part _ equal => ?_,
    ⟨dropped, added, one, fun none => noHead (unwritten none), fun none => noTail (unwritten none),
      fun process same => queue process (fewer same)⟩, tail, nonempty, pops,
    fun none process same => live (unwritten none) process (fewer same)⟩
  cases written : writes part.bit
  · rw [keeps _ (fewer same) part written, keeps _ (fewer same') part written, equal]
  · exact depends _ _ (fewer same) (fewer same') part written equal

/-! ### Frames of record changes -/

/-- Queueing a signal writes the queue's tail and reads nothing. -/
private theorem Framed.queueAt (source : PID) (signal : Signal) (base : ProcessState) :
    Framed (bitsOf 0) (bitsOf Field.queueTail) base (queueAt source signal) := by
  refine ⟨fun process _ part none => ?_, fun process process' _ _ part written _ => ?_,
    ⟨0, [{ source, signal }], by decide, fun _ => rfl, fun none => ?_, fun process _ => ?_⟩,
    fun read => ?_, fun read => ?_, fun written => ?_, fun _ process _ => rfl⟩
  · cases part <;> rfl
  · cases part <;> simp (config := { decide := true }) at written
  · simp (config := { decide := true }) at none
  · simp [Concurrent.Kernel.queueAt, Kernel.append_eq]
  · simp (config := { decide := true }) at read
  · simp (config := { decide := true }) at read
  · simp (config := { decide := true }) at written

/-- Handling a `DOWN` reads and writes the monitors and their aliases, and the
eager link exits for a `normal` one, and writes the mailbox. -/
private theorem Framed.down (source : PID) (reference : List Nat) (reason : Term) (base : ProcessState) :
    Framed (bitsOf (Field.monitoring ||| Field.aliases ||| (if isNormal reason then Field.eagerExits else 0)))
      (bitsOf (Field.monitoring ||| Field.aliases ||| (if isNormal reason then Field.eagerExits else 0) |||
        Field.mailbox)) base (·.down source reference reason) := by
  have reads : ∀ {process : ProcessState}, process.Same
      (bitsOf (Field.monitoring ||| Field.aliases ||| (if isNormal reason then Field.eagerExits else 0))) base →
      process.monitoring = base.monitoring ∧ process.aliases = base.aliases ∧
        (isNormal reason = true → process.eagerExits = base.eagerExits) := by
    intro process same
    refine ⟨same.2.2 .monitoring (by cases isNormal reason <;> decide),
      same.2.2 .aliases (by cases isNormal reason <;> decide), fun normal => ?_⟩
    exact same.2.2 .eagerExits (by simp only [normal, ↓reduceIte]; decide)
  refine ⟨fun process _ part none => ?_, fun process process' same same' part written equal => ?_,
    ⟨0, [], by decide, fun _ => rfl, fun _ => rfl, fun process _ => ?_⟩,
    fun read => ?_, fun read => ?_, fun written => ?_, fun _ process _ => ?_⟩
  · cases normal : isNormal reason <;> simp only [normal, ↓reduceIte] at none <;>
      unfold ProcessState.down <;> simp only [normal, Bool.false_and, Bool.true_and, Bool.false_eq_true,
        ↓reduceIte] <;> (repeat' split) <;>
      cases part <;> first | rfl | (simp (config := { decide := true }) at none; done)
  · obtain ⟨monitoring, aliases, eager⟩ := reads same
    obtain ⟨monitoring', aliases', eager'⟩ := reads same'
    have sameMonitoring : process.monitoring = process'.monitoring := monitoring.trans monitoring'.symm
    have sameAliases : process.aliases = process'.aliases := aliases.trans aliases'.symm
    cases normal : isNormal reason
    · simp only [normal] at written
      unfold ProcessState.down
      simp only [normal, Bool.false_and, Bool.false_eq_true, ↓reduceIte, sameMonitoring]
      cases part <;> simp only [ProcessState.get] at equal ⊢ <;> split <;>
        (try (injection equal with mailbox senders; simp only [ProcessState.mail, mailbox, senders])) <;>
        (try simp_all) <;> rfl
    · simp only [normal, ↓reduceIte] at written
      have sameEager : process.eagerExits = process'.eagerExits := (eager normal).trans (eager' normal).symm
      unfold ProcessState.down
      simp only [normal, Bool.true_and, sameMonitoring, sameEager]
      cases part <;> simp only [ProcessState.get] at equal ⊢ <;> (repeat' split) <;>
        (try (injection equal with mailbox senders; simp only [ProcessState.mail, mailbox, senders])) <;>
        (try simp_all) <;> rfl
  · unfold ProcessState.down; dsimp only; (repeat' split) <;> simp
  all_goals first
    | (by_cases normal : isNormal reason = true <;>
        simp (config := { decide := true }) [normal, bitsOf, tailBit, headBit] at read; done)
    | (by_cases normal : isNormal reason = true <;>
        simp (config := { decide := true }) [normal, bitsOf, headBit] at written; done)
    | (unfold ProcessState.down; dsimp only; (repeat' split) <;> rfl)

private example (base : ProcessState) :
    Framed (bitsOf 0) (bitsOf Field.parked) base (fun process => { process with parked := none }) := by
  framed_update

private example (base : ProcessState) (target : PID) :
    Framed (bitsOf Field.links) (bitsOf Field.links) base
      (fun process => { process with links := Kernel.filter (·.1 != target) process.links }) := by
  framed_update

private example (base : ProcessState) (reference : List Nat) :
    Framed (bitsOf (Field.monitoring ||| Field.aliases)) (bitsOf (Field.monitoring ||| Field.aliases)) base
      (fun process => { process with
          monitoring := Kernel.filter (·.1 != reference) process.monitoring
          aliases := Kernel.erase process.aliases reference }) := by
  framed_update

private example (base : ProcessState) (processId : PID) :
    Framed (bitsOf (Field.links ||| Field.eagerExits)) (bitsOf (Field.links ||| Field.eagerExits)) base
      (fun process => { process with
          links := Kernel.filter (·.1 != processId) process.links
          eagerExits := insertPid processId process.eagerExits }) := by
  framed_update

/-! ### Composing effects within frames -/

private theorem readsOf_append (frames frames' : List Frame) (processId : PID) :
    readsOf (frames ++ frames') processId = (readsOf frames processId).union (readsOf frames' processId) := by
  funext bit; simp [readsOf, Mask.union, List.any_append]

private theorem writesOf_append (frames frames' : List Frame) (processId : PID) :
    writesOf (frames ++ frames') processId = (writesOf frames processId).union (writesOf frames' processId) := by
  funext bit; simp [writesOf, Mask.union, List.any_append]

/-- Frames that read a queue's tail only with its head, and, unless they write
the whole record, read its head without its tail, or remove it, only where
there is one. -/
private def WellFramed (frames : List Frame) (state : State) : Prop :=
  ∀ processId, (readsOf frames processId tailBit → readsOf frames processId headBit) ∧
    ∀ process, state.record processId = some process → ¬ (∀ bit, bit < 17 → writesOf frames processId bit) →
      (readsOf frames processId headBit → readsOf frames processId tailBit ∨ process.queue ≠ []) ∧
      (writesOf frames processId headBit → process.queue ≠ [])

/-- Two effects within frames, one after the other, are within both frames,
when the second reads of what the first writes only what the first reads, and
they neither both remove a queue's head nor remove it after appending to it. -/
private theorem Effect.InFrames.andThen {effect effect' : Effect} {frames frames' : List Frame} {state : State}
    (framed : effect.InFrames frames state) (framed' : effect'.InFrames frames' (effect.apply state))
    (wellFramed : WellFramed (frames ++ frames') state)
    (popped : ∀ processId, readsOf frames' processId headBit → writesOf frames processId headBit →
      readsOf frames processId tailBit)
    (once : ∀ processId, writesOf frames processId headBit → writesOf frames' processId headBit → False)
    (appended : ∀ processId, writesOf frames processId tailBit → writesOf frames' processId headBit → False) :
    (effect.andThen effect').InFrames (frames ++ frames') state := by
  intro processId
  rw [Effect.record_andThen, readsOf_append, writesOf_append]
  have bits := wellFramed processId
  rw [readsOf_append, writesOf_append] at bits
  by_cases all : ∀ bit, bit < 17 → (writesOf frames processId).union (writesOf frames' processId) bit
  · exact .inr (.inl all)
  have widen : ∀ {reads writes : Mask} {process : ProcessState} {change : ProcessState → ProcessState},
      state.record processId = some process → Framed reads writes process change →
      (∀ bit, reads bit → (readsOf frames processId).union (readsOf frames' processId) bit) →
      (∀ bit, writes bit → (writesOf frames processId).union (writesOf frames' processId) bit) →
      Framed ((readsOf frames processId).union (readsOf frames' processId))
        ((writesOf frames processId).union (writesOf frames' processId)) process change :=
    fun found framed moreReads moreWrites => framed.mono moreReads moreWrites bits.1
      (fun read => ((bits.2 _ found all).1 read)) (fun written => ((bits.2 _ found all).2 written))
  have left : ∀ bit, readsOf frames processId bit → (readsOf frames processId).union (readsOf frames' processId) bit :=
    fun bit read => by simp [Mask.union, read]
  have right : ∀ bit, readsOf frames' processId bit → (readsOf frames processId).union (readsOf frames' processId) bit :=
    fun bit read => by simp [Mask.union, read]
  have left' : ∀ bit, writesOf frames processId bit →
      (writesOf frames processId).union (writesOf frames' processId) bit := fun bit written => by simp [Mask.union, written]
  have right' : ∀ bit, writesOf frames' processId bit →
      (writesOf frames processId).union (writesOf frames' processId) bit := fun bit written => by simp [Mask.union, written]
  rcases framed processId with same | all | ⟨change, equal, used, inside⟩
  · -- The first leaves the record: the second is within its own frames.
    have keep : (effect.apply state).record processId = state.record processId := by
      rw [Effect.record_apply, same]; rfl
    rw [same]
    rcases framed' processId with same' | all' | ⟨change', equal', used', inside'⟩
    · exact .inl (by rw [same']; rfl)
    · exact .inr (.inl fun bit lower => right' bit (all' bit lower))
    · refine .inr (.inr ⟨change', by rw [equal']; rfl, ?_, fun process found => ?_⟩)
      · obtain ⟨bit, lower, read | written⟩ := used'
        · exact ⟨bit, lower, .inl (right bit read)⟩
        · exact ⟨bit, lower, .inr (right' bit written)⟩
      · rw [keep] at inside'
        exact widen found (inside' process found) right right'
  · exact .inr (.inl fun bit lower => left' bit (all bit lower))
  · rcases framed' processId with same' | all' | ⟨change', equal', used', inside'⟩
    · refine .inr (.inr ⟨change, by rw [same', equal]; rfl, ?_, fun process found => ?_⟩)
      · obtain ⟨bit, lower, read | written⟩ := used
        · exact ⟨bit, lower, .inl (left bit read)⟩
        · exact ⟨bit, lower, .inr (left' bit written)⟩
      · exact widen found (inside process found) left left'
    · exact .inr (.inl fun bit lower => right' bit (all' bit lower))
    · refine .inr (.inr ⟨change' ∘ change, by rw [equal, equal']; funext record; cases record <;> rfl, ?_,
        fun process found => ?_⟩)
      · obtain ⟨bit, lower, read | written⟩ := used
        · exact ⟨bit, lower, .inl (left bit read)⟩
        · exact ⟨bit, lower, .inr (left' bit written)⟩
      · have after : (effect.apply state).record processId = some (change process) := by
          rw [Effect.record_apply, equal, found]; rfl
        exact (inside process found).comp (inside' _ after) (popped processId)
          (once processId) (appended processId) (fun read => (bits.2 _ found all).1 (by simp [Mask.union, read]))

/-! ### Frames of steps -/




/-- An effect changing one record by a change within a frame given by one entry. -/
private theorem Effect.InFrames.modify {processId : PID} {change : ProcessState → ProcessState}
    {reads writes : Nat} {state : State} {frames : List Frame}
    (inside : (processId, reads, writes) ∈ frames)
    (used : ∃ bit, bit < 17 ∧ (reads.testBit bit ∨ writes.testBit bit))
    (framed : ∀ process, state.record processId = some process →
      Framed (readsOf frames processId) (writesOf frames processId) process change) :
    (Effect.modify processId change).InFrames frames state := by
  intro other
  rw [Effect.record_modify]
  by_cases same : other = processId
  · subst same
    simp only [↓reduceIte]
    refine .inr (.inr ⟨change, rfl, ?_, framed⟩)
    obtain ⟨bit, lower, read | written⟩ := used
    · exact ⟨bit, lower, .inl (List.any_eq_true.mpr ⟨_, inside, by simp [read]⟩)⟩
    · exact ⟨bit, lower, .inr (List.any_eq_true.mpr ⟨_, inside, by simp [written]⟩)⟩
  · simp [same]

/-- The empty effect is within any frames. -/
private theorem Effect.InFrames.empty (frames : List Frame) (state : State) : ({} : Effect).InFrames frames state :=
  fun _ => .inl rfl

private theorem Effect.record_recordless {effect : Effect} (records : effect.records = []) (processId : PID) :
    effect.record processId = id := by
  simp only [Effect.record, records, changeOf]

private theorem Effect.InFrames.recordless {effect : Effect} (records : effect.records = []) {frames : List Frame}
    {state : State} : effect.InFrames frames state :=
  fun processId => .inl (Effect.record_recordless records processId)

/-- A change within the frame of one entry is within all the frames of its
process, when none of them reads or removes the queue's head. -/
private theorem Framed.widen {frames : List Frame} {processId : PID} {reads writes reads' writes' : Nat}
    {base : ProcessState} {change : ProcessState → ProcessState}
    (framed : Framed (bitsOf reads') (bitsOf writes') base change)
    (fewerReads : ∀ bit, reads'.testBit bit → reads.testBit bit)
    (fewerWrites : ∀ bit, writes'.testBit bit → writes.testBit bit)
    (inside : (processId, reads, writes) ∈ frames)
    (quiet : ∀ entry ∈ frames, entry.1 = processId →
      entry.2.1.testBit headBit = false ∧ entry.2.1.testBit tailBit = false ∧ entry.2.2.testBit headBit = false) :
    Framed (readsOf frames processId) (writesOf frames processId) base change := by
  have none : ∀ {bit}, (bit = headBit ∨ bit = tailBit) → readsOf frames processId bit = false := by
    intro bit is
    simp only [readsOf, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]
    intro entry mem same
    have := quiet entry mem same
    rcases is with rfl | rfl <;> simp [this]
  have noPop : writesOf frames processId headBit = false := by
    simp only [writesOf, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]
    intro entry mem same
    simp [(quiet entry mem same).2.2]
  refine framed.mono (fun bit read => List.any_eq_true.mpr ⟨_, inside, by simpa [bitsOf] using fewerReads bit read⟩)
    (fun bit written => List.any_eq_true.mpr ⟨_, inside, by simpa [bitsOf] using fewerWrites bit written⟩)
    (fun read => by rw [none (.inr rfl)] at read; simp at read)
    (fun read => by rw [none (.inl rfl)] at read; simp at read)
    (fun written => by rw [noPop] at written; simp at written)

/-- Queueing a signal is within its frames. -/
private theorem Effect.InFrames.enqueue (state : State) (source target : PID) (signal : Signal) :
    (state.enqueueEffect source target signal).InFrames (state.enqueueFrames source target signal) state := by
  have quiet : ∀ entry ∈ state.enqueueFrames source target signal, ∀ processId, entry.1 = processId →
      entry.2.1.testBit headBit = false ∧ entry.2.1.testBit tailBit = false ∧ entry.2.2.testBit headBit = false := by
    intro entry mem _ _
    simp only [State.enqueueFrames, State.appendFrames] at mem
    split at mem <;> (try split at mem) <;> (try split at mem) <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem <;>
      (try rcases mem with rfl | rfl) <;> (try subst mem) <;> (dsimp only; decide)
  have queued : ∀ (receiver sender : PID) (appended : Signal) (reads : Nat),
      (receiver, reads, Field.queueTail) ∈ state.enqueueFrames source target signal →
      (Effect.modify receiver (queueAt sender appended)).InFrames (state.enqueueFrames source target signal) state :=
    fun receiver sender appended reads inside => Effect.InFrames.modify inside ⟨1, by decide, .inr (by decide)⟩
      fun process _ => (Framed.queueAt sender appended process).widen (by simp [Nat.zero_testBit])
        (fun _ written => written) inside (quiet · · receiver)
  have fallback : state.alive target = false →
      (state.fallbackEffect source target signal).InFrames (state.enqueueFrames source target signal) state := by
    intro dead
    have frames : state.enqueueFrames source target signal = (target, Field.live, 0) :: match signal with
        | .link => state.appendFrames target source (.exit (.atom "noproc") true false)
        | .monitor reference => state.appendFrames target source (.down reference (.atom "noproc"))
        | .unlink _ => [(source, Field.links, Field.links)]
        | .isAlive => state.appendFrames target source (.reply (.atom "false"))
        | _ => [] := by unfold State.enqueueFrames; rw [dead]; rfl
    cases signal <;> simp only [State.fallbackEffect]
    all_goals first
      | exact Effect.InFrames.empty _ _
      | (apply queued source target _ Field.live
         rw [frames]; simp [State.appendFrames])
      | skip
    rename_i id
    have inside : (source, Field.links, Field.links) ∈ state.enqueueFrames source target (.unlink id) := by
      rw [frames]; simp
    refine Effect.InFrames.modify inside ⟨6, by decide, .inl (by decide)⟩ fun process _ => ?_
    have framed : Framed (bitsOf Field.links) (bitsOf Field.links) process
        (fun process => { process with links := Kernel.filter (·.1 != target) process.links }) := by
      framed_update
    exact framed.widen (fun _ read => read) (fun _ written => written) inside (quiet · · source)
  unfold State.enqueueEffect
  cases found : state.record target with
  | some process =>
    simp only
    split
    · rename_i alive
      have : state.alive target = true := by simp [State.alive, found, alive]
      apply queued target source signal Field.live
      simp only [State.enqueueFrames, this, ↓reduceIte, State.appendFrames, List.mem_singleton]
    · rename_i exiting
      have : state.alive target = false := by
        simp only [State.alive, found]; cases equal : process.exiting <;> simp_all
      exact fallback this
  | none =>
    have : state.alive target = false := by simp [State.alive, found]
    exact fallback this

private theorem State.enqueueFrames_congr {state other : State} {source target : PID} (signal : Signal)
    (alive : other.alive target = state.alive target) :
    other.enqueueFrames source target signal = state.enqueueFrames source target signal := by
  simp only [State.enqueueFrames, State.appendFrames, alive]

/-- A process runs when it is alive and has not started ending. -/
private theorem State.running_eq (state : State) (processId : PID) :
    state.running processId = (state.alive processId && (state.process processId).dying.isNone) := by
  unfold State.running State.alive State.process
  cases state.record processId <;> rfl

private theorem State.alive_modify (state : State) (processId target : PID) (change : ProcessState → ProcessState)
    (live : ∀ process, (change process).exiting.isSome = process.exiting.isSome) :
    (state.modify processId change).alive target = state.alive target := by
  unfold State.modify
  split
  · rename_i process found
    simp only [State.alive, State.record_set]
    by_cases same : target = processId
    · subst same; simp only [↓reduceIte, found]
      have := live process
      cases equal : (change process).exiting <;> cases equal' : process.exiting <;> simp_all
    · simp [same]
  · rfl

private theorem State.running_modify (state : State) (processId target : PID) (change : ProcessState → ProcessState)
    (keeps : ∀ process, (change process).exiting = process.exiting ∧ (change process).dying = process.dying) :
    (state.modify processId change).running target = state.running target := by
  unfold State.modify
  split
  · rename_i process found
    simp only [State.running, State.record_set]
    by_cases same : target = processId
    · subst same; simp only [↓reduceIte, found, (keeps process).1, (keeps process).2]
    · simp [same]
  · rfl

private theorem State.alive_fallback (state : State) (source target other : PID) (signal : Signal) :
    (state.fallback source target signal).alive other = state.alive other := by
  cases signal <;> simp only [State.fallback] <;> first | rfl | exact State.alive_modify _ _ _ _ fun _ => rfl

private theorem State.alive_enqueue (state : State) (source target other : PID) (signal : Signal) :
    (state.enqueue source target signal).alive other = state.alive other := by
  unfold State.enqueue
  split
  · rename_i process found
    split
    · rename_i exiting
      simp only [State.alive, State.record_set]
      by_cases same : other = target
      · subst same; simp [found, exiting]
      · simp [same]
    · exact State.alive_fallback _ _ _ _ _
  · exact State.alive_fallback _ _ _ _ _

private theorem State.alive_unpark (state : State) (processId other : PID) :
    (state.unpark processId).alive other = state.alive other := by
  unfold State.unpark
  split
  · rw [State.alive_enqueue]; exact State.alive_modify _ _ _ _ fun _ => rfl
  · rfl

private theorem Effect.InFrames.congr {effect : Effect} {frames : List Frame} {state other : State}
    (framed : effect.InFrames frames state) (same : ∀ processId, other.record processId = state.record processId) :
    effect.InFrames frames other := by
  intro processId
  rcases framed processId with same' | all | ⟨change, equal, used, inside⟩
  · exact .inl same'
  · exact .inr (.inl all)
  · exact .inr (.inr ⟨change, equal, used, fun process found => inside process (by rw [← same]; exact found)⟩)

/-- Frames that read none of the fields of a mask. -/
private theorem readsOf_false {frames : List Frame} {processId : PID} {bit : Nat}
    (none : ∀ entry ∈ frames, entry.2.1.testBit bit = false) : readsOf frames processId bit = false := by
  simp only [readsOf, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]
  intro entry mem _
  simp [none entry mem]

private theorem writesOf_false {frames : List Frame} {processId : PID} {bit : Nat}
    (none : ∀ entry ∈ frames, entry.2.2.testBit bit = false) : writesOf frames processId bit = false := by
  simp only [writesOf, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]
  intro entry mem _
  simp [none entry mem]

/-- The entries of `State.enqueueFrames` read only liveness, links and unlinks,
and write only the queue's tail and links. -/
private theorem enqueueFrames_bits {state : State} {source target : PID} {signal : Signal} {entry : Frame}
    (mem : entry ∈ state.enqueueFrames source target signal) :
    (∀ bit, entry.2.1.testBit bit → bit = 16 ∨ bit = 6 ∨ bit = 12) ∧
      ∀ bit, entry.2.2.testBit bit → bit = 1 ∨ bit = 6 := by
  simp only [State.enqueueFrames, State.appendFrames] at mem
  split at mem <;> (try split at mem) <;> (try split at mem) <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem <;>
    (try rcases mem with rfl | rfl) <;> (try subst mem) <;> dsimp only <;>
    exact ⟨fun bit set => by mask_bits, fun bit set => by mask_bits⟩

/-- An effect within frames is within larger well-formed frames. -/
private theorem Effect.InFrames.mono {effect : Effect} {frames frames' : List Frame} {state : State}
    (framed : effect.InFrames frames state)
    (moreReads : ∀ processId bit, readsOf frames processId bit → readsOf frames' processId bit)
    (moreWrites : ∀ processId bit, writesOf frames processId bit → writesOf frames' processId bit)
    (wellFramed : WellFramed frames' state) : effect.InFrames frames' state := by
  intro processId
  by_cases all' : ∀ bit, bit < 17 → writesOf frames' processId bit
  · exact .inr (.inl all')
  rcases framed processId with same | all | ⟨change, equal, used, inside⟩
  · exact .inl same
  · exact .inr (.inl fun bit lower => moreWrites _ _ (all bit lower))
  · refine .inr (.inr ⟨change, equal, ?_, fun process found => ?_⟩)
    · obtain ⟨bit, lower, read | written⟩ := used
      · exact ⟨bit, lower, .inl (moreReads _ _ read)⟩
      · exact ⟨bit, lower, .inr (moreWrites _ _ written)⟩
    · exact (inside process found).mono (moreReads _) (moreWrites _) (wellFramed processId).1
        ((wellFramed processId).2 _ found all').1 ((wellFramed processId).2 _ found all').2

/-- Frames that read no queue's head or tail and remove no head are well formed. -/
private theorem WellFramed.quiet {frames : List Frame} {state : State}
    (quiet : ∀ entry ∈ frames, entry.2.1.testBit headBit = false ∧ entry.2.1.testBit tailBit = false ∧
      entry.2.2.testBit headBit = false) : WellFramed frames state :=
  fun processId => ⟨fun read => by rw [readsOf_false fun entry mem => (quiet entry mem).2.1] at read; simp at read,
    fun _ _ _ => ⟨fun read => by rw [readsOf_false fun entry mem => (quiet entry mem).1] at read; simp at read,
      fun written => by rw [writesOf_false fun entry mem => (quiet entry mem).2.2] at written; simp at written⟩⟩

private theorem readsOf_mono {frames frames' : List Frame} (sub : ∀ entry ∈ frames, entry ∈ frames')
    (processId : PID) (bit : Nat) (read : readsOf frames processId bit) : readsOf frames' processId bit := by
  simp only [readsOf, List.any_eq_true] at read ⊢
  obtain ⟨entry, mem, set⟩ := read
  exact ⟨entry, sub entry mem, set⟩

private theorem writesOf_mono {frames frames' : List Frame} (sub : ∀ entry ∈ frames, entry ∈ frames')
    (processId : PID) (bit : Nat) (written : writesOf frames processId bit) : writesOf frames' processId bit := by
  simp only [writesOf, List.any_eq_true] at written ⊢
  obtain ⟨entry, mem, set⟩ := written
  exact ⟨entry, sub entry mem, set⟩


private theorem writesOf_bits {frames : List Frame} {processId : PID} {bit : Nat}
    (written : writesOf frames processId bit) : ∃ entry ∈ frames, entry.2.2.testBit bit := by
  simp only [writesOf, List.any_eq_true, Bool.and_eq_true] at written
  obtain ⟨entry, mem, -, set⟩ := written
  exact ⟨entry, mem, set⟩

/-- Queueing a monitor signal writes only the queue's tail. -/
private theorem enqueueFrames_monitor {state : State} {source target : PID} {reference : List Nat} {entry : Frame}
    (mem : entry ∈ state.enqueueFrames source target (.monitor reference)) : ∀ bit, entry.2.2.testBit bit → bit = 1 := by
  simp only [State.enqueueFrames, State.appendFrames] at mem
  split at mem <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at mem <;>
    (try rcases mem with rfl | rfl) <;> (try subst mem) <;> dsimp only <;> intro bit set <;> mask_bits

private theorem Realizes.records {effect : Effect} {before after : State} (realizes : Realizes effect before after) :
    ∀ processId, after.record processId = (effect.apply before).record processId := fun processId => by
  rw [realizes.record, Effect.record_apply]

/-- Clearing a parked monitor signal is within a frame writing it. -/
private theorem Effect.InFrames.unparked (state : State) (processId : PID) :
    (Effect.modify processId fun process => { process with parked := none }).InFrames
      [(processId, Field.parked, Field.parked)] state := by
  refine Effect.InFrames.modify (List.mem_singleton.mpr rfl) ⟨13, by decide, .inl (by decide)⟩ fun process _ => ?_
  have framed : Framed (bitsOf Field.parked) (bitsOf Field.parked) process
      (fun process => { process with parked := none }) := by framed_update
  exact framed.widen (fun _ read => read) (fun _ written => written) (List.mem_singleton.mpr rfl)
    fun entry mem _ => by simp only [List.mem_singleton] at mem; subst mem; dsimp only; decide

/-- The entries of `State.enqueueFrames` read no queue and remove no head. -/
private theorem enqueueFrames_quiet {state : State} {source target : PID} {signal : Signal} {entry : Frame}
    (mem : entry ∈ state.enqueueFrames source target signal) :
    entry.2.1.testBit headBit = false ∧ entry.2.1.testBit tailBit = false ∧ entry.2.2.testBit headBit = false := by
  obtain ⟨reads, writes⟩ := enqueueFrames_bits mem
  refine ⟨?_, ?_, ?_⟩
  · cases set : entry.2.1.testBit headBit
    · rfl
    · have := reads _ set; simp [headBit] at this
  · cases set : entry.2.1.testBit tailBit
    · rfl
    · have := reads _ set; simp [tailBit] at this
  · cases set : entry.2.2.testBit headBit
    · rfl
    · have := writes _ set; simp [headBit] at this

/-- Sending a parked monitor signal is within its frames. -/
private theorem Effect.InFrames.unpark (state : State) (source target : PID) (reference : List Nat)
    (parked : (state.process source).parked = some (target, reference)) :
    (state.unparkEffect source).InFrames
      ([(source, Field.parked, Field.parked)] ++ state.enqueueFrames source target (.monitor reference)) state := by
  let unparked := state.modify source fun process => { process with parked := none }
  have first := Effect.InFrames.unparked state source
  have second : (unparked.enqueueEffect source target (.monitor reference)).InFrames
      (state.enqueueFrames source target (.monitor reference))
      ((Effect.modify source fun process => { process with parked := none }).apply state) := by
    have equal : unparked.enqueueFrames source target (.monitor reference) =
        state.enqueueFrames source target (.monitor reference) :=
      State.enqueueFrames_congr _ (State.alive_modify _ _ _ _ fun _ => rfl)
    rw [← equal]
    exact (Effect.InFrames.enqueue unparked _ _ _).congr fun other =>
      ((Realizes.modify state source _).records other).symm
  have parkedBits : ∀ {other bit}, writesOf [(source, Field.parked, Field.parked)] other bit → bit = 13 := by
    intro other bit written
    obtain ⟨entry, mem, set⟩ := writesOf_bits written
    simp only [List.mem_singleton] at mem; subst mem; dsimp only at set; mask_bits
  have unparkFramed := first.andThen second
    (WellFramed.quiet fun entry mem => by
      simp only [List.mem_append, List.mem_singleton] at mem
      rcases mem with rfl | mem
      · dsimp only; decide
      · exact enqueueFrames_quiet mem)
    (fun other _ written => by have := parkedBits written; simp [headBit] at this)
    (fun other written _ => by have := parkedBits written; simp [headBit] at this)
    (fun other written _ => by have := parkedBits written; simp [tailBit] at this)
  have unparkEq : state.unparkEffect source = (Effect.modify source fun process => { process with parked := none }).andThen
      (unparked.enqueueEffect source target (.monitor reference)) := by
    simp only [State.unparkEffect, parked]; rfl
  rw [← unparkEq] at unparkFramed
  exact unparkFramed

/-- Sending a signal is within its frames. -/
private theorem Effect.InFrames.send (state : State) (source target : PID) (signal : Signal) :
    (state.sendEffect source target signal).InFrames (state.sendFrames source target signal) state := by
  have quietEnqueue : ∀ {signal : Signal} {entry : Frame}, entry ∈ state.enqueueFrames source target signal →
      entry.2.1.testBit headBit = false ∧ entry.2.1.testBit tailBit = false ∧ entry.2.2.testBit headBit = false :=
    fun mem => enqueueFrames_quiet mem
  have quiet : ∀ entry ∈ state.sendFrames source target signal,
      entry.2.1.testBit headBit = false ∧ entry.2.1.testBit tailBit = false ∧ entry.2.2.testBit headBit = false := by
    intro entry mem
    simp only [State.sendFrames] at mem
    split at mem
    · split at mem
      · simp only [List.mem_cons, Kernel.append_eq, List.mem_append] at mem
        rcases mem with rfl | mem | mem
        · dsimp only; decide
        · exact quietEnqueue mem
        · exact quietEnqueue mem
      · simp only [List.mem_cons] at mem
        rcases mem with rfl | mem
        · dsimp only; decide
        · exact quietEnqueue mem
    · simp only [List.mem_cons] at mem
      rcases mem with rfl | mem
      · dsimp only; decide
      · exact quietEnqueue mem
  have wellFramed : WellFramed (state.sendFrames source target signal) state := WellFramed.quiet quiet
  have inside : ∀ {signal'} entry, entry ∈ state.enqueueFrames source target signal' →
      (signal' = signal ∨ ∃ parked reference, (state.process source).parked = some (parked, reference) ∧
        parked = target ∧ signal' = .monitor reference) →
      entry ∈ state.sendFrames source target signal := by
    intro signal' entry mem which
    simp only [State.sendFrames]
    rcases which with rfl | ⟨parked, reference, found, rfl, rfl⟩
    · split
      · split <;> simp [Kernel.append_eq, mem]
      · simp [mem]
    · simp [found, Kernel.append_eq, mem]
  have direct : (state.enqueueEffect source target signal).InFrames (state.sendFrames source target signal) state :=
    (Effect.InFrames.enqueue state source target signal).mono
      (readsOf_mono fun entry mem => inside entry mem (.inl rfl))
      (writesOf_mono fun entry mem => inside entry mem (.inl rfl)) wellFramed
  unfold State.sendEffect
  cases parked : (state.process source).parked with
  | none => exact direct
  | some found =>
    obtain ⟨other, reference⟩ := found
    simp only
    split
    · rename_i same
      have same : other = target := eq_of_beq same
      subst same
      have unparkFramed := Effect.InFrames.unpark state source other reference parked
      have third : ((state.unpark source).enqueueEffect source other signal).InFrames
          (state.enqueueFrames source other signal) ((state.unparkEffect source).apply state) := by
        have equal : (state.unpark source).enqueueFrames source other signal = state.enqueueFrames source other signal :=
          State.enqueueFrames_congr _ (State.alive_unpark _ _ _)
        rw [← equal]
        exact (Effect.InFrames.enqueue _ _ _ _).congr fun processId => ((Realizes.unpark state source).records processId).symm
      have writeBits : ∀ {processId bit}, writesOf ([(source, Field.parked, Field.parked)] ++
          state.enqueueFrames source other (.monitor reference)) processId bit → bit = 13 ∨ bit = 1 := by
        intro processId bit written
        obtain ⟨entry, mem, set⟩ := writesOf_bits written
        simp only [List.mem_append, List.mem_singleton] at mem
        rcases mem with rfl | mem
        · dsimp only at set; left; mask_bits
        · right; exact enqueueFrames_monitor mem _ set
      have total := unparkFramed.andThen third
        (WellFramed.quiet fun entry mem => by
          simp only [List.mem_append, List.mem_singleton] at mem
          rcases mem with (rfl | mem) | mem
          · dsimp only; decide
          · exact enqueueFrames_quiet mem
          · exact enqueueFrames_quiet mem)
        (fun processId _ written => by have := writeBits written; simp [headBit] at this)
        (fun processId written _ => by have := writeBits written; simp [headBit] at this)
        (fun processId _ written => by
          obtain ⟨entry, mem, set⟩ := writesOf_bits written
          have := (enqueueFrames_bits mem).2 _ set; simp [headBit] at this)
      refine total.mono (readsOf_mono fun entry mem => ?_) (writesOf_mono fun entry mem => ?_) wellFramed <;>
        (simp only [List.mem_append, List.mem_singleton] at mem
         rcases mem with (rfl | mem) | mem
         · simp [State.sendFrames, parked]
         · exact inside entry mem (.inr ⟨other, reference, parked, rfl, rfl⟩)
         · exact inside entry mem (.inl rfl))
    · exact direct

/-- Firing a timer is within its frames. -/
private theorem Effect.InFrames.fire (state : State) (timer : Timer) :
    (state.fireEffect timer).InFrames (state.enqueueFrames clock timer.destination (.message timer.message)) state := by
  let retimed : State := { state with timers := Kernel.filter (·.reference != timer.reference) state.timers }
  have second : (retimed.enqueueEffect clock timer.destination (.message timer.message)).InFrames
      (state.enqueueFrames clock timer.destination (.message timer.message))
      ((Effect.retime (Kernel.filter (·.reference != timer.reference))).apply state) :=
    (Effect.InFrames.enqueue retimed _ _ _).congr fun processId =>
      ((Realizes.retime state _).records processId).symm
  have total := (Effect.InFrames.empty [] state).andThen (effect := Effect.retime _) second
    (WellFramed.quiet fun _ mem => enqueueFrames_quiet (List.nil_append _ ▸ mem))
    (fun _ _ written => by simp [writesOf] at written)
    (fun _ written => by simp [writesOf] at written)
    (fun _ written => by simp [writesOf] at written)
  exact total

/-! ### Frames of own steps -/

/-- Changing one record within the one frame of its process, reading no queue. -/
private theorem Effect.InFrames.single {processId : PID} {reads writes : Nat} {change : ProcessState → ProcessState}
    {state : State} (framed : ∀ base, Framed (bitsOf reads) (bitsOf writes) base change)
    (used : ∃ bit, bit < 17 ∧ (reads.testBit bit ∨ writes.testBit bit))
    (quiet : reads.testBit headBit = false ∧ reads.testBit tailBit = false ∧ writes.testBit headBit = false) :
    (Effect.modify processId change).InFrames [(processId, reads, writes)] state :=
  Effect.InFrames.modify (List.mem_singleton.mpr rfl) used fun process _ =>
    (framed process).widen (fun _ read => read) (fun _ written => written) (List.mem_singleton.mpr rfl)
      fun entry mem _ => by simp only [List.mem_singleton] at mem; subst mem; exact quiet

/-- An effect within frames is within frames with more entries that read no queue. -/
private theorem Effect.InFrames.more {effect : Effect} {frames more : List Frame} {state : State}
    (framed : effect.InFrames frames state)
    (quiet : ∀ entry ∈ frames ++ more, entry.2.1.testBit headBit = false ∧ entry.2.1.testBit tailBit = false ∧
      entry.2.2.testBit headBit = false) : effect.InFrames (frames ++ more) state :=
  framed.mono (readsOf_mono fun _ mem => List.mem_append_left _ mem)
    (writesOf_mono fun _ mem => List.mem_append_left _ mem) (WellFramed.quiet quiet)

private theorem Effect.InFrames.receiveStep (state : State) (processId : PID) (reads : Nat)
    (remaining : List Mail)
    (quiet : reads.testBit headBit = false ∧ reads.testBit tailBit = false)
    (mailbox : reads.testBit 2 = true) :
    (Effect.modify processId fun process => { process with mailbox := remaining }).InFrames
      [(processId, reads, Field.mailbox)] state := by
  refine Effect.InFrames.single (fun base => ?_) ⟨2, by decide, .inr (by decide)⟩ ⟨quiet.1, quiet.2, by decide⟩
  have widen : ∀ bit, (Field.mailbox).testBit bit → reads.testBit bit := fun bit set => by
    have : bit = 2 := by mask_bits
    subst this; exact mailbox
  exact (show Framed (bitsOf Field.mailbox) (bitsOf Field.mailbox) base
      (fun process => { process with mailbox := remaining }) by framed_update).mono
    (fun bit read => widen bit read) (fun _ written => written)
    (fun read => by simp [bitsOf, quiet.2] at read) (fun read => by simp [bitsOf, quiet.1] at read)
    (fun written => by simp [bitsOf] at written; contradiction)

/-- Effects changing records alike are within the same frames. -/
private theorem Effect.InFrames.of_record {effect effect' : Effect} {frames : List Frame} {state : State}
    (framed : effect.InFrames frames state) (same : ∀ processId, effect'.record processId = effect.record processId) :
    effect'.InFrames frames state := fun processId => by rw [same]; exact framed processId

private theorem Effect.record_retime (change : List Timer → List Timer) (processId : PID) :
    (Effect.retime change).record processId = id := rfl

private theorem Effect.record_cancelTimer (change : List Timer → List Timer) (processId : PID) :
    (Effect.cancelTimer change).record processId = id := rfl

private theorem Effect.InFrames.cancelTimerStep (state : State) (processId reference : PID)
    (change : List Timer → List Timer) :
    ((Effect.cancelTimer change).andThen (.modify processId fun process => { process with cancels := process.cancels + 1 })).InFrames
      [(processId, Field.cancels, Field.cancels), (reference, Field.referenced, Field.referenced)] state :=
  ((Effect.InFrames.single (state := state) (change := fun process => { process with cancels := process.cancels + 1 })
    (fun _ => by framed_update) ⟨11, by decide, .inl (by decide)⟩ (by decide)).more
    (more := [(reference, Field.referenced, Field.referenced)]) fun entry mem => by
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> (dsimp only; decide)).of_record
    fun processId => by rw [Effect.record_andThen, Effect.record_cancelTimer]; rfl

private theorem Effect.InFrames.newStep (state : State) (processId fresh : PID) (reatomize : Effect)
    (untouched : ∀ processId, reatomize.record processId = id) :
    ((allocateEffect processId).andThen reatomize).InFrames
      [(processId, Field.refCounter, Field.refCounter), (fresh, 0, Field.referenced)] state := by
  have first : (allocateEffect processId).InFrames [(processId, Field.refCounter, Field.refCounter)] state :=
    Effect.InFrames.single (fun _ => by framed_update) ⟨4, by decide, .inl (by decide)⟩ (by decide)
  refine (first.more (more := [(fresh, 0, Field.referenced)]) fun entry mem => ?_).of_record fun other => ?_
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> (dsimp only; decide)
  · rw [Effect.record_andThen, untouched]; rfl

private theorem Effect.InFrames.startTimerStep (state : State) (processId destination fresh : PID) (retime : Effect)
    (untimed : ∀ processId, retime.record processId = id) :
    ((allocateEffect processId).andThen retime).InFrames
      [(processId, Field.refCounter, Field.refCounter), (destination, Field.live ||| Field.exiting, 0),
        (fresh, 0, Field.referenced)]
      state := by
  have first : (allocateEffect processId).InFrames [(processId, Field.refCounter, Field.refCounter)] state :=
    Effect.InFrames.single (fun _ => by framed_update) ⟨4, by decide, .inl (by decide)⟩ (by decide)
  refine (first.more (more := [(destination, Field.live ||| Field.exiting, 0), (fresh, 0, Field.referenced)])
    fun entry mem => ?_).of_record
    fun other => ?_
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl <;> (dsimp only; decide)
  · rw [Effect.record_andThen, untimed]; rfl

/-- Frames whose every field is a field of some entry of other frames for the same process. -/
private def Covered (frames frames' : List Frame) : Prop :=
  ∀ entry ∈ frames, ∀ bit,
    (entry.2.1.testBit bit → ∃ entry' ∈ frames', entry'.1 = entry.1 ∧ entry'.2.1.testBit bit) ∧
    (entry.2.2.testBit bit → ∃ entry' ∈ frames', entry'.1 = entry.1 ∧ entry'.2.2.testBit bit)

/-- An effect within frames is within well-formed frames covering them. -/
private theorem Effect.InFrames.cover {effect : Effect} {frames frames' : List Frame} {state : State}
    (framed : effect.InFrames frames state) (covered : Covered frames frames') (wellFramed : WellFramed frames' state) :
    effect.InFrames frames' state := by
  refine framed.mono (fun processId bit read => ?_) (fun processId bit written => ?_) wellFramed
  · simp only [readsOf, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at read ⊢
    obtain ⟨entry, mem, same, set⟩ := read
    obtain ⟨entry', mem', same', set'⟩ := (covered entry mem bit).1 set
    exact ⟨entry', mem', same'.trans same, set'⟩
  · simp only [writesOf, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at written ⊢
    obtain ⟨entry, mem, same, set⟩ := written
    obtain ⟨entry', mem', same', set'⟩ := (covered entry mem bit).2 set
    exact ⟨entry', mem', same'.trans same, set'⟩


private theorem State.process_modify_keeps {β : Type} {state : State} {processId other : PID}
    {change : ProcessState → ProcessState} {get : ProcessState → β}
    (keeps : ∀ process, get (change process) = get process) :
    get ((state.modify processId change).process other) = get (state.process other) := by
  unfold State.modify
  split
  · rename_i process found
    simp only [State.process, State.record_set]
    by_cases same : other = processId
    · subst same; simp [found, keeps]
    · simp [same]
  · rfl

/-- Frames that remove no queue's head. -/
private theorem noPop {frames : List Frame} (none : ∀ entry ∈ frames, entry.2.2.testBit headBit = false)
    (processId : PID) (written : writesOf frames processId headBit) : False := by
  rw [writesOf_false none] at written; simp at written

/-- Requesting a monitor of another process is within its frames. -/
private theorem Effect.InFrames.monitorStep (state : State) (processId target : PID) (alias : Bool)
    (other : ¬ target = processId) :
    (state.requestEffect processId (.monitor target alias)).InFrames
      ((processId, Field.refCounter ||| Field.parked ||| Field.monitoring ||| Field.aliases,
        Field.refCounter ||| Field.parked ||| Field.monitoring ||| Field.aliases) ::
        match (state.process processId).parked with
        | some (parked, reference) => state.enqueueFrames processId parked (.monitor reference)
        | none => []) state := by
  let allocated := (state.allocate processId).2
  let reference := (state.allocate processId).1
  let change := fun process : ProcessState => { process with
    monitoring := Kernel.append process.monitoring [(reference, target)]
    aliases := if alias then Kernel.append process.aliases [reference] else process.aliases
    parked := some (target, reference) }
  have unfolded : state.requestEffect processId (.monitor target alias) =
      (allocateEffect processId).andThen ((allocated.unparkEffect processId).andThen (.modify processId change)) := by
    simp only [State.requestEffect, other, ↓reduceIte]; rfl
  have parkedSame : (allocated.process processId).parked = (state.process processId).parked :=
    State.process_modify_keeps (get := (·.parked)) fun _ => rfl
  have first : (allocateEffect processId).InFrames [(processId, Field.refCounter, Field.refCounter)] state :=
    Effect.InFrames.single (fun _ => by framed_update) ⟨4, by decide, .inl (by decide)⟩ (by decide)
  let unparkFrames : List Frame := match (state.process processId).parked with
    | some (parked, reference) =>
        [(processId, Field.parked, Field.parked)] ++ state.enqueueFrames processId parked (.monitor reference)
    | none => []
  have second : (allocated.unparkEffect processId).InFrames unparkFrames ((allocateEffect processId).apply state) := by
    have back : ∀ other, ((allocateEffect processId).apply state).record other = allocated.record other :=
      fun other => ((Realizes.allocate state processId).records other).symm
    cases parked : (state.process processId).parked with
    | none =>
      have : allocated.unparkEffect processId = {} := by simp only [State.unparkEffect, parkedSame, parked]
      rw [this]; exact Effect.InFrames.empty _ _
    | some found =>
      obtain ⟨parkedTarget, parkedReference⟩ := found
      have framed := Effect.InFrames.unpark allocated processId parkedTarget parkedReference (parkedSame.trans parked)
      have equal : allocated.enqueueFrames processId parkedTarget (.monitor parkedReference) =
          state.enqueueFrames processId parkedTarget (.monitor parkedReference) :=
        State.enqueueFrames_congr _ (State.alive_modify _ _ _ _ fun _ => rfl)
      simp only [unparkFrames, parked]
      rw [← equal]
      exact framed.congr back
  have third : (Effect.modify processId change).InFrames
      [(processId, Field.parked ||| Field.monitoring ||| Field.aliases, Field.parked ||| Field.monitoring ||| Field.aliases)]
      (((allocateEffect processId).andThen (allocated.unparkEffect processId)).apply state) :=
    Effect.InFrames.single (fun _ => by simp only [change]; framed_update) ⟨8, by decide, .inl (by decide)⟩ (by decide)
  have quietUnpark : ∀ entry ∈ unparkFrames,
      entry.2.1.testBit headBit = false ∧ entry.2.1.testBit tailBit = false ∧ entry.2.2.testBit headBit = false := by
    intro entry mem
    simp only [unparkFrames] at mem
    split at mem
    · simp only [List.mem_append, List.mem_singleton] at mem
      rcases mem with rfl | mem
      · dsimp only; decide
      · exact enqueueFrames_quiet mem
    · simp at mem
  have quiet : ∀ entry ∈ [(processId, Field.refCounter, Field.refCounter)] ++ unparkFrames ++
      [(processId, Field.parked ||| Field.monitoring ||| Field.aliases, Field.parked ||| Field.monitoring ||| Field.aliases)],
      entry.2.1.testBit headBit = false ∧ entry.2.1.testBit tailBit = false ∧ entry.2.2.testBit headBit = false := by
    intro entry mem
    simp only [List.mem_append, List.mem_singleton] at mem
    rcases mem with (rfl | mem) | rfl
    · dsimp only; decide
    · exact quietUnpark entry mem
    · dsimp only; decide
  have total := (first.andThen second
    (WellFramed.quiet fun entry mem => quiet entry (List.mem_append_left _ mem))
    (fun processId _ written => (noPop (fun entry mem => by simp only [List.mem_singleton] at mem; subst mem; dsimp only; decide) processId written).elim)
    (fun processId written _ => (noPop (fun entry mem => by simp only [List.mem_singleton] at mem; subst mem; dsimp only; decide) processId written).elim)
    (fun processId _ written => (noPop (fun entry mem => (quietUnpark entry mem).2.2) processId written).elim)).andThen third
    (WellFramed.quiet quiet)
    (fun processId _ written => (noPop (fun entry mem => (quiet entry (List.mem_append_left _ mem)).2.2) processId written).elim)
    (fun processId written _ => (noPop (fun entry mem => (quiet entry (List.mem_append_left _ mem)).2.2) processId written).elim)
    (fun processId _ written => (noPop (fun entry mem => by simp only [List.mem_singleton] at mem; subst mem; dsimp only; decide) processId written).elim)
  rw [unfolded]
  refine (total.of_record fun other => ?_).cover ?_ (WellFramed.quiet fun entry mem => ?_)
  · simp only [Effect.record_andThen]; rfl
  · intro entry mem bit
    have head : (processId, Field.refCounter ||| Field.parked ||| Field.monitoring ||| Field.aliases,
        Field.refCounter ||| Field.parked ||| Field.monitoring ||| Field.aliases) ∈
        (processId, Field.refCounter ||| Field.parked ||| Field.monitoring ||| Field.aliases,
          Field.refCounter ||| Field.parked ||| Field.monitoring ||| Field.aliases) ::
          (match (state.process processId).parked with
          | some (parked, reference) => state.enqueueFrames processId parked (.monitor reference)
          | none => []) := List.mem_cons_self
    simp only [List.mem_append, List.mem_singleton] at mem
    rcases mem with (rfl | mem) | rfl
    · exact ⟨fun set => ⟨_, head, rfl, by dsimp only at set ⊢; mask_bits⟩,
        fun set => ⟨_, head, rfl, by dsimp only at set ⊢; mask_bits⟩⟩
    · simp only [unparkFrames] at mem
      split at mem
      · rename_i parked
        simp only [List.mem_append, List.mem_singleton] at mem
        rcases mem with rfl | mem
        · exact ⟨fun set => ⟨_, List.mem_cons_self, rfl, by dsimp only at set ⊢; mask_bits⟩,
            fun set => ⟨_, List.mem_cons_self, rfl, by dsimp only at set ⊢; mask_bits⟩⟩
        · exact ⟨fun set => ⟨entry, List.mem_cons_of_mem _ mem, rfl, set⟩,
            fun set => ⟨entry, List.mem_cons_of_mem _ mem, rfl, set⟩⟩
      · simp at mem
    · exact ⟨fun set => ⟨_, head, rfl, by dsimp only at set ⊢; mask_bits⟩,
        fun set => ⟨_, head, rfl, by dsimp only at set ⊢; mask_bits⟩⟩
  · simp only [List.mem_cons] at mem
    rcases mem with rfl | mem
    · dsimp only; decide
    · split at mem
      · exact enqueueFrames_quiet mem
      · simp at mem

/-- Queueing a `flush` to a live process itself, as asking whether a dead
process is alive does, is within its frames. -/
private theorem Effect.InFrames.flushStep (state : State) (processId target : PID)
    (alive : state.alive processId = true) :
    (state.enqueueEffect processId processId .flush).InFrames
      [(target, Field.live, 0), (processId, Field.live, Field.queueTail)] state := by
  have effect : state.enqueueEffect processId processId .flush = .modify processId (queueAt processId .flush) := by
    unfold State.enqueueEffect
    simp only [State.alive] at alive
    split
    · rename_i process found
      rw [found] at alive; simp only at alive; simp [alive]
    · rename_i found
      rw [found] at alive; simp at alive
  rw [effect]
  have inside : (processId, Field.live, Field.queueTail) ∈ [(target, Field.live, 0), (processId, Field.live, Field.queueTail)] := by simp
  refine Effect.InFrames.modify inside ⟨1, by decide, .inr (by decide)⟩ fun process _ =>
    (Framed.queueAt processId .flush process).widen (reads := Field.live)
      (fun _ read => by simp [Nat.zero_testBit] at read) (fun _ written => written) inside
      fun entry mem _ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> (dsimp only; decide)

/-! ### Frames of handling a signal -/

private theorem Effect.InFrames.ite {first second : Effect} {frames : List Frame} {state : State} (condition : Prop)
    [Decidable condition] (framed : first.InFrames frames state) (framed' : second.InFrames frames state) :
    (if condition then first else second).InFrames frames state := by
  split
  · exact framed
  · exact framed'

/-- Frames that read and remove no queue. -/
private def QuietFrames (frames : List Frame) : Prop :=
  ∀ entry ∈ frames, entry.2.1.testBit headBit = false ∧ entry.2.1.testBit tailBit = false ∧
    entry.2.2.testBit headBit = false ∧ entry.2.2.testBit tailBit = false

/-- Two effects within frames reading and changing no queue compose within both. -/
private theorem Effect.InFrames.andThen_quiet {effect effect' : Effect} {frames frames' : List Frame} {state : State}
    (framed : effect.InFrames frames state) (framed' : effect'.InFrames frames' (effect.apply state))
    (quiet : QuietFrames frames) (quiet' : QuietFrames frames') :
    (effect.andThen effect').InFrames (frames ++ frames') state := by
  have both : QuietFrames (frames ++ frames') := fun entry mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact quiet entry mem
    · exact quiet' entry mem
  refine framed.andThen framed' (WellFramed.quiet fun entry mem => ⟨(both entry mem).1, (both entry mem).2.1,
      (both entry mem).2.2.1⟩) (fun processId read _ => ?_) (fun processId written _ => ?_) (fun processId written _ => ?_)
  · rw [readsOf_false fun entry mem => (quiet' entry mem).1] at read; simp at read
  · rw [writesOf_false fun entry mem => (quiet entry mem).2.2.1] at written; simp at written
  · rw [writesOf_false fun entry mem => (quiet entry mem).2.2.2] at written; simp at written

/-- Removing the oldest signal of a queue that has one reads and writes its head. -/
private theorem Framed.pop (base : ProcessState) (nonempty : base.queue ≠ []) :
    Framed (bitsOf Field.queueHead) (bitsOf Field.queueHead) base
      (fun process => { process with queue := process.queue.drop 1 }) := by
  refine ⟨fun process _ part none => ?_, fun process process' _ _ part written _ => ?_,
    ⟨1, [], by decide, fun none => by simp [bitsOf] at none; contradiction, fun _ => rfl, fun process _ => by simp⟩,
    fun read => by simp [bitsOf, tailBit] at read; contradiction, fun _ => .inr nonempty, fun _ => nonempty,
    fun _ process _ => rfl⟩
  · cases part <;> first | rfl | (simp [bitsOf, Part.bit] at none; contradiction)
  · cases part <;> simp [bitsOf, Part.bit] at written <;> contradiction

private theorem readsOf_single (processId : PID) (reads writes : Nat) :
    readsOf [(processId, reads, writes)] processId = bitsOf reads := by
  funext bit; simp [readsOf, bitsOf]

private theorem writesOf_single (processId : PID) (reads writes : Nat) :
    writesOf [(processId, reads, writes)] processId = bitsOf writes := by
  funext bit; simp [writesOf, bitsOf]

/-- Handling the oldest queued signal by a change reading and writing no queue
is within the frames of the change and of the head. -/
private theorem Effect.InFrames.handleWith {state : State} {processId : PID} {entry : Entry} {rest : List Entry}
    {effect : Effect} {frames : List Frame} (queue : (state.process processId).queue = entry :: rest)
    (framed : effect.InFrames frames
      ((Effect.modify processId fun process => { process with queue := process.queue.drop 1 }).apply state))
    (quiet : QuietFrames frames) :
    ((Effect.modify processId fun process => { process with queue := process.queue.drop 1 }).andThen effect).InFrames
      ([(processId, Field.queueHead, Field.queueHead)] ++ frames) state := by
  have nonempty : ∀ process, state.record processId = some process → process.queue ≠ [] := fun process found => by
    simp [State.process, found] at queue; simp [queue]
  have first : (Effect.modify processId fun process => { process with queue := process.queue.drop 1 }).InFrames
      [(processId, Field.queueHead, Field.queueHead)] state :=
    Effect.InFrames.modify (List.mem_singleton.mpr rfl) ⟨0, by decide, .inl (by decide)⟩ fun process found => by
      rw [readsOf_single, writesOf_single]; exact Framed.pop process (nonempty process found)
  have headOnly : ∀ {other bit}, (readsOf [(processId, Field.queueHead, Field.queueHead)] other bit ∨
      writesOf [(processId, Field.queueHead, Field.queueHead)] other bit) → other = processId ∧ bit = 0 := by
    intro other bit set
    simp only [readsOf, writesOf, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at set
    rcases set with ⟨same, set⟩ | ⟨same, set⟩ <;> exact ⟨same.symm, by mask_bits⟩
  refine first.andThen framed (fun other => ⟨fun read => ?_, fun process found _ => ⟨fun read => ?_, fun written => ?_⟩⟩)
    (fun other read _ => ?_) (fun other _ written => ?_) (fun other written _ => ?_)
  · rw [readsOf_append] at read ⊢
    simp only [Mask.union, Bool.or_eq_true] at read ⊢
    rcases read with read | read
    · have := (headOnly (.inl read)).2; simp [tailBit] at this
    · rw [readsOf_false fun entry mem => (quiet entry mem).2.1] at read; simp at read
  · rw [readsOf_append] at read
    simp only [Mask.union, Bool.or_eq_true] at read
    rcases read with read | read
    · obtain ⟨rfl, -⟩ := headOnly (.inl read); exact .inr (nonempty process found)
    · rw [readsOf_false fun entry mem => (quiet entry mem).1] at read; simp at read
  · rw [writesOf_append] at written
    simp only [Mask.union, Bool.or_eq_true] at written
    rcases written with written | written
    · obtain ⟨rfl, -⟩ := headOnly (.inr written); exact nonempty process found
    · rw [writesOf_false fun entry mem => (quiet entry mem).2.2.1] at written; simp at written
  · rw [readsOf_false fun entry mem => (quiet entry mem).1] at read; simp at read
  · rw [writesOf_false fun entry mem => (quiet entry mem).2.2.1] at written; simp at written
  · have := (headOnly (.inr written)).2; simp [tailBit] at this

/-- Frames for one process within the fields of one entry for it. -/
private theorem Covered.single {frames : List Frame} {processId : PID} {reads writes : Nat}
    (inside : ∀ entry ∈ frames, entry.1 = processId ∧
      ∀ bit, (entry.2.1.testBit bit → reads.testBit bit) ∧ (entry.2.2.testBit bit → writes.testBit bit)) :
    Covered frames [(processId, reads, writes)] := fun entry mem bit =>
  ⟨fun set => ⟨_, List.mem_singleton.mpr rfl, (inside entry mem).1.symm, ((inside entry mem).2 bit).1 set⟩,
    fun set => ⟨_, List.mem_singleton.mpr rfl, (inside entry mem).1.symm, ((inside entry mem).2 bit).2 set⟩⟩

/-- The frame of handling a signal: the head, and fields reading and writing no queue. -/
private theorem WellFramed.handle {state : State} {processId : PID} {entry : Entry} {rest : List Entry}
    {reads writes : Nat} (queue : (state.process processId).queue = entry :: rest)
    (quiet : reads.testBit tailBit = false) :
    WellFramed [(processId, Field.queueHead ||| reads, Field.queueHead ||| writes)] state := by
  have nonempty : ∀ process, state.record processId = some process → process.queue ≠ [] := fun process found => by
    simp [State.process, found] at queue; simp [queue]
  intro other
  refine ⟨fun read => ?_, fun process found _ => ⟨fun read => ?_, fun written => ?_⟩⟩
  · simp only [readsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at read
    have := read.2; rw [Nat.testBit_or, quiet] at this
    have : Field.queueHead.testBit tailBit = false := by decide
    simp_all
  · simp only [readsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at read
    obtain ⟨rfl, -⟩ := read; exact .inr (nonempty process found)
  · simp only [writesOf, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at written
    obtain ⟨rfl, -⟩ := written; exact nonempty process found



/-- Handling a signal that does not end the process removes it, then handles it. -/
private theorem Task.handleEffect_of_continues {state : State} {processId : PID} {task : Task α} {entry : Entry}
    {rest : List Entry} (queue : (state.process processId).queue = entry :: rest)
    (continues : ((state.set processId { state.process processId with queue := rest }).handle processId
      (task.wait.map (·.1)) entry).2.2 = none) :
    task.handleEffect state processId =
      (Effect.modify processId fun process => { process with queue := process.queue.drop 1 }).andThen
        ((state.set processId { state.process processId with queue := rest }).handleEffect processId entry) := by
  simp only [Task.handleEffect, queue]
  split
  · rename_i equal; rw [equal] at continues; simp at continues
  · rfl

/-- Handling a signal in a confined step is within its frames. -/
private theorem Effect.InFrames.handle {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {processId : PID} {task : Task α} {frames : List Frame}
    (confined : Config.confined (.running state tasks finished false) (.handle processId) = true)
    (found : task.handleFrames state processId = some frames) :
    (task.handleEffect state processId).InFrames frames state := by
  simp only [Config.confined] at confined
  simp only [Task.handleFrames] at found
  cases queue : (state.process processId).queue with
  | nil => simp [queue] at confined
  | cons entry rest =>
    simp only [queue] at confined found ⊢
    obtain ⟨source, signal⟩ := entry
    let popped := state.set processId { state.process processId with queue := rest }
    cases signal with
    | message message =>
      rw [Task.handleEffect_of_continues queue (by simp only [State.handle]; try split <;> rfl)]
      simp only [Option.some.injEq] at found
      rw [← found]
      refine (Effect.InFrames.handleWith queue (frames := [(processId, 0, Field.mailbox)])
        (Effect.InFrames.single (fun _ => by framed_update) ⟨2, by decide, .inr (by decide)⟩ (by decide))
        (by intro entry mem; simp only [List.mem_singleton] at mem; subst mem; dsimp only; decide)).cover
        (Covered.single (by covered_single)) (WellFramed.handle queue (by decide))
    | aliasMessage alias message =>
      rw [Task.handleEffect_of_continues queue (by simp only [State.handle]; try split <;> rfl)]
      simp only [Option.some.injEq] at found
      rw [← found]
      refine (Effect.InFrames.handleWith queue (frames := [(processId, 0, Field.mailbox)]) ?_
        (by intro entry mem; simp only [List.mem_singleton] at mem; subst mem; dsimp only; decide)).cover
        (Covered.single (by covered_single)) (WellFramed.handle queue (by decide))
      simp only [State.handleEffect]
      split
      · exact Effect.InFrames.single (fun _ => by framed_update) ⟨2, by decide, .inr (by decide)⟩ (by decide)
      · exact Effect.InFrames.empty _ _
    | monitor reference =>
      rw [Task.handleEffect_of_continues queue (by simp only [State.handle]; try split <;> rfl)]
      simp only [Option.some.injEq] at found
      rw [← found]
      refine (Effect.InFrames.handleWith queue (frames := [(processId, Field.monitors, Field.monitors)])
        (Effect.InFrames.single (fun _ => by framed_update) ⟨7, by decide, .inr (by decide)⟩ (by decide))
        (by intro entry mem; simp only [List.mem_singleton] at mem; subst mem; dsimp only; decide)).cover
        (Covered.single (by covered_single)) (WellFramed.handle queue (by decide))
    | down reference reason =>
      rw [Task.handleEffect_of_continues queue (by simp only [State.handle]; try split <;> rfl)]
      simp only [Option.some.injEq] at found
      rw [← found]
      cases normal : isNormal reason
      · simp only [normal, Bool.false_eq_true, ↓reduceIte, Nat.or_zero] at found ⊢
        refine (Effect.InFrames.handleWith queue (frames := [(processId, Field.monitoring ||| Field.aliases,
            Field.monitoring ||| Field.aliases ||| Field.mailbox)]) ?_
          (by intro entry mem; simp only [List.mem_singleton] at mem; subst mem; dsimp only; decide)).cover
          (Covered.single (by covered_single)) (WellFramed.handle queue (by decide))
        simp only [State.handleEffect]
        exact Effect.InFrames.single (fun base => by simpa [normal] using Framed.down source reference reason base)
          ⟨8, by decide, .inr (by decide)⟩ (by decide)
      · simp only [normal, ↓reduceIte] at found ⊢
        refine (Effect.InFrames.handleWith queue (frames := [(processId,
            Field.monitoring ||| Field.aliases ||| Field.eagerExits,
            Field.monitoring ||| Field.aliases ||| Field.eagerExits ||| Field.mailbox)]) ?_
          (by intro entry mem; simp only [List.mem_singleton] at mem; subst mem; dsimp only; decide)).cover
          (Covered.single (by covered_single)) (WellFramed.handle queue (by decide))
        simp only [State.handleEffect]
        exact Effect.InFrames.single (fun base => by simpa [normal] using Framed.down source reference reason base)
          ⟨8, by decide, .inr (by decide)⟩ (by decide)
    | _ => simp at confined

/-! ### Frames of a process ending -/

private theorem mem_insertPid {processId other : PID} :
    ∀ {pids : List PID}, other ∈ insertPid processId pids ↔ other = processId ∨ other ∈ pids
  | [] => by simp [insertPid]
  | first :: rest => by
    unfold insertPid
    split
    · simp
    · simp only [List.mem_cons, mem_insertPid (pids := rest)]; exact or_left_comm

private theorem State.process_modify_other (state : State) {processId other : PID}
    (change : ProcessState → ProcessState) (differ : other ≠ processId) :
    (state.modify processId change).process other = state.process other := by
  unfold State.modify
  split
  · simp only [State.process, State.record_set, differ, ↓reduceIte]
  · rfl

/-- The frame of one eager link exit of a process that ended, on its own record and its target's. -/
private def eagerFrames (processId target : PID) : List Frame :=
  [(processId, Field.exiting, Field.exiting),
    (target, Field.live ||| Field.trapExit ||| Field.links ||| Field.eagerExits, Field.links ||| Field.eagerExits)]

private theorem eagerFrames_quiet (processId target : PID) : QuietFrames (eagerFrames processId target) := by
  intro entry mem
  simp only [eagerFrames, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with mem | mem <;> subst mem <;> (dsimp only; decide)

/-- A link exit of a process that ended, applied as it is sent, is within its frame. -/
private theorem Effect.InFrames.eagerExit (state : State) (processId target : PID) (reason : Term)
    (ended : state.alive processId = false) :
    (State.eagerExitEffect processId reason state target).InFrames (eagerFrames processId target) state := by
  unfold State.eagerExitEffect
  split
  · rename_i eager
    have differ : target ≠ processId := fun same => by
      subst same; simp [State.eagerLink, ended] at eager
    let change := fun process : ProcessState => { process with exiting := process.exiting.map fun (exiting : Exiting) =>
      { exiting with links := Kernel.filter (· != target) exiting.links } }
    have still : (state.modify processId change).eagerLink processId target reason = true := by
      have alive : (state.modify processId change).alive target = state.alive target :=
        State.alive_modify _ _ _ _ fun process => by simp only [change]; cases process.exiting <;> rfl
      simp only [State.eagerLink, alive, State.process_modify_other _ _ differ] at eager ⊢
      exact eager
    have link : (state.modify processId change).linkExitEffect processId target reason =
        .modify target fun process => { process with
          links := Kernel.filter (·.1 != processId) process.links
          eagerExits := insertPid processId process.eagerExits } := by
      unfold State.linkExitEffect; rw [still]; rfl
    rw [link]
    exact Effect.InFrames.andThen_quiet (frames := [(processId, Field.exiting, Field.exiting)])
      (Effect.InFrames.single (fun _ => by framed_update) ⟨15, by decide, .inr (by decide)⟩ (by decide))
      (Effect.InFrames.single (fun _ => by framed_update) ⟨6, by decide, .inr (by decide)⟩ (by decide))
      (by quiet_frames) (by quiet_frames)
  · exact Effect.InFrames.empty _ _

private theorem eagerFrames_flatMap_quiet (processId : PID) (targets : List PID) :
    QuietFrames (targets.flatMap (eagerFrames processId)) := fun entry mem => by
  obtain ⟨target, -, mem⟩ := List.mem_flatMap.mp mem
  exact eagerFrames_quiet processId target entry mem

/-- The link exits of a process that ended, applied as they are sent, are within their frames. -/
private theorem Effect.InFrames.eagerExits (processId : PID) (reason : Term) (step : State → PID → State)
    (realizes : ∀ state target, Realizes (State.eagerExitEffect processId reason state target) state (step state target))
    (keepsEnded : ∀ state target, state.alive processId = false → (step state target).alive processId = false) :
    ∀ (targets : List PID) (state : State), state.alive processId = false →
      (chainEffect step (State.eagerExitEffect processId reason) state targets).InFrames
        (targets.flatMap (eagerFrames processId)) state
  | [], _, _ => Effect.InFrames.empty _ _
  | target :: rest, state, ended => by
    simp only [chainEffect, List.flatMap_cons]
    exact Effect.InFrames.andThen_quiet (Effect.InFrames.eagerExit state processId target reason ended)
      ((Effect.InFrames.eagerExits processId reason step realizes keepsEnded rest (step state target)
        (keepsEnded _ _ ended)).congr fun other => ((realizes state target).records other).symm)
      (eagerFrames_quiet _ _) (eagerFrames_flatMap_quiet _ _)

private theorem all_testBit {bit : Nat} (lower : bit < 17) : Field.all.testBit bit = true := by
  rw [show Field.all = 2 ^ 17 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simpa using lower

/-- Frames writing all of one record, then frames reading and changing no queue, are well formed. -/
private theorem WellFramed.allThen {processId : PID} {frames : List Frame} {state : State}
    (quiet : ∀ entry ∈ frames, entry.2.1.testBit headBit = false ∧ entry.2.1.testBit tailBit = false ∧
      entry.2.2.testBit headBit = false) :
    WellFramed ([(processId, Field.all, Field.all)] ++ frames) state := by
  intro other
  have first : ∀ {bit}, (readsOf [(processId, Field.all, Field.all)] other bit ∨
      writesOf [(processId, Field.all, Field.all)] other bit) → other = processId := by
    intro bit set
    simp only [readsOf, writesOf, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at set
    rcases set with ⟨same, -⟩ | ⟨same, -⟩ <;> exact same.symm
  refine ⟨fun read => ?_, fun process _ notAll => ⟨fun read => ?_, fun written => ?_⟩⟩
  · rw [readsOf_append] at read ⊢
    simp only [Mask.union, Bool.or_eq_true] at read ⊢
    rcases read with read | read
    · have := first (.inl read); subst this
      left; simp [readsOf, all_testBit (show headBit < 17 by decide)]
    · rw [readsOf_false fun entry mem => (quiet entry mem).2.1] at read; simp at read
  · exfalso; rw [readsOf_append] at read
    simp only [Mask.union, Bool.or_eq_true] at read
    rcases read with read | read
    · have := first (.inl read); subst this
      exact notAll fun bit lower => by
        rw [writesOf_append]; simp [Mask.union, writesOf, all_testBit lower]
    · rw [readsOf_false fun entry mem => (quiet entry mem).1] at read; simp at read
  · exfalso; rw [writesOf_append] at written
    simp only [Mask.union, Bool.or_eq_true] at written
    rcases written with written | written
    · have := first (.inr written); subst this
      exact notAll fun bit lower => by
        rw [writesOf_append]; simp [Mask.union, writesOf, all_testBit lower]
    · rw [writesOf_false fun entry mem => (quiet entry mem).2.2] at written; simp at written

/-- The frame of an eager link exit in `State.endFrames`, reading the queue's head
only while a link from the process is queued. -/
private def eagerFrame (state : State) (processId target : PID) : Frame :=
  (target, Field.live ||| Field.trapExit ||| (if Kernel.any (state.process target).queue
      (fun entry => entry.source == processId && entry.signal matches .link) then Field.queueHead else 0) |||
    Field.links ||| Field.eagerExits, Field.links ||| Field.eagerExits)

private theorem endFrames_eq (state : State) (processId : PID) :
    (state.endFrames processId) = (processId, Field.all, Field.all) ::
      Kernel.filterMap (fun (target, unlinking) =>
        if unlinking.isNone then some (eagerFrame state processId target) else none)
        (state.process processId).links := rfl

private theorem mem_eagerFrame {state : State} {processId : PID} {entry : Frame}
    (mem : entry ∈ Kernel.filterMap (fun (target, unlinking) =>
      if unlinking.isNone then some (eagerFrame state processId target) else none) (state.process processId).links) :
    ∃ target, entry = eagerFrame state processId target := by
  simp only [Kernel.filterMap_eq, List.mem_filterMap] at mem
  obtain ⟨⟨target, unlinking⟩, -, found⟩ := mem
  split at found
  · simp only [Option.some.injEq] at found; exact ⟨target, found.symm⟩
  · simp at found

private theorem eagerFrame_mem {state : State} {processId target : PID}
    (inside : (target, none) ∈ (state.process processId).links) :
    eagerFrame state processId target ∈ Kernel.filterMap (fun (target, unlinking) =>
      if unlinking.isNone then some (eagerFrame state processId target) else none) (state.process processId).links := by
  simp only [Kernel.filterMap_eq, List.mem_filterMap]
  exact ⟨(target, none), inside, by simp⟩

private theorem eagerFrame_bits (state : State) (processId target : PID) :
    (eagerFrame state processId target).2.1.testBit tailBit = false ∧
      (eagerFrame state processId target).2.2.testBit headBit = false ∧
      ((eagerFrame state processId target).2.1.testBit headBit = true → (state.process target).queue ≠ []) ∧
      ∀ bit, ((bit = 16 ∨ bit = 10 ∨ bit = 6 ∨ bit = 14) → (eagerFrame state processId target).2.1.testBit bit) ∧
        ((bit = 6 ∨ bit = 14) → (eagerFrame state processId target).2.2.testBit bit) := by
  simp only [eagerFrame]
  split
  · rename_i linking
    refine ⟨by decide, by decide, fun _ empty => ?_, fun bit => ⟨fun set => ?_, fun set => ?_⟩⟩
    · rw [empty] at linking; simp [Kernel.any_eq] at linking
    · rcases set with rfl | rfl | rfl | rfl <;> decide
    · rcases set with rfl | rfl <;> decide
  · refine ⟨by decide, by decide, fun read => by simp at read; contradiction, fun bit => ⟨fun set => ?_, fun set => ?_⟩⟩
    · rcases set with rfl | rfl | rfl | rfl <;> decide
    · rcases set with rfl | rfl <;> decide

/-! ### Frames of the phases of a process that ended -/

/-- The entries of `State.sendFrames` read no queue and remove no head. -/
private theorem sendFrames_quiet {state : State} {source target : PID} {signal : Signal} {entry : Frame}
    (mem : entry ∈ state.sendFrames source target signal) :
    entry.2.1.testBit headBit = false ∧ entry.2.1.testBit tailBit = false ∧ entry.2.2.testBit headBit = false := by
  simp only [State.sendFrames] at mem
  split at mem
  · split at mem
    · simp only [List.mem_cons, Kernel.append_eq, List.mem_append] at mem
      rcases mem with mem | mem | mem
      · subst mem; dsimp only; decide
      · exact enqueueFrames_quiet mem
      · exact enqueueFrames_quiet mem
    · simp only [List.mem_cons] at mem
      rcases mem with mem | mem
      · subst mem; dsimp only; decide
      · exact enqueueFrames_quiet mem
  · simp only [List.mem_cons] at mem
    rcases mem with mem | mem
    · subst mem; dsimp only; decide
    · exact enqueueFrames_quiet mem

private theorem State.sendFrames_congr {state other : State} {source target : PID} (signal : Signal)
    (parked : (other.process source).parked = (state.process source).parked)
    (alive : other.alive target = state.alive target) :
    other.sendFrames source target signal = state.sendFrames source target signal := by
  simp only [State.sendFrames, parked, State.enqueueFrames_congr _ alive]

/-- A change of a record, then a send, is within the frame of the change and the send's frames. -/
private theorem Effect.InFrames.thenSend {state : State} {processId source target : PID} {signal : Signal}
    {reads writes : Nat} {change : ProcessState → ProcessState}
    (first : (Effect.modify processId change).InFrames [(processId, reads, writes)] state)
    (quiet : reads.testBit tailBit = false ∧ writes.testBit tailBit = false)
    (head : reads.testBit headBit = true ∨ writes.testBit headBit = true →
      ∀ process, state.record processId = some process → process.queue ≠ [])
    (parked : ((state.modify processId change).process source).parked = (state.process source).parked)
    (alive : (state.modify processId change).alive target = state.alive target) :
    ((Effect.modify processId change).andThen ((state.modify processId change).sendEffect source target signal)).InFrames
      ([(processId, reads, writes)] ++ state.sendFrames source target signal) state := by
  have second := (Effect.InFrames.send (state.modify processId change) source target signal).congr
    fun other => ((Realizes.modify state processId change).records other).symm
  rw [State.sendFrames_congr _ parked alive] at second
  refine first.andThen second (fun other => ⟨fun read => ?_, fun process found _ => ⟨fun read => ?_, fun written => ?_⟩⟩)
    (fun other read _ => ?_) (fun other _ written => ?_) (fun other _ written => ?_)
  · rw [readsOf_append] at read
    simp only [Mask.union, Bool.or_eq_true] at read
    rcases read with read | read
    · simp only [readsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true] at read
      rw [quiet.1] at read; simp at read
    · rw [readsOf_false fun entry mem => (sendFrames_quiet mem).2.1] at read; simp at read
  · rw [readsOf_append] at read
    simp only [Mask.union, Bool.or_eq_true] at read
    rcases read with read | read
    · simp only [readsOf, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at read
      obtain ⟨same, set⟩ := read; subst same
      exact .inr (head (.inl set) process found)
    · rw [readsOf_false fun entry mem => (sendFrames_quiet mem).1] at read; simp at read
  · rw [writesOf_append] at written
    simp only [Mask.union, Bool.or_eq_true] at written
    rcases written with written | written
    · simp only [writesOf, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at written
      obtain ⟨same, set⟩ := written; subst same
      exact head (.inr set) process found
    · rw [writesOf_false fun entry mem => (sendFrames_quiet mem).2.2] at written; simp at written
  · rw [readsOf_false fun entry mem => (sendFrames_quiet mem).1] at read; simp at read
  · rw [writesOf_false fun entry mem => (sendFrames_quiet mem).2.2] at written; simp at written
  · rw [writesOf_false fun entry mem => (sendFrames_quiet mem).2.2] at written; simp at written

/-- Frames of a record with a queued signal, reading no tail, and then frames
reading no queue and removing no head, are well formed. -/
private theorem WellFramed.headThen {state : State} {processId : PID} {reads writes : Nat} {frames : List Frame}
    (nonempty : ∀ process, state.record processId = some process → process.queue ≠ [])
    (tail : reads.testBit tailBit = false)
    (quiet : ∀ entry ∈ frames, entry.2.1.testBit headBit = false ∧ entry.2.1.testBit tailBit = false ∧
      entry.2.2.testBit headBit = false) :
    WellFramed ((processId, reads, writes) :: frames) state := by
  intro other
  refine ⟨fun read => ?_, fun process found _ => ⟨fun read => ?_, fun written => ?_⟩⟩
  · simp only [readsOf, List.any_cons, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at read
    rcases read with ⟨-, set⟩ | read
    · rw [tail] at set; simp at set
    · have := readsOf_false (frames := frames) (processId := other) fun entry mem => (quiet entry mem).2.1
      simp only [readsOf] at this; rw [this] at read; simp at read
  · simp only [readsOf, List.any_cons, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at read
    rcases read with ⟨same, -⟩ | read
    · subst same; exact .inr (nonempty process found)
    · have := readsOf_false (frames := frames) (processId := other) fun entry mem => (quiet entry mem).1
      simp only [readsOf] at this; rw [this] at read; simp at read
  · simp only [writesOf, List.any_cons, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at written
    rcases written with ⟨same, -⟩ | written
    · subst same; exact nonempty process found
    · have := writesOf_false (frames := frames) (processId := other) fun entry mem => (quiet entry mem).2.2
      simp only [writesOf] at this; rw [this] at written; simp at written

/-- The next phase of a process that ended is within its frames. -/
private theorem Effect.InFrames.phaseStep {state : State} {processId : PID} {frames : List Frame}
    (found : state.phaseFrames processId = some frames) :
    (state.phaseEffect processId).InFrames frames state := by
  unfold State.phaseFrames at found
  cases record : state.record processId with
  | none => simp [record] at found
  | some process =>
    have same : state.process processId = process := by simp [State.process, record]
    simp only [record] at found
    cases exits : process.exiting with
    | none => simp [exits] at found
    | some exiting =>
      simp only [exits] at found
      simp only [State.phaseEffect, same, exits]
      -- The frames of the last phase write the whole record.
      have last : ∀ {reads writes : Nat} {frames : List Frame} {effect : Effect},
          effect.InFrames ([(processId, reads, writes)] ++ frames) state →
          (∀ entry ∈ frames, entry.2.1.testBit headBit = false ∧ entry.2.1.testBit tailBit = false ∧
            entry.2.2.testBit headBit = false) → reads < 2 ^ 17 → writes < 2 ^ 17 →
          effect.InFrames ((processId, Field.all, Field.all) :: frames) state := by
        intro reads writes frames effect framed quiet lowReads lowWrites
        have below : ∀ {mask bit : Nat}, mask < 2 ^ 17 → mask.testBit bit = true → bit < 17 := by
          intro mask bit low set
          apply Classical.byContradiction; intro high
          rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le low (Nat.pow_le_pow_right (by decide) (by omega)))] at set
          simp at set
        refine framed.cover (fun entry mem bit => ?_) (WellFramed.allThen quiet)
        rcases List.mem_append.mp mem with mem | mem
        · simp only [List.mem_singleton] at mem; subst mem
          exact ⟨fun set => ⟨_, List.mem_cons_self, rfl, all_testBit (below lowReads set)⟩,
            fun set => ⟨_, List.mem_cons_self, rfl, all_testBit (below lowWrites set)⟩⟩
        · exact ⟨fun set => ⟨entry, List.mem_cons_of_mem _ mem, rfl, set⟩,
            fun set => ⟨entry, List.mem_cons_of_mem _ mem, rfl, set⟩⟩
      cases downs : exiting.downs with
      | cons down rest =>
        obtain ⟨reference, watcher⟩ := down
        simp only [downs, Option.some.injEq] at found ⊢
        rw [← found]
        have sent := Effect.InFrames.thenSend (state := state) (processId := processId)
          (reads := Field.exiting) (writes := Field.exiting)
          (change := setDowns rest) (source := processId) (target := watcher)
          (signal := .down reference exiting.reason)
          (Effect.InFrames.single (fun _ => by delta setDowns; framed_update) ⟨15, by decide, .inr (by decide)⟩
            (by decide))
          (by decide) (fun set => absurd set (by decide))
          (State.process_modify_keeps (get := (·.parked)) fun _ => rfl)
          (State.alive_modify _ _ _ _ fun process => by simp only [setDowns]; cases process.exiting <;> rfl)
        split
        · exact last sent (fun _ mem => sendFrames_quiet mem) (by decide) (by decide)
        · exact sent
      | nil =>
        cases queue : process.queue with
        | nil =>
          simp only [downs, queue, Option.some.injEq] at found ⊢
          rw [← found]
          exact Effect.InFrames.empty _ _
        | cons entry rest =>
          simp only [downs, queue, Option.some.injEq] at found ⊢
          rw [← found]
          have nonempty : ∀ process', state.record processId = some process' → process'.queue ≠ [] :=
            fun process' found' => by rw [record] at found'; cases found'; simp [queue]
          let pop := fun process : ProcessState => { process with queue := process.queue.drop 1 }
          have first : (Effect.modify processId pop).InFrames [(processId, Field.queueHead, Field.queueHead)] state :=
            Effect.InFrames.modify (List.mem_singleton.mpr rfl) ⟨0, by decide, .inl (by decide)⟩ fun process' found' => by
              rw [readsOf_single, writesOf_single]; exact Framed.pop process' (nonempty process' found')
          have parked : ((state.modify processId pop).process processId).parked =
              (state.process processId).parked := State.process_modify_keeps (get := (·.parked)) fun _ => rfl
          have alive : (state.modify processId pop).alive entry.source = state.alive entry.source :=
            State.alive_modify _ _ _ _ fun _ => rfl
          -- Not the last phase: the head, and what answering sends.
          have answered : ∀ {frames : List Frame} {effect : Effect},
              effect.InFrames ([(processId, Field.queueHead, Field.queueHead)] ++ frames) state →
              (∀ entry ∈ frames, entry.2.1.testBit headBit = false ∧ entry.2.1.testBit tailBit = false ∧
                entry.2.2.testBit headBit = false) →
              effect.InFrames ((if rest.isEmpty then (processId, Field.all, Field.all)
                else (processId, Field.exiting ||| Field.queueHead, Field.queueHead)) :: frames) state := by
            intro frames effect framed quiet
            split
            · exact last framed quiet (by decide) (by decide)
            · refine framed.cover (fun frame mem bit => ?_) (WellFramed.headThen nonempty (by decide) quiet)
              rcases List.mem_append.mp mem with mem | mem
              · simp only [List.mem_singleton] at mem; subst mem
                exact ⟨fun set => ⟨_, List.mem_cons_self, rfl, by dsimp only at set ⊢; mask_bits⟩,
                  fun set => ⟨_, List.mem_cons_self, rfl, by dsimp only at set ⊢; mask_bits⟩⟩
              · exact ⟨fun set => ⟨frame, List.mem_cons_of_mem _ mem, rfl, set⟩,
                  fun set => ⟨frame, List.mem_cons_of_mem _ mem, rfl, set⟩⟩
          have sends : ∀ signal, ((Effect.modify processId pop).andThen
              ((state.modify processId pop).sendEffect processId entry.source signal)).InFrames
              ((if rest.isEmpty then (processId, Field.all, Field.all)
                else (processId, Field.exiting ||| Field.queueHead, Field.queueHead)) ::
                state.sendFrames processId entry.source signal) state := fun signal =>
            answered (Effect.InFrames.thenSend (source := processId) first (by decide) (fun _ => nonempty) parked alive)
              fun _ mem => sendFrames_quiet mem
          obtain ⟨source, signal⟩ := entry
          cases signal with
          | link => exact sends _
          | monitor reference => exact sends _
          | isAlive => exact sends _
          | _ =>
            refine answered (frames := []) (first.of_record fun other => ?_) (fun _ mem => by simp at mem)
            rw [Effect.record_andThen]; rfl

/-! ### Effects decided by what frames read

A step's effect depends on its state only through what its frames read: at
another state agreeing on them, the step has the same effect. -/

private theorem State.fallbackEffect_congr (state other : State) (source target : PID) (signal : Signal) :
    other.fallbackEffect source target signal = state.fallbackEffect source target signal := by
  cases signal <;> rfl

private theorem State.enqueueEffect_congr {state other : State} {source target : PID} (signal : Signal)
    (alive : other.alive target = state.alive target) :
    other.enqueueEffect source target signal = state.enqueueEffect source target signal := by
  unfold State.enqueueEffect
  simp only [State.alive] at alive
  rw [State.fallbackEffect_congr state other]
  cases found : state.record target <;> cases found' : other.record target <;> simp only [found, found'] at alive ⊢
  · rename_i process
    cases exiting : process.exiting <;> simp_all
  · rename_i process
    cases exiting : process.exiting <;> simp_all
  · rename_i process process'
    cases exiting : process.exiting <;> cases exiting' : process'.exiting <;> simp_all

private theorem State.unparkEffect_congr {state other : State} {processId : PID}
    (parked : (other.process processId).parked = (state.process processId).parked)
    (alive : ∀ target reference, (state.process processId).parked = some (target, reference) →
      (other.modify processId fun process => { process with parked := none }).alive target =
        (state.modify processId fun process => { process with parked := none }).alive target) :
    other.unparkEffect processId = state.unparkEffect processId := by
  unfold State.unparkEffect
  rw [parked]
  cases found : (state.process processId).parked with
  | none => rfl
  | some found' =>
    obtain ⟨target, reference⟩ := found'
    simp only
    rw [State.enqueueEffect_congr _ (alive target reference found)]

private theorem State.sendEffect_congr {state other : State} {source target : PID} (signal : Signal)
    (parked : (other.process source).parked = (state.process source).parked)
    (alive : other.alive target = state.alive target) :
    other.sendEffect source target signal = state.sendEffect source target signal := by
  have kept : ∀ (state : State), (state.modify source fun process => { process with parked := none }).alive target =
      state.alive target := fun state => State.alive_modify state source target _ fun _ => rfl
  unfold State.sendEffect
  rw [parked]
  split
  · rename_i parkedTarget reference found
    split
    · rename_i same
      have same : parkedTarget = target := eq_of_beq same
      subst same
      have unparked := State.unparkEffect_congr (state := state) (other := other) (processId := source) parked
        fun target' reference' found' => by
          rw [found] at found'; simp only [Option.some.injEq, Prod.mk.injEq] at found'
          rw [← found'.1, kept, kept, alive]
      rw [unparked, State.enqueueEffect_congr (state := state.unpark source) _
        (by rw [State.alive_unpark, State.alive_unpark]; exact alive)]
    · rw [State.enqueueEffect_congr _ alive]
  · rw [State.enqueueEffect_congr _ alive]

private theorem State.alive_send (state : State) (source target other : PID) (signal : Signal) :
    (state.send source target signal).alive other = state.alive other := by
  unfold State.send
  simp only
  rw [State.alive_enqueue]
  split
  · split
    · exact State.alive_unpark _ _ _
    · rfl
  · rfl

private theorem mem_eagerTargets {processId : PID} :
    ∀ {links : List (PID × Option Nat)} {pids : List PID},
      processId ∈ Kernel.foldl (fun pids (peer, unlinking) =>
        if unlinking.isNone then insertPid peer pids else pids) pids links →
      processId ∈ pids ∨ (processId, none) ∈ links
  | [], _, mem => .inl (by simpa [Kernel.foldl_eq] using mem)
  | (peer, unlinking) :: rest, pids, mem => by
    simp only [Kernel.foldl_eq, List.foldl_cons] at mem
    rcases mem_eagerTargets (links := rest) (by simpa [Kernel.foldl_eq] using mem) with inside | inside
    · split at inside
      · rename_i none
        rcases mem_insertPid.mp inside with same | inside
        · subst same; cases unlinking <;> simp_all
        · exact .inl inside
      · exact .inl inside
    · exact .inr (List.mem_cons_of_mem _ inside)

/-- An effect changing only the record of one process, within frames writing all of it. -/
private theorem Effect.InFrames.onlyAll {effect : Effect} {processId : PID} {state : State}
    (only : ∀ other, other ≠ processId → effect.record other = id)
    (allWritten : ∀ bit, bit < 17 → writesOf [(processId, Field.all, Field.all)] processId bit) :
    effect.InFrames [(processId, Field.all, Field.all)] state := fun other => by
  by_cases same : other = processId
  · subst same; exact .inr (.inl allWritten)
  · exact .inl (only other same)

/-- A process ending is within its frames. -/
private theorem Effect.InFrames.terminateStep (state : State) (processId : PID) (reason : Term)
    (alive : state.alive processId = true) :
    (state.terminateEffect processId reason).InFrames (state.endFrames processId) state := by
  have found : state.record processId = some (state.process processId) := by
    simp only [State.alive] at alive
    cases record : state.record processId with
    | none => rw [record] at alive; simp at alive
    | some process => simp [State.process, record]
  let process := state.process processId
  let links := Kernel.foldl (fun links (peer, unlinking) =>
    if unlinking.isNone then insertPid peer links else links) [] process.links
  -- The ending record, written whole.
  have allWritten : ∀ bit, bit < 17 → writesOf [(processId, Field.all, Field.all)] processId bit := by
    intro bit lower
    simp only [writesOf, List.any_cons, List.any_nil, Bool.or_false, beq_self_eq_true, Bool.true_and]
    exact all_testBit lower
  let exit (state : State) (target : PID) : State := if state.eagerLink processId target reason then
      (state.modify processId fun process => { process with exiting := process.exiting.map fun exiting =>
        { exiting with links := Kernel.filter (· != target) exiting.links } }).linkExit processId target reason
    else state
  have realizes : ∀ state target,
      Realizes (State.eagerExitEffect processId reason state target) state (exit state target) := by
    intro state target
    unfold State.eagerExitEffect
    simp only [exit]
    split
    · exact (Realizes.modify _ _ _).andThen (Realizes.linkExit _ _ _ _)
    · exact Realizes.refl _
  have keepsEnded : ∀ state target, state.alive processId = false → (exit state target).alive processId = false := by
    intro state target ended
    simp only [exit]
    split
    · unfold State.linkExit
      split
      · refine (State.alive_modify _ _ _ _ ?_).trans ((State.alive_modify _ _ _ _ ?_).trans ended)
        · intro process; rfl
        · intro process; cases process.exiting <;> rfl
      · refine (State.alive_send _ _ _ _ _).trans ((State.alive_modify _ _ _ _ ?_).trans ended)
        intro process; cases process.exiting <;> rfl
    · exact ended
  unfold State.terminateEffect
  dsimp only
  refine Effect.InFrames.cover (Effect.InFrames.andThen (frames := [(processId, Field.all, Field.all)])
    (frames' := links.flatMap (eagerFrames processId))
    (Effect.InFrames.onlyAll ?only allWritten) ?chain ?wellFramed ?popped ?once ?appended) ?covered ?wellFramed'
  case only =>
    intro other differ
    rw [Effect.record_andThen]
    have put : ∀ (process : ProcessState), (Effect.put processId process).record other = id := fun _ => by
      simp [Effect.put, Effect.record, changeOf, Ne.symm differ]
    rw [put, State.dropOwnedEffect_record]; rfl
  case chain =>
    refine (Effect.InFrames.eagerExits processId reason exit realizes keepsEnded links _ ?dead).congr ?records
    case dead => simp [State.alive, State.record_set]
    case records =>
      intro other
      rw [Effect.record_apply, Effect.record_andThen, State.record_set, State.dropOwnedEffect_record]
      by_cases same : other = processId
      · subst same; simp [Effect.put, Effect.record, changeOf]
      · simp [Effect.put, Effect.record, changeOf, Ne.symm same, same, State.record]
  case wellFramed => exact WellFramed.allThen fun entry mem =>
    ⟨(eagerFrames_flatMap_quiet _ _ entry mem).1, (eagerFrames_flatMap_quiet _ _ entry mem).2.1,
      (eagerFrames_flatMap_quiet _ _ entry mem).2.2.1⟩
  case popped =>
    intro other read _
    rw [readsOf_false fun entry mem => (eagerFrames_flatMap_quiet processId links entry mem).1] at read; simp at read
  case once =>
    intro other _ written
    rw [writesOf_false fun entry mem => (eagerFrames_flatMap_quiet processId links entry mem).2.2.1] at written
    simp at written
  case appended =>
    intro other _ written
    rw [writesOf_false fun entry mem => (eagerFrames_flatMap_quiet processId links entry mem).2.2.1] at written
    simp at written
  case covered =>
    rw [endFrames_eq]
    intro entry mem bit
    have head : (processId, Field.all, Field.all) ∈ (processId, Field.all, Field.all) ::
        Kernel.filterMap (fun (target, unlinking) =>
          if unlinking.isNone then some (eagerFrame state processId target) else none)
          (state.process processId).links := List.mem_cons_self
    rcases List.mem_append.mp mem with mem | mem
    · simp only [List.mem_singleton] at mem; subst mem
      exact ⟨fun set => ⟨_, head, rfl, set⟩, fun set => ⟨_, head, rfl, set⟩⟩
    · obtain ⟨target, inside, mem⟩ := List.mem_flatMap.mp mem
      simp only [eagerFrames, List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with mem | mem <;> subst mem
      · have exiting : ∀ {mask : Nat}, mask = Field.exiting → mask.testBit bit → Field.all.testBit bit := by
          intro mask equal set; subst equal
          have : bit = 15 := by mask_bits
          subst this; decide
        exact ⟨fun set => ⟨_, head, rfl, exiting rfl set⟩, fun set => ⟨_, head, rfl, exiting rfl set⟩⟩
      · have linked : (target, none) ∈ (state.process processId).links := by
          rcases mem_eagerTargets inside with none | linked
          · simp at none
          · exact linked
        have entry' := List.mem_cons_of_mem (processId, Field.all, Field.all) (eagerFrame_mem linked)
        obtain ⟨-, -, -, bits⟩ := eagerFrame_bits state processId target
        refine ⟨fun set => ⟨_, entry', rfl, (bits bit).1 ?_⟩, fun set => ⟨_, entry', rfl, (bits bit).2 ?_⟩⟩ <;>
          (dsimp only at set; mask_bits)
  case wellFramed' =>
    rw [endFrames_eq]
    intro other
    have allOf : other = processId →
        ∀ bit, bit < 17 → writesOf ((processId, Field.all, Field.all) :: Kernel.filterMap
          (fun (target, unlinking) => if unlinking.isNone then some (eagerFrame state processId target) else none)
          (state.process processId).links) other bit := by
      intro same bit lower
      simp only [writesOf, List.any_cons, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact .inl ⟨same.symm, all_testBit lower⟩
    refine ⟨fun read => ?_, fun process found notAll => ⟨fun read => ?_, fun written => ?_⟩⟩
    · simp only [readsOf, List.any_cons, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at read ⊢
      rcases read with ⟨same, -⟩ | ⟨entry, mem, same, set⟩
      · exact .inl ⟨same, all_testBit (by decide)⟩
      · obtain ⟨target, rfl⟩ := mem_eagerFrame mem
        rw [(eagerFrame_bits state processId target).1] at set; simp at set
    · simp only [readsOf, List.any_cons, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at read
      rcases read with ⟨same, -⟩ | ⟨entry, mem, same, set⟩
      · exact (notAll (allOf same.symm)).elim
      · obtain ⟨target, rfl⟩ := mem_eagerFrame mem
        right
        have := (eagerFrame_bits state processId target).2.2.1 set
        simp only [eagerFrame] at same; subst same
        simpa [State.process, found] using this
    · simp only [writesOf, List.any_cons, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at written
      rcases written with ⟨same, -⟩ | ⟨entry, mem, same, set⟩
      · exact (notAll (allOf same.symm)).elim
      · obtain ⟨target, rfl⟩ := mem_eagerFrame mem
        rw [(eagerFrame_bits state processId target).2.1] at set; simp at set

/-- A process ending, publishing what it recorded, is within its frames. -/
private theorem Effect.InFrames.endStep (state : State) (processId : PID) (reason : Term)
    (alive : state.alive processId = true) (unowned : Kernel.any state.tables (·.owner == processId) = false) :
    (state.endEffect processId reason).InFrames (state.endFrames processId) state := fun other => by
  simp only [State.endEffect, Effect.record_andThen, Effect.record_publishRecorded, Function.id_comp,
    State.stopEffect_unowned reason unowned]
  exact Effect.InFrames.terminateStep state processId reason alive other

/-! ### Views alike -/

private theorem Term.identicalList_refl : ∀ (terms : List Term), (∀ term ∈ terms, term.identical term = true) →
    Term.identicalList terms terms = true
  | [], _ => by simp [Term.identicalList]
  | term :: rest, same => by
    simp only [Term.identicalList, Bool.and_eq_true]
    exact ⟨same term List.mem_cons_self, Term.identicalList_refl rest fun term mem => same term (List.mem_cons_of_mem _ mem)⟩

private theorem Term.identicalEntries_refl : ∀ (entries : List (Term × Term)),
    (∀ key value, (key, value) ∈ entries → key.identical key = true ∧ value.identical value = true) →
    Term.identicalEntries entries entries = true
  | [], _ => by simp [Term.identicalEntries]
  | (key, value) :: rest, same => by
    simp only [Term.identicalEntries, Bool.and_eq_true]
    have := same key value List.mem_cons_self
    exact ⟨⟨this.1, this.2⟩, Term.identicalEntries_refl rest fun key value mem => same key value (List.mem_cons_of_mem _ mem)⟩

private theorem Term.identical_refl (term : Term) : term.identical term = true := by
  induction term using Term.induct with
  | function external module name arity captures same =>
    simp only [Term.identical, beq_self_eq_true, Bool.true_and]
    exact Term.identicalList_refl _ fun term mem => same term (by simpa using mem)
  | tuple terms same =>
    simp only [Term.identical]
    exact Term.identicalList_refl _ fun term mem => same term (by simpa using mem)
  | map entries same =>
    simp only [Term.identical]
    exact Term.identicalEntries_refl _ same
  | cons head tail sameHead sameTail => simp [Term.identical, sameHead, sameTail]
  | _ => simp [Term.identical]

private theorem Sender.identical_refl : ∀ sender : Sender, Sender.identical sender sender = true
  | .process pid => (Kernel.pidEq_iff pid pid).2 rfl
  | .timer | .untracked => rfl

private theorem OwnView.identical_refl (view : OwnView) : view.identical view = true := by
  cases view with
  | env env =>
    cases recorded : env.recorded <;>
    simp [OwnView.identical, environmentIdentical, recorded, optionIdentical, Term.identical_refl,
      Term.identicalEntries_refl _ fun key value _ => ⟨Term.identical_refl key, Term.identical_refl value⟩]
  | receive env message timesOut =>
    simp only [OwnView.identical, environmentIdentical, beq_self_eq_true, Bool.true_and, Bool.and_true,
      Term.identicalEntries_refl _ fun key value _ => ⟨Term.identical_refl key, Term.identical_refl value⟩]
    cases env.recorded <;> cases message <;>
      simp [optionIdentical, Term.identical_refl, mailIdentical, Sender.identical_refl]
  | answer shape =>
    cases shape with
    | reply value => simp [OwnView.identical, Answer.Shape.identical, Term.identical_refl]
    | wait waiting => cases waiting <;> simp [OwnView.identical, Answer.Shape.identical, Wait.identical, Term.identical_refl,
        Term.identicalList_refl _ fun term _ => Term.identical_refl term]
    | «continue» | suspended => rfl
  | monitor shape unparked =>
    cases shape with
    | reply value => simp [OwnView.identical, Answer.Shape.identical, Term.identical_refl]
    | wait waiting => cases waiting <;> simp [OwnView.identical, Answer.Shape.identical, Wait.identical, Term.identical_refl,
        Term.identicalList_refl _ fun term _ => Term.identical_refl term]
    | «continue» | suspended => simp [OwnView.identical, Answer.Shape.identical]
  | _ => simp [OwnView.identical]

private theorem handleViewIdentical_refl (view : Option (Option Term × Option Term)) :
    handleViewIdentical view view = true := by
  rcases view with _ | ⟨exits, resumed⟩
  · rfl
  · cases exits <;> cases resumed <;> simp [handleViewIdentical, optionIdentical, Term.identical_refl]

/-- The bits of `clock`'s frames for the persistent terms and their staged update. -/
private def tableBit : Nat := 17
private def stagedBit : Nat := 18
/-- The bit of an array of atomics or an ETS table, a field of its reference. -/
private def referencedBit : Nat := 19

/-- Two states agreeing on the persistent terms, the arrays of atomics, the ETS
tables and the timers that frames read. -/
private def SharedAgree (frames : List Frame) (state other : State) : Prop :=
  (readsOf frames clock tableBit = true → other.persistent.table = state.persistent.table) ∧
  (readsOf frames clock stagedBit = true → other.persistent.staged = state.persistent.staged) ∧
  (∀ reference, readsOf frames reference referencedBit = true →
    entryOf (·.reference) reference other.atomics = entryOf (·.reference) reference state.atomics) ∧
  (∀ reference, readsOf frames reference referencedBit = true →
    entryOf (·.reference) reference other.tables = entryOf (·.reference) reference state.tables) ∧
  (∀ reference, readsOf frames reference referencedBit = true →
    entryOf (·.reference) reference other.timers = entryOf (·.reference) reference state.timers)

/-- Two states agree on what frames read: the records the frames read exist in
both or neither, and agree on the fields read. -/

private def Agree (frames : List Frame) (state other : State) : Prop :=
  ∀ processId, (∃ bit, bit < 17 ∧ readsOf frames processId bit) →
    (other.record processId).isSome = (state.record processId).isSome ∧
    RecordSame (readsOf frames processId) (state.record processId) (other.record processId)

private theorem readsOf_of_mem {frames : List Frame} {entry : Frame} (mem : entry ∈ frames) {bit : Nat}
    (set : entry.2.1.testBit bit = true) : readsOf frames entry.1 bit :=
  List.any_eq_true.mpr ⟨entry, mem, by simp [set]⟩

private theorem Agree.alive {frames : List Frame} {state other : State} (agree : Agree frames state other)
    {entry : Frame} (mem : entry ∈ frames) (read : entry.2.1.testBit liveBit = true) :
    other.alive entry.1 = state.alive entry.1 := by
  have := (agree entry.1 ⟨liveBit, by decide, readsOf_of_mem mem read⟩).2.1 (readsOf_of_mem mem read)
  simp only [State.alive]
  cases found : state.record entry.1 <;> cases found' : other.record entry.1 <;>
    simp_all [liveOf]

private theorem Agree.get {frames : List Frame} {state other : State} (agree : Agree frames state other)
    {entry : Frame} (mem : entry ∈ frames) (part : Part) (read : entry.2.1.testBit part.bit = true) :
    (other.process entry.1).get part = (state.process entry.1).get part := by
  obtain ⟨exists', same⟩ := agree entry.1 ⟨part.bit, part.bit_lt, readsOf_of_mem mem read⟩
  simp only [State.process]
  cases found : state.record entry.1 <;> cases found' : other.record entry.1 <;> simp only [found, found'] at exists' ⊢ <;>
    first | rfl | (simp at exists'; done) | exact ((same.2 _ _ found found').2.2 part (readsOf_of_mem mem read)).symm

private theorem Agree.head {frames : List Frame} {state other : State} (agree : Agree frames state other)
    {entry : Frame} (mem : entry ∈ frames) (read : entry.2.1.testBit headBit = true) :
    (other.process entry.1).queue.head? = (state.process entry.1).queue.head? := by
  obtain ⟨exists', same⟩ := agree entry.1 ⟨headBit, by decide, readsOf_of_mem mem read⟩
  simp only [State.process]
  cases found : state.record entry.1 <;> cases found' : other.record entry.1 <;> simp only [found, found'] at exists' ⊢ <;>
    first | rfl | (simp at exists'; done) | exact ((same.2 _ _ found found').2.1 (readsOf_of_mem mem read)).symm

private theorem Agree.queue {frames : List Frame} {state other : State} (agree : Agree frames state other)
    {entry : Frame} (mem : entry ∈ frames) (read : entry.2.1.testBit tailBit = true) :
    (other.process entry.1).queue = (state.process entry.1).queue := by
  obtain ⟨exists', same⟩ := agree entry.1 ⟨tailBit, by decide, readsOf_of_mem mem read⟩
  simp only [State.process]
  cases found : state.record entry.1 <;> cases found' : other.record entry.1 <;> simp only [found, found'] at exists' ⊢ <;>
    first | rfl | (simp at exists'; done) | exact ((same.2 _ _ found found').1 (readsOf_of_mem mem read)).symm

private theorem Agree.mono {frames frames' : List Frame} {state other : State} (agree : Agree frames state other)
    (sub : ∀ entry ∈ frames', entry ∈ frames) : Agree frames' state other := by
  intro processId used
  obtain ⟨bit, lower, read⟩ := used
  obtain ⟨exists', same⟩ := agree processId ⟨bit, lower, readsOf_mono sub _ _ read⟩
  refine ⟨exists', fun read => same.1 (readsOf_mono sub _ _ read), fun process process' found found' => ?_⟩
  exact (same.2 process process' found found').mono (readsOf_mono sub processId)

/-- What the frames of sending read: the sender's parked monitor signal, and whether the target is alive. -/
private theorem enqueueFrames_live (state : State) (source target : PID) (signal : Signal) :
    ∃ entry ∈ state.enqueueFrames source target signal, entry.1 = target ∧ entry.2.1.testBit liveBit = true := by
  simp only [State.enqueueFrames, State.appendFrames]
  split <;> exact ⟨_, List.mem_cons_self, rfl, by dsimp only; decide⟩

private theorem sendFrames_reads (state : State) (source target : PID) (signal : Signal) :
    (∃ entry ∈ state.sendFrames source target signal, entry.1 = source ∧ entry.2.1.testBit 13 = true) ∧
    ∃ entry ∈ state.sendFrames source target signal, entry.1 = target ∧ entry.2.1.testBit liveBit = true := by
  obtain ⟨entry, mem, same, read⟩ := enqueueFrames_live state source target signal
  simp only [State.sendFrames]
  split
  · split
    · exact ⟨⟨_, List.mem_cons_self, rfl, by dsimp only; decide⟩,
        ⟨entry, List.mem_cons_of_mem _ (by simp [Kernel.append_eq, mem]), same, read⟩⟩
    · exact ⟨⟨_, List.mem_cons_self, rfl, by dsimp only; decide⟩, ⟨entry, List.mem_cons_of_mem _ mem, same, read⟩⟩
  · exact ⟨⟨_, List.mem_cons_self, rfl, by dsimp only; decide⟩, ⟨entry, List.mem_cons_of_mem _ mem, same, read⟩⟩

/-- Sending decides the same at a state agreeing on what its frames read. -/
private theorem State.sendEffect_agree {state other : State} {source target : PID} {signal : Signal}
    {frames : List Frame} (agree : Agree frames state other)
    (sub : ∀ entry ∈ state.sendFrames source target signal, entry ∈ frames) :
    other.sendEffect source target signal = state.sendEffect source target signal := by
  obtain ⟨⟨parkedEntry, parkedMem, parkedSame, parkedRead⟩, ⟨liveEntry, liveMem, liveSame, liveRead⟩⟩ :=
    sendFrames_reads state source target signal
  have parked := agree.get (sub _ parkedMem) .parked parkedRead
  have alive := agree.alive (sub _ liveMem) liveRead
  rw [parkedSame] at parked; rw [liveSame] at alive
  exact State.sendEffect_congr _ parked alive

/-- A confined own step reads the same view at a state agreeing on what its
frames read, with queued signals none of which are inert in either. -/
private theorem Task.ownView_agree {state other : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {processId : PID} {task : Task α} {frames : List Frame}
    (confined : Config.confined (.running state tasks finished false) (.own processId) = true)
    (lookup : Kernel.lookup processId tasks = some task)
    (found : task.ownFrames state processId = some frames) (agree : Agree frames state other)
    (shared : SharedAgree frames state other)
    (awaited : readsOf frames processId tailBit → readsOf frames processId liveBit →
      Kernel.any (other.process processId).queue (other.awaitedEntry processId) =
        Kernel.any (state.process processId).queue (state.awaitedEntry processId)) :
    task.ownView other processId = task.ownView state processId := by
  obtain ⟨computation, finish, wait, loop⟩ := task
  cases wait with
  | some => rfl
  | none =>
  simp only [Config.confined, lookup] at confined
  have head : ∀ {reads writes : Nat} {rest : List Frame}, frames = (processId, reads, writes) :: rest →
      (processId, reads, writes) ∈ frames := fun equal => equal ▸ List.mem_cons_self
  cases computation with
  | receive timeout select next =>
    simp only [Task.ownFrames] at found
    dsimp only at confined
    cases selected : selectMessage (select (state.view processId)) (state.process processId).mailbox with
    | some => simp [selected] at confined
    | none =>
      simp only [selected] at found
      -- Every frame of the receive reads the environment and the mailbox.
      have facts : ∀ {reads : Nat}, frames = [(processId, reads, 0)] → reads.testBit 3 = true →
          reads.testBit 4 = true → reads.testBit 2 = true →
          other.view processId = state.view processId ∧
            (other.process processId).mailbox = (state.process processId).mailbox := by
        intro reads equal pdict refCounter mailbox
        have inside : (processId, reads, 0) ∈ frames := by rw [equal]; exact List.mem_cons_self
        have samePdict := agree.get inside .pdict pdict
        have sameCounter := agree.get inside .refCounter refCounter
        have sameMailbox := agree.get inside .mailbox mailbox
        simp only [ProcessState.get] at samePdict sameCounter sameMailbox
        obtain ⟨samePdict, sameRecorded⟩ := Prod.ext_iff.mp samePdict
        exact ⟨by simp [State.view, sameCounter]; exact ⟨samePdict, sameRecorded⟩,
          congrArg (fun pair : List Mail × Bool => pair.1) sameMailbox⟩
      have parkedNone : timeout = .finite → (state.process processId).parked = none := by
        rintro rfl; simp [selected] at confined; simp_all
      cases timeout with
      | infinity | loop =>
        simp only [Option.some.injEq] at found
        obtain ⟨view, mailbox⟩ := facts found.symm (by decide) (by decide) (by decide)
        simp only [Task.ownView, view, mailbox]
      | _ =>
        (try simp only [parkedNone rfl] at found)
        simp only [Option.some.injEq] at found
        obtain ⟨view, mailbox⟩ := facts found.symm (by decide) (by decide) (by decide)
        have tail : readsOf frames processId tailBit := by
          rw [← found]; simp [readsOf]; decide
        have live : readsOf frames processId liveBit := by
          rw [← found]; simp [readsOf]; decide
        simp only [Task.ownView, view, mailbox, awaited tail live]
  | request query next =>
    have counter : ∀ {reads writes : Nat} {rest : List Frame}, frames = (processId, reads, writes) :: rest →
        reads.testBit 4 = true → (other.process processId).refCounter = (state.process processId).refCounter :=
      fun equal set => agree.get (head equal) .refCounter set
    cases query with
    | persistentGet key =>
      simp only [Task.ownFrames, State.fusedSend, State.requestFrames, Option.some.injEq] at found
      have table := shared.1 (by rw [← found]; exact readsOf_head _ _ _ _ _ (by decide))
      simp only [Task.ownView, State.request, PersistentTerms.lookup, table, Answer.shape]
    | persistentPut | persistentErase =>
      simp only [Task.ownFrames, State.fusedSend, State.requestFrames, Option.some.injEq] at found
      have table := shared.1 (by rw [← found]; exact readsOf_head _ _ _ _ _ (by decide))
      have staged := shared.2.1 (by rw [← found]; exact readsOf_head _ _ _ _ _ (by decide))
      simp only [Task.ownView, State.request, PersistentTerms.lookup, State.stage, table, staged]
      repeat' split
      all_goals rfl
    | persistentAwait =>
      simp only [Task.ownFrames, State.fusedSend, State.requestFrames, Option.some.injEq] at found
      have staged := shared.2.1 (by rw [← found]; exact readsOf_head _ _ _ _ _ (by decide))
      simp only [Task.ownView, State.request, staged]
      repeat' split
      all_goals rfl
    | monitor target alias =>
      -- Its first frame reads the reference counter and the parked monitor signal.
      have headOf : ∃ reads writes rest, frames = (processId, reads, writes) :: rest ∧
          reads.testBit 4 = true ∧ reads.testBit 13 = true := by
        simp only [Task.ownFrames] at found
        split at found
        · simp only [State.requestFrames, Option.map_eq_some_iff] at found
          obtain ⟨frames', found', rfl⟩ := found
          split at found' <;> simp only [Option.some.injEq] at found' <;> subst found' <;>
            exact ⟨_, _, _, rfl, by decide, by decide⟩
        · simp only [State.requestFrames] at found
          split at found <;> simp only [Option.some.injEq] at found <;> subst found <;>
            exact ⟨_, _, _, rfl, by decide, by decide⟩
      obtain ⟨reads, writes, rest, equal, readsCounter, readsParked⟩ := headOf
      have same := counter equal readsCounter
      have parked := agree.get (head equal) .parked readsParked
      simp only [ProcessState.get] at parked
      simp only [Task.ownView, State.request, State.allocate, same, parked]
      split <;> rfl
    | demonitor reference flush info =>
      simp at confined
    | startTimer destination message duration =>
      simp only [Task.ownFrames, State.fusedSend, State.requestFrames, Option.some.injEq] at found
      have same := counter found.symm (by decide)
      simp only [Task.ownView, State.request, State.allocate, same]
      split <;> simp [Answer.shape]
    | atomicsNew signed size =>
      simp only [Task.ownFrames, State.fusedSend, State.requestFrames, Option.some.injEq] at found
      have same := counter found.symm (by decide)
      simp only [Task.ownView, State.request, State.allocate, same, Answer.shape]
    | atomics reference op =>
      simp only [Task.ownFrames, State.fusedSend, State.requestFrames, Option.some.injEq] at found
      have array := shared.2.2.1 reference (by rw [← found]; exact readsOf_head _ _ _ _ _ (by decide))
      simp only [entryOf] at array
      simp only [Task.ownView, State.request, array]
      split
      · split <;> rfl
      · rfl
    | etsNew name type access heir =>
      simp only [Task.ownFrames, State.fusedSend, State.requestFrames, Option.some.injEq] at found
      have same := counter found.symm (by decide)
      simp only [Task.ownView, State.request, State.allocate, same, Answer.shape]
    | ets reference op =>
      simp only [Task.ownFrames, State.fusedSend, State.requestFrames, Option.some.injEq] at found
      have table := shared.2.2.2.1 reference (by rw [← found]; exact readsOf_head _ _ _ _ _ (by decide))
      simp only [entryOf] at table
      simp only [Task.ownView, State.request, table]
      repeat' split
      all_goals rfl
    | cancelTimer reference =>
      simp only [Task.ownFrames, State.fusedSend, State.requestFrames, Option.some.injEq] at found
      have same := agree.get (head found.symm) .cancels (by dsimp only [Part.bit]; decide)
      simp only [ProcessState.get] at same
      have timer := shared.2.2.2.2 reference
        (readsOf_of_mem (entry := (reference, Field.referenced, Field.referenced)) (by rw [← found]; simp)
          (show Field.referenced.testBit referencedBit = true by decide))
      simp only [entryOf] at timer
      simp only [Task.ownView, same, timer]
    | alive target =>
      simp only [Task.ownFrames, State.fusedSend, State.requestFrames] at found
      simp only [Task.ownView, State.request]
      by_cases self : target = processId
      · subst self; simp [Answer.shape]
      · have differ : (target == processId) = false := by simpa using self
        simp only [differ, self, Bool.false_eq_true, ↓reduceIte] at found ⊢
        have alive : other.alive target = state.alive target := by
          split at found
          · rename_i targetAlive
            simp only [State.enqueueFrames, targetAlive, ↓reduceIte, State.appendFrames, Option.some.injEq] at found
            exact agree.alive (entry := (target, Field.live, Field.queueTail))
              (by rw [← found]; exact List.mem_cons_self) (by dsimp only; decide)
          · simp only [Option.some.injEq] at found
            exact agree.alive (entry := (target, Field.live, 0)) (by rw [← found]; exact List.mem_cons_self)
              (by dsimp only; decide)
        rw [alive]
        split <;> simp [Answer.shape]
    | processInfo target =>
      simp only [Task.ownFrames, State.fusedSend, State.requestFrames] at found
      simp only [Task.ownView, State.request]
      by_cases self : target = processId
      · subst self; simp [Answer.shape]
      · have differ : (target == processId) = false := by simpa using self
        simp only [differ, self, Bool.false_eq_true, ↓reduceIte] at found ⊢
        have alive : other.alive target = state.alive target := by
          split at found
          · rename_i targetAlive
            simp only [State.enqueueFrames, targetAlive, ↓reduceIte, State.appendFrames, Option.some.injEq] at found
            exact agree.alive (entry := (target, Field.live, Field.queueTail))
              (by rw [← found]; exact List.mem_cons_self) (by dsimp only; decide)
          · simp only [Option.some.injEq] at found
            exact agree.alive (entry := (target, Field.live, 0)) (by rw [← found]; exact List.mem_cons_self)
              (by dsimp only; decide)
        rw [alive]
        split <;> simp [Answer.shape]
    | sendAlias alias message => rfl
    | _ => simp at confined
  | _ => first | rfl | simp at confined

/-! ### Termination decided by what its frames read -/

/-- Removing a target from the links a process that ended has left to signal. -/
private def exitingWithout (target : PID) (process : ProcessState) : ProcessState :=
  { process with exiting := process.exiting.map fun (exiting : Exiting) =>
    { exiting with links := Kernel.filter (· != target) exiting.links } }

/-- Removing the link to a process that ended, applying its exit as it is sent. -/
private def linkRemoved (processId : PID) (process : ProcessState) : ProcessState :=
  { process with
    links := Kernel.filter (·.1 != processId) process.links
    eagerExits := insertPid processId process.eagerExits }

/-- A link exit of a process that ended, decided by whether it is applied as it is sent. -/
private theorem State.eagerExitEffect_eq (state : State) (processId target : PID) (reason : Term)
    (ended : state.alive processId = false) :
    State.eagerExitEffect processId reason state target =
      if state.eagerLink processId target reason then
        (Effect.modify processId (exitingWithout target)).andThen (.modify target (linkRemoved processId))
      else {} := by
  unfold State.eagerExitEffect
  split
  · rename_i eager
    have differ : target ≠ processId := fun same => by
      subst same; simp [State.eagerLink, ended] at eager
    have still : (state.modify processId (exitingWithout target)).eagerLink processId target reason = true := by
      have alive : (state.modify processId (exitingWithout target)).alive target = state.alive target :=
        State.alive_modify _ _ _ _ fun process => by simp only [exitingWithout]; cases process.exiting <;> rfl
      simp only [State.eagerLink, alive, State.process_modify_other _ _ differ] at eager ⊢
      exact eager
    have link : (state.modify processId (exitingWithout target)).linkExitEffect processId target reason =
        .modify target (linkRemoved processId) := by
      unfold State.linkExitEffect; rw [still]; rfl
    exact congrArg _ link
  · rfl

/-- Whether a link exit is applied as it is sent reads only liveness, trapping and queues. -/
private theorem State.eagerLink_modify (state : State) (changed processId target : PID) (reason : Term)
    (change : ProcessState → ProcessState)
    (live : ∀ process, (change process).exiting.isSome = process.exiting.isSome)
    (trap : ∀ process, (change process).trapExit = process.trapExit)
    (queue : ∀ process, (change process).queue = process.queue) :
    (state.modify changed change).eagerLink processId target reason = state.eagerLink processId target reason := by
  have trap' := State.process_modify_keeps (state := state) (processId := changed) (other := target)
    (get := (·.trapExit)) trap
  have queue' := State.process_modify_keeps (state := state) (processId := changed) (other := target)
    (get := (·.queue)) queue
  simp only [State.eagerLink, State.alive_modify _ _ _ _ live]
  try simp only at trap' queue'
  rw [trap', queue']

/-- Whether a link exit is applied as it is sent, which other link exits of
the same process that ended do not change. -/
private theorem State.eagerLink_exit (state : State) (processId target other : PID) (reason : Term)
    (ended : state.alive processId = false) :
    (if state.eagerLink processId target reason then
        (state.modify processId (exitingWithout target)).linkExit processId target reason
      else state).eagerLink processId other reason = state.eagerLink processId other reason := by
  split
  · rename_i eager
    have differ : target ≠ processId := fun same => by
      subst same; simp [State.eagerLink, ended] at eager
    unfold State.linkExit
    have still : (state.modify processId (exitingWithout target)).eagerLink processId target reason = true := by
      have alive : (state.modify processId (exitingWithout target)).alive target = state.alive target :=
        State.alive_modify _ _ _ _ fun process => by simp only [exitingWithout]; cases process.exiting <;> rfl
      simp only [State.eagerLink, alive, State.process_modify_other _ _ differ] at eager ⊢
      exact eager
    rw [still]
    simp only [↓reduceIte]
    refine (State.eagerLink_modify _ _ _ _ _ _ ?_ ?_ ?_).trans (State.eagerLink_modify _ _ _ _ _ _ ?_ ?_ ?_) <;>
      intro process <;> first | rfl | (simp only [exitingWithout]; cases process.exiting <;> rfl)
  · rfl

/-- A link exit of a process that ended, applied as it is sent, as `State.terminate` folds them. -/
private def State.eagerExit (processId : PID) (reason : Term) (state : State) (target : PID) : State :=
  if state.eagerLink processId target reason then
    (state.modify processId (exitingWithout target)).linkExit processId target reason
  else state

private theorem State.alive_eagerExit (state : State) (processId target other : PID) (reason : Term) :
    (State.eagerExit processId reason state target).alive other = state.alive other := by
  unfold State.eagerExit
  split
  · unfold State.linkExit
    split
    · refine (State.alive_modify _ _ _ _ ?_).trans (State.alive_modify _ _ _ _ ?_) <;> intro process
      · rfl
      · simp only [exitingWithout]; cases process.exiting <;> rfl
    · refine (State.alive_send _ _ _ _ _).trans (State.alive_modify _ _ _ _ ?_)
      intro process; simp only [exitingWithout]; cases process.exiting <;> rfl
  · rfl

/-- The link exits of a process that ended, each decided as at the start. -/
private def eagerChain (processId : PID) (eager : PID → Bool) : List PID → Effect
  | [] => {}
  | target :: rest =>
      (if eager target then
        (Effect.modify processId (exitingWithout target)).andThen (.modify target (linkRemoved processId))
      else {}).andThen (eagerChain processId eager rest)

private theorem chainEffect_eagerExit (processId : PID) (reason : Term) :
    ∀ (targets : List PID) (state : State), state.alive processId = false →
      chainEffect (State.eagerExit processId reason) (State.eagerExitEffect processId reason) state targets =
        eagerChain processId (fun target => state.eagerLink processId target reason) targets
  | [], _, _ => rfl
  | target :: rest, state, ended => by
    simp only [chainEffect, eagerChain]
    rw [State.eagerExitEffect_eq state processId target reason ended,
      chainEffect_eagerExit processId reason rest _ ((State.alive_eagerExit _ _ _ _ _).trans ended)]
    congr 2
    funext other
    exact State.eagerLink_exit state processId target other reason ended

private theorem eagerChain_congr {processId : PID} {eager eager' : PID → Bool} :
    ∀ {targets : List PID}, (∀ target ∈ targets, eager' target = eager target) →
      eagerChain processId eager' targets = eagerChain processId eager targets
  | [], _ => rfl
  | target :: rest, same => by
    simp only [eagerChain, same target List.mem_cons_self,
      eagerChain_congr fun target mem => same target (List.mem_cons_of_mem _ mem)]

/-- A process ending decides the same at a state where its record, whether a
timer is to it, and whether each link exit is applied as it is sent are the same. -/
private theorem State.terminateEffect_congr {state other : State} {processId : PID} {reason : Term}
    (process : other.process processId = state.process processId)
    (timed : Kernel.any other.timers (·.destination == processId) = Kernel.any state.timers (·.destination == processId))
    (eager : ∀ target, (target, none) ∈ (state.process processId).links → target ≠ processId →
      other.eagerLink processId target reason = state.eagerLink processId target reason) :
    other.terminateEffect processId reason = state.terminateEffect processId reason := by
  -- The link exits are decided once the process ended, which changes only its own record.
  have ended : ∀ (state : State) (timers : List Timer) (tables : List Table) (record : ProcessState),
      record.exiting.isSome → ∀ target, ({ state with timers, tables }.set processId record).eagerLink processId target
        reason = if target = processId then false else state.eagerLink processId target reason := by
    intro state timers tables record exiting target
    split
    · rename_i same; subst same
      simp only [State.eagerLink, State.alive, State.record_set, ↓reduceIte]
      cases equal : record.exiting <;> simp_all
    · rename_i differ
      simp only [State.eagerLink, State.alive, State.process, State.record_set, differ, ↓reduceIte]
      rfl
  unfold State.terminateEffect State.dropOwnedEffect
  dsimp only
  rw [process, timed]
  erw [chainEffect_eagerExit processId reason _ _ (by simp [State.alive, State.record_set]),
    chainEffect_eagerExit processId reason _ _ (by simp [State.alive, State.record_set])]
  congr 1
  refine eagerChain_congr fun target mem => ?_
  rw [ended _ _ _ _ rfl, ended _ _ _ _ rfl]
  split
  · rfl
  · rename_i differ
    have linked : (target, none) ∈ (state.process processId).links := by
      rcases mem_eagerTargets mem with none | linked
      · simp at none
      · exact linked
    exact eager target linked differ

/-- A record agreeing on every field, its queue included, is the same record. -/
private theorem Agree.process {frames : List Frame} {state other : State} (agree : Agree frames state other)
    {entry : Frame} (mem : entry ∈ frames) (all : entry.2.1 = Field.all) :
    other.process entry.1 = state.process entry.1 := by
  refine ProcessState.ext_get (agree.queue mem (by rw [all]; decide)) fun part => agree.get mem part ?_
  rw [all]; exact all_testBit part.bit_lt

/-- What a confined process ending has, from its confinement: no timer to it and no table. -/
private theorem Config.confined_owns {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {processId : PID} {β : Type} {computation : Result β}
    {finish : Except Exception β → Option (Except Exception α)} {loop : Loop β}
    (lookup : Kernel.lookup processId tasks = some ⟨computation, finish, none, loop⟩)
    (confined : Config.confined (.running state tasks finished false) (.own processId) = true)
    (ends : ⟨computation, finish, none, loop⟩ = (⟨computation, finish, none, loop⟩ : Task α) ∧
      ((∃ value, computation = .ok value) ∨ ∃ exception, computation = .error exception)) :
    Kernel.any state.timers (·.destination == processId) = false ∧
      Kernel.any state.tables (·.owner == processId) = false := by
  simp only [Config.confined, lookup, Bool.and_eq_true] at confined
  rcases ends.2 with ⟨value, rfl⟩ | ⟨exception, rfl⟩
  · have leaves := confined.2
    simp only [Bool.and_eq_true, Bool.not_eq_true', State.owns, Bool.or_eq_false_iff] at leaves
    exact leaves.2
  · cases exception with
    | exhausted => simp at confined
    | _ =>
      have leaves := confined.2
      simp only [Bool.and_eq_true, Bool.not_eq_true', State.owns, Bool.or_eq_false_iff] at leaves
      exact leaves.2

/-- A confined phase is of a process that ended. -/
private theorem Config.confined_phase {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {processId : PID}
    (confined : Config.confined (.running state tasks finished false) (.phase processId) = true) :
    (state.process processId).exiting ≠ none := by
  intro live
  simp [Config.confined, live] at confined

/-- A monitor of another process, with no monitor signal parked, parks its
signal and keeps which processes are alive. -/
private theorem State.request_monitor_parks {state replied : State} {processId target : PID} {alias : Bool}
    {next : Term → Result β} {value : Term} (other : target ≠ processId)
    (unparked : (state.process processId).parked = none) (recorded : (state.record processId).isSome = true)
    (found : state.request processId next (.monitor target alias) = .reply value replied) :
    (replied.process processId).parked =
        some (target, Kernel.append processId [(state.process processId).refCounter + 1]) ∧
      (∀ pid, replied.alive pid = state.alive pid) ∧ replied.parkedMonitored processId = true := by
  simp only [State.request, State.allocate, other, ↓reduceIte, Answer.reply.injEq] at found
  obtain ⟨-, rfl⟩ := found
  have keep : ((state.modify processId fun process => { process with refCounter := process.refCounter + 1 }).process
      processId).parked = none :=
    (State.process_modify_keeps (change := fun process => { process with refCounter := process.refCounter + 1 })
      (get := (·.parked)) fun _ => rfl).trans unparked
  simp only [State.unpark, keep]
  obtain ⟨process, recorded⟩ := Option.isSome_iff_exists.mp recorded
  refine ⟨?_, fun pid => (State.alive_modify _ _ _ _ (by intro; rfl)).trans
    (State.alive_modify _ _ _ _ (by intro; rfl)), ?_⟩
  · simp [State.modify, State.process, State.record_set, recorded]
  · simp [State.parkedMonitored, State.modify, State.process, State.record_set, recorded, Kernel.any_eq,
      Kernel.append_eq]

/-- A monitor taken with the send after it is within the monitor's frame and
those of queueing its signal and the message. -/
private theorem Effect.InFrames.fusedStep {state replied : State} {processId target : PID} {alias : Bool}
    {next : Term → Result β} {value message : Term} (other : target ≠ processId)
    (unparked : (state.process processId).parked = none) (recorded : (state.record processId).isSome = true)
    (found : state.request processId next (.monitor target alias) = .reply value replied) :
    ((state.requestEffect processId (.monitor target alias)).andThen
      (replied.sendEffect processId target (.message message))).InFrames
      (Kernel.append [(processId, Field.refCounter ||| Field.parked ||| Field.monitoring ||| Field.aliases,
          Field.refCounter ||| Field.parked ||| Field.monitoring ||| Field.aliases)]
        (Kernel.append (state.enqueueFrames processId target
            (.monitor (Kernel.append processId [(state.process processId).refCounter + 1])))
          (state.enqueueFrames processId target (.message message)))) state := by
  have parks := State.request_monitor_parks other unparked recorded found
  have realizes : Realizes (state.requestEffect processId (.monitor target alias)) state replied := by
    simpa [found, Answer.state] using Realizes.request state processId next (.monitor target alias)
  have first := Effect.InFrames.monitorStep state processId target alias other
  simp only [unparked] at first
  have second := (Effect.InFrames.send replied processId target (.message message)).congr
    fun pid => (Effect.record_apply _ _ _).trans (realizes.record pid).symm
  have sent : replied.sendFrames processId target (.message message) =
      (processId, Field.parked, Field.parked) :: Kernel.append (state.enqueueFrames processId target
        (.monitor (Kernel.append processId [(state.process processId).refCounter + 1])))
        (state.enqueueFrames processId target (.message message)) := by
    simp only [State.sendFrames, parks.1, beq_self_eq_true, ↓reduceIte,
      State.enqueueFrames_congr _ (parks.2.1 target)]
  rw [sent] at second
  have quietHead : ∀ entry ∈ [(processId, Field.refCounter ||| Field.parked ||| Field.monitoring ||| Field.aliases,
      Field.refCounter ||| Field.parked ||| Field.monitoring ||| Field.aliases)],
      entry.2.1.testBit headBit = false ∧ entry.2.1.testBit tailBit = false ∧ entry.2.2.testBit headBit = false := by
    intro entry mem; simp only [List.mem_singleton] at mem; subst mem; dsimp only; decide
  have quietSent : ∀ entry ∈ (processId, Field.parked, Field.parked) :: Kernel.append (state.enqueueFrames processId
      target (.monitor (Kernel.append processId [(state.process processId).refCounter + 1])))
      (state.enqueueFrames processId target (.message message)),
      entry.2.1.testBit headBit = false ∧ entry.2.1.testBit tailBit = false ∧ entry.2.2.testBit headBit = false := by
    intro entry mem
    simp only [List.mem_cons, Kernel.append_eq, List.mem_append] at mem
    rcases mem with rfl | mem | mem
    · dsimp only; decide
    · exact enqueueFrames_quiet mem
    · exact enqueueFrames_quiet mem
  have total := first.andThen second
    (WellFramed.quiet fun entry mem => by
      rcases List.mem_append.mp mem with mem | mem
      · exact quietHead entry mem
      · exact quietSent entry mem)
    (fun pid _ written => (noPop (fun entry mem => (quietHead entry mem).2.2) pid written).elim)
    (fun pid written _ => (noPop (fun entry mem => (quietHead entry mem).2.2) pid written).elim)
    (fun pid _ written => (noPop (fun entry mem => (quietSent entry mem).2.2) pid written).elim)
  have head : (processId, Field.refCounter ||| Field.parked ||| Field.monitoring ||| Field.aliases,
      Field.refCounter ||| Field.parked ||| Field.monitoring ||| Field.aliases) ∈
      Kernel.append [(processId, Field.refCounter ||| Field.parked ||| Field.monitoring ||| Field.aliases,
          Field.refCounter ||| Field.parked ||| Field.monitoring ||| Field.aliases)]
        (Kernel.append (state.enqueueFrames processId target
            (.monitor (Kernel.append processId [(state.process processId).refCounter + 1])))
          (state.enqueueFrames processId target (.message message))) := by
    simp [Kernel.append_eq]
  refine total.cover (fun entry mem bit => ?_) (WellFramed.quiet fun entry mem => ?_)
  · simp only [List.mem_append, List.mem_cons, Kernel.append_eq, List.not_mem_nil,
      false_or, or_assoc] at mem
    rcases mem with rfl | rfl | mem | mem
    · exact ⟨fun set => ⟨_, head, rfl, set⟩, fun set => ⟨_, head, rfl, set⟩⟩
    · exact ⟨fun set => ⟨_, head, rfl, by dsimp only at set ⊢; mask_bits⟩,
        fun set => ⟨_, head, rfl, by dsimp only at set ⊢; mask_bits⟩⟩
    · have inside : entry ∈ Kernel.append [(processId, Field.refCounter ||| Field.parked ||| Field.monitoring |||
          Field.aliases, Field.refCounter ||| Field.parked ||| Field.monitoring ||| Field.aliases)]
          (Kernel.append (state.enqueueFrames processId target
            (.monitor (Kernel.append processId [(state.process processId).refCounter + 1])))
          (state.enqueueFrames processId target (.message message))) := by
        simp only [Kernel.append_eq, List.mem_append] at mem ⊢; exact .inr (.inl mem)
      exact ⟨fun set => ⟨entry, inside, rfl, set⟩, fun set => ⟨entry, inside, rfl, set⟩⟩
    · have inside : entry ∈ Kernel.append [(processId, Field.refCounter ||| Field.parked ||| Field.monitoring |||
          Field.aliases, Field.refCounter ||| Field.parked ||| Field.monitoring ||| Field.aliases)]
          (Kernel.append (state.enqueueFrames processId target
            (.monitor (Kernel.append processId [(state.process processId).refCounter + 1])))
          (state.enqueueFrames processId target (.message message))) := by
        simp only [Kernel.append_eq, List.mem_append] at mem ⊢; exact .inr (.inr mem)
      exact ⟨fun set => ⟨entry, inside, rfl, set⟩, fun set => ⟨entry, inside, rfl, set⟩⟩
  · simp only [Kernel.append_eq, List.mem_append, List.mem_singleton] at mem
    rcases mem with rfl | mem | mem
    · dsimp only; decide
    · exact enqueueFrames_quiet mem
    · exact enqueueFrames_quiet mem

/-- A confined own step has the same effect at a state agreeing on what its
frames read, where the process is alike alive, and where, when it ends, no
timer is to it if none was and each of its link exits is applied as it is sent
alike. -/
private theorem Task.ownEffect_agree {state other : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {processId : PID} {task : Task α} {frames : List Frame}
    (confined : Config.confined (.running state tasks finished false) (.own processId) = true)
    (lookup : Kernel.lookup processId tasks = some task)
    (found : task.ownFrames state processId = some frames) (agree : Agree frames state other)
    (shared : SharedAgree frames state other)
    (timedTo : state.endFrames processId = frames →
      Kernel.any state.timers (·.destination == processId) = false →
        Kernel.any other.timers (·.destination == processId) = false)
    (ownedTo : state.endFrames processId = frames →
      Kernel.any state.tables (·.owner == processId) = false →
        Kernel.any other.tables (·.owner == processId) = false)
    (eager : state.endFrames processId = frames → ∀ target reason,
      (target, none) ∈ (state.process processId).links → target ≠ processId →
      other.eagerLink processId target reason = state.eagerLink processId target reason) :
    task.ownEffect other processId = task.ownEffect state processId := by
  obtain ⟨computation, finish, wait, loop⟩ := task
  cases wait with
  | some => rfl
  | none =>
  have confined₀ := confined
  simp only [Config.confined, lookup] at confined
  have head : ∀ {reads writes : Nat} {rest : List Frame}, frames = (processId, reads, writes) :: rest →
      (processId, reads, writes) ∈ frames := fun equal => equal ▸ List.mem_cons_self
  have ending : ∀ reason, Kernel.any state.timers (·.destination == processId) = false →
      Kernel.any state.tables (·.owner == processId) = false →
      state.endFrames processId = frames →
      other.endEffect processId reason = state.endEffect processId reason := by
    intro reason none unowned equal
    have inside : (processId, Field.all, Field.all) ∈ frames := by
      rw [show frames = (state.endFrames processId) by rw [equal], endFrames_eq]; exact List.mem_cons_self
    have same := agree.process inside rfl
    simp only [State.endEffect]
    rw [State.stopEffect_unowned reason unowned, State.stopEffect_unowned reason (ownedTo equal unowned)]
    rw [State.terminateEffect_congr same (by rw [timedTo equal none, none]) fun target linked differ =>
      eager equal target reason linked differ]
    simp only at same
    rw [same]
  cases computation with
  | ok =>
    simp only [Task.ownFrames, Option.some.injEq] at found
    exact ending _ (Config.confined_owns lookup confined₀ ⟨rfl, .inl ⟨_, rfl⟩⟩).1
      (Config.confined_owns lookup confined₀ ⟨rfl, .inl ⟨_, rfl⟩⟩).2 found
  | error exception =>
    cases exception with
    | exhausted => simp at confined
    | _ =>
      simp only [Task.ownFrames, Option.some.injEq] at found
      exact ending _ (Config.confined_owns lookup confined₀ ⟨rfl, .inr ⟨_, rfl⟩⟩).1
        (Config.confined_owns lookup confined₀ ⟨rfl, .inr ⟨_, rfl⟩⟩).2 found
  | send destination message =>
    simp only [Task.ownFrames, Option.some.injEq] at found
    exact State.sendEffect_agree agree fun entry mem => found ▸ mem
  | receive timeout select next =>
    simp only [Task.ownFrames] at found
    dsimp only at confined
    cases selected : selectMessage (select (state.view processId)) (state.process processId).mailbox with
    | some => simp [selected] at confined
    | none =>
      simp only [selected] at found
      have facts : ∀ {reads : Nat}, frames = [(processId, reads, 0)] → reads.testBit 3 = true →
          reads.testBit 4 = true → reads.testBit 2 = true →
          other.view processId = state.view processId ∧
            (other.process processId).mailbox = (state.process processId).mailbox := by
        intro reads equal pdict refCounter mailbox
        have inside : (processId, reads, 0) ∈ frames := by rw [equal]; exact List.mem_cons_self
        have samePdict := agree.get inside .pdict pdict
        have sameCounter := agree.get inside .refCounter refCounter
        have sameMailbox := agree.get inside .mailbox mailbox
        simp only [ProcessState.get] at samePdict sameCounter sameMailbox
        obtain ⟨samePdict, sameRecorded⟩ := Prod.ext_iff.mp samePdict
        exact ⟨by simp [State.view, sameCounter]; exact ⟨samePdict, sameRecorded⟩,
          congrArg (fun pair : List Mail × Bool => pair.1) sameMailbox⟩
      have parkedNone : timeout = .finite → (state.process processId).parked = none := by
        rintro rfl; simp [selected] at confined; simp_all
      have same : other.view processId = state.view processId ∧
          (other.process processId).mailbox = (state.process processId).mailbox := by
        cases timeout <;> (try simp only [parkedNone rfl] at found) <;> simp only [Option.some.injEq] at found <;>
          exact facts found.symm (by decide) (by decide) (by decide)
      simp only [Task.ownEffect, same.1, same.2, selected]
      cases timeout with
      | finite =>
        simp only [parkedNone rfl, Option.some.injEq] at found
        subst found
        have parkedSame := agree.get List.mem_cons_self .parked (by dsimp only; decide)
        simp only [ProcessState.get] at parkedSame
        simp [State.unparkEffect, parkedSame, parkedNone rfl]
      | _ => rfl
  | request query next =>
    have counter : ∀ {reads writes : Nat} {rest : List Frame}, frames = (processId, reads, writes) :: rest →
        reads.testBit 4 = true → (other.process processId).refCounter = (state.process processId).refCounter :=
      fun equal set => agree.get (head equal) .refCounter set
    cases query with
    | persistentGet | persistentAwait => rfl
    | persistentPut | persistentErase =>
      simp only [Task.ownFrames, State.fusedSend, State.requestFrames, Option.some.injEq] at found
      have table := shared.1 (by rw [← found]; exact readsOf_head _ _ _ _ _ (by decide))
      have staged := shared.2.1 (by rw [← found]; exact readsOf_head _ _ _ _ _ (by decide))
      have unparked : (state.process processId).parked = none := by simp at confined; exact confined.2
      have parked := agree.get (entry := (processId, Field.parked, 0)) (by rw [← found]; simp) .parked
        (by dsimp only [Part.bit]; decide)
      simp only [ProcessState.get] at parked
      simp only [Task.ownEffect, State.fusedSend, State.requestEffect, PersistentTerms.lookup, table, staged, stageEffect,
        State.unparkEffect, parked, unparked]
    | monitor target alias =>
      -- Monitoring alone decides the same at a state agreeing on what its frames read.
      have requested : ∀ base, state.requestFrames processId (.monitor target alias) = some base →
          (∀ entry ∈ base, entry ∈ frames) →
          other.requestEffect processId (.monitor target alias) = state.requestEffect processId (.monitor target alias) := by
        intro base found sub
        simp only [State.requestFrames] at found
        simp only [State.requestEffect, State.allocate]
        by_cases self : target = processId
        · subst self
          simp only [↓reduceIte]
        · have differ : (target == processId) = false := by simpa using self
          simp only [differ, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at found
          subst found
          have same := agree.get (sub _ List.mem_cons_self) .refCounter (by dsimp only [Part.bit]; decide)
          have parked := agree.get (sub _ List.mem_cons_self) .parked (by dsimp only [Part.bit]; decide)
          simp only [ProcessState.get] at same parked
          simp only [self, ↓reduceIte, same]
          -- Allocating keeps the parked monitor signal, and whether its target is alive.
          let allocate := fun process : ProcessState => { process with refCounter := process.refCounter + 1 }
          have unparked : (other.modify processId allocate).unparkEffect processId =
              (state.modify processId allocate).unparkEffect processId := by
            refine State.unparkEffect_congr ?_ fun parkedTarget reference found' => ?_
            · exact (State.process_modify_keeps (change := allocate) (get := (·.parked)) fun _ => rfl).trans
                (parked.trans (State.process_modify_keeps (change := allocate) (get := (·.parked)) fun _ => rfl).symm)
            · rw [State.process_modify_keeps (state := state) (change := allocate) (get := (·.parked))
                (fun _ => rfl)] at found'
              have inside : ∃ entry ∈ frames, entry.1 = parkedTarget ∧ entry.2.1.testBit liveBit = true := by
                obtain ⟨entry, mem, same, read⟩ := enqueueFrames_live state processId parkedTarget (.monitor reference)
                refine ⟨entry, sub _ ?_, same, read⟩
                simp only [found']; exact List.mem_cons_of_mem _ mem
              obtain ⟨entry, mem, sameTarget, read⟩ := inside
              have alive := agree.alive mem read
              rw [sameTarget] at alive
              refine (State.alive_modify _ _ _ _ ?_).trans ((State.alive_modify _ _ _ _ ?_).trans
                (alive.trans ((State.alive_modify _ _ _ _ ?_).trans (State.alive_modify _ _ _ _ ?_)).symm)) <;>
                intro process <;> rfl
          rw [unparked]
      -- Its first frame reads the reference counter and the parked monitor signal.
      have headOf : ∃ reads writes rest, frames = (processId, reads, writes) :: rest ∧
          reads.testBit 4 = true ∧ reads.testBit 13 = true := by
        simp only [Task.ownFrames] at found
        split at found
        · simp only [State.requestFrames, Option.map_eq_some_iff] at found
          obtain ⟨frames', found', rfl⟩ := found
          split at found' <;> simp only [Option.some.injEq] at found' <;> subst found' <;>
            exact ⟨_, _, _, rfl, by decide, by decide⟩
        · simp only [State.requestFrames] at found
          split at found <;> simp only [Option.some.injEq] at found <;> subst found <;>
            exact ⟨_, _, _, rfl, by decide, by decide⟩
      obtain ⟨reads, writes, rest, equal, readsCounter, readsParked⟩ := headOf
      have same := counter equal readsCounter
      have parked := agree.get (head equal) .parked readsParked
      have recorded := (agree processId ⟨13, by decide, readsOf_of_mem (head equal) readsParked⟩).1
      simp only [ProcessState.get] at parked
      have unparked : (other.process processId).parked.isNone = (state.process processId).parked.isNone := by
        rw [parked]
      simp only [Task.ownFrames] at found
      simp only [Task.ownEffect, same, State.fusedSend_congr unparked]
      split at found
      · rename_i alias' target' message rest' fused
        obtain ⟨queryEq, -, differ, unparkedState⟩ := State.fusedSend_eq_some fused
        simp only [Request.monitor.injEq] at queryEq
        obtain ⟨rfl, rfl⟩ := queryEq
        simp only [Option.map_eq_some_iff] at found
        obtain ⟨base, found, rfl⟩ := found
        rw [requested base found fun entry mem => by simp [Kernel.append_eq, mem]]
        simp only [fused]
        obtain ⟨repliedOther, foundOther⟩ := State.request_monitor other processId next target alias
        obtain ⟨repliedState, foundState⟩ := State.request_monitor state processId next target alias
        rw [foundOther, foundState]
        have alive := confined₀
        simp only [Config.confined, lookup, Bool.and_eq_true] at alive
        have recordedState : (state.record processId).isSome = true := by
          have := alive.1.1
          unfold State.alive at this
          split at this <;> simp_all
        have parksState := State.request_monitor_parks differ unparkedState recordedState foundState
        have parksOther := State.request_monitor_parks differ (parked.trans unparkedState)
          (recorded.trans recordedState) foundOther
        have targetAlive : other.alive target = state.alive target := by
          obtain ⟨entry, mem, sameTarget, read⟩ := enqueueFrames_live state processId target (.monitor
            (Kernel.append processId [(state.process processId).refCounter + 1]))
          have := agree.alive (entry := entry) (by
            simp only [Kernel.append_eq, List.mem_append] at mem ⊢; exact .inr (.inl mem)) read
          rwa [sameTarget] at this
        dsimp only
        rw [State.sendEffect_congr (state := repliedState) (other := repliedOther) _
          (by simp only [parksOther.1, parksState.1, same])
          (by simp only [parksOther.2.1, parksState.2.1, targetAlive])]
      · rename_i unfused
        rw [requested _ found fun _ mem => mem]
        simp only [unfused]
    | demonitor reference flush info =>
      -- The target forgets the monitor its watcher held, which the watcher's frames read.
      have inside : (processId, Field.monitoring ||| Field.aliases ||| Field.parked,
          Field.monitoring ||| Field.aliases ||| Field.parked) ∈ frames := by
        simp only [Task.ownFrames, State.fusedSend, State.requestFrames] at found
        split at found
        · split at found <;> simp only [Option.some.injEq] at found <;> rw [← found] <;> simp
        · simp only [Option.some.injEq] at found; rw [← found]; simp
      have monitoring := agree.get inside .monitoring (by dsimp only [Part.bit]; decide)
      simp only [ProcessState.get] at monitoring
      simp only [Task.ownEffect, State.fusedSend, State.requestEffect, ProcessState.monitorTarget, monitoring]
    | startTimer destination message duration =>
      simp only [Task.ownFrames, State.fusedSend, State.requestFrames, Option.some.injEq] at found
      have same := counter found.symm (by decide)
      have alive : other.alive destination = state.alive destination :=
        agree.alive (entry := (destination, Field.live ||| Field.exiting, 0)) (by rw [← found]; simp) (by dsimp only; decide)
      have dying := congrArg Prod.snd (agree.get (entry := (destination, Field.live ||| Field.exiting, 0))
        (by rw [← found]; simp) .exiting (by dsimp only [Part.bit]; decide))
      simp only [ProcessState.get] at dying
      have running : other.running destination = state.running destination := by
        rw [State.running_eq, State.running_eq, alive, dying]
      have running' : (other.modify processId fun process => { process with refCounter := process.refCounter + 1 }).running
          destination = (state.modify processId fun process =>
            { process with refCounter := process.refCounter + 1 }).running destination := by
        rw [State.running_modify other processId destination
            (fun process => { process with refCounter := process.refCounter + 1 }) fun _ => ⟨rfl, rfl⟩,
          State.running_modify state processId destination
            (fun process => { process with refCounter := process.refCounter + 1 }) fun _ => ⟨rfl, rfl⟩, running]
      try simp only [ProcessState.get] at same
      simp only [Task.ownEffect, State.fusedSend, State.requestEffect, State.allocate, same, running']
      rfl
    | cancelTimer reference =>
      simp only [Task.ownFrames, State.fusedSend, State.requestFrames, Option.some.injEq] at found
      have timer := shared.2.2.2.2 reference
        (readsOf_of_mem (entry := (reference, Field.referenced, Field.referenced)) (by rw [← found]; simp)
          (show Field.referenced.testBit referencedBit = true by decide))
      simp only [entryOf] at timer
      simp only [Task.ownEffect, State.fusedSend, State.requestEffect, timer]
    | alive target =>
      simp only [Task.ownFrames, State.fusedSend, State.requestFrames] at found
      simp only [Task.ownEffect, State.fusedSend, State.requestEffect]
      by_cases same : target = processId
      · simp [same]
      · have differ : (target == processId) = false := by simpa using same
        simp only [differ, same, Bool.false_eq_true, ↓reduceIte] at found ⊢
        split at found
        · rename_i targetAlive
          simp only [Option.some.injEq] at found
          simp only [State.enqueueFrames, targetAlive, ↓reduceIte, State.appendFrames] at found
          have alive : other.alive target = state.alive target :=
            agree.alive (entry := (target, Field.live, Field.queueTail)) (by rw [← found]; exact List.mem_cons_self)
              (by dsimp only; decide)
          rw [alive, targetAlive]
          exact State.enqueueEffect_congr _ alive
        · rename_i targetDead
          simp only [Option.some.injEq] at found
          have alive : other.alive target = state.alive target :=
            agree.alive (entry := (target, Field.live, 0)) (by rw [← found]; exact List.mem_cons_self)
              (by dsimp only; decide)
          simp only [Bool.not_eq_true] at targetDead
          rw [alive, targetDead]
          have self : other.alive processId = state.alive processId :=
            agree.alive (entry := (processId, Field.live, Field.queueTail))
              (by rw [← found]; simp) (by dsimp only; decide)
          exact State.enqueueEffect_congr _ self
    | processInfo target =>
      simp only [Task.ownFrames, State.fusedSend, State.requestFrames] at found
      simp only [Task.ownEffect, State.fusedSend, State.requestEffect]
      by_cases same : target = processId
      · simp [same]
      · have differ : (target == processId) = false := by simpa using same
        simp only [differ, same, Bool.false_eq_true, ↓reduceIte] at found ⊢
        split at found
        · rename_i targetAlive
          simp only [Option.some.injEq] at found
          simp only [State.enqueueFrames, targetAlive, ↓reduceIte, State.appendFrames] at found
          have alive : other.alive target = state.alive target :=
            agree.alive (entry := (target, Field.live, Field.queueTail)) (by rw [← found]; exact List.mem_cons_self)
              (by dsimp only; decide)
          rw [alive, targetAlive]
          exact State.enqueueEffect_congr _ alive
        · rename_i targetDead
          simp only [Option.some.injEq] at found
          have alive : other.alive target = state.alive target :=
            agree.alive (entry := (target, Field.live, 0)) (by rw [← found]; exact List.mem_cons_self)
              (by dsimp only; decide)
          rw [alive]
          simp [targetDead]
    | sendAlias alias message =>
      simp only [Task.ownFrames, State.fusedSend, State.requestFrames, Option.some.injEq] at found
      exact State.sendEffect_agree agree fun entry mem => found ▸ mem
    | atomicsNew signed size =>
      simp only [Task.ownFrames, State.fusedSend, State.requestFrames, Option.some.injEq] at found
      have same := counter found.symm (by decide)
      try simp only [ProcessState.get] at same
      simp only [Task.ownEffect, State.fusedSend, State.requestEffect, State.allocate, same]
    | atomics reference op =>
      simp only [Task.ownFrames, State.fusedSend, State.requestFrames, Option.some.injEq] at found
      have array := shared.2.2.1 reference (by rw [← found]; exact readsOf_head _ _ _ _ _ (by decide))
      simp only [entryOf] at array
      simp only [Task.ownEffect, State.fusedSend, State.requestEffect, array]
    | etsNew name type access heir =>
      simp only [Task.ownFrames, State.fusedSend, State.requestFrames, Option.some.injEq] at found
      have same := counter found.symm (by decide)
      try simp only [ProcessState.get] at same
      simp only [Task.ownEffect, State.fusedSend, State.requestEffect, State.allocate, same]
    | ets reference op =>
      simp only [Task.ownFrames, State.fusedSend, State.requestFrames, Option.some.injEq] at found
      have table := shared.2.2.2.1 reference (by rw [← found]; exact readsOf_head _ _ _ _ _ (by decide))
      simp only [entryOf] at table
      simp only [Task.ownEffect, State.fusedSend, State.requestEffect, table]
    | _ => simp at confined
  | _ => simp at confined

/-- The kinds of signal whose handling can be confined. -/
private def _root_.Lynx.Concurrent.Signal.handledConfined : Signal → Bool
  | .message _ | .aliasMessage .. | .monitor _ | .down .. => true
  | _ => false

/-- Handling a confined kind of signal neither resumes nor ends the process. -/
private theorem State.handle_confined (state : State) (processId : PID) (waiting : Option Wait) (entry : Entry)
    (kind : entry.signal.handledConfined = true) :
    (state.handle processId waiting entry).2 = (none, none) := by
  obtain ⟨source, signal⟩ := entry
  cases signal <;> simp [Signal.handledConfined] at kind <;> simp only [State.handle] <;> (try split) <;> rfl

/-- Handling a confined kind of signal reads the same and has the same effect at
a state agreeing on what its frames read. -/
private theorem Task.handle_agree {state other : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {processId : PID} {task task' : Task α} {frames : List Frame}
    (confined : Config.confined (.running state tasks finished false) (.handle processId) = true)
    (found : task.handleFrames state processId = some frames) (agree : Agree frames state other) :
    task'.handleView other processId = task.handleView state processId ∧
      task'.handleEffect other processId = task.handleEffect state processId := by
  simp only [Config.confined] at confined
  simp only [Task.handleFrames] at found
  cases queue : (state.process processId).queue with
  | nil => simp [queue] at confined
  | cons entry rest =>
    simp only [queue] at confined found
    have kind : entry.signal.handledConfined = true := by
      obtain ⟨source, signal⟩ := entry; cases signal <;> simp_all [Signal.handledConfined]
    -- Every frame of handling reads the head, so the other state handles the same signal.
    have own : ∃ reads writes, frames = [(processId, Field.queueHead ||| reads, Field.queueHead ||| writes)] := by
      obtain ⟨source, signal⟩ := entry
      cases signal <;> simp only [Option.some.injEq] at found <;>
        first | exact ⟨_, _, found.symm⟩ | simp [Signal.handledConfined] at kind
    obtain ⟨reads, writes, equal⟩ := own
    have inside : (processId, Field.queueHead ||| reads, Field.queueHead ||| writes) ∈ frames := by
      rw [equal]; exact List.mem_cons_self
    have head := agree.head inside (by rw [Nat.testBit_or]; exact Bool.or_eq_true_iff.mpr (.inl (by decide)))
    rw [queue] at head
    obtain ⟨rest', queue'⟩ : ∃ rest', (other.process processId).queue = entry :: rest' := by
      cases equal' : (other.process processId).queue with
      | nil => rw [equal'] at head; simp at head
      | cons first rest' => rw [equal'] at head; simp at head; exact ⟨rest', by rw [head]⟩
    have continues : ∀ (state : State) waiting, (state.handle processId waiting entry).2.2 = none := fun state waiting => by
      rw [State.handle_confined state processId waiting entry kind]
    refine ⟨?_, ?_⟩
    · simp only [Task.handleView, queue, queue']
      have kept := fun (state : State) waiting => State.handle_confined state processId waiting entry kind
      simp only [kept]
    · rw [Task.handleEffect_of_continues queue (continues _ _), Task.handleEffect_of_continues queue' (continues _ _)]
      congr 1
      have set : ∀ (state : State) (process : ProcessState), (state.set processId process).process processId = process :=
        fun state process => by simp [State.process, State.record_set]
      obtain ⟨source, signal⟩ := entry
      cases signal with
      | message message => rfl
      | monitor reference => rfl
      | aliasMessage alias message =>
        simp only [Option.some.injEq] at found
        have mem : (processId, Field.queueHead ||| Field.aliases, Field.queueHead ||| Field.mailbox) ∈ frames := by
          rw [← found]; exact List.mem_cons_self
        have aliases := agree.get mem .aliases (by dsimp only [Part.bit]; decide)
        simp only [ProcessState.get] at aliases
        simp only [State.handleEffect, set, aliases]
      | down reference reason =>
        simp only [Option.some.injEq] at found
        cases normal : isNormal reason
        · simp only [normal, Bool.false_eq_true, ↓reduceIte, Nat.or_zero] at found
          have mem : (processId, Field.queueHead ||| (Field.monitoring ||| Field.aliases),
              Field.queueHead ||| (Field.monitoring ||| Field.aliases ||| Field.mailbox)) ∈ frames := by
            rw [← found]; exact List.mem_cons_self
          have monitoring := agree.get mem .monitoring (by dsimp only [Part.bit]; decide)
          simp only [ProcessState.get] at monitoring
          simp only [State.handleEffect]
        · simp only [normal, ↓reduceIte] at found
          have mem : (processId, Field.queueHead ||| (Field.monitoring ||| Field.aliases ||| Field.eagerExits),
              Field.queueHead ||| (Field.monitoring ||| Field.aliases ||| Field.eagerExits ||| Field.mailbox)) ∈ frames := by
            rw [← found]; exact List.mem_cons_self
          have monitoring := agree.get mem .monitoring (by dsimp only [Part.bit]; decide)
          have eager := agree.get mem .eagerExits (by dsimp only [Part.bit]; decide)
          simp only [ProcessState.get] at monitoring eager
          simp only [State.handleEffect]
      | _ => simp [Signal.handledConfined] at kind

/-- The next phase of a process that ended is enabled alike and has the same
effect at a state agreeing on what its frames read. -/
private theorem State.phase_agree {state other : State} {processId : PID} {frames : List Frame}
    (found : state.phaseFrames processId = some frames) (agree : Agree frames state other) :
    (other.phase processId).isSome = (state.phase processId).isSome ∧
      other.phaseEffect processId = state.phaseEffect processId := by
  unfold State.phaseFrames at found
  cases record : state.record processId with
  | none => simp [record] at found
  | some process =>
    simp only [record] at found
    cases exits : process.exiting with
    | none => simp [exits] at found
    | some exiting =>
      simp only [exits] at found
      have same : state.process processId = process := by simp [State.process, record]
      -- The record exists alike, as every frame of a phase reads some of it.
      have own : ∀ {entry : Frame} {rest : List Frame}, frames = entry :: rest → entry.1 = processId →
          entry.2.1.testBit 15 = true →
          other.record processId = some { other.process processId with } ∧
            (other.process processId).exiting = some exiting := by
        intro entry rest equal pid set
        have inside : entry ∈ frames := by rw [equal]; exact List.mem_cons_self
        obtain ⟨exists', -⟩ := agree processId ⟨15, by decide, pid ▸ readsOf_of_mem inside set⟩
        have exiting' := congrArg Prod.fst (agree.get inside .exiting set)
        rw [pid] at exiting'
        simp only [ProcessState.get, same, exits] at exiting'
        refine ⟨?_, exiting'⟩
        cases found' : other.record processId with
        | none => rw [found', record] at exists'; simp at exists'
        | some process' => simp [State.process, found']
      have recordOf : ∀ (state : State) (process : ProcessState), state.record processId = some process →
          state.process processId = process := fun state process found => by simp [State.process, found]
      -- Sending from the process reads its parked monitor signal and whether the target is alive.
      have sends : ∀ {signal : Signal} {target : PID} (change : ProcessState → ProcessState),
          (∀ process, (change process).parked = process.parked) →
          (∀ process, (change process).exiting.isSome = process.exiting.isSome) →
          (∀ entry ∈ state.sendFrames processId target signal, entry ∈ frames) →
          (other.modify processId change).sendEffect processId target signal =
            (state.modify processId change).sendEffect processId target signal := by
        intro signal target change keepsParked live sub
        obtain ⟨⟨parkedEntry, parkedMem, parkedSame, parkedRead⟩, ⟨liveEntry, liveMem, liveSame, liveRead⟩⟩ :=
          sendFrames_reads state processId target signal
        have parked := agree.get (sub _ parkedMem) .parked parkedRead
        have alive := agree.alive (sub _ liveMem) liveRead
        rw [parkedSame] at parked; rw [liveSame] at alive
        refine State.sendEffect_congr _ ?_ ?_
        · exact (State.process_modify_keeps (get := (·.parked)) keepsParked).trans
            (parked.trans (State.process_modify_keeps (get := (·.parked)) keepsParked).symm)
        · exact (State.alive_modify _ _ _ _ live).trans (alive.trans (State.alive_modify _ _ _ _ live).symm)
      cases downs : exiting.downs with
      | cons down rest =>
        obtain ⟨reference, watcher⟩ := down
        simp only [downs, Option.some.injEq] at found
        obtain ⟨record', exiting'⟩ := own found.symm (by split <;> rfl) (by split <;> (dsimp only; decide))
        refine ⟨by cases links : exiting.links <;> simp [State.phase, record, record', exits, exiting', links, downs], ?_⟩
        simp only [State.phaseEffect, same, exits, exiting', downs]
        rw [sends (setDowns rest) (fun _ => rfl) (fun process => by simp only [setDowns]; cases process.exiting <;> rfl)
          fun entry mem => found ▸ List.mem_cons_of_mem _ mem]
      | nil =>
        cases queue : process.queue with
        | nil =>
          simp only [downs, queue, Option.some.injEq] at found
          obtain ⟨record', exiting'⟩ := own found.symm (by split <;> rfl) (by split <;> (dsimp only; decide))
          have inside : (processId, Field.all, Field.all) ∈ frames := by rw [← found]; exact List.mem_cons_self
          have queue' := agree.queue inside (by dsimp only; decide)
          rw [same, queue] at queue'
          refine ⟨by cases links : exiting.links <;>
            simp [State.phase, record, record', exits, exiting', links, downs, queue, queue'], ?_⟩
          simp only [State.phaseEffect, same, exits, exiting', downs, queue, queue']
        | cons entry rest =>
          simp only [downs, queue, Option.some.injEq] at found
          obtain ⟨record', exiting'⟩ := own found.symm (by split <;> rfl) (by split <;> (dsimp only; decide))
          have inside : (if rest.isEmpty then (processId, Field.all, Field.all)
              else (processId, Field.exiting ||| Field.queueHead, Field.queueHead)) ∈ frames := by
            rw [← found]; exact List.mem_cons_self
          have head := agree.head inside (by split <;> (dsimp only; decide))
          rw [show (if rest.isEmpty then (processId, Field.all, Field.all)
              else (processId, Field.exiting ||| Field.queueHead, Field.queueHead)).1 = processId by split <;> rfl,
            same, queue] at head
          obtain ⟨rest', queue'⟩ : ∃ rest', (other.process processId).queue = entry :: rest' := by
            cases equal' : (other.process processId).queue with
            | nil => rw [equal'] at head; simp at head
            | cons first rest' => rw [equal'] at head; simp at head; exact ⟨rest', by rw [head]⟩
          refine ⟨by cases links : exiting.links <;>
            simp [State.phase, record, record', exits, exiting', links, downs, queue, queue'], ?_⟩
          simp only [State.phaseEffect, same, exits, exiting', downs, queue, queue']
          congr 1
          obtain ⟨source, signal⟩ := entry
          have keepsParked : ∀ process : ProcessState, ({ process with queue := process.queue.drop 1 }).parked =
              process.parked := fun _ => rfl
          have live : ∀ process : ProcessState, ({ process with queue := process.queue.drop 1 }).exiting.isSome =
              process.exiting.isSome := fun _ => rfl
          cases signal <;> simp only [State.answerEffect]
          all_goals first
            | rfl
            | exact sends _ keepsParked live fun entry mem => found ▸ List.mem_cons_of_mem _ mem

/-- The timer with a reference is the first that can fire with it. -/
private theorem find?_firstOfEach (reference : List Nat) :
    ∀ (seen : List (List Nat)) (timers : List Timer), reference ∉ seen →
      Kernel.find? (·.reference == reference) (firstOfEach seen timers) =
        Kernel.find? (·.reference == reference) timers
  | _, [], _ => rfl
  | seen, head :: rest, fresh => by
    simp only [firstOfEach]
    split
    · rename_i inside
      have differ : (head.reference == reference) = false := by
        simp only [Kernel.contains_eq, List.contains_iff_mem] at inside
        exact beq_false_of_ne fun same => fresh (same ▸ inside)
      rw [find?_firstOfEach reference seen rest fresh]
      simp only [Kernel.find?_eq, List.find?_cons, differ]
    · simp only [Kernel.find?_eq, List.find?_cons]
      split
      · rfl
      · rename_i differ
        have := find?_firstOfEach reference (head.reference :: seen) rest (by
          simp only [List.mem_cons, not_or]
          exact ⟨fun same => by simp [same] at differ, fresh⟩)
        simpa [Kernel.find?_eq] using this

/-- Firing a timer, at a state agreeing on it and on the liveness of its destination. -/
private theorem State.fire_agree {state other : State} {reference : List Nat} {timer : Timer}
    (found : Kernel.find? (·.reference == reference) state.firing = some timer)
    (timers : Kernel.find? (·.reference == reference) other.timers =
      Kernel.find? (·.reference == reference) state.timers)
    (agree : Agree ((reference, Field.referenced, Field.referenced) ::
      state.enqueueFrames clock timer.destination (.message timer.message)) state other) :
    Kernel.find? (·.reference == reference) other.firing = some timer ∧
      other.fireEffect timer = state.fireEffect timer := by
  refine ⟨?_, ?_⟩
  · simp only [State.firing] at found ⊢
    rw [find?_firstOfEach _ _ _ (by simp)] at found ⊢
    rw [timers]; exact found
  · obtain ⟨entry, mem, same, read⟩ := enqueueFrames_live state clock timer.destination (.message timer.message)
    have alive := agree.alive (List.mem_cons_of_mem _ mem) read
    rw [same] at alive
    simp only [State.fireEffect]
    congr 1
    exact State.enqueueEffect_congr _ alive

/-! ### Normalization after a confined step is local -/

/-- A record normalizing leaves as it is, given which processes are gone. -/
private def Clean (gone : PID → Bool) (processId : PID) (process : ProcessState) : Prop :=
  normRecord gone processId process = process ∧ process.finished = false

/-- Every record of a normalized state is clean. -/
private theorem Clean.of_normalized {state : State} (sorted : state.Sorted) (normalized : state.normalize = state)
    {processId : PID} {process : ProcessState} (found : state.record processId = some process) :
    Clean state.gone processId process := by
  have equal := congrArg (·.record processId) normalized
  simp only [State.record_normalize sorted, found, Option.map_some, Option.filter] at equal
  split at equal
  · rename_i kept
    simp only [Option.some.injEq] at equal
    refine ⟨by rw [← State.normalizeRecord_eq found]; exact equal, ?_⟩
    rw [← equal]; simpa using kept
  · simp at equal

/-- Normalizing leaves clean records as they are. -/
private theorem State.record_normalize_clean {state : State} (sorted : state.Sorted) {processId : PID}
    (clean : ∀ process, state.record processId = some process → Clean state.gone processId process) :
    state.normalize.record processId = state.record processId := by
  rw [State.record_normalize sorted]
  cases found : state.record processId with
  | none => rfl
  | some process =>
    obtain ⟨same, kept⟩ := clean process found
    simp [Option.filter, State.normalizeRecord_eq found, same, kept]

/-- A live record is clean when none of its queued signals is inert and none
of the links it is removing is to a process that is gone. -/
private theorem Clean.live {gone : PID → Bool} {processId : PID} {process : ProcessState}
    (live : process.exiting = none)
    (queue : ∀ entry ∈ process.queue, inert gone processId process entry = false)
    (links : ∀ link ∈ process.links, link.2.isSome = true → gone link.1 = false)
    (monitors : ∀ monitor ∈ process.monitors, gone monitor.2 = false) :
    Clean gone processId process := by
  refine ⟨?_, by simp [ProcessState.finished, live]⟩
  unfold normRecord
  rw [live]
  simp only [Kernel.filter_eq]
  rw [List.filter_eq_self.mpr fun entry mem => by simp [queue entry mem],
    List.filter_eq_self.mpr fun link mem => by
      cases some : link.2.isSome <;> simp [some, links link mem],
    List.filter_eq_self.mpr fun monitor mem => by simp [monitors monitor mem]]
  cases process; simp_all

/-- What a clean live record satisfies. -/
private theorem Clean.live_facts {gone : PID → Bool} {processId : PID} {process : ProcessState}
    (clean : Clean gone processId process) (live : process.exiting = none) :
    (∀ entry ∈ process.queue, inert gone processId process entry = false) ∧
      (∀ link ∈ process.links, link.2.isSome = true → gone link.1 = false) ∧
      ∀ monitor ∈ process.monitors, gone monitor.2 = false := by
  have equal := clean.1
  unfold normRecord at equal
  rw [live] at equal
  simp only [Kernel.filter_eq] at equal
  have queue := congrArg ProcessState.queue equal
  have links := congrArg ProcessState.links equal
  have monitors := congrArg ProcessState.monitors equal
  simp only at queue links monitors
  refine ⟨fun entry mem => ?_, fun link mem some => ?_, fun monitor mem => ?_⟩
  · have := List.filter_eq_self.mp queue entry mem; simpa using this
  · have := List.filter_eq_self.mp links link mem; simp [some] at this; exact this
  · have := List.filter_eq_self.mp monitors monitor mem; simpa using this

/-- A live record stays clean through a change that keeps or removes its queued
signals and the links it is removing, making none of them inert or gone, and
appends signals that are not inert. -/
private theorem Clean.preserve {gone gone' : PID → Bool} {processId : PID} {process process' : ProcessState}
    (clean : Clean gone processId process) (live : process.exiting = none) (live' : process'.exiting = none)
    (queue : ∀ entry ∈ process'.queue, (entry ∈ process.queue ∧
      (inert gone' processId process' entry = true → inert gone processId process entry = true)) ∨
      inert gone' processId process' entry = false)
    (links : ∀ link ∈ process'.links, link.2.isSome = true → link ∈ process.links ∧ (gone' link.1 = true → gone link.1 = true))
    (monitors : ∀ monitor ∈ process'.monitors, (monitor ∈ process.monitors ∧
      (gone' monitor.2 = true → gone monitor.2 = true)) ∨ gone' monitor.2 = false) :
    Clean gone' processId process' := by
  obtain ⟨queueFacts, linkFacts, monitorFacts⟩ := clean.live_facts live
  refine Clean.live live' (fun entry mem => ?_) (fun link mem some => ?_) (fun monitor mem => ?_)
  · rcases queue entry mem with ⟨old, more⟩ | fresh
    · cases inside : inert gone' processId process' entry
      · rfl
      · exact absurd (more inside) (by simp [queueFacts entry old])
    · exact fresh
  · obtain ⟨old, more⟩ := links link mem some
    cases going : gone' link.1
    · rfl
    · exact absurd (more going) (by simp [linkFacts link old some])
  · rcases monitors monitor mem with ⟨old, more⟩ | fresh
    · cases going : gone' monitor.2
      · rfl
      · exact absurd (more going) (by simp [monitorFacts monitor old])
    · exact fresh

/-- Whether a signal is inert reads only whether its sender is gone, and the
receiver's references, monitors and aliases. -/
private theorem inert_congr {gone gone' : PID → Bool} {processId : PID} {process process' : ProcessState}
    {entry : Entry} (source : gone' entry.source = gone entry.source)
    (refCounter : process'.refCounter = process.refCounter) (monitoring : process'.monitoring = process.monitoring)
    (aliases : process'.aliases = process.aliases) :
    inert gone' processId process' entry = inert gone processId process entry := by
  simp only [inert, source, refCounter, monitoring, aliases]

/-- An effect within frames that do not mention a record leaves it as it is. -/
private theorem Effect.InFrames.untouched {effect : Effect} {frames : List Frame} {state : State} {processId : PID}
    (framed : effect.InFrames frames state)
    (absent : ∀ bit, bit < 17 → readsOf frames processId bit = false ∧ writesOf frames processId bit = false) :
    effect.record processId = id := by
  rcases framed processId with same | all | ⟨_, _, ⟨bit, lower, used⟩, _⟩
  · exact same
  · have := all 0 (by decide); rw [(absent 0 (by decide)).2] at this; simp at this
  · rcases used with read | written
    · rw [(absent bit lower).1] at read; simp at read
    · rw [(absent bit lower).2] at written; simp at written

/-- Whether a record refers to a process in what normalizing reads of whether
it is gone, as `State.leavesOthers` checks. -/
private def Refers (process : ProcessState) (other : PID) : Bool :=
  match process.exiting with
  | some exiting =>
      Kernel.any process.queue (·.source == other) ||
        Kernel.contains exiting.links other || Kernel.any exiting.downs (·.2 == other)
  | none =>
      Kernel.any process.queue (fun entry => entry.source == other && match entry.signal with
          | .isAlive | .monitor _ => true
          | _ => false) ||
        Kernel.any process.links (fun link => link.1 == other && link.2.isSome) ||
        Kernel.any process.monitors (·.2 == other)

/-- A clean record stays clean when the processes that become gone are none it refers to. -/
private theorem Clean.gone {gone gone' : PID → Bool} {processId : PID} {process : ProcessState}
    (clean : Clean gone processId process)
    (differ : ∀ other, gone' other ≠ gone other → Refers process other = false) :
    Clean gone' processId process := by
  cases exiting : process.exiting with
  | none =>
    obtain ⟨queue, links, monitors⟩ := clean.live_facts exiting
    refine Clean.live exiting (fun entry mem => ?_) (fun link mem some => ?_) (fun monitor mem => ?_)
    · rw [← queue entry mem]
      obtain ⟨source, signal⟩ := entry
      by_cases same : gone' source = gone source
      · cases signal <;> simp [inert, same]
      · have := differ source same
        simp only [Refers, exiting, Bool.or_eq_false_iff, Kernel.any_eq, List.any_eq_false] at this
        have := this.1.1 _ mem
        cases signal <;> simp_all [inert]
    · rw [← links link mem some]
      by_cases same : gone' link.1 = gone link.1
      · exact same
      · have := differ link.1 same
        simp only [Refers, exiting, Bool.or_eq_false_iff, Kernel.any_eq, List.any_eq_false] at this
        have := this.1.2 _ mem
        simp_all
    · rw [← monitors monitor mem]
      by_cases same : gone' monitor.2 = gone monitor.2
      · exact same
      · have := differ monitor.2 same
        simp only [Refers, exiting, Bool.or_eq_false_iff, Kernel.any_eq, List.any_eq_false] at this
        have := this.2 _ mem
        simp_all
  | some exiting' =>
    obtain ⟨same, kept⟩ := clean
    refine ⟨?_, kept⟩
    have refers : ∀ other, Refers process other = true → gone' other = gone other := fun other refers => by
      by_cases equal : gone' other = gone other
      · exact equal
      · rw [differ other equal] at refers; simp at refers
    have queue : ∀ entry ∈ process.queue, gone' entry.source = gone entry.source := fun entry mem =>
      refers _ (by simp only [Refers, exiting, Kernel.any_eq, Kernel.contains_eq, Bool.or_eq_true, List.any_eq_true,
        beq_iff_eq]; exact .inl (.inl ⟨entry, mem, rfl⟩))
    have links : ∀ target ∈ exiting'.links, gone' target = gone target := fun target mem =>
      refers _ (by simp only [Refers, exiting, Kernel.any_eq, Kernel.contains_eq, Bool.or_eq_true, List.elem_eq_true_of_mem mem,
        true_or, or_true])
    have downs : ∀ down ∈ exiting'.downs, gone' down.2 = gone down.2 := fun down mem =>
      refers _ (by simp only [Refers, exiting, Kernel.any_eq, Kernel.contains_eq, Bool.or_eq_true, List.any_eq_true,
        beq_iff_eq]; exact .inr ⟨down, mem, rfl⟩)
    have congruent : normRecord gone' processId process = normRecord gone processId process := by
      unfold normRecord
      rw [exiting]
      simp only [Kernel.filter_eq]
      rw [List.filter_congr (l := process.queue) fun entry mem => by rw [queue entry mem],
        List.filter_congr (l := exiting'.links) fun target mem => by rw [links target mem],
        List.filter_congr (l := exiting'.downs) fun down mem => by rw [downs down mem]]
    rw [congruent, same]

/-- An effect that leaves every process alive or gone as it was. -/
private def Effect.KeepsAlive (effect : Effect) : Prop :=
  ∀ processId record, liveOf (effect.record processId record) = liveOf record

private theorem Effect.KeepsAlive.empty : ({} : Effect).KeepsAlive := fun _ _ => rfl

private theorem Effect.KeepsAlive.recordless {effect : Effect} (records : effect.records = []) : effect.KeepsAlive :=
  fun processId _ => by rw [Effect.record_recordless records processId]; rfl

private theorem Effect.KeepsAlive.andThen {first second : Effect} (one : first.KeepsAlive) (two : second.KeepsAlive) :
    (first.andThen second).KeepsAlive := fun processId record => by
  rw [Effect.record_andThen]; exact (two _ _).trans (one _ _)

private theorem Effect.KeepsAlive.modify {processId : PID} {change : ProcessState → ProcessState}
    (live : ∀ process, (change process).exiting.isSome = process.exiting.isSome) :
    (Effect.modify processId change).KeepsAlive := fun other record => by
  rw [Effect.record_modify]
  split
  · cases record with
    | none => rfl
    | some process =>
      simp only [Option.map_some, liveOf]
      have := live process
      cases equal : process.exiting <;> cases equal' : (change process).exiting <;> simp_all
  · rfl

/-- A record change that keeps whether the process ended, as a change of no
field or a case on whether it ended shows, keeps every process alive or gone. -/
private theorem Effect.KeepsAlive.of_modify {processId : PID} {change : ProcessState → ProcessState}
    (live : ∀ process, (change process).exiting.isSome = process.exiting.isSome := by
      intro process; first | rfl | (cases process.exiting <;> rfl)) :
    (Effect.modify processId change).KeepsAlive :=
  Effect.KeepsAlive.modify live

private theorem Effect.KeepsAlive.retime (change : List Timer → List Timer) : (Effect.retime change).KeepsAlive :=
  fun _ _ => rfl

private theorem Effect.KeepsAlive.cancelTimer (change : List Timer → List Timer) : (Effect.cancelTimer change).KeepsAlive :=
  fun _ _ => rfl

private theorem Effect.KeepsAlive.gone {effect : Effect} (keeps : effect.KeepsAlive) (state : State) :
    (effect.apply state).gone = state.gone := by
  funext processId
  simp only [State.gone, State.alive, Effect.record_apply]
  have := keeps processId (state.record processId)
  cases found : state.record processId <;> cases found' : effect.record processId (state.record processId) <;>
    simp_all [liveOf]
  rename_i process process'
  cases equal : process.exiting <;> cases equal' : process'.exiting <;> simp_all

private theorem State.enqueueEffect_keepsAlive (state : State) (source target : PID) (signal : Signal) :
    (state.enqueueEffect source target signal).KeepsAlive := by
  unfold State.enqueueEffect State.fallbackEffect
  repeat' split
  all_goals first
    | exact Effect.KeepsAlive.empty
    | (refine Effect.KeepsAlive.modify ?_; intro process; rfl)

private theorem State.unparkEffect_keepsAlive (state : State) (processId : PID) :
    (state.unparkEffect processId).KeepsAlive := by
  unfold State.unparkEffect
  split
  · refine (Effect.KeepsAlive.modify ?_).andThen (State.enqueueEffect_keepsAlive _ _ _ _)
    intro process; rfl
  · exact Effect.KeepsAlive.empty

private theorem State.sendEffect_keepsAlive (state : State) (source target : PID) (signal : Signal) :
    (state.sendEffect source target signal).KeepsAlive := by
  unfold State.sendEffect
  repeat' split
  all_goals first
    | exact (State.unparkEffect_keepsAlive _ _).andThen (State.enqueueEffect_keepsAlive _ _ _ _)
    | exact State.enqueueEffect_keepsAlive _ _ _ _

private theorem Effect.apply_empty (state : State) : ({} : Effect).apply state = state := by
  cases state; rfl

/-- Every record of a state is clean, but those of some processes. -/
private def CleanOutside (state : State) (except : PID → Prop) : Prop :=
  ∀ processId, ¬ except processId → ∀ process, state.record processId = some process →
    Clean state.gone processId process

/-- An effect on no record keeps a normalized state clean. -/
private theorem CleanOutside.recordless {effect : Effect} (records : effect.records = []) {state : State}
    (sorted : state.Sorted) (normalized : state.normalize = state) {except : PID → Prop} :
    CleanOutside (effect.apply state) except := by
  have same : ∀ processId, (effect.apply state).record processId = state.record processId := fun processId => by
    rw [Effect.record_apply, Effect.record_recordless records]; rfl
  have gone : (effect.apply state).gone = state.gone := funext fun processId => by
    simp only [State.gone, State.alive, same]
  intro processId _ process found
  rw [same] at found
  rw [gone]
  exact Clean.of_normalized sorted normalized found

private theorem Effect.apply_andThen_record (first second : Effect) (state : State) (processId : PID) :
    ((first.andThen second).apply state).record processId = (second.apply (first.apply state)).record processId := by
  simp only [Effect.record_apply, Effect.record_andThen, Function.comp]

private theorem Effect.apply_andThen_gone (first second : Effect) (state : State) :
    ((first.andThen second).apply state).gone = (second.apply (first.apply state)).gone := by
  funext processId
  simp only [State.gone, State.alive, Effect.apply_andThen_record]

private theorem CleanOutside.andThen {first second : Effect} {state : State} {except : PID → Prop}
    (clean : CleanOutside (second.apply (first.apply state)) except) :
    CleanOutside ((first.andThen second).apply state) except := by
  intro processId outside process found
  rw [Effect.apply_andThen_record] at found
  rw [Effect.apply_andThen_gone]
  exact clean processId outside process found

/-- Cleanliness depends only on the records. -/
private theorem CleanOutside.ofRecords {state state' : State} {except : PID → Prop}
    (same : ∀ processId, state'.record processId = state.record processId) (clean : CleanOutside state except) :
    CleanOutside state' except := by
  have gone : state'.gone = state.gone := by funext processId; simp only [State.gone, State.alive, same]
  intro processId outside process found
  rw [gone]; rw [same] at found; exact clean processId outside process found

/-- A process ending owning no table changes the records as terminating it does. -/
private theorem State.endEffect_record (state : State) (processId : PID) (reason : Term)
    (unowned : Kernel.any state.tables (·.owner == processId) = false) (other : PID) :
    ((state.endEffect processId reason).apply state).record other =
      ((state.terminateEffect processId reason).apply state).record other := by
  simp only [State.endEffect, Effect.record_apply, Effect.record_andThen, Effect.record_publishRecorded,
    Function.id_comp, State.stopEffect_unowned reason unowned]

/-- Changing one record, keeping every process alive or gone, keeps the others
clean, and that one when the change is clean. -/
private theorem CleanOutside.modify {state : State} {except : PID → Prop} {processId : PID}
    {change : ProcessState → ProcessState}
    (live : ∀ process, (change process).exiting.isSome = process.exiting.isSome)
    (clean : CleanOutside state except)
    (here : ¬ except processId → ∀ process, state.record processId = some process →
      Clean state.gone processId (change process)) :
    CleanOutside ((Effect.modify processId change).apply state) except := by
  intro other outside process found
  rw [(Effect.KeepsAlive.modify live).gone]
  rw [Effect.record_apply, Effect.record_modify] at found
  split at found
  · rename_i same; subst same
    cases record : state.record other with
    | none => rw [record] at found; simp at found
    | some original =>
      rw [record] at found; simp only [Option.map_some, Option.some.injEq] at found; subst found
      exact here outside original record
  · exact clean other outside process found

/-- Appending a signal that is not inert to a clean live record keeps it clean. -/
private theorem Clean.queued {gone : PID → Bool} {processId source : PID} {signal : Signal} {process : ProcessState}
    (clean : Clean gone processId process) (live : process.exiting = none)
    (fresh : inert gone processId (queueAt source signal process) { source, signal } = false) :
    Clean gone processId (queueAt source signal process) := by
  refine clean.preserve live live (fun entry mem => ?_) (fun link mem _ => ⟨mem, id⟩) (fun _ mem => .inl ⟨mem, id⟩)
  have mem' : entry ∈ process.queue ∨ entry = { source, signal } := by
    simpa [queueAt, Kernel.append_eq] using mem
  rcases mem' with old | rfl
  · exact .inl ⟨old, fun inside => by rw [inert_congr rfl rfl rfl rfl] at inside; exact inside⟩
  · exact .inr fresh

/-- Queueing a signal keeps a state clean, when the signal is not inert at a
live target, and, when the target is gone, the sender falling back is live and
the `DOWN` it queues for a monitor is not inert. -/
private theorem CleanOutside.enqueue {state : State} {except : PID → Prop} {source target : PID} {signal : Signal}
    (clean : CleanOutside state except)
    (fresh : ∀ process, state.record target = some process → process.exiting = none →
      inert state.gone target (queueAt source signal process) { source, signal } = false)
    (fallback : state.alive target = false → (signal matches .link | .monitor _ | .isAlive | .unlink _) →
      ¬ except source ∧ ∀ process, state.record source = some process → process.exiting = none)
    (notUnlink : ∀ id, signal ≠ .unlink id)
    (down : state.alive target = false → ∀ reference, signal = .monitor reference →
      ∀ process, state.record source = some process →
        inert state.gone source (queueAt target (.down reference (.atom "noproc")) process)
          { source := target, signal := .down reference (.atom "noproc") } = false) :
    CleanOutside ((state.enqueueEffect source target signal).apply state) except := by
  have viaFallback : state.alive target = false →
      CleanOutside ((state.fallbackEffect source target signal).apply state) except := by
    intro dead
    cases signal with
    | link =>
      obtain ⟨outside, live⟩ := fallback dead rfl
      refine CleanOutside.modify (fun _ => rfl) clean fun _ process found =>
        (clean source outside process found).queued (live process found) ?_
      simp [inert]
    | monitor reference =>
      obtain ⟨outside, live⟩ := fallback dead rfl
      exact CleanOutside.modify (fun _ => rfl) clean fun _ process found =>
        (clean source outside process found).queued (live process found) (down dead reference rfl process found)
    | isAlive =>
      obtain ⟨outside, live⟩ := fallback dead rfl
      refine CleanOutside.modify (fun _ => rfl) clean fun _ process found =>
        (clean source outside process found).queued (live process found) ?_
      simp [inert]
    | unlink id => exact absurd rfl (notUnlink id)
    | _ => simpa [State.fallbackEffect, Effect.apply_empty] using clean
  unfold State.enqueueEffect
  cases found : state.record target with
  | none => exact viaFallback (by simp [State.alive, found])
  | some process =>
    simp only
    split
    · rename_i live
      refine CleanOutside.modify (fun _ => rfl) clean fun outside _ found' => ?_
      rw [found] at found'; cases found'
      have exiting : process.exiting = none := by simpa using live
      exact (clean target outside process found).queued exiting (fresh process found exiting)
    · rename_i exiting
      exact viaFallback (by
        simp only [State.alive, found]; cases equal : process.exiting <;> simp_all)

/-- `State.inertEntry` is `inert` with the process's own record. -/
private theorem State.inertEntry_eq (state : State) (processId : PID) (entry : Entry) :
    state.inertEntry processId entry = inert state.gone processId (state.process processId) entry := by
  obtain ⟨source, signal⟩ := entry
  cases signal <;> rfl

/-- Sending a parked monitor signal keeps a state clean, from a live process
that still monitors it. -/
private theorem CleanOutside.unpark {state : State} {except : PID → Prop} {processId : PID}
    (clean : CleanOutside state except) (outside : ¬ except processId) (alive : state.alive processId = true)
    (monitored : state.parkedMonitored processId = true) :
    CleanOutside ((state.unparkEffect processId).apply state) except := by
  have found : ∃ process, state.record processId = some process ∧ process.exiting = none := by
    simp only [State.alive] at alive
    cases record : state.record processId with
    | none => rw [record] at alive; simp at alive
    | some process => rw [record] at alive; exact ⟨process, rfl, by simpa using alive⟩
  obtain ⟨process, record, live⟩ := found
  have same : state.process processId = process := by simp [State.process, record]
  unfold State.unparkEffect
  cases parked : (state.process processId).parked with
  | none => simpa [Effect.apply_empty] using clean
  | some found' =>
    obtain ⟨target, reference⟩ := found'
    simp only
    let unparked := fun process : ProcessState => { process with parked := none }
    have cleaned := CleanOutside.modify (change := unparked) (fun _ => rfl) clean fun _ process' found' =>
      (clean processId outside process' found').preserve (by rw [record] at found'; cases found'; exact live)
        (by rw [record] at found'; cases found'; exact live) (fun entry mem => .inl ⟨mem, fun inside => by
          rw [inert_congr rfl rfl rfl rfl] at inside; exact inside⟩) (fun link mem _ => ⟨mem, id⟩)
          (fun _ mem => .inl ⟨mem, id⟩)
    refine CleanOutside.andThen ?_
    have recordOf : ((Effect.modify processId unparked).apply state).record processId = some (unparked process) := by
      rw [Effect.record_apply, Effect.record_modify, record]; simp
    have goneOf := (Effect.KeepsAlive.modify (change := unparked) (processId := processId) fun _ => rfl).gone state
    have aliveOf : ∀ pid, ((Effect.modify processId unparked).apply state).alive pid = state.alive pid := fun pid => by
      have := congrFun goneOf pid; simpa [State.gone] using this
    rw [State.enqueueEffect_congr (state := (Effect.modify processId unparked).apply state) _
      (by rw [aliveOf]; exact State.alive_modify _ _ _ _ fun _ => rfl)]
    refine CleanOutside.enqueue cleaned (fun process' _ _ => ?_) (fun _ _ => ⟨outside, fun process' found' => ?_⟩)
      (fun id => by simp) (fun _ reference' equal process' found' => ?_)
    · simp [inert, State.gone, aliveOf, alive]
    · rw [recordOf] at found'; cases found'; exact live
    · simp only [Signal.monitor.injEq] at equal; subst equal
      rw [recordOf] at found'; cases found'
      have parked' : process.parked = some (target, reference) := same ▸ parked
      simp only [State.parkedMonitored, same, parked', Kernel.any_eq, List.any_eq_true, beq_iff_eq] at monitored
      obtain ⟨⟨reference', watched⟩, mem, equal'⟩ := monitored
      simp only at equal'; subst equal'
      simp only [inert, queueAt, unparked, Kernel.any_eq, Bool.and_eq_false_iff, Bool.not_eq_false',
        List.any_eq_true, beq_iff_eq]
      exact .inr ⟨_, mem, rfl⟩

private theorem State.alive_eq_of_gone {state other : State} (gone : state.gone = other.gone) (processId : PID) :
    state.alive processId = other.alive processId := by
  have := congrFun gone processId
  simp only [State.gone] at this
  cases equal : state.alive processId <;> cases equal' : other.alive processId <;> simp_all

/-- An effect that changes none of what inertness reads of any record, nor whether it ended. -/
private def Effect.KeepsInert (effect : Effect) : Prop :=
  ∀ processId record process', effect.record processId record = some process' → ∃ process, record = some process ∧
    process'.refCounter = process.refCounter ∧ process'.monitoring = process.monitoring ∧
    process'.aliases = process.aliases ∧ process'.links = process.links ∧ process.exiting = process'.exiting

private theorem Effect.KeepsInert.empty : ({} : Effect).KeepsInert := fun _ _ process' found =>
  ⟨process', found, rfl, rfl, rfl, rfl, rfl⟩

private theorem Effect.KeepsInert.modify {processId : PID} {change : ProcessState → ProcessState}
    (keeps : ∀ process, (change process).refCounter = process.refCounter ∧
      (change process).monitoring = process.monitoring ∧ (change process).aliases = process.aliases ∧
      (change process).links = process.links ∧ process.exiting = (change process).exiting) :
    (Effect.modify processId change).KeepsInert := fun other record process' found => by
  rw [Effect.record_modify] at found
  split at found
  · cases record with
    | none => simp at found
    | some process =>
      simp only [Option.map_some, Option.some.injEq] at found; subst found
      exact ⟨process, rfl, keeps process⟩
  · exact ⟨process', found, rfl, rfl, rfl, rfl, rfl⟩

private theorem Effect.KeepsInert.andThen {first second : Effect} (one : first.KeepsInert) (two : second.KeepsInert) :
    (first.andThen second).KeepsInert := fun processId record process'' found => by
  rw [Effect.record_andThen] at found
  obtain ⟨process', middle, a, b, c, d, e⟩ := two processId _ process'' found
  obtain ⟨process, start, a', b', c', d', e'⟩ := one processId record process' middle
  exact ⟨process, start, a.trans a', b.trans b', c.trans c', d.trans d', e'.trans e⟩

private theorem State.enqueueEffect_keepsInert (state : State) (source target : PID) (signal : Signal)
    (notUnlink : ∀ id, signal ≠ .unlink id) : (state.enqueueEffect source target signal).KeepsInert := by
  unfold State.enqueueEffect State.fallbackEffect
  repeat' split
  all_goals first
    | exact Effect.KeepsInert.empty
    | exact absurd rfl (notUnlink _)
    | (refine Effect.KeepsInert.modify ?_; intro process; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

private theorem State.unparkEffect_keepsInert (state : State) (processId : PID) :
    (state.unparkEffect processId).KeepsInert := by
  unfold State.unparkEffect
  split
  · refine (Effect.KeepsInert.modify ?_).andThen (State.enqueueEffect_keepsInert _ _ _ _ fun _ => by simp)
    intro process; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact Effect.KeepsInert.empty

/-- Sending a signal from a live process that still monitors its parked monitor
signal keeps a state clean, when the signal is not inert at a live target, and
is not a link removal or a monitor signal, which only unparking sends. -/
private theorem CleanOutside.send {state : State} {except : PID → Prop} {source target : PID} {signal : Signal}
    (clean : CleanOutside state except) (outside : ¬ except source) (alive : state.alive source = true)
    (monitored : state.parkedMonitored source = true)
    (fresh : ∀ process, state.record target = some process → process.exiting = none →
      inert state.gone target (queueAt source signal process) { source, signal } = false)
    (notUnlink : ∀ id, signal ≠ .unlink id) (notMonitor : ∀ reference, signal ≠ .monitor reference) :
    CleanOutside ((state.sendEffect source target signal).apply state) except := by
  have live : ∀ (state' : State), state'.alive source = true → ∀ process, state'.record source = some process →
      process.exiting = none := fun state' alive' process found => by
    simp only [State.alive, found] at alive'; simpa using alive'
  -- Queueing the signal at a state reached from this one by changes that keep
  -- every process alive or gone and the fields inertness reads.
  have queue : ∀ (state' : State), CleanOutside state' except → state'.gone = state.gone →
      (∀ process', state'.record target = some process' → ∃ process, state.record target = some process ∧
        process'.refCounter = process.refCounter ∧ process'.monitoring = process.monitoring ∧
        process'.aliases = process.aliases ∧ process'.links = process.links ∧ process.exiting = process'.exiting) →
      CleanOutside ((state'.enqueueEffect source target signal).apply state') except := by
    intro state' clean' gone' fields
    refine CleanOutside.enqueue clean' (fun process' found' exiting' => ?_) (fun _ kind => ⟨outside, ?_⟩) notUnlink
      (fun _ reference equal => absurd equal (notMonitor reference))
    · obtain ⟨process, found, refCounter, monitoring, aliases, links, exiting⟩ := fields process' found'
      rw [gone', inert_congr (process' := queueAt source signal process') (process := queueAt source signal process)
        rfl refCounter monitoring aliases]
      exact fresh process found (exiting.trans exiting')
    · have aliveOf : state'.alive source = true := by
        have := congrFun gone' source; simp only [State.gone] at this
        cases equal : state'.alive source <;> simp_all
      exact live state' aliveOf
  unfold State.sendEffect
  split
  · rename_i parkedTarget reference parked
    split
    · refine CleanOutside.andThen ?_
      have goneOf := (State.unparkEffect_keepsAlive state source).gone state
      have unparked := CleanOutside.unpark clean outside alive monitored
      rw [State.enqueueEffect_congr (state := (state.unparkEffect source).apply state) _
        (by rw [State.alive_unpark, State.alive_eq_of_gone goneOf])]
      exact queue _ unparked goneOf fun process' found' => by
        rw [Effect.record_apply] at found'
        exact State.unparkEffect_keepsInert state source target _ process' found'
    · exact queue state clean rfl fun process found => ⟨process, found, rfl, rfl, rfl, rfl, rfl⟩
  · exact queue state clean rfl fun process found => ⟨process, found, rfl, rfl, rfl, rfl, rfl⟩

/-- A change keeping a live record's queue and what inertness reads keeps it clean. -/
private theorem Clean.neutral {gone : PID → Bool} {processId : PID} {process process' : ProcessState}
    (clean : Clean gone processId process) (live : process.exiting = none) (live' : process'.exiting = none)
    (queue : process'.queue = process.queue) (refCounter : process'.refCounter = process.refCounter)
    (monitoring : process'.monitoring = process.monitoring) (aliases : process'.aliases = process.aliases)
    (links : process'.links = process.links)
    (monitors : ∀ monitor ∈ process'.monitors, monitor ∈ process.monitors ∨ gone monitor.2 = false) :
    Clean gone processId process' :=
  clean.preserve live live' (fun entry mem => .inl ⟨queue ▸ mem, fun inside => by
    rwa [inert_congr rfl refCounter monitoring aliases] at inside⟩)
    (fun link mem _ => ⟨links ▸ mem, id⟩) (fun monitor mem => (monitors monitor mem).imp (⟨·, id⟩) id)

/-- Removing the oldest signal of a clean live record keeps it clean. -/
private theorem Clean.pop {gone : PID → Bool} {processId : PID} {process : ProcessState}
    (clean : Clean gone processId process) (live : process.exiting = none) :
    Clean gone processId { process with queue := process.queue.drop 1 } :=
  clean.preserve live live (fun _ mem => .inl ⟨List.mem_of_mem_drop mem, id⟩) (fun _ mem _ => ⟨mem, id⟩)
    (fun _ mem => .inl ⟨mem, id⟩)

/-- A change that adds monitors and aliases, keeping the queue and the rest of
what inertness reads, keeps a live record clean. -/
private theorem Clean.grow {gone : PID → Bool} {processId : PID} {process process' : ProcessState}
    (clean : Clean gone processId process) (live : process.exiting = none) (live' : process'.exiting = none)
    (queue : process'.queue = process.queue) (refCounter : process'.refCounter = process.refCounter)
    (monitoring : ∀ entry ∈ process.monitoring, entry ∈ process'.monitoring)
    (aliases : ∀ alias ∈ process.aliases, alias ∈ process'.aliases) (links : process'.links = process.links)
    (monitors : ∀ monitor ∈ process'.monitors, monitor ∈ process.monitors ∨ gone monitor.2 = false) :
    Clean gone processId process' := by
  refine clean.preserve live live' (fun entry mem => .inl ⟨queue ▸ mem, fun inside => ?_⟩)
    (fun link mem _ => ⟨links ▸ mem, id⟩) (fun monitor mem => (monitors monitor mem).imp (⟨·, id⟩) id)
  have anyMono : ∀ {test : List Nat × PID → Bool},
      Kernel.any process'.monitoring test = false → Kernel.any process.monitoring test = false := by
    intro test none
    simp only [Kernel.any_eq, List.any_eq_false] at none ⊢
    exact fun entry mem => none entry (monitoring entry mem)
  have containsMono : ∀ {alias : List Nat},
      Kernel.contains process'.aliases alias = false → Kernel.contains process.aliases alias = false := by
    intro alias none
    cases inside : Kernel.contains process.aliases alias
    · rfl
    · simp only [Kernel.contains_eq, List.contains_iff_mem] at inside none
      exact absurd (aliases _ inside) (by simpa using none)
  obtain ⟨source, signal⟩ := entry
  cases signal with
  | down reference reason =>
    simp only [inert, refCounter, Bool.and_eq_true, Bool.not_eq_true'] at inside ⊢
    exact ⟨inside.1, anyMono inside.2⟩
  | aliasMessage alias message =>
    simp only [inert, refCounter, Bool.and_eq_true, Bool.not_eq_true'] at inside ⊢
    exact ⟨⟨inside.1.1, containsMono inside.1.2⟩, anyMono inside.2⟩
  | _ => simpa only [inert, links] using inside

private theorem reference_eq_of_allocated {reference owner : List Nat} {count : Nat}
    (owned : reference.dropLast = owner) (last : reference.getLast? = some count) :
    reference = owner ++ [count] := by
  obtain ⟨prefix', rfl⟩ := List.getLast?_eq_some_iff.mp last
  rw [List.dropLast_concat] at owned; rw [owned]

/-- Allocating a reference keeps a live record clean when no queued signal carries it. -/
private theorem Clean.allocate {gone : PID → Bool} {processId : PID} {process : ProcessState}
    (clean : Clean gone processId process) (live : process.exiting = none)
    (fresh : ∀ entry ∈ process.queue, entry.carries (Kernel.append processId [process.refCounter + 1]) = false) :
    Clean gone processId { process with refCounter := process.refCounter + 1 } := by
  refine clean.preserve live live (fun entry mem => .inl ⟨mem, fun inside => ?_⟩) (fun link mem _ => ⟨mem, id⟩)
    (fun _ mem => .inl ⟨mem, id⟩)
  have carries := fresh entry mem
  obtain ⟨source, signal⟩ := entry
  have allocated : ∀ (reference : List Nat), reference ≠ Kernel.append processId [process.refCounter + 1] →
      (reference.dropLast == processId && match reference.getLast? with
        | some count => 1 ≤ count && count ≤ process.refCounter + 1
        | none => false) = true →
      (reference.dropLast == processId && match reference.getLast? with
        | some count => 1 ≤ count && count ≤ process.refCounter
        | none => false) = true := by
    intro reference differ owned
    simp only [Bool.and_eq_true, beq_iff_eq] at owned ⊢
    refine ⟨owned.1, ?_⟩
    cases last : reference.getLast? with
    | none => rw [last] at owned; simp at owned
    | some count =>
      rw [last] at owned; simp only [Bool.and_eq_true, decide_eq_true_eq] at owned ⊢
      refine ⟨owned.2.1, ?_⟩
      rcases Nat.lt_or_ge count (process.refCounter + 1) with lower | upper
      · omega
      · exact absurd (by rw [reference_eq_of_allocated owned.1 last, Kernel.append_eq]; congr; omega) differ
  cases signal with
  | down reference reason =>
    simp only [Entry.carries, beq_eq_false_iff_ne] at carries
    simp only [inert] at inside ⊢
    obtain ⟨own, rest⟩ := Bool.and_eq_true_iff.mp inside
    exact Bool.and_eq_true_iff.mpr ⟨allocated reference carries own, rest⟩
  | aliasMessage alias message =>
    simp only [Entry.carries, beq_eq_false_iff_ne] at carries
    simp only [inert] at inside ⊢
    obtain ⟨⟨own, held⟩, rest⟩ := And.imp_left Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp inside)
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨allocated alias carries own, held⟩, rest⟩
  | _ => simpa only [inert] using inside

/-- Removing a monitor and alias keeps a live record clean when no queued signal carries its reference. -/
private theorem Clean.demonitor {gone : PID → Bool} {processId : PID} {process process' : ProcessState}
    {reference : List Nat} (clean : Clean gone processId process) (live : process.exiting = none)
    (live' : process'.exiting = none) (queue : process'.queue = process.queue)
    (refCounter : process'.refCounter = process.refCounter) (links : process'.links = process.links)
    (monitoring : process'.monitoring = Kernel.filter (·.1 != reference) process.monitoring)
    (aliases : process'.aliases = Kernel.erase process.aliases reference)
    (fresh : ∀ entry ∈ process.queue, entry.carries reference = false)
    (monitors : process'.monitors = process.monitors) :
    Clean gone processId process' := by
  refine clean.preserve live live' (fun entry mem => .inl ⟨queue ▸ mem, fun inside => ?_⟩)
    (fun link mem _ => ⟨links ▸ mem, id⟩) (fun _ mem => .inl ⟨monitors ▸ mem, id⟩)
  have carries := fresh entry (queue ▸ mem)
  obtain ⟨source, signal⟩ := entry
  have anyKept : ∀ (other : List Nat), other ≠ reference →
      Kernel.any process'.monitoring (·.1 == other) = Kernel.any process.monitoring (·.1 == other) := by
    intro other differ
    rw [monitoring]
    simp only [Kernel.any_eq, Kernel.filter_eq, List.any_filter]
    congr 1; funext entry
    by_cases same : entry.1 = other
    · subst same; simp [differ]
    · simp [same]
  have containsKept : ∀ (other : List Nat), other ≠ reference →
      Kernel.contains process'.aliases other = Kernel.contains process.aliases other := by
    intro other differ
    rw [aliases]
    simp only [Kernel.contains_eq, Kernel.erase_eq]
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_erase_of_ne differ]
  cases signal with
  | down reference' reason =>
    simp only [Entry.carries, beq_eq_false_iff_ne] at carries
    simp only [inert, refCounter] at inside ⊢
    rwa [anyKept reference' carries] at inside
  | aliasMessage alias message =>
    simp only [Entry.carries, beq_eq_false_iff_ne] at carries
    simp only [inert, refCounter] at inside ⊢
    rwa [anyKept alias carries, containsKept alias carries] at inside
  | _ => simpa only [inert, links] using inside

private theorem CleanOutside.retime {state : State} {except : PID → Prop} (change : List Timer → List Timer)
    (clean : CleanOutside state except) : CleanOutside ((Effect.retime change).apply state) except := by
  intro processId outside process found
  rw [(Effect.KeepsAlive.retime change).gone]
  rw [Effect.record_apply, Effect.record_retime] at found
  exact clean processId outside process found

private theorem CleanOutside.reatomize {state : State} {except : PID → Prop} (change : List Atomics → List Atomics)
    (clean : CleanOutside state except) : CleanOutside ((Effect.reatomize change).apply state) except := by
  intro processId outside process found
  rw [(Effect.KeepsAlive.recordless (effect := Effect.reatomize change) rfl).gone]
  rw [Effect.record_apply, Effect.record_recordless (effect := Effect.reatomize change) rfl] at found
  exact clean processId outside process found

private theorem CleanOutside.retable {state : State} {except : PID → Prop} (change : List Table → List Table)
    (clean : CleanOutside state except) : CleanOutside ((Effect.retable change).apply state) except := by
  intro processId outside process found
  rw [(Effect.KeepsAlive.recordless (effect := Effect.retable change) rfl).gone]
  rw [Effect.record_apply, Effect.record_recordless (effect := Effect.retable change) rfl] at found
  exact clean processId outside process found

private theorem CleanOutside.cancelTimer {state : State} {except : PID → Prop} (change : List Timer → List Timer)
    (clean : CleanOutside state except) : CleanOutside ((Effect.cancelTimer change).apply state) except := by
  intro processId outside process found
  rw [(Effect.KeepsAlive.cancelTimer change).gone]
  rw [Effect.record_apply, Effect.record_cancelTimer] at found
  exact clean processId outside process found

/-- Changing a record by an effect or by `State.modify` gives the same records. -/
private theorem Effect.apply_modify_record (state : State) (processId other : PID) (change : ProcessState → ProcessState) :
    ((Effect.modify processId change).apply state).record other = (state.modify processId change).record other :=
  ((Realizes.modify state processId change).records other).symm

private theorem Effect.apply_modify_alive (state : State) (processId other : PID) (change : ProcessState → ProcessState) :
    ((Effect.modify processId change).apply state).alive other = (state.modify processId change).alive other := by
  simp only [State.alive, Effect.apply_modify_record]

private theorem Effect.apply_modify_process (state : State) (processId other : PID) (change : ProcessState → ProcessState) :
    ((Effect.modify processId change).apply state).process other = (state.modify processId change).process other := by
  simp only [State.process, Effect.apply_modify_record]

private theorem Effect.apply_modify_parkedMonitored (state : State) (processId other : PID)
    (change : ProcessState → ProcessState) :
    ((Effect.modify processId change).apply state).parkedMonitored other =
      (state.modify processId change).parkedMonitored other := by
  simp only [State.parkedMonitored, Effect.apply_modify_process]

private theorem State.record_modify_of_records {state other : State} {processId target : PID}
    {change : ProcessState → ProcessState}
    (records : ∀ processId, other.record processId = state.record processId) :
    (other.modify processId change).record target = (state.modify processId change).record target := by
  unfold State.modify
  rw [records]
  split
  · simp only [State.record_set, records]
  · exact records target

/-- Unparking decides alike at states with the same records. -/
private theorem State.unparkEffect_records {state other : State} (processId : PID)
    (records : ∀ processId, other.record processId = state.record processId) :
    other.unparkEffect processId = state.unparkEffect processId := by
  have process : ∀ processId, other.process processId = state.process processId := fun processId => by
    simp [State.process, records]
  refine State.unparkEffect_congr (by rw [process]) fun target _ _ => ?_
  simp only [State.alive]
  rw [State.record_modify_of_records records]

private theorem CleanOutside.retimeIf {state : State} {except : PID → Prop} (condition : Prop) [Decidable condition]
    (change : List Timer → List Timer) (clean : CleanOutside state except) :
    CleanOutside ((if condition then Effect.retime change else {}).apply state) except := by
  split
  · exact CleanOutside.retime change clean
  · simpa [Effect.apply_empty] using clean

private theorem State.parkedMonitored_modify (state : State) (changed processId : PID)
    (change : ProcessState → ProcessState) (parked : ∀ process, (change process).parked = process.parked)
    (monitoring : ∀ process, (change process).monitoring = process.monitoring) :
    (state.modify changed change).parkedMonitored processId = state.parkedMonitored processId := by
  have parked' := State.process_modify_keeps (state := state) (processId := changed) (other := processId)
    (get := (·.parked)) parked
  have monitoring' := State.process_modify_keeps (state := state) (processId := changed) (other := processId)
    (get := (·.monitoring)) monitoring
  simp only [State.parkedMonitored]
  rw [parked', monitoring']

private theorem Effect.KeepsAlive.live_of_record {effect : Effect} (keeps : effect.KeepsAlive) {state : State}
    {processId : PID} {process : ProcessState} (found : (effect.apply state).record processId = some process)
    (alive : state.alive processId = true) : process.exiting = none := by
  have := keeps processId (state.record processId)
  rw [← Effect.record_apply, found] at this
  simp only [State.alive] at alive
  cases record : state.record processId with
  | none => rw [record] at alive; simp at alive
  | some original =>
    rw [record] at alive this
    simp only [liveOf] at this alive
    rw [alive] at this; simpa using this

/-- Normalizing after a confined own step that does not end the process changes no record. -/
private theorem Task.ownEffect_clean {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {processId : PID} {task : Task α}
    (sorted : state.Sorted) (normalized : state.normalize = state)
    (confined : Config.confined (.running state tasks finished false) (.own processId) = true)
    (lookup : Kernel.lookup processId tasks = some task)
    (continues : ∀ value, task.computation ≠ .ok value) (raises : ∀ exception, task.computation ≠ .error exception) :
    CleanOutside ((task.ownEffect state processId).apply state) (fun _ => False) := by
  have clean : CleanOutside state (fun _ => False) := fun _ _ _ found => Clean.of_normalized sorted normalized found
  obtain ⟨computation, finish, wait, loop⟩ := task
  cases wait with
  | some => simpa [Task.ownEffect, Effect.apply_empty] using clean
  | none =>
  simp only [Config.confined, lookup, Bool.and_eq_true] at confined
  obtain ⟨⟨alive, monitored⟩, confined⟩ := confined
  have record : ∃ process, state.record processId = some process ∧ process.exiting = none := by
    simp only [State.alive] at alive
    cases found : state.record processId with
    | none => rw [found] at alive; simp at alive
    | some process => rw [found] at alive; exact ⟨process, rfl, by simpa using alive⟩
  obtain ⟨process, found, live⟩ := record
  have same : state.process processId = process := by simp [State.process, found]
  have notGone : state.gone processId = false := by simp [State.gone, alive]
  cases computation with
  | ok value => exact absurd rfl (continues value)
  | error exception => exact absurd rfl (raises exception)
  | get | set | schedule => simp at confined
  | send destination message =>
    exact CleanOutside.send clean (by simp) alive monitored (fun _ _ _ => by simp [inert]) (by simp) (by simp)
  | receive timeout select next =>
    simp only at confined
    simp only [Task.ownEffect]
    rw [show selectMessage (select (state.view processId)) (state.process processId).mailbox = none by simp_all]
    cases timeout with
    | finite => exact clean.unpark (by simp) alive monitored
    | _ => simpa [Effect.apply_empty] using clean
  | request query next =>
    cases query with
    | persistentGet | persistentPut | persistentErase | persistentAwait | atomics | ets =>
      simp only [Task.ownEffect, State.fusedSend]
      exact CleanOutside.recordless (State.requestEffect_recordless state processId rfl (fun _ => by simp_all)).1 sorted normalized
    | demonitor reference flush info =>
      simp at confined
    | cancelTimer reference =>
      simp only [Task.ownEffect, State.fusedSend, State.requestEffect]
      split
      · refine CleanOutside.andThen (CleanOutside.modify (fun _ => rfl) (CleanOutside.cancelTimer _ clean)
          fun _ process' found' => ?_)
        rw [Effect.record_apply, Effect.record_cancelTimer, found] at found'; cases found'
        rw [(Effect.KeepsAlive.cancelTimer _).gone]
        exact (clean processId (by simp) process found).neutral live live rfl rfl rfl rfl rfl fun _ mem => .inl mem
      · simpa [Effect.apply_empty] using clean
    | alive target =>
      simp only [Task.ownEffect, State.fusedSend, State.requestEffect]
      split
      · simpa [Effect.apply_empty] using clean
      · split
        · rename_i targetAlive
          refine CleanOutside.enqueue clean (fun _ _ _ => by simp [inert, notGone]) (fun dead => ?_) (by simp)
            (fun _ _ equal => by simp at equal)
          rw [targetAlive] at dead; simp at dead
        · refine CleanOutside.enqueue clean (fun _ _ _ => by simp [inert]) (fun dead => ?_) (by simp)
            (fun _ _ equal => by simp at equal)
          rw [alive] at dead; simp at dead
    | processInfo target =>
      simp only [Task.ownEffect, State.fusedSend, State.requestEffect]
      split
      · simpa [Effect.apply_empty] using clean
      · split
        · rename_i targetAlive
          refine CleanOutside.enqueue clean (fun _ _ _ => by simp [inert, notGone]) (fun dead => ?_) (by simp)
            (fun _ _ equal => by simp at equal)
          rw [targetAlive] at dead; simp at dead
        · simpa [Effect.apply_empty] using clean
    | sendAlias alias message =>
      simp only [Task.ownEffect, State.fusedSend, State.requestEffect]
      refine CleanOutside.send clean (by simp) alive monitored (fun process' found' live' => ?_) (by simp) (by simp)
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at confined
      have alive' : state.alive alias.dropLast = true := by simp [State.alive, found', live']
      rcases confined with dead | notInert
      · rw [alive'] at dead; simp at dead
      · rw [State.inertEntry_eq] at notInert
        have : state.process alias.dropLast = process' := by simp [State.process, found']
        rw [this] at notInert
        rwa [inert_congr (process' := queueAt _ _ process') (process := process') rfl rfl rfl rfl]
    | monitor target alias =>
      have monitorClean : CleanOutside ((state.requestEffect processId (.monitor target alias)).apply state)
          (fun _ => False) := by
        simp only [Kernel.any_eq, Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true] at confined
        let allocate := fun process : ProcessState => { process with refCounter := process.refCounter + 1 }
        have allocated : CleanOutside ((allocateEffect processId).apply state) (fun _ => False) :=
          CleanOutside.modify (change := allocate) (fun _ => rfl) clean fun _ process' found' => by
            rw [found] at found'; cases found'
            exact (clean processId (by simp) process found).allocate live fun entry mem => by
              have := confined entry (same ▸ mem); simpa [same] using this
        simp only [State.requestEffect, State.allocate]
        refine CleanOutside.andThen ?_
        split
        · simpa [Effect.apply_empty] using allocated
        · refine CleanOutside.andThen ?_
          have records := Effect.apply_modify_record state processId (change := allocate)
          rw [← State.unparkEffect_records processId records]
          have aliveAllocated : ((allocateEffect processId).apply state).alive processId = true := by
            unfold allocateEffect
            rw [Effect.apply_modify_alive]
            exact (State.alive_modify _ _ _ allocate fun _ => rfl).trans alive
          have monitoredAllocated : ((allocateEffect processId).apply state).parkedMonitored processId = true := by
            unfold allocateEffect
            rw [Effect.apply_modify_parkedMonitored]
            refine (State.parkedMonitored_modify state processId processId _ ?_ ?_).trans monitored <;>
              intro process <;> rfl
          have unparked := CleanOutside.unpark allocated (by simp) aliveAllocated monitoredAllocated
          refine CleanOutside.modify (fun _ => rfl) unparked fun _ process' found' => ?_
          have live' : process'.exiting = none :=
            Effect.KeepsAlive.live_of_record (State.unparkEffect_keepsAlive _ _) found' (by
              first
                | exact aliveAllocated
                | (rw [Effect.apply_modify_alive]; exact (State.alive_modify _ _ _ _ fun _ => rfl).trans alive))
          refine (unparked processId (by simp) process' found').grow live' live' rfl rfl
            (fun entry mem => by simp [Kernel.append_eq, mem]) (fun alias' mem => ?_) rfl (fun _ mem => .inl mem)
          split <;> simp [Kernel.append_eq, mem]
      simp only [Task.ownEffect]
      split
      · rename_i alias' target' message rest' value replied fused found'
        obtain ⟨queryEq, -, differ, unparked⟩ := State.fusedSend_eq_some fused
        simp only [Request.monitor.injEq] at queryEq
        obtain ⟨rfl, -⟩ := queryEq
        have realizes : Realizes (state.requestEffect processId (.monitor target alias)) state replied := by
          simpa [found', Answer.state] using Realizes.request state processId next (.monitor target alias)
        have parks := State.request_monitor_parks differ unparked (by simp [found]) found'
        have repliedClean := CleanOutside.ofRecords (fun pid => (realizes.record pid).trans
          (Effect.record_apply _ _ _).symm) monitorClean
        have sent := CleanOutside.send (target := target) (signal := .message message) repliedClean (by simp) ((parks.2.1 processId).trans alive) parks.2.2
          (fun _ _ _ => by simp [inert]) (by simp) (by simp)
        refine CleanOutside.ofRecords (fun pid => ?_) sent
        rw [Effect.apply_andThen_record, Effect.record_apply, Effect.record_apply, Effect.record_apply,
          realizes.record]
      · exact monitorClean
    | startTimer destination message duration =>
      simp only [Kernel.any_eq, Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true] at confined
      let allocate := fun process : ProcessState => { process with refCounter := process.refCounter + 1 }
      have allocated : CleanOutside ((allocateEffect processId).apply state) (fun _ => False) :=
        CleanOutside.modify (change := allocate) (fun _ => rfl) clean fun _ process' found' => by
          rw [found] at found'; cases found'
          exact (clean processId (by simp) process found).allocate live fun entry mem => by
            have := confined entry (same ▸ mem); simpa [same] using this
      simp only [Task.ownEffect, State.fusedSend, State.requestEffect, State.allocate]
      refine CleanOutside.andThen ?_
      exact CleanOutside.retimeIf _ _ allocated
    | atomicsNew signed size =>
      simp only [Kernel.any_eq, Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true] at confined
      let allocate := fun process : ProcessState => { process with refCounter := process.refCounter + 1 }
      have allocated : CleanOutside ((allocateEffect processId).apply state) (fun _ => False) :=
        CleanOutside.modify (change := allocate) (fun _ => rfl) clean fun _ process' found' => by
          rw [found] at found'; cases found'
          exact (clean processId (by simp) process found).allocate live fun entry mem => by
            have := confined entry (same ▸ mem); simpa [same] using this
      simp only [Task.ownEffect, State.fusedSend, State.requestEffect, State.allocate]
      refine CleanOutside.andThen ?_
      exact CleanOutside.reatomize _ allocated
    | etsNew name type access heir =>
      simp only [Kernel.any_eq, Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true] at confined
      let allocate := fun process : ProcessState => { process with refCounter := process.refCounter + 1 }
      have allocated : CleanOutside ((allocateEffect processId).apply state) (fun _ => False) :=
        CleanOutside.modify (change := allocate) (fun _ => rfl) clean fun _ process' found' => by
          rw [found] at found'; cases found'
          exact (clean processId (by simp) process found).allocate live fun entry mem => by
            have := confined entry (same ▸ mem); simpa [same] using this
      simp only [Task.ownEffect, State.fusedSend, State.requestEffect, State.allocate]
      refine CleanOutside.andThen ?_
      exact CleanOutside.retable _ allocated
    | _ => simp at confined

/-- A change neutral to inertness applied to a live process keeps a state clean. -/
private theorem CleanOutside.neutral {state : State} {except : PID → Prop} {processId : PID}
    {change : ProcessState → ProcessState} (clean : CleanOutside state except) (alive : state.alive processId = true)
    (keeps : ∀ process, (change process).queue = process.queue ∧ (change process).refCounter = process.refCounter ∧
      (change process).monitoring = process.monitoring ∧ (change process).aliases = process.aliases ∧
      (change process).links = process.links ∧ (change process).exiting = process.exiting ∧
      (change process).monitors = process.monitors) :
    CleanOutside ((Effect.modify processId change).apply state) except := by
  refine CleanOutside.modify (fun process => by rw [(keeps process).2.2.2.2.2.1]) clean fun outside process found => ?_
  have live : process.exiting = none := by simp only [State.alive, found] at alive; simpa using alive
  obtain ⟨queue, refCounter, monitoring, aliases, links, exiting, monitors⟩ := keeps process
  exact (clean _ outside process found).neutral live (exiting.trans live) queue refCounter monitoring aliases links
    fun _ mem => .inl (monitors ▸ mem)

/-- Normalizing after handling a confined kind of signal changes no record. -/
private theorem Task.handleEffect_clean {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {processId : PID} {task : Task α}
    (sorted : state.Sorted) (normalized : state.normalize = state)
    (confined : Config.confined (.running state tasks finished false) (.handle processId) = true) :
    CleanOutside ((task.handleEffect state processId).apply state) (fun _ => False) := by
  have clean : CleanOutside state (fun _ => False) := fun _ _ _ found => Clean.of_normalized sorted normalized found
  simp only [Config.confined, Bool.and_eq_true] at confined
  obtain ⟨alive, confined⟩ := confined
  obtain ⟨process, found, live⟩ : ∃ process, state.record processId = some process ∧ process.exiting = none := by
    simp only [State.alive] at alive
    cases record : state.record processId with
    | none => rw [record] at alive; simp at alive
    | some process => rw [record] at alive; exact ⟨process, rfl, by simpa using alive⟩
  have same : state.process processId = process := by simp [State.process, found]
  cases queue : (state.process processId).queue with
  | nil => simp [queue] at confined
  | cons entry rest =>
    simp only [queue] at confined
    have kind : entry.signal.handledConfined = true := by
      obtain ⟨source, signal⟩ := entry; cases signal <;> simp_all [Signal.handledConfined]
    rw [Task.handleEffect_of_continues queue (by rw [State.handle_confined _ _ _ _ kind])]
    refine CleanOutside.andThen ?_
    -- Removing the oldest signal.
    let pop := fun process : ProcessState => { process with queue := process.queue.drop 1 }
    have popped : CleanOutside ((Effect.modify processId pop).apply state) (fun _ => False) :=
      CleanOutside.modify (fun _ => rfl) clean fun _ process' found' => by
        rw [found] at found'; cases found'
        exact (clean processId (by simp) process found).pop live
    have alivePopped : ((Effect.modify processId pop).apply state).alive processId = true := by
      rw [Effect.apply_modify_alive]; exact (State.alive_modify state processId processId pop fun _ => rfl).trans alive
    have recordPopped : ((Effect.modify processId pop).apply state).record processId = some (pop process) := by
      rw [Effect.record_apply, Effect.record_modify, found]; simp
    have neutralAppend : ∀ (source : PID) (message : Term) (state' : State), CleanOutside state' (fun _ => False) →
        state'.alive processId = true →
          CleanOutside ((appendEffect processId source message).apply state') (fun _ => False) :=
      fun _ message state' clean' alive' => CleanOutside.neutral clean' alive' fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨source, signal⟩ := entry
    cases signal with
    | message message => exact neutralAppend source message _ popped alivePopped
    | aliasMessage alias message =>
      simp only [State.handleEffect]
      split
      · exact neutralAppend source message _ popped alivePopped
      · rw [Effect.apply_empty]; exact popped
    | monitor reference =>
      simp only [State.handleEffect]
      refine CleanOutside.modify (fun _ => rfl) popped fun _ process' found' => ?_
      rw [recordPopped] at found'; cases found'
      have fresh : state.gone source = false := by
        have := ((clean processId (by simp) process found).live_facts live).1 ⟨source, .monitor reference⟩
          (by rw [← same, queue]; exact List.mem_cons_self)
        simpa [inert] using this
      have goneOf := (Effect.KeepsAlive.modify (change := pop) (processId := processId) fun _ => rfl).gone state
      refine (popped processId (by simp) _ recordPopped).grow live live rfl rfl (fun _ mem => mem) (fun _ mem => mem) rfl
        fun monitor mem => ?_
      simp only [Kernel.append_eq, List.mem_append, List.mem_singleton] at mem
      rcases mem with old | rfl
      · exact .inl old
      · exact .inr (by rw [goneOf]; exact fresh)
    | down reference reason =>
      simp only [Kernel.any_eq, Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true] at confined
      simp only [State.handleEffect]
      refine CleanOutside.modify (fun process => by unfold ProcessState.down; dsimp only; (repeat' split) <;> rfl)
        popped fun _ process' found' => ?_
      rw [recordPopped] at found'; cases found'
      have cleanPopped := popped processId (by simp) _ recordPopped
      have fresh : ∀ entry ∈ process.queue.drop 1, entry.carries reference = false := fun entry mem => by
        rw [← same, queue] at mem; simpa using confined entry mem
      unfold ProcessState.down
      dsimp only
      split
      · exact cleanPopped.demonitor (reference := reference) live (by split <;> exact live)
          (by split <;> rfl) (by split <;> rfl) (by split <;> rfl) (by split <;> rfl) (by split <;> rfl) fresh
          (by split <;> rfl)
      · exact cleanPopped.neutral live (by split <;> exact live) (by split <;> rfl) (by split <;> rfl)
          (by split <;> rfl) (by split <;> rfl) (by split <;> rfl) fun monitor mem => .inl (by split at mem <;> exact mem)
    | _ => simp [Signal.handledConfined] at kind

/-- The signals a process that ended still answers. -/
private def _root_.Lynx.Concurrent.Signal.request : Signal → Bool
  | .link | .monitor _ | .isAlive => true
  | _ => false

/-- What normalizing keeps of a record that ended. -/
private def endedShape (process : ProcessState) : ProcessState :=
  { queue := process.queue, children := process.children, exiting := process.exiting }

/-- What a clean record that ended satisfies: only requests from processes not
gone queued, links and watchers not gone, and every other field empty. -/
private theorem Clean.exiting_facts {gone : PID → Bool} {processId : PID} {process : ProcessState} {exiting : Exiting}
    (clean : Clean gone processId process) (ended : process.exiting = some exiting) :
    process = endedShape process ∧
    (∀ entry ∈ process.queue, entry.signal.request = true ∧ gone entry.source = false) ∧
    (∀ target ∈ exiting.links, gone target = false) ∧ (∀ down ∈ exiting.downs, gone down.2 = false) := by
  have equal := clean.1
  unfold normRecord at equal
  rw [ended] at equal
  simp only [Kernel.filter_eq] at equal
  have queue := congrArg ProcessState.queue equal
  have exiting' := congrArg ProcessState.exiting equal
  simp only [ended, Option.some.injEq] at queue exiting'
  have links := congrArg Exiting.links exiting'
  have downs := congrArg Exiting.downs exiting'
  simp only at links downs
  refine ⟨?_, fun entry mem => ?_, fun target mem => ?_, fun down mem => ?_⟩
  · rw [← equal]; simp [endedShape]
  · have := List.filter_eq_self.mp queue entry mem
    obtain ⟨source, signal⟩ := entry
    cases signal <;> simp_all [Signal.request]
  · have := List.filter_eq_self.mp links target mem; simpa using this
  · have := List.filter_eq_self.mp downs down mem; simpa using this

/-- A record that ended with every field but its queue, children
and exiting empty, holding only what normalizing keeps, is clean while something is left. -/
private theorem Clean.exiting {gone : PID → Bool} {processId : PID} {process : ProcessState} {exiting : Exiting}
    (ended : process.exiting = some exiting)
    (shape : process = endedShape process)
    (queue : ∀ entry ∈ process.queue, entry.signal.request = true ∧ gone entry.source = false)
    (links : ∀ target ∈ exiting.links, gone target = false) (downs : ∀ down ∈ exiting.downs, gone down.2 = false)
    (left : process.finished = false) : Clean gone processId process := by
  refine ⟨?_, left⟩
  unfold normRecord
  rw [ended]
  simp only [Kernel.filter_eq]
  rw [List.filter_eq_self.mpr fun entry mem => by
      have := queue entry mem; obtain ⟨source, signal⟩ := entry
      cases signal <;> simp only [Signal.request] at this <;> simp [this.2] <;> simp at this,
    List.filter_eq_self.mpr fun target mem => by simp [links target mem],
    List.filter_eq_self.mpr fun down mem => by simp [downs down mem]]
  conv => rhs; rw [shape]
  simp [endedShape, ended]

/-- Sending from a process with no parked monitor signal only queues the signal. -/
private theorem State.sendEffect_unparked {state : State} {source target : PID} {signal : Signal}
    (unparked : (state.process source).parked = none) :
    state.sendEffect source target signal = state.enqueueEffect source target signal := by
  simp [State.sendEffect, unparked]

/-- A record that ended, changed by keeping what normalizing keeps, stays clean while something is left. -/
private theorem Clean.ended {gone : PID → Bool} {processId : PID} {process process' : ProcessState}
    {exiting exiting' : Exiting} (clean : Clean gone processId process) (ended : process.exiting = some exiting)
    (ended' : process'.exiting = some exiting') (shape : process' = endedShape process')
    (queue : ∀ entry ∈ process'.queue, entry ∈ process.queue)
    (links : ∀ target ∈ exiting'.links, target ∈ exiting.links)
    (downs : ∀ down ∈ exiting'.downs, down ∈ exiting.downs) (left : process'.finished = false) :
    Clean gone processId process' := by
  obtain ⟨-, queueFacts, linkFacts, downFacts⟩ := clean.exiting_facts ended
  exact Clean.exiting ended' shape (fun entry mem => queueFacts entry (queue entry mem))
    (fun target mem => linkFacts target (links target mem)) (fun down mem => downFacts down (downs down mem)) left

/-- Whether the next phase of a process that ended leaves nothing, as `State.phaseFrames` reads it. -/
private def State.lastPhase (state : State) (processId : PID) : Prop :=
  match (state.process processId).exiting with
  | some exiting => match exiting.downs, (state.process processId).queue with
    | _ :: rest, queue => rest = [] ∧ queue = []
    | [], _ :: rest => rest = []
    | [], [] => True
  | none => True

/-- Normalizing after a confined phase changes no record but the process's own
when it leaves nothing. -/
private theorem State.phaseEffect_clean {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {processId : PID}
    (sorted : state.Sorted) (normalized : state.normalize = state)
    (confined : Config.confined (.running state tasks finished false) (.phase processId) = true) :
    CleanOutside ((state.phaseEffect processId).apply state) (fun other => other = processId ∧ state.lastPhase processId) := by
  have clean : CleanOutside state (fun other => other = processId ∧ state.lastPhase processId) :=
    fun _ _ _ found => Clean.of_normalized sorted normalized found
  simp only [Config.confined, Bool.and_eq_true, Option.isNone_iff_eq_none] at confined
  obtain ⟨unparked, confined⟩ := confined
  cases exits : (state.process processId).exiting with
  | none => simp [exits] at confined
  | some exiting =>
    obtain ⟨process, found⟩ : ∃ process, state.record processId = some process := by
      cases record : state.record processId with
      | none => simp [State.process, record] at exits
      | some process => exact ⟨process, rfl⟩
    have same : state.process processId = process := by simp [State.process, found]
    rw [same] at exits unparked
    have cleanOwn := Clean.of_normalized sorted normalized found
    obtain ⟨shape, -, -, -⟩ := cleanOwn.exiting_facts exits
    simp only [same, exits] at confined
    simp only [State.phaseEffect, same, exits]
    -- Queueing what the phase sends, at a state changing only its own record.
    have sends : ∀ (change : ProcessState → ProcessState) (target : PID) (signal : Signal),
        (∀ process, (change process).exiting.isSome = process.exiting.isSome) →
        (∀ process, (change process).parked = process.parked) →
        (∀ process', state.record target = some process' → process'.exiting = none →
          inert state.gone target (queueAt processId signal process') { source := processId, signal } = false) →
        (∀ id, signal ≠ .unlink id) → (∀ reference, signal ≠ .monitor reference) →
        signal ≠ .link → signal ≠ .isAlive →
        (¬ state.lastPhase processId → Clean state.gone processId (change process)) →
        CleanOutside (((Effect.modify processId change).andThen
          ((state.modify processId change).sendEffect processId target signal)).apply state)
          (fun other => other = processId ∧ state.lastPhase processId) := by
      intro change target signal keeps keepsParked fresh notUnlink notMonitor notLink notAlive here
      refine CleanOutside.andThen ?_
      have records := Effect.apply_modify_record state processId (change := change)
      have goneOf := (Effect.KeepsAlive.modify (processId := processId) keeps).gone state
      have changed := CleanOutside.modify keeps clean fun outside process' found' => by
        rw [found] at found'; cases found'
        exact here fun last => outside ⟨rfl, last⟩
      rw [State.sendEffect_unparked (by
          rw [State.process_modify_keeps (get := (·.parked)) keepsParked, same]; exact unparked),
        State.enqueueEffect_congr (state := (Effect.modify processId change).apply state) _
          (by simp only [State.alive, records])]
      refine CleanOutside.enqueue changed (fun process' found' live' => ?_) (fun _ kind => ?_) notUnlink
        (fun _ reference equal => absurd equal (notMonitor reference))
      · rw [goneOf]
        by_cases self : target = processId
        · subst self
          rw [records] at found'
          unfold State.modify at found'; rw [found] at found'
          simp only [State.record_set, ↓reduceIte, Option.some.injEq] at found'
          have := keeps process; rw [found', live', exits] at this; simp at this
        · have : ((Effect.modify processId change).apply state).record target = state.record target := by
            rw [Effect.record_apply, Effect.record_modify]; simp [self]
          rw [this] at found'
          exact fresh process' found' live'
      · cases signal <;> simp at kind <;> first
          | exact absurd rfl (notMonitor _) | exact absurd rfl (notUnlink _) | exact absurd rfl notLink
          | exact absurd rfl notAlive
    -- A signal the phase sends that is not inert at the target in this state.
    have freshOf : ∀ (target : PID) (signal : Signal),
        state.inertEntry target { source := processId, signal } = false →
        ∀ process', state.record target = some process' → process'.exiting = none →
          inert state.gone target (queueAt processId signal process') { source := processId, signal } = false := by
      intro target signal notInert process' found' _
      rw [State.inertEntry_eq] at notInert
      have : state.process target = process' := by simp [State.process, found']
      rw [this] at notInert
      rwa [inert_congr (process' := queueAt _ _ process') (process := process') rfl rfl rfl rfl]
    obtain ⟨reason, links, downs⟩ := exiting
    cases downs with
    | cons down rest =>
      obtain ⟨reference, watcher⟩ := down
      cases links with
      | cons => simp at confined
      | nil =>
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at confined
        refine sends (setDowns rest) watcher (.down reference reason)
          (fun process => by simp only [setDowns]; cases process.exiting <;> rfl) (fun _ => rfl)
          (freshOf watcher _ confined) (by simp) (by simp) (by simp) (by simp) fun notLast => ?_
        refine Clean.ended cleanOwn exits (exiting' := { reason, links := [], downs := rest })
          (by simp [setDowns, exits]) ?_ (fun _ mem => mem) (fun _ mem => mem)
          (fun _ mem => List.mem_cons_of_mem _ mem) ?_
        · rw [shape]; simp [setDowns, endedShape, exits]
        · simp only [State.lastPhase, same, exits] at notLast
          cases rest with
          | nil =>
            have : process.queue ≠ [] := fun empty => notLast ⟨rfl, empty⟩
            cases queue : process.queue with
            | nil => exact absurd queue this
            | cons => simp [ProcessState.finished, setDowns, exits, queue]
          | cons => simp [ProcessState.finished, setDowns, exits]
    | nil =>
      cases links with
      | cons => simp at confined
      | nil =>
        cases queue : process.queue with
        | nil => simp only; rw [Effect.apply_empty]; exact clean
        | cons entry rest =>
          simp only [queue] at confined ⊢
          let pop := fun process : ProcessState => { process with queue := process.queue.drop 1 }
          have here : ¬ state.lastPhase processId → Clean state.gone processId (pop process) := fun notLast => by
            simp only [State.lastPhase, same, exits, queue] at notLast
            refine Clean.ended cleanOwn exits (exiting' := { reason, links := [], downs := [] })
              (by simp [pop, exits]) ?_ (fun _ mem => List.mem_of_mem_drop mem) (fun _ mem => mem) (fun _ mem => mem) ?_
            · rw [shape]; simp [pop, endedShape, exits]
            · cases rest with
              | nil => exact absurd rfl notLast
              | cons => simp [ProcessState.finished, pop, exits, queue]
          obtain ⟨source, signal⟩ := entry
          cases signal with
          | link =>
            exact sends pop source _ (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => by simp [inert])
              (by simp) (by simp) (by simp) (by simp) here
          | isAlive =>
            exact sends pop source _ (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => by simp [inert])
              (by simp) (by simp) (by simp) (by simp) here
          | monitor reference =>
            simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at confined
            exact sends pop source _ (fun _ => rfl) (fun _ => rfl) (freshOf source _ confined)
              (by simp) (by simp) (by simp) (by simp) here
          | _ =>
            simp only [State.answerEffect]
            refine CleanOutside.andThen ?_
            rw [Effect.apply_empty]
            exact CleanOutside.modify (fun _ => rfl) clean fun outside process' found' => by
              rw [found] at found'; cases found'
              exact here fun last => outside ⟨rfl, last⟩

/-- Normalizing after a confined unparking changes no record: no unparking is
confined, as whether it is enabled depends on its process's task. -/
private theorem State.unparkEffect_clean {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {processId : PID}
    (confined : Config.confined (.running state tasks finished false) (.unpark processId) = true) :
    CleanOutside ((state.unparkEffect processId).apply state) (fun _ => False) := by
  simp [Config.confined] at confined

/-- Normalizing after firing a timer changes no record. -/
private theorem State.fireEffect_clean {state : State} (timer : Timer) (sorted : state.Sorted)
    (normalized : state.normalize = state) :
    CleanOutside ((state.fireEffect timer).apply state) (fun _ => False) := by
  have clean : CleanOutside state (fun _ => False) := fun _ _ _ found => Clean.of_normalized sorted normalized found
  simp only [State.fireEffect]
  refine CleanOutside.andThen ?_
  have retimed := CleanOutside.retime (Kernel.filter (·.reference != timer.reference)) clean
  rw [State.enqueueEffect_congr (state := (Effect.retime (Kernel.filter (·.reference != timer.reference))).apply state)
    _ (by simp only [State.alive, Effect.record_apply, Effect.record_retime]; rfl)]
  exact CleanOutside.enqueue retimed (fun _ _ _ => by simp [inert]) (fun _ kind => by simp at kind) (by simp)
    (fun _ _ equal => by simp at equal)

/-- No other record refers to a process that leaves the others alone. -/
private theorem State.refers_of_leavesOthers {state : State} {processId other : PID} {process : ProcessState}
    (leaves : state.leavesOthers processId = true) (differ : other ≠ processId)
    (found : state.record other = some process) : Refers process processId = false := by
  have mem : (other, process) ∈ state.processes := mem_of_lookup found
  simp only [State.leavesOthers, Kernel.all_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at leaves
  rcases leaves (other, process) mem with same | kept
  · exact absurd same differ
  unfold Refers
  cases exiting : process.exiting with
  | none =>
    simp only [exiting, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at kept ⊢
    exact kept
  | some =>
    simp only [exiting] at kept ⊢
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at kept
    simp only [kept, Bool.or_false]

/-- Removing the link to a process that ended keeps a live record clean that does not refer to it. -/
private theorem Clean.unlinked {gone : PID → Bool} {processId target : PID} {process : ProcessState}
    (clean : Clean gone target process) (live : process.exiting = none)
    (refers : Refers process processId = false) : Clean gone target (linkRemoved processId process) := by
  have noAcks : ∀ entry ∈ process.queue, entry.source = processId →
      (entry.signal matches .isAlive | .monitor _) = false := by
    intro entry mem same
    simp only [Refers, live, Bool.or_eq_false_iff, Kernel.any_eq, List.any_eq_false] at refers
    have := refers.1.1 entry mem
    simp only [same, beq_self_eq_true, Bool.true_and] at this
    simpa using this
  refine clean.preserve live live (fun entry mem => .inl ⟨mem, fun inside => ?_⟩)
    (fun link mem _ => ⟨by simp [linkRemoved, Kernel.filter_eq] at mem; exact mem.1, id⟩)
    (fun _ mem => .inl ⟨mem, id⟩)
  obtain ⟨source, signal⟩ := entry
  cases signal with
  | _ => simp only [inert, linkRemoved] at inside ⊢; exact inside

private theorem Refers.unlinked {process : ProcessState} {processId : PID} (refers : Refers process processId = false) :
    Refers (linkRemoved processId process) processId = false := by
  unfold Refers at refers ⊢
  simp only [linkRemoved]
  cases exiting : process.exiting <;> simp only [exiting] at refers ⊢
  · simp only [Bool.or_eq_false_iff] at refers ⊢
    refine ⟨⟨refers.1.1, ?_⟩, refers.2⟩
    simp only [Kernel.any_eq, Kernel.filter_eq, List.any_filter] at refers ⊢
    simp [List.any_eq_false]
    intros; simp_all
  · exact refers

/-- The link exits of a process that ended, applied as they are sent, keep a
state clean but for its own record, while no other record refers to it and
the exits go to live processes. -/
private theorem CleanOutside.eagerExits {processId : PID} {eager : PID → Bool} :
    ∀ (targets : List PID) (state : State), CleanOutside state (· = processId) →
      (∀ other process, other ≠ processId → state.record other = some process → Refers process processId = false) →
      (∀ target, eager target = true → target ≠ processId ∧ state.alive target = true) →
      CleanOutside ((eagerChain processId eager targets).apply state) (· = processId)
  | [], state, clean, _, _ => by simpa [eagerChain, Effect.apply_empty] using clean
  | target :: rest, state, clean, refers, eagerAlive => by
    simp only [eagerChain]
    refine CleanOutside.andThen ?_
    -- The first exit, then the rest from the state it leads to.
    have step : ∀ (effect : Effect), effect.KeepsAlive →
        CleanOutside (effect.apply state) (· = processId) →
        (∀ other process, other ≠ processId → (effect.apply state).record other = some process →
          Refers process processId = false) →
        CleanOutside ((eagerChain processId eager rest).apply (effect.apply state)) (· = processId) :=
      fun effect keeps clean' refers' => CleanOutside.eagerExits rest _ clean' refers' fun target' eager' => by
        obtain ⟨differ, alive⟩ := eagerAlive target' eager'
        exact ⟨differ, (State.alive_eq_of_gone (keeps.gone state) target').trans alive⟩
    split
    · rename_i taken
      obtain ⟨differ, alive⟩ := eagerAlive target taken
      have keepsFirst : (Effect.modify processId (exitingWithout target)).KeepsAlive :=
        Effect.KeepsAlive.modify fun process => by simp only [exitingWithout]; cases process.exiting <;> rfl
      have keeps := keepsFirst.andThen (Effect.KeepsAlive.modify (processId := target)
        (change := linkRemoved processId) fun _ => rfl)
      refine step _ keeps ?_ ?_
      · refine CleanOutside.andThen ?_
        have first := CleanOutside.modify (processId := processId) (change := exitingWithout target)
          (fun process => by simp only [exitingWithout]; cases process.exiting <;> rfl) clean
          fun outside => absurd rfl outside
        refine CleanOutside.modify (fun _ => rfl) first fun _ process found => ?_
        have record : state.record target = some process := by
          rw [Effect.record_apply, Effect.record_modify, ite_eq_right differ] at found; exact found
        have live : process.exiting = none := by simp only [State.alive, record] at alive; simpa using alive
        rw [keepsFirst.gone]
        exact (clean target differ process record).unlinked live (refers target process differ record)
      · intro other process differ' found
        rw [Effect.apply_andThen_record, Effect.record_apply, Effect.record_modify, Effect.record_apply,
          Effect.record_modify, ite_eq_right differ'] at found
        by_cases same : other = target
        · subst same
          cases record : state.record other with
          | none => rw [record] at found; simp at found
          | some original =>
            rw [record] at found; simp only [↓reduceIte, id, Option.map_some, Option.some.injEq] at found; subst found
            exact Refers.unlinked (refers other original differ' record)
        · rw [ite_eq_right same] at found; exact refers other process differ' found
    · rw [Effect.apply_empty]
      exact CleanOutside.eagerExits rest state clean refers eagerAlive

/-- Normalizing after a confined ending changes no record but the process's own. -/
private theorem State.terminateEffect_clean {state : State} {processId : PID} (reason : Term)
    (sorted : state.Sorted) (normalized : state.normalize = state) (alive : state.alive processId = true)
    (leaves : state.leavesOthers processId = true) :
    CleanOutside ((state.terminateEffect processId reason).apply state) (· = processId) := by
  unfold State.terminateEffect
  dsimp only
  refine CleanOutside.andThen ?_
  generalize hfirst : state.dropOwnedEffect processId = retime
  have untimed : ∀ other, retime.record other = id := fun other => by
    rw [← hfirst]; exact State.dropOwnedEffect_record _ _ _
  -- After the process ends: its record is replaced by one that ended, and the others are as they were.
  have recordOf : ∀ (record : ProcessState) other, other ≠ processId →
      ((retime.andThen (Effect.put processId record)).apply state).record other = state.record other := by
    intro record other differ
    rw [Effect.record_apply, Effect.record_andThen, Function.comp, untimed]
    simp [Effect.put, Effect.record, changeOf, Ne.symm differ]
  have recordOwn : ∀ (record : ProcessState),
      ((retime.andThen (Effect.put processId record)).apply state).record processId = some record := by
    intro record
    rw [Effect.record_apply, Effect.record_andThen, Function.comp, untimed]
    simp [Effect.put, Effect.record, changeOf]
  have goneOf : ∀ (record : ProcessState), record.exiting.isSome = true → ∀ other,
      ((retime.andThen (Effect.put processId record)).apply state).gone other =
        if other = processId then true else state.gone other := by
    intro record ended other
    split
    · rename_i same; subst same
      simp only [State.gone, State.alive, recordOwn]
      cases equal : record.exiting <;> simp_all
    · rename_i differ
      simp only [State.gone, State.alive, recordOf record other differ]
  erw [chainEffect_eagerExit processId reason _ _ (by simp [State.alive, State.record_set])]
  refine CleanOutside.eagerExits _ _ (fun other differ process found => ?_)
    (fun other process differ found => ?_) (fun target eager => ?_)
  · rw [recordOf _ other differ] at found
    refine (Clean.of_normalized sorted normalized found).gone fun other' changed => ?_
    rw [goneOf _ rfl] at changed
    split at changed
    · rename_i same; subst same; exact State.refers_of_leavesOthers leaves differ found
    · exact absurd rfl changed
  · rw [recordOf _ other differ] at found
    exact State.refers_of_leavesOthers leaves differ found
  · have differ : target ≠ processId := fun same => by
      subst same; simp [State.eagerLink, State.alive, State.record_set] at eager
    refine ⟨differ, ?_⟩
    simp only [State.eagerLink, Bool.and_eq_true] at eager
    have aliveEnded := eager.1.1.2
    simp only [State.alive, State.record_set, differ, ↓reduceIte] at aliveEnded
    simp only [State.alive, recordOf _ target differ]
    exact aliveEnded

/-- A confined own step of a live process is within its frames. -/
private theorem Effect.InFrames.own {state : State} {tasks : List (PID × Task α)} {finished : Option (Except Exception α)}
    {processId : PID} {task : Task α} {frames : List Frame}
    (alive : state.alive processId = true) (lookup : Kernel.lookup processId tasks = some task)
    (confined : Config.confined (.running state tasks finished false) (.own processId) = true)
    (found : task.ownFrames state processId = some frames) :
    (task.ownEffect state processId).InFrames frames state := by
  obtain ⟨computation, finish, wait, loop⟩ := task
  cases wait with
  | some => simp only [Task.ownEffect]; exact Effect.InFrames.empty _ _
  | none =>
    have confined₀ := confined
    simp only [Config.confined, lookup] at confined
    cases computation with
    | ok =>
      simp only [Task.ownEffect, Task.ownFrames, Option.some.injEq] at found ⊢
      rw [← found]
      exact Effect.InFrames.endStep state processId _ alive (Config.confined_owns lookup confined₀ ⟨rfl, .inl ⟨_, rfl⟩⟩).2
    | error exception =>
      cases exception with
      | exhausted => simp at confined
      | _ =>
        simp only [Task.ownEffect, Task.ownFrames, Option.some.injEq] at found ⊢
        rw [← found]
        exact Effect.InFrames.endStep state processId _ alive
          (Config.confined_owns lookup confined₀ ⟨rfl, .inr ⟨_, rfl⟩⟩).2
    | get | set => simp at confined
    | schedule => simp at confined
    | send destination message =>
      simp only [Task.ownEffect, Task.ownFrames, Option.some.injEq] at found ⊢
      rw [← found]
      exact Effect.InFrames.send state processId destination _
    | receive timeout select =>
      simp only [Task.ownEffect, Task.ownFrames] at found ⊢
      split at found
      · rename_i selected
        simp only [Option.some.injEq] at found
        rw [← found]
        simp only [selected]
        exact Effect.InFrames.receiveStep state processId _ _ (by decide) (by decide)
      · rename_i unselected
        simp only [unselected]
        cases timeout with
        | finite =>
          have parked : (state.process processId).parked = none := by
            simp [unselected] at confined; simp_all
          simp only [State.unparkEffect, parked]
          exact Effect.InFrames.empty _ _
        | _ => exact Effect.InFrames.empty _ _
    | request query next =>
      cases query with
      | persistentGet | persistentPut | persistentErase | persistentAwait | atomics | ets =>
        simp only [Task.ownEffect, State.fusedSend]
        exact Effect.InFrames.recordless (State.requestEffect_recordless state processId rfl (fun _ => by simp_all)).1
      | demonitor reference flush info =>
        simp at confined
      | monitor target alias =>
        have alone : ∀ base, state.requestFrames processId (.monitor target alias) = some base →
            (state.requestEffect processId (.monitor target alias)).InFrames base state := by
          intro base found
          simp only [State.requestFrames] at found
          by_cases self : target = processId
          · subst self
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at found
            rw [← found]
            have first : (allocateEffect target).InFrames [(target, Field.refCounter ||| Field.parked, Field.refCounter)] state :=
              Effect.InFrames.single (fun _ => by framed_update) ⟨4, by decide, .inl (by decide)⟩ (by decide)
            refine first.of_record fun other => ?_
            simp only [State.requestEffect, ↓reduceIte, Effect.record_andThen]; rfl
          · have : (target == processId) = false := by simpa using self
            simp only [this, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at found
            rw [← found]
            exact Effect.InFrames.monitorStep state processId target alias self
        simp only [Task.ownEffect, Task.ownFrames] at found ⊢
        split at found
        · rename_i alias' target' message rest fused
          obtain ⟨queryEq, -, differ, unparked⟩ := State.fusedSend_eq_some fused
          simp only [Request.monitor.injEq] at queryEq
          obtain ⟨rfl, -⟩ := queryEq
          simp only [Option.map_eq_some_iff] at found
          obtain ⟨base, found, rfl⟩ := found
          have differ' : (target == processId) = false := by simpa using differ
          simp only [State.requestFrames, differ', Bool.false_eq_true, ↓reduceIte, unparked,
            Option.some.injEq] at found
          subst found
          obtain ⟨replied, foundReplied⟩ := State.request_monitor state processId next target alias
          simp only [fused, foundReplied]
          have recorded : (state.record processId).isSome = true := by
            unfold State.alive at alive
            split at alive <;> simp_all
          exact Effect.InFrames.fusedStep differ unparked recorded foundReplied
        · rename_i unfused
          simp only [unfused]
          exact alone _ found
      | startTimer destination message duration =>
        simp only [Task.ownEffect, State.requestEffect, Task.ownFrames, State.fusedSend, State.requestFrames,
          Option.some.injEq] at found ⊢
        rw [← found]
        exact Effect.InFrames.startTimerStep state processId destination _ _ fun _ => by split <;> rfl
      | atomicsNew signed size =>
        simp only [Task.ownEffect, State.requestEffect, Task.ownFrames, State.fusedSend, State.requestFrames,
          Option.some.injEq] at found ⊢
        rw [← found]
        exact Effect.InFrames.newStep state processId _ _ fun _ => rfl
      | etsNew name type access heir =>
        simp only [Task.ownEffect, State.requestEffect, Task.ownFrames, State.fusedSend, State.requestFrames,
          Option.some.injEq] at found ⊢
        rw [← found]
        exact Effect.InFrames.newStep state processId _ _ fun _ => rfl
      | cancelTimer reference =>
        simp only [Task.ownEffect, State.requestEffect, Task.ownFrames, State.fusedSend, State.requestFrames,
          Option.some.injEq] at found ⊢
        rw [← found]
        split
        · exact Effect.InFrames.cancelTimerStep state processId _ _
        · exact Effect.InFrames.empty _ _
      | alive target =>
        simp only [Task.ownEffect, State.requestEffect, Task.ownFrames, State.fusedSend, State.requestFrames] at found ⊢
        by_cases self : target = processId
        · simp only [self, ↓reduceIte]; exact Effect.InFrames.empty _ _
        · have : (target == processId) = false := by simpa using self
          simp only [this, self, Bool.false_eq_true, ↓reduceIte] at found ⊢
          split at found
          · rename_i targetAlive
            simp only [targetAlive, ↓reduceIte, Option.some.injEq] at found ⊢
            rw [← found]
            exact Effect.InFrames.enqueue state processId target _
          · rename_i targetDead
            simp only [targetDead, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at found ⊢
            rw [← found]
            exact Effect.InFrames.flushStep state processId target alive
      | processInfo target =>
        simp only [Task.ownEffect, State.requestEffect, Task.ownFrames, State.fusedSend, State.requestFrames] at found ⊢
        by_cases self : target = processId
        · simp only [self, ↓reduceIte]; exact Effect.InFrames.empty _ _
        · have : (target == processId) = false := by simpa using self
          simp only [this, self, Bool.false_eq_true, ↓reduceIte] at found ⊢
          split at found
          · rename_i targetAlive
            simp only [targetAlive, ↓reduceIte, Option.some.injEq] at found ⊢
            rw [← found]
            exact Effect.InFrames.enqueue state processId target _
          · rename_i targetDead
            simp only [targetDead, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at found ⊢
            rw [← found]
            exact Effect.InFrames.empty _ _
      | sendAlias alias message =>
        simp only [Task.ownEffect, State.requestEffect, Task.ownFrames, State.fusedSend, State.requestFrames,
          Option.some.injEq] at found ⊢
        rw [← found]
        exact Effect.InFrames.send state processId _ _
      | _ => simp at confined

/-! ### Assembling: steps by their effects -/

/-- The effect of a step at a running configuration. -/
private def Config.effectOf : Config α → Key → Effect
  | .running state tasks _ false, .own processId =>
      match Kernel.lookup processId tasks with
      | some task => task.ownEffect state processId
      | none => {}
  | .running state tasks _ false, .handle processId =>
      match Kernel.lookup processId tasks with
      | some task => task.handleEffect state processId
      | none => {}
  | .running state _ _ false, .phase processId => state.phaseEffect processId
  | .running state _ _ false, .unpark processId => state.unparkEffect processId
  | .running state _ _ false, .fire reference =>
      match Kernel.find? (·.reference == reference) state.firing with
      | some timer => state.fireEffect timer
      | none => {}
  | .running state _ _ false, .commit => state.commitEffect
  | _, _ => {}

/-- Only a process that does not return steps to exhaustion. -/
private theorem Task.own_exhausted {state : State} {processId : PID} {task : Task α} {transition : Transition α}
    (mem : transition ∈ task.own state processId) (exhausted : transition.exhausted = true) :
    task.wait = none ∧ task.computation = .error .exhausted := by
  obtain ⟨computation, finish, wait, loop⟩ := task
  cases wait with
  | some => simp [Task.own] at mem
  | none =>
    cases computation with
    | error exception =>
      cases exception <;> simp only [Task.own, List.mem_singleton] at mem <;> subst mem <;>
        simp [Task.returned, Task.ended] at exhausted
      exact ⟨rfl, rfl⟩
    | receive timeout select next =>
      simp only [Task.own] at mem
      split at mem
      · simp only [List.mem_singleton] at mem; subst mem; simp at exhausted
      · repeat' split at mem
        all_goals simp_all
    | request query next =>
      simp only [Task.own] at mem
      (repeat' split at mem) <;> simp only [List.mem_singleton, List.not_mem_nil] at mem <;> subst mem <;> simp at exhausted
    | _ => simp only [Task.own, List.mem_singleton, Task.returned, Task.ended] at mem <;> subst mem <;> simp at exhausted

/-- Handling a signal never steps to exhaustion. -/
private theorem Task.handle_not_exhausted {state : State} {processId : PID} {task : Task α} {transition : Transition α}
    (mem : transition ∈ task.handle state processId) : transition.exhausted = false := by
  simp only [Task.handle] at mem
  split at mem
  · simp at mem
  · split at mem
    · simp only [List.mem_singleton] at mem; subst mem; rfl
    · split at mem <;> simp only [List.mem_singleton] at mem <;> subst mem <;> rfl

/-- A confined own step is not one the process did not return from. -/
private theorem Config.own_not_exhausted {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {processId : PID} {task : Task α} {transition : Transition α}
    (confined : Config.confined (.running state tasks finished false) (.own processId) = true)
    (lookup : Kernel.lookup processId tasks = some task) (head : (task.own state processId).head? = some transition) :
    transition.exhausted = false := by
  cases exhausted : transition.exhausted
  · rfl
  obtain ⟨computation, finish, wait, loop⟩ := task
  obtain ⟨waits, computes⟩ := Task.own_exhausted (List.mem_of_head? head) exhausted
  simp only at waits computes
  simp only [Config.confined, lookup, waits, computes, Bool.and_false, Bool.false_eq_true] at confined

/-- A confined step leads to its effect's state, normalized, which keeps the
records sorted and the elapsed oracle. -/
private theorem Config.stepOf_effect {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {key : Key} {event : Event} {next : Config α}
    {elapsed : PID → Nat → Nat} (within : state.Within elapsed)
    (confined : Config.confined (.running state tasks finished false) key = true)
    (step : (Config.running state tasks finished false).stepOf key = some (event, next)) :
    ∃ raw tasks' finished', Realizes ((Config.running state tasks finished false).effectOf key) state raw ∧
      raw.Within elapsed ∧ next = .running raw.normalize tasks' finished' false := by
  cases key with
  | choose => simp [Config.confined] at confined
  | commit =>
    simp only [Config.stepOf, Option.map_eq_some_iff, Prod.mk.injEq] at step
    obtain ⟨update, -, -, rfl⟩ := step
    exact ⟨_, _, _, Realizes.commit state, within.commit, rfl⟩
  | own processId =>
    obtain ⟨task, transition, lookup, head, rfl⟩ := Config.stepOf_own step
    have exhausted := Config.own_not_exhausted confined lookup head
    refine ⟨transition.state, rewriteTask processId (fun _ => transition.tasks) tasks,
      transition.finished.orElse fun _ => finished, ?_, within.own (List.mem_of_head? head), by simp [exhausted]⟩
    simp only [Config.effectOf, lookup]
    exact Realizes.own (List.mem_of_head? head)
  | handle processId =>
    obtain ⟨task, transition, lookup, head, rfl⟩ := Config.stepOf_handle step
    have exhausted : transition.exhausted = false := Task.handle_not_exhausted (List.mem_of_head? head)
    refine ⟨transition.state, rewriteTask processId (fun _ => transition.tasks) tasks,
      transition.finished.orElse fun _ => finished, ?_, within.handleStep (List.mem_of_head? head), by simp [exhausted]⟩
    simp only [Config.effectOf, lookup]
    exact Realizes.handleStep (List.mem_of_head? head)
  | phase processId =>
    simp only [Config.stepOf, Option.map_eq_some_iff, Prod.mk.injEq] at step
    obtain ⟨raw, phase, -, rfl⟩ := step
    exact ⟨raw, _, _, Realizes.phase phase, within.phase phase, rfl⟩
  | unpark processId => simp [Config.confined] at confined
  | fire reference =>
    simp only [Config.stepOf, Option.map_eq_some_iff, Prod.mk.injEq] at step
    obtain ⟨timer, found, -, rfl⟩ := step
    refine ⟨_, _, _, ?_, within.fire timer, rfl⟩
    simp only [Config.effectOf, found]
    exact Realizes.fire state timer
  | link => simp [Config.confined] at confined
  | release => simp [Config.confined] at confined

/-! ### Assembling: frames that read heads only where there are some -/

/-- Each entry of frames reads a queue's tail only with its head, and its head
without its tail only where the queue has a signal. -/
private def HeadSafe (frames : List Frame) (state : State) : Prop :=
  ∀ entry ∈ frames, (entry.2.1.testBit tailBit = true → entry.2.1.testBit headBit = true) ∧
    (entry.2.1.testBit headBit = true → entry.2.1.testBit tailBit = true ∨ (state.process entry.1).queue ≠ [])

private theorem HeadSafe.quiet {frames : List Frame} {state : State}
    (quiet : ∀ entry ∈ frames, entry.2.1.testBit headBit = false ∧ entry.2.1.testBit tailBit = false) :
    HeadSafe frames state := fun entry mem =>
  ⟨fun read => by rw [(quiet entry mem).2] at read; simp at read,
    fun read => by rw [(quiet entry mem).1] at read; simp at read⟩

private theorem HeadSafe.cons {entry : Frame} {frames : List Frame} {state : State}
    (first : (entry.2.1.testBit tailBit = true → entry.2.1.testBit headBit = true) ∧
      (entry.2.1.testBit headBit = true → entry.2.1.testBit tailBit = true ∨ (state.process entry.1).queue ≠ []))
    (rest : HeadSafe frames state) : HeadSafe (entry :: frames) state := fun entry' mem => by
  rcases List.mem_cons.mp mem with rfl | mem
  · exact first
  · exact rest entry' mem

/-- Frames reading heads only where there are some meet what keeping their reads needs. -/
private theorem HeadSafe.reads {frames : List Frame} {state : State} (safe : HeadSafe frames state) :
    (∀ processId process, state.record processId = some process → readsOf frames processId headBit →
      readsOf frames processId tailBit ∨ process.queue ≠ []) ∧
    (∀ processId, readsOf frames processId tailBit → readsOf frames processId headBit) := by
  refine ⟨fun processId process found read => ?_, fun processId read => ?_⟩
  · simp only [readsOf, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at read
    obtain ⟨entry, mem, same, set⟩ := read
    rcases (safe entry mem).2 set with tail | nonempty
    · exact .inl (List.any_eq_true.mpr ⟨entry, mem, by simp [same, tail]⟩)
    · rw [same] at nonempty
      exact .inr (by simpa [State.process, found] using nonempty)
  · simp only [readsOf, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at read
    obtain ⟨entry, mem, same, set⟩ := read
    exact List.any_eq_true.mpr ⟨entry, mem, by simp [same, (safe entry mem).1 set]⟩

private theorem sendFrames_headSafe (state other : State) (source target : PID) (signal : Signal) :
    HeadSafe (state.sendFrames source target signal) other :=
  HeadSafe.quiet fun _ mem => ⟨(sendFrames_quiet mem).1, (sendFrames_quiet mem).2.1⟩

private theorem enqueueFrames_headSafe (state other : State) (source target : PID) (signal : Signal) :
    HeadSafe (state.enqueueFrames source target signal) other :=
  HeadSafe.quiet fun _ mem => ⟨(enqueueFrames_quiet mem).1, (enqueueFrames_quiet mem).2.1⟩

private theorem HeadSafe.literal {processId : PID} {reads writes : Nat} {state : State}
    (tail : reads.testBit tailBit = true → reads.testBit headBit = true)
    (head : reads.testBit headBit = true → reads.testBit tailBit = true ∨ (state.process processId).queue ≠ []) :
    (((processId, reads, writes) : Frame).2.1.testBit tailBit = true →
      ((processId, reads, writes) : Frame).2.1.testBit headBit = true) ∧
    (((processId, reads, writes) : Frame).2.1.testBit headBit = true →
      ((processId, reads, writes) : Frame).2.1.testBit tailBit = true ∨
        (state.process ((processId, reads, writes) : Frame).1).queue ≠ []) := ⟨tail, head⟩

/-- An entry reading no queue reads heads only where there are some. -/
private theorem HeadSafe.quietFrame {processId : PID} {reads writes : Nat} {state : State}
    (head : reads.testBit headBit = false) (tail : reads.testBit tailBit = false) :
    (((processId, reads, writes) : Frame).2.1.testBit tailBit = true →
      ((processId, reads, writes) : Frame).2.1.testBit headBit = true) ∧
    (((processId, reads, writes) : Frame).2.1.testBit headBit = true →
      ((processId, reads, writes) : Frame).2.1.testBit tailBit = true ∨
        (state.process ((processId, reads, writes) : Frame).1).queue ≠ []) :=
  HeadSafe.literal (fun read => by simp [tail] at read) (fun read => by simp [head] at read)

/-- An entry reading a queue's head and tail reads heads only where there are
some. -/
private theorem HeadSafe.bothFrame {processId : PID} {reads writes : Nat} {state : State}
    (head : reads.testBit headBit = true) (tail : reads.testBit tailBit = true) :
    (((processId, reads, writes) : Frame).2.1.testBit tailBit = true →
      ((processId, reads, writes) : Frame).2.1.testBit headBit = true) ∧
    (((processId, reads, writes) : Frame).2.1.testBit headBit = true →
      ((processId, reads, writes) : Frame).2.1.testBit tailBit = true ∨
        (state.process ((processId, reads, writes) : Frame).1).queue ≠ []) :=
  HeadSafe.literal (fun _ => head) (fun _ => .inl tail)

/-- The frames of a process ending read heads only where there are some. -/
private theorem endFrames_headSafe (state : State) (processId : PID) :
    HeadSafe (state.endFrames processId) state := by
  rw [endFrames_eq]
  refine HeadSafe.cons (HeadSafe.bothFrame (by decide) (by decide)) fun entry mem => ?_
  obtain ⟨target, rfl⟩ := mem_eagerFrame mem
  obtain ⟨tail, -, head, -⟩ := eagerFrame_bits state processId target
  exact ⟨fun read => by rw [tail] at read; simp at read, fun read => .inr (head read)⟩

/-- The frames of a confined step read heads only where there are some. -/
private theorem Config.headSafe {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {key : Key} {frames : List Frame}
    (confined : Config.confined (.running state tasks finished false) key = true)
    (found : (Config.running state tasks finished false).frames key = some frames) :
    HeadSafe frames state := by
  cases key with
  | choose => simp [Config.confined] at confined
  | commit =>
    simp only [Config.frames, Option.some.injEq] at found; rw [← found]
    exact HeadSafe.quiet fun entry mem => by simp only [List.mem_singleton] at mem; subst mem; decide
  | own processId =>
    simp only [Config.frames, Option.bind_eq_some_iff] at found
    obtain ⟨task, lookup, found⟩ := found
    obtain ⟨computation, finish, wait, loop⟩ := task
    cases wait with
    | some => simp only [Task.ownFrames, Option.some.injEq] at found; rw [← found]; intro _ mem; simp at mem
    | none =>
    simp only [Config.confined, lookup, Bool.and_eq_true] at confined
    cases computation with
    | ok =>
      simp only [Task.ownFrames, Option.some.injEq] at found
      rw [← found]
      exact endFrames_headSafe state processId
    | error exception =>
      cases exception with
      | exhausted => simp at confined
      | _ =>
        simp only [Task.ownFrames, Option.some.injEq] at found
        rw [← found]
        exact endFrames_headSafe state processId
    | send => simp only [Task.ownFrames, Option.some.injEq] at found; rw [← found]; exact sendFrames_headSafe _ _ _ _ _
    | receive timeout select next =>
      simp only [Task.ownFrames] at found
      split at found
      · simp only [Option.some.injEq] at found; rw [← found]
        exact HeadSafe.cons (HeadSafe.quietFrame (by decide) (by decide)) (fun _ mem => by simp at mem)
      · rename_i unselected
        have both : ∀ {reads : Nat}, reads.testBit headBit = true → reads.testBit tailBit = true →
            HeadSafe [(processId, reads, 0)] state :=
          fun head tail => HeadSafe.cons (HeadSafe.bothFrame head tail) (fun _ mem => by simp at mem)
        cases timeout with
        | infinity | loop =>
          simp only [Option.some.injEq] at found; rw [← found]
          exact HeadSafe.cons (HeadSafe.quietFrame (by decide) (by decide)) (fun _ mem => by simp at mem)
        | immediate => simp only [Option.some.injEq] at found; rw [← found]; exact both (by decide) (by decide)
        | finite =>
          have parked : (state.process processId).parked = none := by simp_all
          simp only [parked, Option.some.injEq] at found; rw [← found]; exact both (by decide) (by decide)
    | request query next =>
      simp only [Task.ownFrames] at found
      have empty : HeadSafe ([] : List Frame) state := fun _ mem => by simp at mem
      cases query with
      | persistentGet | persistentPut | persistentErase | persistentAwait | atomics | ets =>
        simp only [State.fusedSend, State.requestFrames, Option.some.injEq] at found; rw [← found]
        exact HeadSafe.quiet fun entry mem => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl <;> dsimp only <;> exact ⟨by decide, by decide⟩
      | monitor target alias =>
        have alone : ∀ base, state.requestFrames processId (.monitor target alias) = some base →
            HeadSafe base state := by
          intro base found
          simp only [State.requestFrames] at found
          split at found
          · simp only [Option.some.injEq] at found; rw [← found]
            exact HeadSafe.cons (HeadSafe.quietFrame (by decide) (by decide)) empty
          · simp only [Option.some.injEq] at found; rw [← found]
            refine HeadSafe.cons (HeadSafe.quietFrame (by decide) (by decide)) ?_
            split
            · exact enqueueFrames_headSafe _ _ _ _ _
            · exact empty
        split at found
        · simp only [Option.map_eq_some_iff] at found
          obtain ⟨base, found, rfl⟩ := found
          intro entry mem
          simp only [Kernel.append_eq, List.mem_append] at mem
          rcases mem with mem | mem | mem
          · exact alone base found entry mem
          · exact enqueueFrames_headSafe _ _ _ _ _ entry mem
          · exact enqueueFrames_headSafe _ _ _ _ _ entry mem
        · exact alone _ found
      | demonitor =>
        simp at confined
      | atomicsNew | etsNew =>
        simp only [State.fusedSend, State.requestFrames, Option.some.injEq] at found; rw [← found]
        exact HeadSafe.cons (HeadSafe.quietFrame (by decide) (by decide))
          (HeadSafe.cons (HeadSafe.quietFrame (by decide) (by decide)) empty)
      | startTimer =>
        simp only [State.fusedSend, State.requestFrames, Option.some.injEq] at found; rw [← found]
        exact HeadSafe.cons (HeadSafe.quietFrame (by decide) (by decide))
          (HeadSafe.cons (HeadSafe.quietFrame (by decide) (by decide))
            (HeadSafe.cons (HeadSafe.quietFrame (by decide) (by decide)) empty))
      | cancelTimer =>
        simp only [State.fusedSend, State.requestFrames, Option.some.injEq] at found; rw [← found]
        exact HeadSafe.cons (HeadSafe.quietFrame (by decide) (by decide))
          (HeadSafe.cons (HeadSafe.quietFrame (by decide) (by decide)) empty)
      | alive target =>
        simp only [State.fusedSend, State.requestFrames] at found
        split at found
        · simp only [Option.some.injEq] at found; rw [← found]; exact empty
        · split at found <;> simp only [Option.some.injEq] at found <;> rw [← found]
          · rename_i targetAlive
            simp only [State.enqueueFrames, targetAlive, ↓reduceIte, State.appendFrames]
            exact HeadSafe.cons (HeadSafe.quietFrame (by decide) (by decide)) empty
          · exact HeadSafe.cons (HeadSafe.quietFrame (by decide) (by decide))
              (HeadSafe.cons (HeadSafe.quietFrame (by decide) (by decide)) empty)
      | processInfo target =>
        simp only [State.fusedSend, State.requestFrames] at found
        split at found
        · simp only [Option.some.injEq] at found; rw [← found]; exact empty
        · split at found <;> simp only [Option.some.injEq] at found <;> rw [← found]
          · rename_i targetAlive
            simp only [State.enqueueFrames, targetAlive, ↓reduceIte, State.appendFrames]
            exact HeadSafe.cons (HeadSafe.quietFrame (by decide) (by decide)) empty
          · exact HeadSafe.cons (HeadSafe.quietFrame (by decide) (by decide)) empty
      | sendAlias =>
        simp only [State.fusedSend, State.requestFrames, Option.some.injEq] at found; rw [← found]
        exact sendFrames_headSafe _ _ _ _ _
      | _ => simp at confined
    | _ => simp at confined
  | handle processId =>
    simp only [Config.frames, Option.bind_eq_some_iff] at found
    obtain ⟨task, -, found⟩ := found
    simp only [Task.handleFrames] at found
    cases queue : (state.process processId).queue with
    | nil => simp only [queue, Option.some.injEq] at found; rw [← found]; intro _ mem; simp at mem
    | cons entry rest =>
      simp only [queue] at found
      have own : ∀ {reads writes : Nat}, reads.testBit tailBit = false →
          HeadSafe [(processId, Field.queueHead ||| reads, Field.queueHead ||| writes)] state := fun tail =>
        HeadSafe.cons ⟨fun read => by simp [Nat.testBit_or, tail] at read; exact absurd read (by decide),
          fun _ => .inr (by simp [queue])⟩ (fun _ mem => by simp at mem)
      simp only [Config.confined, Bool.and_eq_true, queue] at confined
      obtain ⟨source, signal⟩ := entry
      cases signal <;> simp at confined <;> simp only [Option.some.injEq] at found <;>
        rw [← found] <;> first | exact own (by decide) | exact own (by split <;> decide)
  | phase processId =>
    simp only [Config.frames] at found
    unfold State.phaseFrames at found
    have empty : HeadSafe ([] : List Frame) state := fun _ mem => by simp at mem
    cases record : state.record processId with
    | none => simp [record] at found
    | some process =>
      have same : state.process processId = process := by simp [State.process, record]
      simp only [record] at found
      cases exits : process.exiting with
      | none => simp [exits] at found
      | some exiting =>
        simp only [exits] at found
        cases downs : exiting.downs with
        | cons down rest =>
          simp only [downs, Option.some.injEq] at found; rw [← found]
          refine HeadSafe.cons ?_ (sendFrames_headSafe _ _ _ _ _)
          split
          · exact HeadSafe.bothFrame (by decide) (by decide)
          · exact HeadSafe.quietFrame (by decide) (by decide)
        | nil =>
          cases queue : process.queue with
          | nil =>
            simp only [downs, queue, Option.some.injEq] at found; rw [← found]
            refine HeadSafe.cons ?_ empty
            split
            · exact HeadSafe.bothFrame (by decide) (by decide)
            · exact HeadSafe.quietFrame (by decide) (by decide)
          | cons entry rest =>
            simp only [downs, queue, Option.some.injEq] at found; rw [← found]
            refine HeadSafe.cons ?_ ?_
            · split
              · exact HeadSafe.bothFrame (by decide) (by decide)
              · exact HeadSafe.literal (fun read => absurd read (by decide)) fun _ => .inr (by simp [same, queue])
            · obtain ⟨source, signal⟩ := entry
              cases signal <;> first | exact sendFrames_headSafe _ _ _ _ _ | exact empty
  | unpark processId =>
    simp only [Config.frames] at found
    split at found
    · simp only [Option.some.injEq] at found; rw [← found]
      exact HeadSafe.cons (HeadSafe.quietFrame (by decide) (by decide)) (enqueueFrames_headSafe _ _ _ _ _)
    · simp at found
  | fire reference =>
    simp only [Config.frames] at found
    split at found
    · simp only [Option.some.injEq] at found; rw [← found]
      exact HeadSafe.cons (HeadSafe.quietFrame (by decide) (by decide)) (enqueueFrames_headSafe _ _ _ _ _)
    · simp at found
  | link => simp [Config.frames] at found
  | release => simp [Config.frames] at found

/-! ### Assembling: no step queues a link -/

/-- Every link signal queued at the second state was queued at the first. -/
private def NoNewLinks (state state' : State) : Prop :=
  ∀ processId process', state'.record processId = some process' → ∀ entry ∈ process'.queue, entry.signal = .link →
    ∃ process, state.record processId = some process ∧ entry ∈ process.queue

private theorem NoNewLinks.refl (state : State) : NoNewLinks state state :=
  fun _ process found _ mem _ => ⟨process, found, mem⟩

private theorem NoNewLinks.trans {first second third : State} (one : NoNewLinks first second)
    (two : NoNewLinks second third) : NoNewLinks first third := fun processId process found entry mem link => by
  obtain ⟨middle, found', mem'⟩ := two processId process found entry mem link
  exact one processId middle found' entry mem' link

private theorem NoNewLinks.andThen {first second : Effect} {state : State}
    (one : NoNewLinks state (first.apply state)) (two : NoNewLinks (first.apply state) (second.apply (first.apply state))) :
    NoNewLinks state ((first.andThen second).apply state) := fun processId process found => by
  rw [Effect.apply_andThen_record] at found
  exact (one.trans two) processId process found

private theorem NoNewLinks.empty (state : State) : NoNewLinks state (({} : Effect).apply state) := by
  rw [Effect.apply_empty]; exact NoNewLinks.refl state

private theorem NoNewLinks.recordless {effect : Effect} (records : effect.records = []) (state : State) :
    NoNewLinks state (effect.apply state) := fun processId process' found entry mem _ => by
  rw [Effect.record_apply, Effect.record_recordless records] at found
  exact ⟨process', found, mem⟩

private theorem NoNewLinks.cancelTimer (state : State) (change : List Timer → List Timer) :
    NoNewLinks state ((Effect.cancelTimer change).apply state) := fun processId process found => by
  rw [Effect.record_apply, Effect.record_cancelTimer] at found
  exact NoNewLinks.refl state processId process found

private theorem NoNewLinks.retime (state : State) (change : List Timer → List Timer) :
    NoNewLinks state ((Effect.retime change).apply state) := fun processId process found => by
  rw [Effect.record_apply, Effect.record_retime] at found
  exact NoNewLinks.refl state processId process found

private theorem NoNewLinks.retimeIf (state : State) (condition : Prop) [Decidable condition]
    (change : List Timer → List Timer) :
    NoNewLinks state ((if condition then Effect.retime change else {}).apply state) := by
  split
  · exact NoNewLinks.retime state change
  · exact NoNewLinks.empty state

private theorem NoNewLinks.modify (state : State) (processId : PID) {change : ProcessState → ProcessState}
    (keeps : ∀ process, ∀ entry ∈ (change process).queue, entry.signal = .link → entry ∈ process.queue) :
    NoNewLinks state ((Effect.modify processId change).apply state) := fun other process found entry mem link => by
  rw [Effect.record_apply, Effect.record_modify] at found
  split at found
  · rename_i same; subst same
    cases record : state.record other with
    | none => rw [record] at found; simp at found
    | some original =>
      rw [record] at found; simp only [Option.map_some, Option.some.injEq] at found; subst found
      exact ⟨original, rfl, keeps original entry mem link⟩
  · exact ⟨process, found, mem⟩

private theorem NoNewLinks.enqueue (state other : State) (source target : PID) (signal : Signal)
    (notLink : signal ≠ .link) : NoNewLinks state ((other.enqueueEffect source target signal).apply state) := by
  have queued : ∀ (processId source' : PID) (signal' : Signal), signal' ≠ .link →
      NoNewLinks state ((Effect.modify processId (queueAt source' signal')).apply state) :=
    fun processId source' signal' notLink' => NoNewLinks.modify state processId fun process entry mem link => by
      have mem' : entry ∈ process.queue ∨ entry = { source := source', signal := signal' } := by
        simpa [queueAt, Kernel.append_eq] using mem
      rcases mem' with old | rfl
      · exact old
      · exact absurd link notLink'
  unfold State.enqueueEffect State.fallbackEffect
  repeat' split
  all_goals first
    | with_reducible exact NoNewLinks.empty state
    | with_reducible exact queued _ _ _ notLink
    | with_reducible exact queued _ _ _ (by simp)
    | exact absurd rfl notLink
    | (exact NoNewLinks.modify state _ fun process entry mem _ => mem)
    | exact NoNewLinks.empty state
    | exact queued _ _ _ notLink
    | exact queued _ _ _ (by simp)

private theorem NoNewLinks.unpark (state other : State) (processId : PID) :
    NoNewLinks state ((other.unparkEffect processId).apply state) := by
  unfold State.unparkEffect
  split
  · exact NoNewLinks.andThen (NoNewLinks.modify state processId fun _ _ mem _ => mem)
      (NoNewLinks.enqueue _ _ _ _ _ (by simp))
  · exact NoNewLinks.empty state

private theorem NoNewLinks.send (state other : State) (source target : PID) (signal : Signal)
    (notLink : signal ≠ .link) : NoNewLinks state ((other.sendEffect source target signal).apply state) := by
  unfold State.sendEffect
  repeat' split
  all_goals first
    | with_reducible exact NoNewLinks.enqueue _ _ _ _ _ notLink
    | with_reducible exact NoNewLinks.andThen (NoNewLinks.unpark _ _ _) (NoNewLinks.enqueue _ _ _ _ _ notLink)
    | exact NoNewLinks.andThen (NoNewLinks.unpark _ _ _) (NoNewLinks.enqueue _ _ _ _ _ notLink)
    | exact NoNewLinks.enqueue _ _ _ _ _ notLink

/-- Replacing a record by one queuing only links the old one queued queues no new link. -/
private theorem NoNewLinks.put {state : State} {processId : PID} {process original : ProcessState}
    (found : state.record processId = some original)
    (kept : ∀ entry ∈ process.queue, entry.signal = .link → entry ∈ original.queue) :
    NoNewLinks state ((Effect.put processId process).apply state) := fun other process' found' entry mem link => by
  rw [Effect.record_apply] at found'
  by_cases self : other = processId
  · subst self
    simp only [Effect.put, Effect.record, changeOf, Option.some.injEq,
      ite_true] at found'
    subst found'
    exact ⟨original, found, kept entry mem link⟩
  · have : (Effect.put processId process).record other = id := by
      simp [Effect.put, Effect.record, changeOf, Ne.symm self]
    rw [this] at found'
    exact ⟨process', found', mem⟩

/-- The link exits of a process that ended queue no link. -/
private theorem NoNewLinks.eagerChain (processId : PID) (eager : PID → Bool) :
    ∀ (targets : List PID) (state : State), NoNewLinks state ((eagerChain processId eager targets).apply state)
  | [], state => NoNewLinks.empty state
  | target :: rest, state => by
    simp only [Lynx.Concurrent.Kernel.eagerChain]
    refine NoNewLinks.andThen ?_ (NoNewLinks.eagerChain processId eager rest _)
    split
    · exact NoNewLinks.andThen (NoNewLinks.modify state processId fun _ _ mem _ => mem)
        (NoNewLinks.modify _ target fun _ _ mem _ => mem)
    · exact NoNewLinks.empty state

/-- An ending queues no link: it keeps the requests of its own queue, and its
link exits only remove links. -/
private theorem NoNewLinks.terminate {state : State} {processId : PID} (reason : Term)
    (alive : state.alive processId = true) :
    NoNewLinks state ((state.terminateEffect processId reason).apply state) := by
  obtain ⟨process, found⟩ : ∃ process, state.record processId = some process := by
    cases record : state.record processId with
    | none => simp [State.alive, record] at alive
    | some process => exact ⟨process, rfl⟩
  have same : state.process processId = process := by simp [State.process, found]
  unfold State.terminateEffect
  dsimp only
  refine NoNewLinks.andThen (NoNewLinks.andThen ?_ ?_) ?_
  · unfold State.dropOwnedEffect
    exact NoNewLinks.andThen (NoNewLinks.retimeIf _ _ _) (NoNewLinks.recordless rfl _)
  · refine NoNewLinks.put (original := process) ?_ fun entry mem _ => ?_
    · simp only [Effect.record_apply, State.dropOwnedEffect_record, id, found]
    · simp only [Kernel.filter_eq, List.mem_filter, same] at mem; exact mem.1
  · erw [chainEffect_eagerExit processId reason _ _ (by simp [State.alive, State.record_set])]
    exact NoNewLinks.eagerChain _ _ _ _

private theorem Effect.publishRecorded_records (processId : PID) (recorded : Option Term) :
    (Effect.publishRecorded processId recorded).records = [] := by
  cases recorded <;> rfl

/-- Starting to end while owning tables keeps the requests queued. -/
private theorem NoNewLinks.die {state : State} {processId : PID} (reason : Term)
    (alive : state.alive processId = true) :
    NoNewLinks state ((state.dieEffect processId reason).apply state) := by
  obtain ⟨process, found⟩ : ∃ process, state.record processId = some process := by
    cases record : state.record processId with
    | none => simp [State.alive, record] at alive
    | some process => exact ⟨process, rfl⟩
  have same : state.process processId = process := by simp [State.process, found]
  unfold State.dieEffect
  refine NoNewLinks.andThen (NoNewLinks.retimeIf _ _ _) ?_
  exact NoNewLinks.modify _ _ fun _ _ mem _ => by
    simp only [ProcessState.ending, Kernel.filter_eq, List.mem_filter] at mem; exact mem.1

private theorem NoNewLinks.stop {state : State} {processId : PID} (reason : Term)
    (alive : state.alive processId = true) :
    NoNewLinks state ((state.stopEffect processId reason).apply state) := by
  unfold State.stopEffect
  split
  · exact NoNewLinks.die reason alive
  · exact NoNewLinks.terminate reason alive

private theorem NoNewLinks.ended {state : State} {processId : PID} (reason : Term)
    (alive : state.alive processId = true) :
    NoNewLinks state ((state.endEffect processId reason).apply state) :=
  NoNewLinks.andThen (NoNewLinks.stop reason alive)
    (NoNewLinks.recordless (Effect.publishRecorded_records _ _) _)

private theorem NoNewLinks.ite {state : State} {first second : Effect} (condition : Prop) [Decidable condition]
    (one : NoNewLinks state (first.apply state)) (two : NoNewLinks state (second.apply state)) :
    NoNewLinks state ((if condition then first else second).apply state) := by
  split
  · exact one
  · exact two

/-- No confined step queues a link signal. -/
private theorem Config.noNewLinks {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {key : Key}
    (confined : Config.confined (.running state tasks finished false) key = true) :
    NoNewLinks state (((Config.running state tasks finished false).effectOf key).apply state) := by
  cases key with
  | choose => simp [Config.confined] at confined
  | commit => exact NoNewLinks.recordless rfl state
  | own processId =>
    simp only [Config.effectOf]
    split
    · rename_i task lookup
      obtain ⟨computation, finish, wait, loop⟩ := task
      cases wait with
      | some => exact NoNewLinks.empty state
      | none =>
      simp only [Config.confined, lookup, Bool.and_eq_true] at confined
      obtain ⟨⟨alive, -⟩, confined⟩ := confined
      cases computation with
      | ok => exact NoNewLinks.ended _ alive
      | error exception =>
        cases exception with
        | exhausted => simp at confined
        | _ => exact NoNewLinks.ended _ alive
      | send => exact NoNewLinks.send _ _ _ _ _ (by simp)
      | receive =>
        simp only [Task.ownEffect]
        split
        · exact NoNewLinks.modify state _ fun _ _ mem _ => mem
        · split
          · exact NoNewLinks.unpark _ _ _
          · exact NoNewLinks.empty state
      | request query next =>
        cases query with
        | persistentGet | persistentPut | persistentErase | persistentAwait | atomics | ets =>
          simp only [Task.ownEffect, State.fusedSend]
          exact NoNewLinks.recordless (State.requestEffect_recordless state processId rfl (fun _ => by simp_all)).1 state
        | monitor target alias =>
          have alone : NoNewLinks state ((state.requestEffect processId (.monitor target alias)).apply state) := by
            simp only [State.requestEffect, State.allocate]
            refine NoNewLinks.andThen (NoNewLinks.modify state _ fun _ _ mem _ => mem) ?_
            split
            · exact NoNewLinks.empty _
            · exact NoNewLinks.andThen (NoNewLinks.unpark _ _ _) (NoNewLinks.modify _ _ fun _ _ mem _ => mem)
          simp only [Task.ownEffect]
          split
          · exact NoNewLinks.andThen alone (NoNewLinks.send _ _ _ _ _ (by simp))
          · exact alone
        | demonitor reference flush info =>
          exact NoNewLinks.andThen (NoNewLinks.modify state _ fun process _ mem _ =>
              (ProcessState.demonitor_keeps reference flush info process).1 _ mem)
            (forgetEffect_cases (holds := fun effect => ∀ state, NoNewLinks state (effect.apply state))
              NoNewLinks.empty (fun _ state => NoNewLinks.modify state _ fun process _ mem _ =>
                (ProcessState.forgetFrom_keeps _ _ process).1 _ mem) _ _)
        | startTimer =>
          simp only [Task.ownEffect, State.fusedSend, State.requestEffect, State.allocate]
          exact NoNewLinks.andThen (NoNewLinks.modify state _ fun _ _ mem _ => mem) (NoNewLinks.retimeIf _ _ _)
        | atomicsNew | etsNew =>
          simp only [Task.ownEffect, State.fusedSend, State.requestEffect, State.allocate]
          exact NoNewLinks.andThen (NoNewLinks.modify state _ fun _ _ mem _ => mem) (NoNewLinks.recordless rfl _)
        | cancelTimer =>
          simp only [Task.ownEffect, State.fusedSend, State.requestEffect]
          split
          · exact NoNewLinks.andThen (NoNewLinks.cancelTimer _ _) (NoNewLinks.modify _ _ fun _ _ mem _ => mem)
          · exact NoNewLinks.empty state
        | alive target =>
          simp only [Task.ownEffect, State.fusedSend, State.requestEffect]
          split
          · exact NoNewLinks.empty state
          · split
            · exact NoNewLinks.enqueue _ _ _ _ _ (by simp)
            · exact NoNewLinks.enqueue _ _ _ _ _ (by simp)
        | processInfo target =>
          simp only [Task.ownEffect, State.fusedSend, State.requestEffect]
          split
          · exact NoNewLinks.empty state
          · split
            · exact NoNewLinks.enqueue _ _ _ _ _ (by simp)
            · exact NoNewLinks.empty state
        | sendAlias => exact NoNewLinks.send _ _ _ _ _ (by simp)
        | _ => simp at confined
      | _ => simp at confined
    · exact NoNewLinks.empty state
  | handle processId =>
    simp only [Config.effectOf]
    split
    · rename_i task lookup
      simp only [Config.confined, Bool.and_eq_true] at confined
      cases queue : (state.process processId).queue with
      | nil => simp [queue] at confined
      | cons entry rest =>
        simp only [queue] at confined
        have kind : entry.signal.handledConfined = true := by
          obtain ⟨source, signal⟩ := entry; cases signal <;> simp_all [Signal.handledConfined]
        rw [Task.handleEffect_of_continues queue (by rw [State.handle_confined _ _ _ _ kind])]
        refine NoNewLinks.andThen (NoNewLinks.modify state _ fun process entry mem _ =>
          List.mem_of_mem_drop mem) ?_
        have keeps : ∀ (state' : State) (processId' : PID) (change : ProcessState → ProcessState),
            (∀ process, (change process).queue = process.queue) →
            NoNewLinks state' ((Effect.modify processId' change).apply state') := fun state' processId' change same =>
          NoNewLinks.modify state' processId' fun process entry mem _ => by rwa [same] at mem
        obtain ⟨source, signal⟩ := entry
        cases signal with
        | message => exact keeps _ _ _ fun _ => rfl
        | aliasMessage =>
          simp only [State.handleEffect]
          split
          · exact keeps _ _ _ fun _ => rfl
          · exact NoNewLinks.empty _
        | monitor => exact keeps _ _ _ fun _ => rfl
        | down reference reason =>
          simp only [State.handleEffect]
          exact keeps _ _ _ fun process => (ProcessState.down_keeps _ reference reason process).1
        | _ => simp [Signal.handledConfined] at kind
    · exact NoNewLinks.empty state
  | phase processId =>
    simp only [Config.effectOf, State.phaseEffect]
    split
    · split
      · exact NoNewLinks.andThen (NoNewLinks.modify state _ fun _ _ mem _ => mem) (NoNewLinks.send _ _ _ _ _ (by simp))
      · split
        · rename_i entry rest _
          refine NoNewLinks.andThen (NoNewLinks.modify state _ fun _ _ mem _ => List.mem_of_mem_drop mem) ?_
          obtain ⟨source, signal⟩ := entry
          cases signal <;> simp only [State.answerEffect] <;>
            first | exact NoNewLinks.empty _ | exact NoNewLinks.send _ _ _ _ _ (by simp)
        · exact NoNewLinks.empty state
    · rename_i live; exact (Config.confined_phase confined live).elim
  | unpark processId => exact NoNewLinks.unpark state state processId
  | fire reference =>
    simp only [Config.effectOf]
    split
    · exact NoNewLinks.andThen (NoNewLinks.retime _ _) (NoNewLinks.enqueue _ _ _ _ _ (by simp))
    · exact NoNewLinks.empty state
  | link => exact NoNewLinks.empty state
  | release => exact NoNewLinks.empty state

/-! ### Assembling: what lies outside records -/

private theorem Effect.Leaves.empty {component : Shared} : ({} : Effect).Leaves component := by
  cases component <;> rfl

private theorem Effect.Leaves.modify {component : Shared} (processId : PID) (change : ProcessState → ProcessState) :
    (Effect.modify processId change).Leaves component := by
  cases component <;> rfl

private theorem Effect.Leaves.put {component : Shared} (processId : PID) (process : ProcessState) :
    (Effect.put processId process).Leaves component := by
  cases component <;> rfl

private theorem Effect.Leaves.retime {component : Shared} (change : List Timer → List Timer)
    (other : component ≠ .timers) : (Effect.retime change).Leaves component := by
  cases component <;> first | rfl | exact absurd rfl other

private theorem Effect.Leaves.cancelTimer {component : Shared} (change : List Timer → List Timer)
    (other : component ≠ .timers) : (Effect.cancelTimer change).Leaves component := by
  cases component <;> first | rfl | exact absurd rfl other

private theorem Effect.Leaves.reshare {component : Shared} (change : PersistentTerms → PersistentTerms)
    (other : component ≠ .persistent) : (Effect.reshare change).Leaves component := by
  cases component <;> first | rfl | exact absurd rfl other

private theorem Effect.Leaves.reatomize {component : Shared} (change : List Atomics → List Atomics)
    (other : component ≠ .atomics) : (Effect.reatomize change).Leaves component := by
  cases component <;> first | rfl | exact absurd rfl other

private theorem Effect.Leaves.retable {component : Shared} (change : List Table → List Table)
    (other : component ≠ .tables) : (Effect.retable change).Leaves component := by
  cases component <;> first | rfl | exact absurd rfl other

private theorem Effect.Leaves.publishRecorded {component : Shared} (processId : PID) (recorded : Option Term)
    (other : component ≠ .published) : (Effect.publishRecorded processId recorded).Leaves component := by
  cases recorded
  · exact Effect.Leaves.empty
  · cases component <;> first | rfl | exact absurd rfl other

private theorem Effect.Leaves.andThen {component : Shared} {first second : Effect}
    (one : first.Leaves component) (two : second.Leaves component) : (first.andThen second).Leaves component := by
  cases component <;> simp only [Effect.Leaves, Effect.andThen] at one two ⊢ <;> rw [one, two]

private theorem Effect.Leaves.ite {component : Shared} {first second : Effect} (condition : Prop)
    [Decidable condition] (one : first.Leaves component) (two : second.Leaves component) :
    (if condition then first else second).Leaves component := by
  split
  · exact one
  · exact two

private theorem Effect.Leaves.timers_getD {effect : Effect} (leaves : effect.Leaves .timers) :
    effect.timers.getD id = id := by
  rw [show effect.timers = none from leaves]; rfl

private theorem Effect.Leaves.persistent_getD {effect : Effect} (leaves : effect.Leaves .persistent) :
    effect.persistent.getD id = id := by
  rw [show effect.persistent = none from leaves]; rfl

private theorem Effect.Leaves.atomics_getD {effect : Effect} (leaves : effect.Leaves .atomics) :
    effect.atomics.getD id = id := by
  rw [show effect.atomics = none from leaves]; rfl

private theorem Effect.Leaves.tables_getD {effect : Effect} (leaves : effect.Leaves .tables) :
    effect.tables.getD id = id := by
  rw [show effect.tables = none from leaves]; rfl

private theorem Effect.Leaves.published_getD {effect : Effect} (leaves : effect.Leaves .published) :
    effect.published.getD id = id := by
  rw [show effect.published = none from leaves]; rfl

private theorem State.enqueueEffect_leaves {component : Shared} (state : State) (source target : PID)
    (signal : Signal) : (state.enqueueEffect source target signal).Leaves component := by
  unfold State.enqueueEffect State.fallbackEffect
  repeat' split
  all_goals first | exact Effect.Leaves.empty | exact Effect.Leaves.modify _ _

private theorem State.unparkEffect_leaves {component : Shared} (state : State) (processId : PID) :
    (state.unparkEffect processId).Leaves component := by
  unfold State.unparkEffect
  split
  · exact (Effect.Leaves.modify _ _).andThen (State.enqueueEffect_leaves _ _ _ _)
  · exact Effect.Leaves.empty

private theorem State.sendEffect_leaves {component : Shared} (state : State) (source target : PID)
    (signal : Signal) : (state.sendEffect source target signal).Leaves component := by
  unfold State.sendEffect
  repeat' split
  all_goals first
    | exact (State.unparkEffect_leaves _ _).andThen (State.enqueueEffect_leaves _ _ _ _)
    | exact State.enqueueEffect_leaves _ _ _ _

private theorem eagerChain_leaves {component : Shared} (processId : PID) (eager : PID → Bool) :
    ∀ targets, (eagerChain processId eager targets).Leaves component
  | [] => Effect.Leaves.empty
  | _ :: rest => (Effect.Leaves.ite _ ((Effect.Leaves.modify _ _).andThen (Effect.Leaves.modify _ _))
      Effect.Leaves.empty).andThen (eagerChain_leaves processId eager rest)

/-- Dropping what a process owns changes only the timers and the tables. -/
private theorem State.dropOwnedEffect_leaves {component : Shared} (state : State) (processId : PID)
    (timers : component ≠ .timers) (tables : component ≠ .tables) :
    (state.dropOwnedEffect processId).Leaves component := by
  unfold State.dropOwnedEffect
  exact (Effect.Leaves.ite _ (Effect.Leaves.retime _ timers) Effect.Leaves.empty).andThen
    (Effect.Leaves.retable _ tables)

private theorem State.terminateEffect_leaves {component : Shared} (state : State) (processId : PID)
    (reason : Term) (timers : component ≠ .timers) (tables : component ≠ .tables) :
    (state.terminateEffect processId reason).Leaves component := by
  unfold State.terminateEffect
  dsimp only
  erw [chainEffect_eagerExit processId reason _ _ (by simp [State.alive, State.record_set])]
  exact ((State.dropOwnedEffect_leaves state processId timers tables).andThen (Effect.Leaves.put _ _)).andThen
    (eagerChain_leaves _ _ _)

private theorem State.dieEffect_leaves {component : Shared} (state : State) (processId : PID)
    (reason : Term) (timers : component ≠ .timers) : (state.dieEffect processId reason).Leaves component := by
  unfold State.dieEffect
  exact (Effect.Leaves.ite _ (Effect.Leaves.retime _ timers) Effect.Leaves.empty).andThen (Effect.Leaves.modify _ _)

private theorem State.stopEffect_leaves {component : Shared} (state : State) (processId : PID)
    (reason : Term) (timers : component ≠ .timers) (tables : component ≠ .tables) :
    (state.stopEffect processId reason).Leaves component := by
  unfold State.stopEffect
  split
  · exact State.dieEffect_leaves state processId reason timers
  · exact State.terminateEffect_leaves state processId reason timers tables

private theorem State.endEffect_leaves {component : Shared} (state : State) (processId : PID) (reason : Term)
    (timers : component ≠ .timers) (tables : component ≠ .tables) (published : component ≠ .published) :
    (state.endEffect processId reason).Leaves component :=
  (State.stopEffect_leaves state processId reason timers tables).andThen
    (Effect.Leaves.publishRecorded _ _ published)

/-- Staging changes only the persistent terms. -/
private theorem stageEffect_leaves {component : Shared} (state : State) (processId : PID) (key : Term)
    (value : Option Term) (other : component ≠ .persistent) : (stageEffect state processId key value).Leaves component :=
  (State.unparkEffect_leaves _ _).andThen (Effect.Leaves.reshare _ other)

/-- Whether a process's own step ends it. -/
private def Task.ends (task : Task α) : Bool :=
  task.wait.isNone && match task.computation with
    | .ok _ => true
    | .error .exhausted => false
    | .error _ => true
    | _ => false

/-- Whether a process's computation is a request of a kind. -/
private def Task.requests (task : Task α) (kind : Request → Bool) : Bool :=
  task.wait.isNone && match task.computation with
    | .request query _ => kind query
    | _ => false

/-- Whether a process's own step may change a component: a request about it,
or ending, which drops the timers to the process and the tables it owns, and
publishes the state it recorded. -/
private def Task.touches (task : Task α) : Shared → Bool
  | .timers => task.ends || task.requests (· matches .startTimer .. | .cancelTimer _ | .dropTimer _ | .dropTimerStatus _)
  | .persistent =>
      task.requests (· matches .persistentGet _ | .persistentPut .. | .persistentErase _ | .persistentAwait)
  | .atomics => task.requests (· matches .atomicsNew .. | .atomics ..)
  | .tables => task.ends || task.requests (· matches .etsNew .. | .ets ..)
  | .published => task.ends

private theorem Task.touches_ne {task : Task α} {component other : Shared} (plain : task.touches component = false)
    (touches : task.touches other = true) : component ≠ other := by
  rintro rfl; rw [plain] at touches; cases touches

/-- What confined steps do to a component: nothing, unless their process's own
step touches it, they commit the persistent terms, or they fire a timer. -/
private theorem Config.leaves {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {key : Key} {component : Shared}
    (confined : Config.confined (.running state tasks finished false) key = true)
    (commit : key = .commit → component ≠ .persistent)
    (fire : ∀ reference, key = .fire reference → component ≠ .timers)
    (plain : ∀ processId task, key = .own processId → Kernel.lookup processId tasks = some task →
      task.touches component = false) :
    ((Config.running state tasks finished false).effectOf key).Leaves component := by
  cases key with
  | choose => simp [Config.confined] at confined
  | commit => exact Effect.Leaves.reshare _ (commit rfl)
  | own processId =>
    simp only [Config.effectOf]
    split
    · rename_i task lookup
      have plain := plain processId _ rfl lookup
      obtain ⟨computation, finish, wait, loop⟩ := task
      cases wait with
      | some => exact Effect.Leaves.empty
      | none =>
      simp only [Config.confined, lookup, Bool.and_eq_true] at confined
      cases computation with
      | ok =>
        exact State.endEffect_leaves _ _ _ (Task.touches_ne plain rfl) (Task.touches_ne plain rfl)
          (Task.touches_ne plain rfl)
      | error exception =>
        cases exception with
        | exhausted => simp at confined
        | _ =>
          exact State.endEffect_leaves _ _ _ (Task.touches_ne plain rfl) (Task.touches_ne plain rfl)
            (Task.touches_ne plain rfl)
      | send => exact State.sendEffect_leaves _ _ _ _
      | receive =>
        simp only [Task.ownEffect]
        split
        · exact Effect.Leaves.modify _ _
        · split
          · exact State.unparkEffect_leaves _ _
          · exact Effect.Leaves.empty
      | request query next =>
        cases query with
        | persistentGet | persistentAwait =>
          simp only [Task.ownEffect, State.fusedSend, State.requestEffect]
          exact Effect.Leaves.empty
        | persistentPut | persistentErase =>
          simp only [Task.ownEffect, State.fusedSend, State.requestEffect]
          repeat' split
          all_goals first | exact Effect.Leaves.empty |
            exact stageEffect_leaves _ _ _ _ (Task.touches_ne plain rfl)
        | atomicsNew =>
          simp only [Task.ownEffect, State.fusedSend, State.requestEffect, State.allocate]
          exact (Effect.Leaves.modify _ _).andThen (Effect.Leaves.reatomize _ (Task.touches_ne plain rfl))
        | atomics =>
          simp only [Task.ownEffect, State.fusedSend, State.requestEffect]
          repeat' split
          all_goals first | exact Effect.Leaves.empty |
            exact Effect.Leaves.reatomize _ (Task.touches_ne plain rfl)
        | etsNew =>
          simp only [Task.ownEffect, State.fusedSend, State.requestEffect, State.allocate]
          exact (Effect.Leaves.modify _ _).andThen (Effect.Leaves.retable _ (Task.touches_ne plain rfl))
        | ets =>
          simp only [Task.ownEffect, State.fusedSend, State.requestEffect]
          repeat' split
          all_goals first | exact Effect.Leaves.empty |
            exact Effect.Leaves.retable _ (Task.touches_ne plain rfl)
        | monitor target alias =>
          have alone : (state.requestEffect processId (.monitor target alias)).Leaves component := by
            simp only [State.requestEffect, State.allocate]
            exact (Effect.Leaves.modify _ _).andThen (Effect.Leaves.ite _ Effect.Leaves.empty
              ((State.unparkEffect_leaves _ _).andThen (Effect.Leaves.modify _ _)))
          simp only [Task.ownEffect]
          split
          · exact alone.andThen (State.sendEffect_leaves _ _ _ _)
          · exact alone
        | demonitor =>
          exact (Effect.Leaves.modify _ _).andThen
            (forgetEffect_cases (holds := (Effect.Leaves · _)) Effect.Leaves.empty (fun _ => Effect.Leaves.modify _ _) _)
        | startTimer =>
          simp only [Task.ownEffect, State.fusedSend, State.requestEffect, State.allocate]
          exact (Effect.Leaves.modify _ _).andThen
            (Effect.Leaves.ite _ (Effect.Leaves.retime _ (Task.touches_ne plain rfl)) Effect.Leaves.empty)
        | cancelTimer =>
          simp only [Task.ownEffect, State.fusedSend, State.requestEffect]
          split
          · exact (Effect.Leaves.cancelTimer _ (Task.touches_ne plain rfl)).andThen (Effect.Leaves.modify _ _)
          · exact Effect.Leaves.empty
        | alive target =>
          simp only [Task.ownEffect, State.fusedSend, State.requestEffect]
          exact Effect.Leaves.ite _ Effect.Leaves.empty (Effect.Leaves.ite _
            (State.enqueueEffect_leaves _ _ _ _) (State.enqueueEffect_leaves _ _ _ _))
        | processInfo target =>
          simp only [Task.ownEffect, State.fusedSend, State.requestEffect]
          exact Effect.Leaves.ite _ Effect.Leaves.empty (Effect.Leaves.ite _
            (State.enqueueEffect_leaves _ _ _ _) Effect.Leaves.empty)
        | sendAlias => exact State.sendEffect_leaves _ _ _ _
        | _ => simp at confined
      | _ => simp at confined
    · exact Effect.Leaves.empty
  | handle processId =>
    simp only [Config.effectOf]
    split
    · simp only [Config.confined, Bool.and_eq_true] at confined
      cases queue : (state.process processId).queue with
      | nil => simp [queue] at confined
      | cons entry rest =>
        simp only [queue] at confined
        have kind : entry.signal.handledConfined = true := by
          obtain ⟨source, signal⟩ := entry; cases signal <;> simp_all [Signal.handledConfined]
        rw [Task.handleEffect_of_continues queue (by rw [State.handle_confined _ _ _ _ kind])]
        refine (Effect.Leaves.modify _ _).andThen ?_
        obtain ⟨source, signal⟩ := entry
        cases signal with
        | message => exact Effect.Leaves.modify _ _
        | aliasMessage =>
          simp only [State.handleEffect]
          exact Effect.Leaves.ite _ (Effect.Leaves.modify _ _) Effect.Leaves.empty
        | monitor => exact Effect.Leaves.modify _ _
        | down =>
          simp only [State.handleEffect]
          exact Effect.Leaves.modify _ _
        | _ => simp [Signal.handledConfined] at kind
    · exact Effect.Leaves.empty
  | phase processId =>
    simp only [Config.effectOf, State.phaseEffect]
    split
    · split
      · exact (Effect.Leaves.modify _ _).andThen (State.sendEffect_leaves _ _ _ _)
      · split
        · rename_i entry rest _
          refine (Effect.Leaves.modify _ _).andThen ?_
          obtain ⟨source, signal⟩ := entry
          cases signal <;> simp only [State.answerEffect] <;>
            first | exact Effect.Leaves.empty | exact State.sendEffect_leaves _ _ _ _
        · exact Effect.Leaves.empty
    · rename_i live; exact (Config.confined_phase confined live).elim
  | unpark processId => exact State.unparkEffect_leaves _ _
  | fire reference =>
    simp only [Config.effectOf]
    split
    · exact (Effect.Leaves.retime _ (fire reference rfl)).andThen (State.enqueueEffect_leaves _ _ _ _)
    · exact Effect.Leaves.empty
  | link => exact Effect.Leaves.empty
  | release => exact Effect.Leaves.empty


/-! ### Assembling: timers -/

private theorem Effect.apply_timers (effect : Effect) (state : State) :
    (effect.apply state).timers = (effect.timers.getD id) state.timers := by
  have kept : ∀ (pids : List PID) (start : State), (pids.foldl (fun changed processId =>
      changed.put processId (effect.record processId (state.record processId))) start).timers = start.timers := by
    intro pids
    induction pids with
    | nil => intro _; rfl
    | cons head rest ih =>
      intro start
      rw [List.foldl_cons, ih]
      cases effect.record head (state.record head) <;> rfl
  unfold Effect.apply
  rw [kept]

/-! ### Assembling: locality by frames -/

/-- Frames writing every field of a record. -/
private def WholeOf (frames : List Frame) (processId : PID) : Prop :=
  ∀ bit, bit < 17 → writesOf frames processId bit

private theorem WholeOf.of_mem {frames : List Frame} {processId : PID}
    (mem : (processId, Field.all, Field.all) ∈ frames) : WholeOf frames processId := fun bit lower =>
  List.any_eq_true.mpr ⟨_, mem, by simp [all_testBit lower]⟩

private theorem CleanOutside.weaken {state : State} {except except' : PID → Prop} (clean : CleanOutside state except)
    (more : ∀ processId, except processId → except' processId) : CleanOutside state except' :=
  fun processId outside => clean processId fun inside => outside (more processId inside)

/-- The last phase of a process that ended writes its whole record. -/
private theorem State.wholeOf_lastPhase {state : State} {processId : PID} {frames : List Frame}
    (found : state.phaseFrames processId = some frames) (last : state.lastPhase processId) :
    WholeOf frames processId := by
  unfold State.phaseFrames at found
  cases record : state.record processId with
  | none => simp [record] at found
  | some process =>
    have same : state.process processId = process := by simp [State.process, record]
    simp only [record] at found
    cases exits : process.exiting with
    | none => simp [exits] at found
    | some exiting =>
      simp only [exits] at found
      simp only [State.lastPhase, same, exits] at last
      refine WholeOf.of_mem ?_
      cases downs : exiting.downs with
      | cons down rest =>
        simp only [downs] at found last
        simp only [Option.some.injEq] at found; rw [← found]
        obtain ⟨rfl, empty⟩ := last
        simp [empty]
      | nil =>
        cases queue : process.queue with
        | nil => simp only [downs, queue, Option.some.injEq] at found; rw [← found]; simp
        | cons entry rest =>
          simp only [downs, queue] at found last
          simp only [Option.some.injEq] at found; rw [← found]
          subst last; simp

/-- Normalizing after a confined step changes no record but those its frames write whole. -/
private theorem Config.clean {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {key : Key} {frames : List Frame}
    (sorted : state.Sorted) (normalized : state.normalize = state)
    (confined : Config.confined (.running state tasks finished false) key = true)
    (found : (Config.running state tasks finished false).frames key = some frames) :
    CleanOutside (((Config.running state tasks finished false).effectOf key).apply state) (WholeOf frames) := by
  cases key with
  | choose => simp [Config.confined] at confined
  | commit => exact CleanOutside.recordless rfl sorted normalized
  | own processId =>
    simp only [Config.frames, Option.bind_eq_some_iff] at found
    obtain ⟨task, lookup, found⟩ := found
    simp only [Config.effectOf, lookup]
    have confined' := confined
    simp only [Config.confined, lookup] at confined'
    obtain ⟨computation, finish, wait, loop⟩ := task
    cases wait with
    | some => simp at confined'
    | none =>
    simp only [Bool.and_eq_true] at confined'
    have ending : ∀ (reason : Term), state.leavesOthers processId = true →
        Kernel.any state.tables (·.owner == processId) = false →
        (state.endFrames processId) = frames →
        CleanOutside ((state.endEffect processId reason).apply state) (WholeOf frames) := by
      intro reason leaves unowned equal
      refine (CleanOutside.ofRecords (State.endEffect_record _ _ _ unowned)
        (State.terminateEffect_clean reason sorted normalized confined'.1.1 leaves)).weaken fun other same => ?_
      subst same
      have frames' : frames = (state.endFrames other) := by rw [equal]
      exact WholeOf.of_mem (by rw [frames', endFrames_eq]; exact List.mem_cons_self)
    have other : (∀ value, computation ≠ .ok value) → (∀ exception, computation ≠ .error exception) →
        CleanOutside ((Task.ownEffect state processId ⟨computation, finish, none, loop⟩).apply state) (WholeOf frames) :=
      fun continues raises => (Task.ownEffect_clean sorted normalized confined lookup continues raises).weaken
        fun _ inside => inside.elim
    cases computation with
    | ok value =>
      simp only [Task.ownFrames, Option.some.injEq] at found
      exact ending _ (by have leaves := confined'.2; simp only [Bool.and_eq_true] at leaves; exact leaves.1)
        (Config.confined_owns lookup confined ⟨rfl, .inl ⟨_, rfl⟩⟩).2 found
    | error exception =>
      cases exception with
      | exhausted => simp at confined'
      | _ =>
        simp only [Task.ownFrames, Option.some.injEq] at found
        exact ending _ (by have leaves := confined'.2; simp only [Bool.and_eq_true] at leaves; exact leaves.1)
          (Config.confined_owns lookup confined ⟨rfl, .inr ⟨_, rfl⟩⟩).2 found
    | _ => exact other (by simp) (by simp)
  | handle processId =>
    simp only [Config.frames, Option.bind_eq_some_iff] at found
    obtain ⟨task, lookup, -⟩ := found
    simp only [Config.effectOf, lookup]
    exact (Task.handleEffect_clean sorted normalized confined).weaken fun _ inside => inside.elim
  | phase processId =>
    simp only [Config.frames] at found
    exact (State.phaseEffect_clean sorted normalized confined).weaken fun other inside => by
      obtain ⟨rfl, last⟩ := inside; exact State.wholeOf_lastPhase found last
  | unpark processId =>
    exact (State.unparkEffect_clean confined).weaken fun _ inside => inside.elim
  | fire reference =>
    simp only [Config.effectOf]
    split
    · exact (State.fireEffect_clean _ sorted normalized).weaken fun _ inside => inside.elim
    · rw [Effect.apply_empty]; exact fun _ _ _ found => Clean.of_normalized sorted normalized found
  | link => simp [Config.frames] at found
  | release => simp [Config.frames] at found

/-! ### Assembling: effects within frames by key -/

/-- A confined step's effect is within its frames. -/
private theorem Config.inFrames {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {key : Key} {frames : List Frame}
    (confined : Config.confined (.running state tasks finished false) key = true)
    (found : (Config.running state tasks finished false).frames key = some frames) :
    ((Config.running state tasks finished false).effectOf key).InFrames frames state := by
  cases key with
  | choose => simp [Config.confined] at confined
  | commit => exact Effect.InFrames.recordless rfl
  | own processId =>
    simp only [Config.frames, Option.bind_eq_some_iff] at found
    obtain ⟨task, lookup, found⟩ := found
    simp only [Config.effectOf, lookup]
    have alive : state.alive processId = true := by
      have confined' := confined
      simp only [Config.confined, lookup] at confined'
      obtain ⟨computation, finish, wait, loop⟩ := task
      cases wait with
      | some => simp at confined'
      | none => simp only [Bool.and_eq_true] at confined'; exact confined'.1.1
    exact Effect.InFrames.own alive lookup confined found
  | handle processId =>
    simp only [Config.frames, Option.bind_eq_some_iff] at found
    obtain ⟨task, lookup, found⟩ := found
    simp only [Config.effectOf, lookup]
    exact Effect.InFrames.handle confined found
  | phase processId =>
    simp only [Config.frames] at found
    exact Effect.InFrames.phaseStep found
  | unpark processId =>
    simp only [Config.frames] at found
    split at found
    · rename_i target reference parked
      simp only [Option.some.injEq] at found; rw [← found]
      exact Effect.InFrames.unpark state processId target reference parked
    · simp at found
  | fire reference =>
    simp only [Config.frames] at found
    simp only [Config.effectOf]
    split at found
    · rename_i timer timerFound
      simp only [Option.some.injEq] at found; rw [← found, timerFound]
      exact (Effect.InFrames.fire state timer).mono (readsOf_mono fun _ mem => List.mem_cons_of_mem _ mem)
        (writesOf_mono fun _ mem => List.mem_cons_of_mem _ mem) (WellFramed.quiet fun entry mem => by
          rcases List.mem_cons.mp mem with rfl | mem
          · exact ⟨show Field.referenced.testBit headBit = false by decide,
              show Field.referenced.testBit tailBit = false by decide,
              show Field.referenced.testBit headBit = false by decide⟩
          · exact enqueueFrames_quiet mem)
    · simp at found
  | link => simp [Config.frames] at found
  | release => simp [Config.frames] at found

/-! ### Assembling: agreeing after the other step -/

/-- After a confined step, normalized, the state agrees with the one before on
what a step apart from it reads. -/
private theorem Config.agree_after {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {key other : Key} {frames frames' : List Frame}
    {raw : State} (sorted : state.Sorted) (normalized : state.normalize = state)
    (confined : Config.confined (.running state tasks finished false) key = true)
    (found : (Config.running state tasks finished false).frames key = some frames)
    (confined' : Config.confined (.running state tasks finished false) other = true)
    (found' : (Config.running state tasks finished false).frames other = some frames')
    (apart : framesApart frames frames' = true)
    (realizes : Realizes ((Config.running state tasks finished false).effectOf key) state raw) (sortedRaw : raw.Sorted) :
    Agree frames' state raw.normalize := by
  intro processId ⟨bit, lower, read⟩
  have notWhole : ¬ WholeOf frames processId := fun whole =>
    (apart_of_framesApart apart processId).1 bit (whole bit lower) (.inl read)
  have clean := Config.clean sorted normalized confined found
  have framed := Config.inFrames confined found
  have records : ∀ processId, raw.record processId =
      (((Config.running state tasks finished false).effectOf key).apply state).record processId :=
    realizes.records
  have gone : raw.gone = (((Config.running state tasks finished false).effectOf key).apply state).gone := by
    funext other; simp only [State.gone, State.alive, records]
  have normalizedRecord : raw.normalize.record processId = raw.record processId :=
    State.record_normalize_clean sortedRaw fun process found => by
      rw [records] at found; rw [gone]; exact clean processId notWhole process found
  rw [normalizedRecord, records]
  obtain ⟨nonempty, tail⟩ := (Config.headSafe confined' found').reads
  have keeps := framed.keeps (fun processId bit written read =>
    (apart_of_framesApart apart processId).1 bit written (.inl read)) nonempty tail processId
  refine ⟨?_, keeps⟩
  rw [Effect.record_apply]
  rcases framed processId with same | all | ⟨change, equal, -, -⟩
  · rw [same]; rfl
  · exact absurd all notWhole
  · rw [equal]; cases state.record processId <;> rfl

/-! ### Assembling: what transfer assumes, after the other step -/

/-- No signal queued at a live process of a normalized state is inert. -/
private theorem State.inertEntry_of_normalized {state : State} (sorted : state.Sorted)
    (normalized : state.normalize = state) {processId : PID} {process : ProcessState}
    (found : state.record processId = some process) (live : process.exiting = none) {entry : Entry}
    (mem : entry ∈ process.queue) : state.inertEntry processId entry = false := by
  rw [State.inertEntry_eq, show state.process processId = process by simp [State.process, found]]
  exact ((Clean.of_normalized sorted normalized found).live_facts live).1 entry mem

/-- No signal queued at a live process of a normalized state is inert, so
whether a receive can time out reads only where the signals come from. -/
private theorem State.awaited_of_normalized {state : State} (sorted : state.Sorted)
    (normalized : state.normalize = state) {processId : PID} (alive : state.alive processId = true) :
    Kernel.any (state.process processId).queue (state.awaitedEntry processId) =
      Kernel.any (state.process processId).queue (fun entry => entry.source != clock) := by
  obtain ⟨process, found, live⟩ : ∃ process, state.record processId = some process ∧ process.exiting = none := by
    cases record : state.record processId with
    | none => simp [State.alive, record] at alive
    | some process => exact ⟨process, rfl, by simpa [State.alive, record] using alive⟩
  have same : state.process processId = process := by simp [State.process, found]
  rw [same]
  simp only [Kernel.any_eq]
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor <;> rintro ⟨entry, mem, holds⟩ <;> refine ⟨entry, mem, ?_⟩ <;>
    simpa [State.awaitedEntry, State.inertEntry_of_normalized sorted normalized found live mem] using holds

/-- A link signal from a process. -/
private def linkFrom (processId : PID) (entry : Entry) : Bool :=
  entry.source == processId && match entry.signal with
    | .link => true
    | _ => false

private theorem State.eagerLink_eq (state : State) (processId target : PID) (reason : Term) :
    state.eagerLink processId target reason = (isNormal reason && state.alive target &&
      !(state.process target).trapExit && !Kernel.any (state.process target).queue (linkFrom processId)) := rfl

private theorem eagerFrame_eq (state : State) (processId target : PID) :
    eagerFrame state processId target = (target, Field.live ||| Field.trapExit |||
      (if Kernel.any (state.process target).queue (linkFrom processId) then Field.queueHead else 0) |||
      Field.links ||| Field.eagerExits, Field.links ||| Field.eagerExits) := rfl

/-- Whether a link exit of an ending process is applied as it is sent, after a
step apart from its end, normalized, is as it was. -/
private theorem Config.eager_after {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {key other : Key} {frames : List Frame}
    {raw : State} {processId : PID} (sorted : state.Sorted) (normalized : state.normalize = state)
    (confined : Config.confined (.running state tasks finished false) key = true)
    (found : (Config.running state tasks finished false).frames key = some frames)
    (confined' : Config.confined (.running state tasks finished false) other = true)
    (found' : (Config.running state tasks finished false).frames other = some (state.endFrames processId))
    (apart : framesApart frames (state.endFrames processId) = true)
    (realizes : Realizes ((Config.running state tasks finished false).effectOf key) state raw) (sortedRaw : raw.Sorted)
    {target : PID} (reason : Term) (linked : (target, none) ∈ (state.process processId).links) :
    raw.normalize.eagerLink processId target reason = state.eagerLink processId target reason := by
  have agree := Config.agree_after sorted normalized confined found confined' found' apart realizes sortedRaw
  have mem : eagerFrame state processId target ∈ (state.endFrames processId) := by
    rw [endFrames_eq]; exact List.mem_cons_of_mem _ (eagerFrame_mem linked)
  obtain ⟨-, -, -, reads⟩ := eagerFrame_bits state processId target
  have alive := agree.alive mem ((reads 16).1 (.inl rfl))
  have trap := agree.get mem .trapExit ((reads 10).1 (.inr (.inl rfl)))
  simp only [eagerFrame, ProcessState.get] at alive trap
  -- The queue: a link from the process stays queued, and none is queued.
  have notWhole : ¬ WholeOf frames target := fun whole =>
    (apart_of_framesApart apart target).1 16 (whole 16 (by decide))
      (.inl (readsOf_of_mem mem ((reads 16).1 (.inl rfl))))
  have records : ∀ other, raw.record other =
      (((Config.running state tasks finished false).effectOf key).apply state).record other := realizes.records
  have clean := Config.clean sorted normalized confined found
  have kept : raw.normalize.record target = raw.record target :=
    State.record_normalize_clean sortedRaw fun process found => by
      rw [records] at found
      have gone : raw.gone = (((Config.running state tasks finished false).effectOf key).apply state).gone := by
        funext other; simp only [State.gone, State.alive, records]
      rw [gone]; exact clean target notWhole process found
  have queue : ∀ entry ∈ (raw.normalize.process target).queue, entry.signal = .link →
      entry ∈ (state.process target).queue := by
    intro entry entryMem link
    simp only [State.process, kept, records] at entryMem
    cases found'' : (((Config.running state tasks finished false).effectOf key).apply state).record target with
    | none => rw [found''] at entryMem; simp at entryMem
    | some process' =>
      rw [found''] at entryMem
      obtain ⟨process, before, inside⟩ := Config.noNewLinks confined target process' found'' entry entryMem link
      simp only [State.process, before]; exact inside
  -- A link from the process queued before stays queued: the step does not remove the head it reads.
  have stays : ∀ entry ∈ (state.process target).queue,
      Kernel.any (state.process target).queue (linkFrom processId) = true →
      entry ∈ (raw.normalize.process target).queue := by
    intro entry entryMem linking
    have headRead : (eagerFrame state processId target).2.1.testBit headBit = true := by
      rw [eagerFrame_eq]; simp only [linking, ↓reduceIte]; decide
    have noPop : writesOf frames target headBit = false := by
      cases written : writesOf frames target headBit
      · rfl
      · exact ((apart_of_framesApart apart target).1 headBit written (.inl (readsOf_of_mem mem headRead))).elim
    simp only [State.process, kept, records, Effect.record_apply]
    cases original : state.record target with
    | none => simp [State.process, original] at entryMem
    | some process =>
      simp only [State.process, original, Option.getD_some] at entryMem
      rcases (Config.inFrames confined found) target with same | all | ⟨change, equal, -, framed⟩
      · rw [same]; exact entryMem
      · exact absurd all notWhole
      · rw [equal]
        obtain ⟨-, -, ⟨dropped, added, -, noHead, -, change'⟩, -⟩ := framed process original
        simp only [Option.map_some, Option.getD_some]
        rw [change' process (ProcessState.Same.refl _ _), noHead noPop]
        simp [entryMem]
  rw [State.eagerLink_eq, State.eagerLink_eq, alive, trap]
  congr 2
  cases linking : Kernel.any (state.process target).queue (linkFrom processId)
  · cases after : Kernel.any (raw.normalize.process target).queue (linkFrom processId)
    · rfl
    · simp only [Kernel.any_eq, List.any_eq_true] at after
      obtain ⟨entry, entryMem, isLink⟩ := after
      have link : entry.signal = .link := by
        simp only [linkFrom, Bool.and_eq_true] at isLink
        obtain ⟨source, signal⟩ := entry; cases signal <;> simp_all
      have before := queue entry entryMem link
      have : Kernel.any (state.process target).queue (linkFrom processId) = true := by
        simp only [Kernel.any_eq, List.any_eq_true]; exact ⟨entry, before, isLink⟩
      rw [linking] at this; simp at this
  · have := linking
    simp only [Kernel.any_eq, List.any_eq_true] at this
    obtain ⟨entry, entryMem, isLink⟩ := this
    simp only [Kernel.any_eq, List.any_eq_true]
    exact ⟨entry, stays entry entryMem linking, isLink⟩

/-! ### Assembling: normalizing early is absorbed -/

/-- A record finished when normalized is finished when normalized with more processes gone. -/
private theorem normRecord_finished {gone gone' : PID → Bool} (more : ∀ processId, gone processId → gone' processId)
    {processId : PID} {process : ProcessState} (finished : (normRecord gone processId process).finished = true) :
    (normRecord gone' processId process).finished = true := by
  unfold normRecord at finished ⊢
  cases exiting : process.exiting with
  | none => simp [exiting, ProcessState.finished] at finished
  | some exiting' =>
    simp only [exiting, ProcessState.finished, Kernel.filter_eq] at finished ⊢
    have empty : ∀ {γ : Type} (list : List γ) (keep keep' : γ → Bool), (∀ item, keep' item → keep item) →
        list.filter keep = [] → list.filter keep' = [] := by
      intro γ list keep keep' fewer none
      rw [List.filter_eq_nil_iff] at none ⊢
      exact fun item mem kept => none item mem (fewer item kept)
    cases links : List.filter (fun target => !gone target) exiting'.links with
    | cons => simp [links] at finished
    | nil =>
    cases downs : List.filter (fun down => !gone down.2) exiting'.downs with
    | cons => simp [links, downs] at finished
    | nil =>
    simp only [links, downs, List.isEmpty_iff] at finished
    have notGone : ∀ other, (!gone' other) = true → (!gone other) = true := fun other kept => by
      cases going : gone other
      · rfl
      · rw [more other going] at kept; exact kept
    have links' := empty _ _ (fun target => !gone' target) (fun target kept => notGone target kept) links
    have downs' := empty _ _ (fun down => !gone' down.2) (fun down kept => notGone down.2 kept) downs
    have queue' := empty _ _ (fun entry => (match entry.signal with
        | .link | .monitor _ | .isAlive => true
        | _ => false) && !gone' entry.source) (fun entry kept => by
      rw [Bool.and_eq_true] at kept ⊢; exact ⟨kept.1, notGone _ kept.2⟩) finished
    simp only [links', downs', List.isEmpty_iff, queue']

private theorem State.record_normalize' {state : State} (sorted : state.Sorted) (processId : PID) :
    state.normalize.record processId =
      ((state.record processId).map (normRecord state.gone processId)).filter (!·.finished) := by
  rw [State.record_normalize sorted]
  cases found : state.record processId with
  | none => rfl
  | some process => simp only [Option.map_some, State.normalizeRecord_eq found]

/-- Normalizing a state whose records are those of another, but for some
already normalized with fewer processes gone, is normalizing the other. -/
private theorem State.normalize_absorbs {state other : State} (sorted : state.Sorted) (sorted' : other.Sorted)
    (timers : other.timers = state.timers) (elapsed : other.elapsed = state.elapsed)
    (shared : other.persistent = state.persistent) (timerCanceled : other.timerCanceled = state.timerCanceled)
    (published : other.published = state.published) (atomics : other.atomics = state.atomics)
    (tables : other.tables = state.tables) (gone : other.gone = state.gone)
    (records : ∀ processId, other.record processId = state.record processId ∨
      ∃ fewer : PID → Bool, (∀ processId, fewer processId → state.gone processId) ∧
        other.record processId = ((state.record processId).map (normRecord fewer processId)).filter (!·.finished)) :
    other.normalize = state.normalize := by
  have same : ∀ processId, other.normalize.record processId = state.normalize.record processId := by
    intro processId
    rw [State.record_normalize' sorted', State.record_normalize' sorted, gone]
    rcases records processId with equal | ⟨fewer, more, equal⟩
    · rw [equal]
    · rw [equal]
      cases state.record processId with
      | none => rfl
      | some process =>
        simp only [Option.map_some, Option.filter]
        by_cases finished : (normRecord fewer processId process).finished = true
        · simp [finished, normRecord_finished more finished]
        · simp only [Bool.not_eq_true] at finished
          simp only [finished, Bool.not_false, ↓reduceIte, Option.map_some, normRecord_normRecord more]
  have processes : other.normalize.processes = state.normalize.processes :=
    Sorted.ext (Sorted.normalize sorted') (Sorted.normalize sorted) fun processId => by
      have := same processId; simpa [State.record, Kernel.lookup_eq] using this
  exact State.ext processes timers shared atomics tables elapsed (by simpa [State.normalize] using timerCanceled)
    (by simpa [State.normalize] using published)

/-! ### Assembling: effects keep records sorted, and revive no process -/

private theorem Effect.apply_sorted (effect : Effect) {state : State} (sorted : state.Sorted) :
    (effect.apply state).Sorted := by
  unfold Effect.apply
  have step : ∀ (pids : List PID) (start : State), start.Sorted → (pids.foldl (fun changed processId =>
      changed.put processId (effect.record processId (state.record processId))) start).Sorted := by
    intro pids
    induction pids with
    | nil => intro _ sorted; exact sorted
    | cons head rest ih =>
      intro start sorted
      rw [List.foldl_cons]
      apply ih
      cases effect.record head (state.record head) with
      | none =>
        show Lynx.Concurrent.Kernel.Sorted (Kernel.filter _ start.processes)
        rw [Kernel.filter_eq]; exact Lynx.Concurrent.Kernel.Sorted.filter sorted _
      | some process => exact Lynx.Concurrent.Kernel.Sorted.insertRecord sorted head process
  exact step _ _ sorted

/-- An effect that makes no gone process live again. -/
private def Effect.NoRevive (effect : Effect) : Prop :=
  ∀ processId record, liveOf (effect.record processId record) = true → liveOf record = true

private theorem Effect.KeepsAlive.noRevive {effect : Effect} (keeps : effect.KeepsAlive) : effect.NoRevive :=
  fun processId record live => by rw [← keeps processId record]; exact live

private theorem Effect.NoRevive.andThen {first second : Effect} (one : first.NoRevive) (two : second.NoRevive) :
    (first.andThen second).NoRevive := fun processId record live => by
  rw [Effect.record_andThen] at live
  exact one processId record (two processId _ live)

private theorem Effect.NoRevive.gone {effect : Effect} (revives : effect.NoRevive) (state : State) (processId : PID)
    (gone : state.gone processId = true) : (effect.apply state).gone processId = true := by
  simp only [State.gone, State.alive, Effect.record_apply] at gone ⊢
  cases live : liveOf (effect.record processId (state.record processId))
  · simp only [liveOf] at live
    cases found : effect.record processId (state.record processId) <;> simp_all
  · have := revives processId (state.record processId) live
    simp only [liveOf] at this
    cases found : state.record processId <;> simp_all

private theorem Effect.KeepsAlive.ite {first second : Effect} (condition : Prop) [Decidable condition]
    (one : first.KeepsAlive) (two : second.KeepsAlive) : (if condition then first else second).KeepsAlive := by
  split
  · exact one
  · exact two

private theorem eagerChain_keepsAlive (processId : PID) (eager : PID → Bool) :
    ∀ targets, (eagerChain processId eager targets).KeepsAlive
  | [] => Effect.KeepsAlive.empty
  | _ :: rest => by
    simp only [Lynx.Concurrent.Kernel.eagerChain]
    refine (Effect.KeepsAlive.ite _ ((Effect.KeepsAlive.modify ?_).andThen (Effect.KeepsAlive.modify ?_))
      Effect.KeepsAlive.empty).andThen (eagerChain_keepsAlive processId eager rest)
    · intro process; simp only [exitingWithout]; cases process.exiting <;> rfl
    · intro process; rfl

/-- An ending revives no process: it ends its own, and its link exits keep the others. -/
private theorem State.terminateEffect_noRevive (state : State) (processId : PID) (reason : Term) :
    (state.terminateEffect processId reason).NoRevive := by
  unfold State.terminateEffect
  dsimp only
  erw [chainEffect_eagerExit processId reason _ _ (by simp [State.alive, State.record_set])]
  refine (Effect.NoRevive.andThen (Effect.NoRevive.andThen ?_ ?_) (eagerChain_keepsAlive _ _ _).noRevive)
  · unfold State.dropOwnedEffect
    exact ((Effect.KeepsAlive.ite _ (Effect.KeepsAlive.retime _) Effect.KeepsAlive.empty).andThen
      (Effect.KeepsAlive.recordless rfl)).noRevive
  · intro other record live
    by_cases same : other = processId
    · subst same; simp [Effect.put, Effect.record, changeOf, liveOf] at live
    · have : ∀ process : ProcessState, (Effect.put processId process).record other = id := fun _ => by
        simp [Effect.put, Effect.record, changeOf, Ne.symm same]
      rw [this] at live; exact live

private theorem State.endEffect_noRevive (state : State) (processId : PID) (reason : Term)
    (unowned : Kernel.any state.tables (·.owner == processId) = false) :
    (state.endEffect processId reason).NoRevive := by
  unfold State.endEffect
  rw [State.stopEffect_unowned reason unowned]
  exact (State.terminateEffect_noRevive state processId reason).andThen fun other record live => by
    rw [Effect.record_publishRecorded] at live; exact live

/-- No confined step makes a gone process live again. -/
private theorem Config.noRevive {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {key : Key}
    (confined : Config.confined (.running state tasks finished false) key = true) :
    ((Config.running state tasks finished false).effectOf key).NoRevive := by
  cases key with
  | choose => simp [Config.confined] at confined
  | commit => exact (Effect.KeepsAlive.recordless rfl).noRevive
  | own processId =>
    simp only [Config.effectOf]
    split
    · rename_i task lookup
      obtain ⟨computation, finish, wait, loop⟩ := task
      cases wait with
      | some => exact Effect.KeepsAlive.empty.noRevive
      | none =>
      have confined₀ := confined
      simp only [Config.confined, lookup, Bool.and_eq_true] at confined
      cases computation with
      | ok => exact State.endEffect_noRevive _ _ _ (Config.confined_owns lookup confined₀ ⟨rfl, .inl ⟨_, rfl⟩⟩).2
      | error exception =>
        cases exception with
        | exhausted => simp at confined
        | _ => exact State.endEffect_noRevive _ _ _ (Config.confined_owns lookup confined₀ ⟨rfl, .inr ⟨_, rfl⟩⟩).2
      | send => exact (State.sendEffect_keepsAlive _ _ _ _).noRevive
      | receive =>
        simp only [Task.ownEffect]
        split
        · exact Effect.KeepsAlive.noRevive (Effect.KeepsAlive.of_modify)
        · split
          · exact (State.unparkEffect_keepsAlive _ _).noRevive
          · exact Effect.KeepsAlive.empty.noRevive
      | request query next =>
        refine Effect.KeepsAlive.noRevive ?_
        cases query with
        | persistentGet | persistentPut | persistentErase | persistentAwait | atomics | ets =>
          exact Effect.KeepsAlive.recordless (State.requestEffect_recordless state processId rfl (fun _ => by simp_all)).1
        | monitor target alias =>
          have alone : (state.requestEffect processId (.monitor target alias)).KeepsAlive := by
            simp only [State.requestEffect, State.allocate]
            exact Effect.KeepsAlive.andThen (Effect.KeepsAlive.of_modify) (Effect.KeepsAlive.ite _ Effect.KeepsAlive.empty
              ((State.unparkEffect_keepsAlive _ _).andThen (Effect.KeepsAlive.of_modify)))
          simp only [Task.ownEffect]
          split
          · exact alone.andThen (State.sendEffect_keepsAlive _ _ _ _)
          · exact alone
        | demonitor reference flush info =>
          exact (Effect.KeepsAlive.modify fun process => by
              rw [(ProcessState.demonitor_keeps reference flush info process).2.2.2.2.2.1]).andThen
            (forgetEffect_cases Effect.KeepsAlive.empty (fun _ => Effect.KeepsAlive.modify fun process => by
              rw [(ProcessState.forgetFrom_keeps _ _ process).2.1]) _)
        | startTimer =>
          simp only [Task.ownEffect, State.fusedSend, State.requestEffect, State.allocate]
          exact Effect.KeepsAlive.andThen (Effect.KeepsAlive.of_modify)
            (Effect.KeepsAlive.ite _ (Effect.KeepsAlive.retime _) Effect.KeepsAlive.empty)
        | atomicsNew | etsNew =>
          simp only [Task.ownEffect, State.fusedSend, State.requestEffect, State.allocate]
          exact Effect.KeepsAlive.andThen (Effect.KeepsAlive.of_modify) (Effect.KeepsAlive.recordless rfl)
        | cancelTimer =>
          simp only [Task.ownEffect, State.fusedSend, State.requestEffect]
          split
          · exact (Effect.KeepsAlive.cancelTimer _).andThen (Effect.KeepsAlive.of_modify)
          · exact Effect.KeepsAlive.empty
        | alive target =>
          simp only [Task.ownEffect, State.fusedSend, State.requestEffect]
          exact Effect.KeepsAlive.ite _ Effect.KeepsAlive.empty (Effect.KeepsAlive.ite _
            (State.enqueueEffect_keepsAlive _ _ _ _) (State.enqueueEffect_keepsAlive _ _ _ _))
        | processInfo target =>
          simp only [Task.ownEffect, State.fusedSend, State.requestEffect]
          exact Effect.KeepsAlive.ite _ Effect.KeepsAlive.empty (Effect.KeepsAlive.ite _
            (State.enqueueEffect_keepsAlive _ _ _ _) Effect.KeepsAlive.empty)
        | sendAlias => exact State.sendEffect_keepsAlive _ _ _ _
        | _ => simp at confined
      | _ => simp at confined
    · exact Effect.KeepsAlive.empty.noRevive
  | handle processId =>
    refine Effect.KeepsAlive.noRevive ?_
    simp only [Config.effectOf]
    split
    · simp only [Config.confined, Bool.and_eq_true] at confined
      cases queue : (state.process processId).queue with
      | nil => simp [queue] at confined
      | cons entry rest =>
        simp only [queue] at confined
        have kind : entry.signal.handledConfined = true := by
          obtain ⟨source, signal⟩ := entry; cases signal <;> simp_all [Signal.handledConfined]
        rw [Task.handleEffect_of_continues queue (by rw [State.handle_confined _ _ _ _ kind])]
        refine Effect.KeepsAlive.andThen (Effect.KeepsAlive.of_modify) ?_
        obtain ⟨source, signal⟩ := entry
        cases signal with
        | message => exact Effect.KeepsAlive.of_modify
        | aliasMessage =>
          simp only [State.handleEffect]
          exact Effect.KeepsAlive.ite _ (Effect.KeepsAlive.of_modify) Effect.KeepsAlive.empty
        | monitor => exact Effect.KeepsAlive.of_modify
        | down reference reason =>
          simp only [State.handleEffect]
          exact Effect.KeepsAlive.modify (processId := processId) (change := (·.down source reference reason))
            fun process => by rw [(ProcessState.down_keeps source reference reason process).2.2.2.2.2.1]
        | _ => simp [Signal.handledConfined] at kind
    · exact Effect.KeepsAlive.empty
  | phase processId =>
    refine Effect.KeepsAlive.noRevive ?_
    simp only [Config.effectOf, State.phaseEffect]
    split
    · split
      · exact (Effect.KeepsAlive.modify fun process => by simp only [setDowns]; cases process.exiting <;> rfl).andThen
          (State.sendEffect_keepsAlive _ _ _ _)
      · split
        · rename_i entry rest _
          refine Effect.KeepsAlive.andThen (Effect.KeepsAlive.of_modify) ?_
          obtain ⟨source, signal⟩ := entry
          cases signal <;> simp only [State.answerEffect] <;>
            first | exact Effect.KeepsAlive.empty | exact State.sendEffect_keepsAlive _ _ _ _
        · exact Effect.KeepsAlive.empty
    · rename_i live; exact (Config.confined_phase confined live).elim
  | unpark processId => exact (State.unparkEffect_keepsAlive _ _).noRevive
  | fire reference =>
    simp only [Config.effectOf]
    split
    · exact ((Effect.KeepsAlive.retime _).andThen (State.enqueueEffect_keepsAlive _ _ _ _)).noRevive
    · exact Effect.KeepsAlive.empty.noRevive
  | link => exact Effect.KeepsAlive.empty.noRevive
  | release => exact Effect.KeepsAlive.empty.noRevive

/-! ### Assembling: persistent terms -/

/-- What a step does to the persistent terms, by its frames: it keeps the
table and the staged update when it does not write them, and changes them only
when it writes the staged update. -/
private def SharedFramed (effect : Effect) (frames : List Frame) : Prop :=
  (writesOf frames clock tableBit = false → ∀ shared : PersistentTerms, ((effect.persistent.getD id) shared).table = shared.table) ∧
  (writesOf frames clock stagedBit = false → ∀ shared : PersistentTerms, ((effect.persistent.getD id) shared).staged = shared.staged) ∧
  (effect.Leaves .persistent ∨ writesOf frames clock stagedBit = true)

private theorem SharedFramed.of_leaves {effect : Effect} (leaves : effect.Leaves .persistent) (frames : List Frame) :
    SharedFramed effect frames :=
  ⟨fun _ _ => by rw [leaves.persistent_getD]; rfl, fun _ _ => by rw [leaves.persistent_getD]; rfl, .inl leaves⟩

/-- Staging writes only the staged update. -/
private theorem stageEffect_framed (state : State) (processId : PID) (key : Term) (value : Option Term)
    {frames : List Frame} (writes : writesOf frames clock stagedBit = true) :
    SharedFramed (stageEffect state processId key value) frames := by
  have persistent : (stageEffect state processId key value).persistent =
      some fun shared => { shared with staged := some { owner := processId, key, value } } := by
    simp only [stageEffect, Effect.andThen, show (state.unparkEffect processId).persistent = none from
      State.unparkEffect_leaves (component := .persistent) state processId]
    rfl
  exact ⟨fun _ _ => by rw [persistent]; rfl, (fun none => by rw [writes] at none; cases none), .inr writes⟩

/-- Frames whose first entry writes a field of a record write it. -/
private theorem writesOf_head (rest : List Frame) (processId : PID) (reads writes bit : Nat)
    (set : writes.testBit bit = true) : writesOf ((processId, reads, writes) :: rest) processId bit = true := by
  simp [writesOf, set]

/-- A process ending writes its liveness. -/
private theorem endFrames_writesLive {state : State} {processId : PID} {frames : List Frame}
    (equal : state.endFrames processId = frames) : writesOf frames processId liveBit = true := by
  rw [show frames = (state.endFrames processId) by rw [equal], endFrames_eq]
  exact writesOf_head _ _ _ _ _ (by decide)

/-! ### Lists kept by reference: confined steps change the entry their frames write -/

/-- A change of a list kept by reference that gives a process no entry it owns
(`owns`) when it owned none. -/
private def OwnsNoMore {α : Type} (owns : α → PID → Bool) (change : List α → List α) (processId : PID) : Prop :=
  ∀ entries : List α, Kernel.any entries (owns · processId) = false →
    Kernel.any (change entries) (owns · processId) = false

/-- Removing entries gives no process one. -/
private theorem OwnsNoMore.filter {α : Type} {owns : α → PID → Bool} (keep : α → Bool) (processId : PID) :
    OwnsNoMore owns (Kernel.filter keep) processId := by
  intro entries none
  simp only [Kernel.any_eq, Kernel.filter_eq, List.any_eq_false, List.mem_filter] at none ⊢
  exact fun entry mem => none entry mem.1

/-- Dropping the entries of a process that owns none changes nothing. -/
private theorem filter_owns_of_none {α : Type} {owns : α → PID → Bool} {entries : List α} {processId : PID}
    (none : Kernel.any entries (owns · processId) = false) :
    Kernel.filter (fun entry => !owns entry processId) entries = entries := by
  simp only [Kernel.filter_eq, Kernel.any_eq, Bool.not_eq_true, List.any_eq_false] at none ⊢
  exact List.filter_eq_self.mpr fun entry mem => by simpa using none entry mem

/-- What a step does to a list kept by reference, the arrays of atomics, the
ETS tables or the timers, by its frames: nothing, one change of the entry of a
reference whose bit its frames write, which gives an entry it owns (`owns`)
only to the process stepping or to one whose liveness its frames read, or
dropping the entries of a process ending, which owns none and whose liveness
its frames write. -/
private def KeyedFramed {α : Type} (key : α → List Nat) (owns : α → PID → Bool)
    (change : Option (List α → List α)) (frames : List Frame) (entries : List α) (stepper : Key) : Prop :=
  change = none ∨
  (∃ reference change', change = some change' ∧ KeyedChange key reference change' ∧
    writesOf frames reference referencedBit = true ∧
    ∀ processId, stepper ≠ .own processId → readsOf frames processId liveBit = false →
      OwnsNoMore owns change' processId) ∨
  (∃ processId, change.getD id = Kernel.filter (fun entry => !owns entry processId) ∧
    Kernel.any entries (owns · processId) = false ∧ stepper = .own processId ∧
    writesOf frames processId liveBit = true)

/-- A step keeps the entry of every reference that frames apart from its own read. -/
private theorem KeyedFramed.entryOf_after {α : Type} {key : α → List Nat} {owns : α → PID → Bool}
    {change : Option (List α → List α)} {frames frames' : List Frame} {entries : List α} {stepper : Key}
    (framed : KeyedFramed key owns change frames entries stepper) (apart : framesApart frames frames' = true)
    {reference : List Nat} (read : readsOf frames' reference referencedBit = true) :
    entryOf key reference ((change.getD id) entries) = entryOf key reference entries := by
  rcases framed with none | ⟨reference', change', equal, changes, writes, -⟩ | ⟨processId, equal, owned, -, -⟩
  · rw [none]; rfl
  · have differ : reference ≠ reference' := by
      intro same; subst same
      exact (apart_of_framesApart apart reference).1 referencedBit writes (.inl read)
    rw [equal]
    exact changes.entryOf_other differ _
  · rw [equal, filter_owns_of_none owned]

/-- The changes of two steps apart commute. -/
private theorem KeyedFramed.comm {α : Type} {key : α → List Nat} {owns : α → PID → Bool}
    {first second : Option (List α → List α)} {frames frames' : List Frame} {entries : List α}
    {stepper other : Key} (one : KeyedFramed key owns first frames entries stepper)
    (two : KeyedFramed key owns second frames' entries other) (apart : framesApart frames frames' = true)
    (distinct : ∀ processId, stepper = .own processId → other = .own processId → False)
    (sorted : SortBy.Sorted key refBefore entries) :
    (second.getD id) ((first.getD id) entries) = (first.getD id) ((second.getD id) entries) := by
  rcases one with none | ⟨reference, change, equal, changes, writes, adds⟩ |
    ⟨processId, equal, owned, same, live⟩
  · rw [none]; rfl
  · rcases two with none' | ⟨reference', change', equal', changes', writes', adds'⟩ |
      ⟨processId', equal', owned', same', live'⟩
    · rw [none']; rfl
    · have differ : reference ≠ reference' := by
        intro same; subst same
        exact (apart_of_framesApart apart reference).1 referencedBit writes (.inr writes')
      rw [equal, equal']
      exact changes.comm changes' differ sorted
    · -- The process ending owns none, and the change gives it none.
      have unread : readsOf frames processId' liveBit = false := by
        cases read : readsOf frames processId' liveBit
        · rfl
        · exact ((apart_of_framesApart apart processId').2 liveBit live' read).elim
      rw [equal, equal', Option.getD_some, filter_owns_of_none owned',
        filter_owns_of_none (adds processId' (fun mine => distinct processId' mine same') unread _ owned')]
  · rcases two with none' | ⟨reference', change', equal', changes', writes', adds'⟩ |
      ⟨processId', equal', owned', same', live'⟩
    · rw [none']; rfl
    · have unread : readsOf frames' processId liveBit = false := by
        cases read : readsOf frames' processId liveBit
        · rfl
        · exact ((apart_of_framesApart apart processId).1 liveBit live (.inl read)).elim
      rw [equal, equal', Option.getD_some, filter_owns_of_none owned,
        filter_owns_of_none (adds' processId (fun mine => distinct processId same mine) unread _ owned)]
    · rw [equal, equal', filter_owns_of_none owned, filter_owns_of_none owned', filter_owns_of_none owned]

/-! ### ETS tables: confined steps change the one their frames write -/

/-- A process ending deletes the tables it owns. -/
private theorem State.endEffect_tables (state : State) (processId : PID) (reason : Term)
    (unowned : Kernel.any state.tables (·.owner == processId) = false) :
    (state.endEffect processId reason).tables.getD id = Kernel.filter (·.owner != processId) := by
  unfold State.endEffect
  rw [State.stopEffect_unowned reason unowned]
  unfold State.terminateEffect
  dsimp only
  erw [chainEffect_eagerExit processId reason _ _ (by simp [State.alive, State.record_set])]
  rw [Effect.tables_andThen, Effect.tables_andThen, Effect.tables_andThen,
    (Effect.Leaves.publishRecorded (component := .tables) _ _ (by decide)).tables_getD,
    (eagerChain_leaves (component := .tables) _ _ _).tables_getD,
    (Effect.Leaves.put (component := .tables) _ _).tables_getD]
  unfold State.dropOwnedEffect
  rw [Effect.tables_andThen]
  split <;> rfl

/-- Confined steps change at most the table whose bit their frames write, or
end a process that owns none. -/
private theorem Config.tablesFramed {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {key : Key} {frames : List Frame}
    (confined : Config.confined (.running state tasks finished false) key = true)
    (found : (Config.running state tasks finished false).frames key = some frames) :
    KeyedFramed (·.reference) (fun table processId => table.owner == processId)
      ((Config.running state tasks finished false).effectOf key).tables frames state.tables key := by
  by_cases touches : ∃ processId task, key = .own processId ∧ Kernel.lookup processId tasks = some task ∧
      task.touches .tables = true
  · obtain ⟨processId, ⟨computation, finish, wait, loop⟩, rfl, lookup, touches⟩ := touches
    cases wait with
    | some => simp [Task.touches, Task.ends, Task.requests] at touches
    | none =>
    simp only [Config.confined, lookup, Bool.and_eq_true] at confined
    cases computation with
    | ok =>
      have owns : Kernel.any state.tables (·.owner == processId) = false := by
        have leaves := confined.2
        simp only [Bool.and_eq_true, Bool.not_eq_true', State.owns, Bool.or_eq_false_iff] at leaves
        exact leaves.2.2
      simp only [Config.frames, lookup, Option.bind_some, Task.ownFrames, State.fusedSend, Option.some.injEq] at found
      refine .inr (.inr ⟨processId, ?_, owns, rfl, endFrames_writesLive found⟩)
      simp only [Config.effectOf, lookup, Task.ownEffect]
      exact State.endEffect_tables _ _ _ owns
    | error exception =>
      cases exception with
      | exhausted => simp at confined
      | _ =>
        have owns : Kernel.any state.tables (·.owner == processId) = false := by
          have leaves := confined.2
          simp only [Bool.and_eq_true, Bool.not_eq_true', State.owns, Bool.or_eq_false_iff] at leaves
          exact leaves.2.2
        simp only [Config.frames, lookup, Option.bind_some, Task.ownFrames, State.fusedSend, Option.some.injEq] at found
        refine .inr (.inr ⟨processId, ?_, owns, rfl, endFrames_writesLive found⟩)
        simp only [Config.effectOf, lookup, Task.ownEffect]
        exact State.endEffect_tables _ _ _ owns
    | request query next =>
      cases query <;> simp [Task.touches, Task.ends, Task.requests] at touches
      · rename_i name type access heir
        simp only [Config.frames, lookup, Option.bind_some, Task.ownFrames, State.fusedSend, State.requestFrames,
          Option.some.injEq] at found
        refine .inr (.inl ⟨_, _, ?_,
          .insert ⟨Kernel.append processId [(state.process processId).refCounter + 1], processId, name, type, access, [], heir⟩, ?_, ?_⟩)
        · simp only [Config.effectOf, lookup, Task.ownEffect, State.fusedSend, State.requestEffect, State.allocate, Effect.andThen,
            allocateEffect, Effect.modify, Effect.retable]
        · rw [← found]; simp [writesOf]; decide
        · intro other differ _ tables none
          simp only [Kernel.any_eq, List.any_eq_false] at none ⊢
          intro table mem
          rcases SortBy.mem_insert mem with rfl | mem
          · intro same
            exact differ (by simp only [beq_iff_eq] at same; rw [same])
          · exact none table mem
      · rename_i reference op
        simp only [Config.frames, lookup, Option.bind_some, Task.ownFrames, State.fusedSend, State.requestFrames,
          Option.some.injEq] at found
        simp only [Config.effectOf, lookup, Task.ownEffect, State.fusedSend, State.requestEffect]
        split
        · split
          · rename_i reply objects applied
            refine .inr (.inl ⟨reference, _, rfl,
              .update reference (fun other : Table => { other with objects }) (fun _ => rfl), ?_, ?_⟩)
            · -- Looking up changes no table.
              rw [← found]
              cases op <;> first
                | (simp only [Table.apply] at applied; (repeat' split at applied) <;> simp at applied; done)
                | (simp [writesOf]; decide)
            · intro other _ _ tables none
              simp only [Kernel.any_eq, Kernel.map_eq, List.any_eq_false, List.mem_map] at none ⊢
              rintro _ ⟨table, mem, rfl⟩
              have := none table mem
              split <;> exact this
          · split
            · refine .inr (.inl ⟨reference, _, rfl, .remove reference, ?_, ?_⟩)
              · rw [← found]; simp [writesOf]; decide
              · intro other _ _ tables none
                simp only [Kernel.any_eq, Kernel.filter_eq, List.any_eq_false, List.mem_filter] at none ⊢
                exact fun table mem => none table mem.1
            · -- Changing a table's access and heir keeps its owner.
              rename_i access heir _
              refine .inr (.inl ⟨reference, _, rfl,
                .update reference (fun other : Table => other.setopts access heir) (fun _ => rfl), ?_, ?_⟩)
              · rw [← found]; simp [writesOf]; decide
              · intro other _ _ tables none
                simp only [Kernel.any_eq, Kernel.map_eq, List.any_eq_false, List.mem_map] at none ⊢
                rintro _ ⟨table, mem, rfl⟩
                have := none table mem
                split <;> exact this
            · exact .inl rfl
          · exact .inl rfl
        · exact .inl rfl
    | _ => simp [Task.touches, Task.ends, Task.requests] at touches
  · refine .inl (Config.leaves (component := .tables) confined (fun _ => by decide) (fun _ _ => by decide)
      fun processId task same lookup => ?_)
    cases equal : task.touches .tables
    · rfl
    · exact (touches ⟨processId, task, same, lookup, equal⟩).elim

/-! ### Timers: confined steps change the one their frames write -/

/-- Writing a field of an entry of frames writes it. -/
private theorem writesOf_of_mem {frames : List Frame} {entry : Frame} (mem : entry ∈ frames) {bit : Nat}
    (set : entry.2.2.testBit bit = true) : writesOf frames entry.1 bit :=
  List.any_eq_true.mpr ⟨entry, mem, by simp [set]⟩

/-- Firing a timer removes it. -/
private theorem State.fireEffect_timers (state : State) (timer : Timer) :
    (state.fireEffect timer).timers = some (Kernel.filter (·.reference != timer.reference)) := by
  have leaves : ({ state with timers := Kernel.filter (·.reference != timer.reference) state.timers }.enqueueEffect
      clock timer.destination (.message timer.message)).timers = none :=
    State.enqueueEffect_leaves (component := .timers) _ _ _ _
  simp only [State.fireEffect, Effect.andThen, Effect.retime, leaves]

/-- A process ending with no timer to it leaves the timers. -/
private theorem State.endEffect_untimed (state : State) (processId : PID) (reason : Term)
    (none : Kernel.any state.timers (·.destination == processId) = false)
    (unowned : Kernel.any state.tables (·.owner == processId) = false) :
    (state.endEffect processId reason).Leaves .timers := by
  unfold State.endEffect
  rw [State.stopEffect_unowned reason unowned]
  unfold State.terminateEffect State.dropOwnedEffect
  dsimp only
  erw [chainEffect_eagerExit processId reason _ _ (by simp [State.alive, State.record_set])]
  refine Effect.Leaves.andThen (Effect.Leaves.andThen (Effect.Leaves.andThen
    (Effect.Leaves.andThen ?_ rfl) (Effect.Leaves.put _ _)) (eagerChain_leaves _ _ _))
    (Effect.Leaves.publishRecorded _ _ (by decide))
  rw [ite_eq_right (by rw [none]; exact Bool.false_ne_true)]; exact Effect.Leaves.empty

/-- Confined steps change at most the timer whose bit their frames write:
starting one, to a process whose liveness they read, canceling one, or firing
it. A process ending has no timer to it. -/
private theorem Config.timersKeyed {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {key : Key} {frames : List Frame}
    (confined : Config.confined (.running state tasks finished false) key = true)
    (found : (Config.running state tasks finished false).frames key = some frames) :
    KeyedFramed (·.reference) (fun timer processId => timer.destination == processId)
      ((Config.running state tasks finished false).effectOf key).timers frames state.timers key := by
  by_cases fire : ∃ reference, key = .fire reference
  · obtain ⟨reference, rfl⟩ := fire
    simp only [Config.frames] at found
    split at found
    · rename_i timer timerFound
      simp only [Option.some.injEq] at found
      have same : timer.reference = reference := by
        have := List.find?_some (by simpa [Kernel.find?_eq] using timerFound)
        simpa using this
      simp only [Config.effectOf, timerFound]
      refine .inr (.inl ⟨timer.reference, _, State.fireEffect_timers _ _, .remove timer.reference, ?_,
        fun other _ _ => OwnsNoMore.filter _ other⟩)
      rw [same]
      exact writesOf_of_mem (entry := (reference, Field.referenced, Field.referenced)) (by rw [← found]; simp)
        (show Field.referenced.testBit referencedBit = true by decide)
    · simp at found
  by_cases touches : ∃ processId task, key = .own processId ∧ Kernel.lookup processId tasks = some task ∧
      task.touches .timers = true
  · obtain ⟨processId, ⟨computation, finish, wait, loop⟩, rfl, lookup, touches⟩ := touches
    cases wait with
    | some => simp [Task.touches, Task.ends, Task.requests] at touches
    | none =>
    cases computation with
    | ok value =>
      refine .inl ?_
      simp only [Config.effectOf, lookup, Task.ownEffect]
      exact State.endEffect_untimed _ _ _ (Config.confined_owns lookup confined ⟨rfl, .inl ⟨value, rfl⟩⟩).1
        (Config.confined_owns lookup confined ⟨rfl, .inl ⟨value, rfl⟩⟩).2
    | error exception =>
      refine .inl ?_
      simp only [Config.effectOf, lookup, Task.ownEffect, State.fusedSend]
      cases exception with
      | exhausted => simp only [Config.confined, lookup, Bool.and_eq_true] at confined; simp at confined
      | _ =>
        exact State.endEffect_untimed _ _ _ (Config.confined_owns lookup confined ⟨rfl, .inr ⟨_, rfl⟩⟩).1
          (Config.confined_owns lookup confined ⟨rfl, .inr ⟨_, rfl⟩⟩).2
    | request query next =>
      cases query <;> simp [Task.touches, Task.ends, Task.requests] at touches
      case startTimer destination message duration =>
        simp only [Config.frames, lookup, Option.bind_some, Task.ownFrames, State.fusedSend, State.requestFrames,
          Option.some.injEq] at found
        simp only [Config.effectOf, lookup, Task.ownEffect, State.fusedSend, State.requestEffect, State.allocate]
        by_cases alive : (state.modify processId fun process =>
            { process with refCounter := process.refCounter + 1 }).running destination = true
        · simp only [alive, ↓reduceIte]
          refine .inr (.inl ⟨_, _, ?_,
            .insert ⟨Kernel.append processId [(state.process processId).refCounter + 1], destination, message,
              duration⟩, ?_, ?_⟩)
          · simp only [Effect.andThen, allocateEffect, Effect.modify, Effect.retime]
          · exact writesOf_of_mem (entry := (Kernel.append processId [(state.process processId).refCounter + 1], 0,
              Field.referenced)) (by rw [← found]; simp) (show Field.referenced.testBit referencedBit = true by decide)
          · intro other _ unread timers none
            simp only [Kernel.any_eq, List.any_eq_false] at none ⊢
            intro timer mem
            rcases SortBy.mem_insert mem with rfl | mem
            · intro same
              simp only [beq_iff_eq] at same
              have read := readsOf_of_mem (frames := frames) (entry := (destination, Field.live ||| Field.exiting, 0))
                (by rw [← found]; simp) (show (Field.live ||| Field.exiting).testBit liveBit = true by decide)
              simp only at read
              rw [same, unread] at read
              cases read
            · exact none timer mem
        · simp only [Bool.not_eq_true] at alive
          simp only [alive, Bool.false_eq_true, ↓reduceIte]; exact .inl rfl
      case cancelTimer reference =>
        simp only [Config.frames, lookup, Option.bind_some, Task.ownFrames, State.fusedSend, State.requestFrames,
          Option.some.injEq] at found
        simp only [Config.effectOf, lookup, Task.ownEffect, State.fusedSend, State.requestEffect]
        split
        · refine .inr (.inl ⟨reference, _, rfl, .remove reference, ?_, fun other _ _ => OwnsNoMore.filter _ other⟩)
          exact writesOf_of_mem (entry := (reference, Field.referenced, Field.referenced))
            (by rw [← found]; simp) (show Field.referenced.testBit referencedBit = true by decide)
        · exact .inl rfl
      all_goals simp only [Config.confined, lookup, Bool.and_eq_true] at confined; simp at confined
    | _ => simp [Task.touches, Task.ends, Task.requests] at touches
  · refine .inl (Config.leaves (component := .timers) confined (fun _ => by decide)
      (fun reference same => absurd ⟨reference, same⟩ fire) fun processId task same lookup => ?_)
    cases equal : task.touches .timers
    · rfl
    · exact (touches ⟨processId, task, same, lookup, equal⟩).elim

/-- A step apart from a process ending, which has no timer to it, gives it none. -/
private theorem Config.timersTo_after {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {key : Key} {frames : List Frame} {raw : State}
    {processId : PID}
    (confined : Config.confined (.running state tasks finished false) key = true)
    (found : (Config.running state tasks finished false).frames key = some frames)
    (apart : framesApart frames (state.endFrames processId) = true) (notOwn : key ≠ .own processId)
    (realizes : Realizes ((Config.running state tasks finished false).effectOf key) state raw)
    (none : Kernel.any state.timers (·.destination == processId) = false) :
    Kernel.any raw.normalize.timers (·.destination == processId) = false := by
  show Kernel.any raw.timers _ = _
  rw [realizes.timers]
  have unread : readsOf frames processId liveBit = false := by
    cases read : readsOf frames processId liveBit
    · rfl
    · exfalso
      have whole : (processId, Field.all, Field.all) ∈ (state.endFrames processId) := by
        rw [endFrames_eq]; exact List.mem_cons_self
      exact (apart_of_framesApart apart processId).2 liveBit
        (List.any_eq_true.mpr ⟨_, whole, by simp [all_testBit (show liveBit < 17 by decide)]⟩) read
  rcases Config.timersKeyed confined found with unchanged | ⟨reference, change, equal, -, -, adds⟩ |
    ⟨other, equal, -, -, -⟩
  · rw [unchanged]; exact none
  · rw [equal]; exact adds processId notOwn unread _ none
  · rw [equal]; exact OwnsNoMore.filter _ processId _ none

/-- No table goes to a process ending after a confined step apart from its end. -/
private theorem Config.tablesTo_after {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {key : Key} {frames : List Frame} {raw : State}
    {processId : PID}
    (confined : Config.confined (.running state tasks finished false) key = true)
    (found : (Config.running state tasks finished false).frames key = some frames)
    (apart : framesApart frames (state.endFrames processId) = true) (notOwn : key ≠ .own processId)
    (realizes : Realizes ((Config.running state tasks finished false).effectOf key) state raw)
    (none : Kernel.any state.tables (·.owner == processId) = false) :
    Kernel.any raw.normalize.tables (·.owner == processId) = false := by
  show Kernel.any raw.tables _ = _
  rw [realizes.tables]
  have unread : readsOf frames processId liveBit = false := by
    cases read : readsOf frames processId liveBit
    · rfl
    · exfalso
      have whole : (processId, Field.all, Field.all) ∈ (state.endFrames processId) := by
        rw [endFrames_eq]; exact List.mem_cons_self
      exact (apart_of_framesApart apart processId).2 liveBit
        (List.any_eq_true.mpr ⟨_, whole, by simp [all_testBit (show liveBit < 17 by decide)]⟩) read
  rcases Config.tablesFramed confined found with unchanged | ⟨reference, change, equal, -, -, adds⟩ |
    ⟨other, equal, -, -, -⟩
  · rw [unchanged]; exact none
  · rw [equal]; exact adds processId notOwn unread _ none
  · rw [equal]; exact OwnsNoMore.filter _ processId _ none

/-! ### Arrays of atomics: confined steps change the one their frames write -/

/-- Confined steps change at most one array of atomics, one whose bit their
frames write. -/
private theorem Config.atomicsFramed {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {key : Key} {frames : List Frame}
    (confined : Config.confined (.running state tasks finished false) key = true)
    (found : (Config.running state tasks finished false).frames key = some frames) :
    KeyedFramed (·.reference) (fun _ _ => false)
      ((Config.running state tasks finished false).effectOf key).atomics frames state.atomics key := by
  by_cases atomic : ∃ processId task, key = .own processId ∧ Kernel.lookup processId tasks = some task ∧
      task.touches .atomics = true
  · obtain ⟨processId, ⟨computation, finish, wait, loop⟩, rfl, lookup, atomic⟩ := atomic
    cases wait with
    | some => simp [Task.touches, Task.requests] at atomic
    | none =>
    cases computation with
    | request query next =>
      cases query <;> simp [Task.touches, Task.requests] at atomic
      · rename_i signed size
        simp only [Config.frames, lookup, Option.bind_some, Task.ownFrames, State.fusedSend, State.requestFrames,
          Option.some.injEq] at found
        refine .inr (.inl ⟨_, _, ?_,
          .insert ⟨Kernel.append processId [(state.process processId).refCounter + 1], signed, size, []⟩, ?_,
          fun _ _ _ _ _ => by simp [Kernel.any_eq]⟩)
        · simp only [Config.effectOf, lookup, Task.ownEffect, State.fusedSend, State.requestEffect, State.allocate, Effect.andThen,
            allocateEffect, Effect.modify, Effect.reatomize]
        · rw [← found]; simp [writesOf]; decide
      · rename_i reference op
        simp only [Config.frames, lookup, Option.bind_some, Task.ownFrames, State.fusedSend, State.requestFrames,
          Option.some.injEq] at found
        simp only [Config.effectOf, lookup, Task.ownEffect, State.fusedSend, State.requestEffect]
        split
        · split
          · rename_i reply cells applied
            refine .inr (.inl ⟨reference, _, rfl,
              .update reference (fun other : Atomics => { other with cells }) (fun _ => rfl), ?_,
              fun _ _ _ _ _ => by simp [Kernel.any_eq]⟩)
            -- Operations that only read an array change no cells.
            rw [← found]
            cases op <;> first
              | (simp only [Atomics.apply] at applied; (repeat' split at applied) <;> simp at applied; done)
              | (simp [writesOf]; decide)
          · exact .inl rfl
        · exact .inl rfl
    | _ => simp [Task.touches, Task.requests] at atomic
  · refine .inl (Config.leaves (component := .atomics) confined (fun _ => by decide) (fun _ _ => by decide)
      fun processId task same lookup => ?_)
    cases equal : task.touches .atomics
    · rfl
    · exact (atomic ⟨processId, task, same, lookup, equal⟩).elim

/-- What confined steps do to the persistent terms is as their frames say. -/
private theorem Config.sharedFramed {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {key : Key} {frames : List Frame}
    (confined : Config.confined (.running state tasks finished false) key = true)
    (found : (Config.running state tasks finished false).frames key = some frames) :
    SharedFramed ((Config.running state tasks finished false).effectOf key) frames := by
  by_cases commit : key = .commit
  · subst commit
    simp only [Config.frames, Option.some.injEq] at found
    rw [← found]
    exact ⟨fun written => absurd written (by decide), fun written => absurd written (by decide), .inr (by decide)⟩
  by_cases persistent : ∃ processId task, key = .own processId ∧ Kernel.lookup processId tasks = some task ∧
      task.touches .persistent = true
  · obtain ⟨processId, ⟨computation, finish, wait⟩, rfl, lookup, persistent⟩ := persistent
    cases wait with
    | some => simp [Task.touches, Task.requests] at persistent
    | none =>
    cases computation with
    | request query next =>
      cases query <;> simp [Task.touches, Task.requests] at persistent
      · simp only [Config.effectOf, lookup, Task.ownEffect, State.fusedSend, State.requestEffect]
        exact SharedFramed.of_leaves Effect.Leaves.empty frames
      · simp only [Config.frames, lookup, Option.bind_some, Task.ownFrames, State.fusedSend, State.requestFrames,
          Option.some.injEq] at found
        have writes : writesOf frames clock stagedBit = true := by
          rw [← found]; exact writesOf_head _ _ _ _ _ (by decide)
        simp only [Config.effectOf, lookup, Task.ownEffect, State.fusedSend, State.requestEffect]
        repeat' split
        all_goals first | exact SharedFramed.of_leaves Effect.Leaves.empty frames | exact stageEffect_framed _ _ _ _ writes
      · simp only [Config.frames, lookup, Option.bind_some, Task.ownFrames, State.fusedSend, State.requestFrames,
          Option.some.injEq] at found
        have writes : writesOf frames clock stagedBit = true := by
          rw [← found]; exact writesOf_head _ _ _ _ _ (by decide)
        simp only [Config.effectOf, lookup, Task.ownEffect, State.fusedSend, State.requestEffect]
        repeat' split
        all_goals first | exact SharedFramed.of_leaves Effect.Leaves.empty frames | exact stageEffect_framed _ _ _ _ writes
      · simp only [Config.effectOf, lookup, Task.ownEffect, State.fusedSend, State.requestEffect]
        exact SharedFramed.of_leaves Effect.Leaves.empty frames
    | _ => simp [Task.touches, Task.requests] at persistent
  · refine SharedFramed.of_leaves (Config.leaves confined (absurd · commit) (fun _ _ => by decide)
      fun processId task same lookup => ?_) frames
    cases equal : task.touches .persistent
    · rfl
    · exact (persistent ⟨processId, task, same, lookup, equal⟩).elim

/-! ### Published states: only ending publishes -/

/-- What a step does to the published states, by its frames: nothing, or
replacing the state of a process whose liveness its frames write, as a process
publishes only as it ends. -/
private def PublishedFramed (effect : Effect) (frames : List Frame) : Prop :=
  effect.Leaves .published ∨ ∃ processId published,
    effect.published = some (insertRecord processId published) ∧ writesOf frames processId liveBit = true

/-- A process ending publishes only what it recorded, and its frames write its liveness. -/
private theorem State.endEffect_publishedFramed (state : State) (processId : PID) (reason : Term) :
    PublishedFramed (state.endEffect processId reason) (state.endFrames processId) := by
  have none : (state.stopEffect processId reason).published = none :=
    State.stopEffect_leaves (component := .published) state processId reason (by decide) (by decide)
  unfold State.endEffect
  cases (state.process processId).recorded with
  | none => exact .inl ((State.stopEffect_leaves state processId reason (by decide) (by decide)).andThen
      Effect.Leaves.empty)
  | some recorded =>
    refine .inr ⟨processId, recorded, ?_, ?_⟩
    · simp only [Effect.andThen, none, Effect.publishRecorded, Effect.publish]
    · rw [endFrames_eq]; exact writesOf_head _ _ _ _ _ (by decide)

/-- Confined steps publish only the state of a process whose liveness their
frames write. -/
private theorem Config.publishedFramed {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {key : Key} {frames : List Frame}
    (confined : Config.confined (.running state tasks finished false) key = true)
    (found : (Config.running state tasks finished false).frames key = some frames) :
    PublishedFramed ((Config.running state tasks finished false).effectOf key) frames := by
  by_cases publishes : ∃ processId task, key = .own processId ∧ Kernel.lookup processId tasks = some task ∧
      task.touches .published = true
  · obtain ⟨processId, ⟨computation, finish, wait⟩, rfl, lookup, publishes⟩ := publishes
    cases wait with
    | some => simp [Task.touches, Task.ends] at publishes
    | none =>
    cases computation with
    | ok =>
      simp only [Config.frames, lookup, Option.bind_some, Task.ownFrames, State.fusedSend, Option.some.injEq] at found
      simp only [Config.effectOf, lookup, Task.ownEffect]
      rw [show frames = (state.endFrames processId) by rw [found]]
      exact State.endEffect_publishedFramed _ _ _
    | error exception =>
      cases exception with
      | exhausted => simp [Task.touches, Task.ends] at publishes
      | _ =>
        simp only [Config.frames, lookup, Option.bind_some, Task.ownFrames, State.fusedSend, Option.some.injEq] at found
        simp only [Config.effectOf, lookup, Task.ownEffect]
        rw [show frames = (state.endFrames processId) by rw [found]]
        exact State.endEffect_publishedFramed _ _ _
    | _ => simp [Task.touches, Task.ends] at publishes
  · refine .inl (Config.leaves confined (fun _ => by decide) (fun _ _ => by decide)
      fun processId task same lookup => ?_)
    cases equal : task.touches .published
    · rfl
    · exact (publishes ⟨processId, task, same, lookup, equal⟩).elim

/-! ### Assembling: the other step, after one apart -/

private theorem splitAt_of_lookup {processId : PID} : ∀ {tasks : List (PID × Task α)} {task : Task α},
    Kernel.lookup processId tasks = some task → ∃ before after, splitAt processId tasks = some (before, task, after)
  | [], _, found => by simp [Kernel.lookup_eq] at found
  | (other, task') :: rest, task, found => by
    simp only [Kernel.lookup_eq, List.lookup_cons] at found
    simp only [splitAt]
    by_cases same : other = processId
    · subst same
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at found ⊢
      exact ⟨[], rest, by rw [found]⟩
    · have differ : (other == processId) = false := by simp [same]
      have differ' : (processId == other) = false := by simp [Ne.symm same]
      simp only [differ'] at found
      obtain ⟨before, after, split⟩ := splitAt_of_lookup (by simpa [Kernel.lookup_eq] using found)
      exact ⟨(other, task') :: before, after, by simp [differ, split]⟩

private theorem rewriteTask_same {processId : PID} {task : Task α} :
    ∀ {tasks : List (PID × Task α)}, Kernel.lookup processId tasks = some task →
      rewriteTask processId (fun _ => [(processId, task)]) tasks = tasks
  | [], found => by simp [Kernel.lookup_eq] at found
  | (key, task') :: rest, found => by
    simp only [Kernel.lookup_eq, List.lookup_cons] at found
    by_cases same : key = processId
    · subst same
      simp only [beq_self_eq_true, Option.some.injEq] at found
      subst found; simp [rewriteTask]
    · have differ : (processId == key) = false := by simp [Ne.symm same]
      simp only [differ] at found
      simp [rewriteTask, same, rewriteTask_same (by simpa [Kernel.lookup_eq] using found)]

private theorem Task.own_waiting {state : State} {processId : PID} {task : Task α} {transition : Transition α}
    (head : (task.own state processId).head? = some transition) : task.wait = none := by
  obtain ⟨computation, finish, wait, loop⟩ := task
  cases wait with
  | none => rfl
  | some => simp [Task.own] at head

/-- A confined step keeps the task of every other process, and of its own when it handles a signal. -/
private theorem Config.lookup_after {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {key : Key} {event : Event} {next : Config α} {processId : PID}
    {task : Task α} (confined : Config.confined (.running state tasks finished false) key = true)
    (fresh : (Config.running state tasks finished false).spawnsFresh key = true)
    (step : (Config.running state tasks finished false).stepOf key = some (event, next))
    (lookup : Kernel.lookup processId tasks = some task) (notOwn : key ≠ .own processId) :
    ∃ state' tasks' finished', next = .running state' tasks' finished' false ∧
      Kernel.lookup processId tasks' = some task := by
  cases key with
  | choose => simp [Config.confined] at confined
  | commit =>
    simp only [Config.stepOf, Option.map_eq_some_iff, Prod.mk.injEq] at step
    obtain ⟨_, -, -, rfl⟩ := step
    exact ⟨_, _, _, rfl, lookup⟩
  | own other =>
    have differ : other ≠ processId := fun same => notOwn (by rw [same])
    obtain ⟨task', transition, lookup', head, rfl⟩ := Config.stepOf_own step
    have exhausted := Config.own_not_exhausted confined lookup' head
    have waiting : task'.wait = none := Task.own_waiting head
    refine ⟨transition.state.normalize, rewriteTask other (fun _ => transition.tasks) tasks,
      transition.finished.orElse fun _ => finished, by simp [exhausted], ?_⟩
    rw [lookup_rewriteTask (Ne.symm differ) (fun _ => Config.own_missing fresh lookup' waiting head differ lookup)]
    exact lookup
  | handle other =>
    obtain ⟨task', transition, lookup', head, rfl⟩ := Config.stepOf_handle step
    obtain ⟨view, viewed, changed, -, exhausted⟩ := Task.handle_change (List.mem_of_head? head)
    have kept : transition.tasks = [(other, task')] := by
      simp only [Config.confined, Bool.and_eq_true] at confined
      cases queue : (state.process other).queue with
      | nil => simp [queue] at confined
      | cons entry rest =>
        simp only [queue] at confined
        have kind : entry.signal.handledConfined = true := by
          obtain ⟨source, signal⟩ := entry; cases signal <;> simp_all [Signal.handledConfined]
        have : view = (none, none) := by
          simp only [Task.handleView, queue, State.handle_confined _ _ _ _ kind, Option.some.injEq] at viewed
          exact viewed.symm
        rw [changed, this, handleChange_keep rfl]
    refine ⟨transition.state.normalize, rewriteTask other (fun _ => transition.tasks) tasks,
      transition.finished.orElse fun _ => finished, by simp [exhausted], ?_⟩
    rw [kept, rewriteTask_same lookup']
    exact lookup
  | phase | unpark | fire =>
    obtain ⟨state', rfl⟩ := Config.stepOf_keeps rfl step
    exact ⟨state', tasks, finished, rfl, lookup⟩
  | link => simp [Config.confined] at confined
  | release => simp [Config.confined] at confined

/-- An entry of frames reading a bit of a record. -/
private theorem readsOf_entry {frames : List Frame} {processId : PID} {bit : Nat}
    (read : readsOf frames processId bit = true) :
    ∃ entry ∈ frames, entry.1 = processId ∧ entry.2.1.testBit bit = true := by
  simp only [readsOf, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at read
  obtain ⟨entry, mem, same, set⟩ := read
  exact ⟨entry, mem, same, set⟩

/-- A confined own step taken at a state agreeing with the original on what its
frames read is enabled, has the same effect, and reads the same view. -/
private theorem Config.own_after {elapsed : PID → Nat → Nat} {state state' : State}
    {tasks tasks' : List (PID × Task α)} {finished finished' : Option (Except Exception α)} {processId : PID}
    {frames : List Frame} {event : Event} {next : Config α} {task : Task α}
    (within : state.Within elapsed) (normalized : state.normalize = state)
    (within' : state'.Within elapsed) (normalized' : state'.normalize = state')
    (confined : Config.confined (.running state tasks finished false) (.own processId) = true)
    (found : (Config.running state tasks finished false).frames (.own processId) = some frames)
    (step : (Config.running state tasks finished false).stepOf (.own processId) = some (event, next))
    (lookup : Kernel.lookup processId tasks = some task) (lookup' : Kernel.lookup processId tasks' = some task)
    (agree : Agree frames state state') (shared : SharedAgree frames state state')
    (timedTo : state.endFrames processId = frames →
      Kernel.any state.timers (·.destination == processId) = false →
        Kernel.any state'.timers (·.destination == processId) = false)
    (ownedTo : state.endFrames processId = frames →
      Kernel.any state.tables (·.owner == processId) = false →
        Kernel.any state'.tables (·.owner == processId) = false)
    (eager : state.endFrames processId = frames → ∀ target reason,
      (target, none) ∈ (state.process processId).links → target ≠ processId →
      state'.eagerLink processId target reason = state.eagerLink processId target reason) :
    ∃ event' raw' tasks'' finished'',
      (Config.running state' tasks' finished' false).stepOf (.own processId) =
        some (event', .running raw'.normalize tasks'' finished'' false) ∧
      Realizes ((Config.running state tasks finished false).effectOf (.own processId)) state' raw' ∧
      raw'.Within elapsed ∧
      (Config.running state tasks finished false).sameView (.running state' tasks' finished' false) (.own processId) = true := by
  have found' : task.ownFrames state processId = some frames := by
    simp only [Config.frames, lookup, Option.bind_some] at found; exact found
  obtain ⟨task₁, transition, lookup₁, head, -⟩ := Config.stepOf_own step
  rw [lookup] at lookup₁; simp only [Option.some.injEq] at lookup₁; subst lookup₁
  have view : task.ownView state' processId = task.ownView state processId :=
    Task.ownView_agree confined lookup found' agree shared fun tail live => by
      obtain ⟨entry, mem, same, set⟩ := readsOf_entry tail
      obtain ⟨entry', mem', same', set'⟩ := readsOf_entry live
      have queue := agree.queue mem set
      have alive' := agree.alive mem' set'
      rw [same] at queue; rw [same'] at alive'
      have alive : state.alive processId = true := by
        simp only [Config.confined, lookup] at confined
        obtain ⟨computation, finish, wait, loop⟩ := task
        cases wait <;> simp_all
      rw [State.awaited_of_normalized within'.1 normalized' (alive'.trans alive),
        State.awaited_of_normalized within.1 normalized alive, queue]
  have identical : (task.ownView state processId).identical (task.ownView state' processId) = true := by
    rw [view]; exact OwnView.identical_refl _
  obtain ⟨transition', head', shape⟩ :=
    (Task.own_shape identical (within.2.1.trans within'.2.1.symm)).head head
  have exhausted : transition'.exhausted = false := by
    rw [← shape.2.2]; exact Config.own_not_exhausted confined lookup head
  obtain ⟨before, after, split⟩ := splitAt_of_lookup lookup'
  have effect : task.ownEffect state' processId = task.ownEffect state processId :=
    Task.ownEffect_agree confined lookup found' agree shared timedTo ownedTo eager
  refine ⟨transition'.event, transition'.state, Kernel.append (Kernel.append before transition'.tasks) after,
    transition'.finished.orElse fun _ => finished', ?_, ?_, within'.own (List.mem_of_head? head'), ?_⟩
  · simp [Config.stepOf, split, head', Transition.apply, exhausted]
  · simp only [Config.effectOf, lookup]
    rw [← effect]
    exact Realizes.own (List.mem_of_head? head')
  · simp only [Config.sameView, lookup, lookup']
    rw [view]; exact OwnView.identical_refl _

/-- Handling a confined kind of signal, at a state agreeing with the original on
what its frames read, is enabled, has the same effect, and reads the same view. -/
private theorem Config.handle_after {elapsed : PID → Nat → Nat} {state state' : State}
    {tasks tasks' : List (PID × Task α)} {finished finished' : Option (Except Exception α)} {processId : PID}
    {frames : List Frame} {event : Event} {next : Config α} {task' : Task α}
    (within' : state'.Within elapsed)
    (confined : Config.confined (.running state tasks finished false) (.handle processId) = true)
    (found : (Config.running state tasks finished false).frames (.handle processId) = some frames)
    (step : (Config.running state tasks finished false).stepOf (.handle processId) = some (event, next))
    (lookup' : Kernel.lookup processId tasks' = some task') (agree : Agree frames state state') :
    ∃ event' raw' tasks'' finished'',
      (Config.running state' tasks' finished' false).stepOf (.handle processId) =
        some (event', .running raw'.normalize tasks'' finished'' false) ∧
      Realizes ((Config.running state tasks finished false).effectOf (.handle processId)) state' raw' ∧
      raw'.Within elapsed ∧
      (Config.running state tasks finished false).sameView (.running state' tasks' finished' false)
        (.handle processId) = true := by
  obtain ⟨task, transition, lookup, head, -⟩ := Config.stepOf_handle step
  have found' : task.handleFrames state processId = some frames := by
    simp only [Config.frames, lookup, Option.bind_some] at found; exact found
  obtain ⟨view, effect⟩ := Task.handle_agree (task' := task') confined found' agree
  -- The queue still has a signal, so handling is enabled.
  obtain ⟨entry, rest, queue'⟩ : ∃ entry rest, (state'.process processId).queue = entry :: rest := by
    have viewed : (task.handleView state processId).isSome = true := by
      cases queue : (state.process processId).queue with
      | nil => simp [Task.handle, queue] at head
      | cons => simp [Task.handleView, queue]
    rw [← view] at viewed
    cases queue' : (state'.process processId).queue with
    | nil => simp [Task.handleView, queue'] at viewed
    | cons entry rest => exact ⟨entry, rest, rfl⟩
  obtain ⟨transition', head'⟩ : ∃ transition', (task'.handle state' processId).head? = some transition' := by
    simp only [Task.handle, queue']
    split <;> (try split) <;> exact ⟨_, rfl⟩
  have mem' := List.mem_of_head? head'
  obtain ⟨before, after, split⟩ := splitAt_of_lookup lookup'
  refine ⟨transition'.event, transition'.state, Kernel.append (Kernel.append before transition'.tasks) after,
    transition'.finished.orElse fun _ => finished', ?_, ?_, within'.handleStep mem', ?_⟩
  · simp [Config.stepOf, split, head', Transition.apply, Task.handle_not_exhausted mem']
  · simp only [Config.effectOf, lookup]
    rw [← effect]
    exact Realizes.handleStep mem'
  · simp only [Config.sameView, lookup, lookup']
    rw [view]; exact handleViewIdentical_refl _

/-- A confined phase, unparking or timer firing, at a state agreeing with the
original on what its frames read, is enabled and has the same effect. -/
private theorem Config.keeps_after {elapsed : PID → Nat → Nat} {state state' : State}
    {tasks tasks' : List (PID × Task α)} {finished finished' : Option (Except Exception α)} {key : Key}
    {frames : List Frame} {event : Event} {next : Config α}
    (within' : state'.Within elapsed) (owner : key.owner = none)
    (confined : Config.confined (.running state tasks finished false) key = true)
    (found : (Config.running state tasks finished false).frames key = some frames)
    (step : (Config.running state tasks finished false).stepOf key = some (event, next))
    (agree : Agree frames state state') (shared : SharedAgree frames state state') :
    ∃ event' raw',
      (Config.running state' tasks' finished' false).stepOf key =
        some (event', .running raw'.normalize tasks' finished' false) ∧
      Realizes ((Config.running state tasks finished false).effectOf key) state' raw' ∧
      raw'.Within elapsed ∧
      (Config.running state tasks finished false).sameView (.running state' tasks' finished' false) key = true := by
  cases key with
  | choose => simp [Config.confined] at confined
  | commit =>
    simp only [Config.frames, Option.some.injEq] at found
    have table := shared.1 (by rw [← found]; exact readsOf_head _ _ _ _ _ (by decide))
    have staged := shared.2.1 (by rw [← found]; exact readsOf_head _ _ _ _ _ (by decide))
    simp only [Config.stepOf, Option.map_eq_some_iff, Prod.mk.injEq] at step
    obtain ⟨update, staging, -, -⟩ := step
    refine ⟨Event.commit update.owner, state'.commit, by simp [Config.stepOf, staged, staging], ?_,
      within'.commit, rfl⟩
    simp only [Config.effectOf]
    rw [← State.commitEffect_congr table staged]
    exact Realizes.commit state'
  | own | handle => simp [Key.owner] at owner
  | link => simp [Config.confined] at confined
  | release => simp [Config.confined] at confined
  | phase processId =>
    simp only [Config.frames] at found
    obtain ⟨enabled, effect⟩ := State.phase_agree found agree
    simp only [Config.stepOf, Option.map_eq_some_iff] at step
    obtain ⟨raw, phase, -⟩ := step
    obtain ⟨raw', phase'⟩ : ∃ raw', state'.phase processId = some raw' := by
      cases found' : state'.phase processId with
      | none => rw [found', phase] at enabled; simp at enabled
      | some raw' => exact ⟨raw', rfl⟩
    refine ⟨Event.phase processId, raw', by simp [Config.stepOf, phase'], ?_, within'.phase phase', rfl⟩
    simp only [Config.effectOf]; rw [← effect]; exact Realizes.phase phase'
  | unpark processId => simp [Config.confined] at confined
  | fire reference =>
    simp only [Config.frames] at found
    split at found
    · rename_i timer timerFound
      simp only [Option.some.injEq] at found
      have timer' := shared.2.2.2.2 reference (by rw [← found]; exact readsOf_head _ _ _ _ _ (by decide))
      simp only [entryOf] at timer'
      rw [← found] at agree
      obtain ⟨timerFound', effect⟩ := State.fire_agree timerFound timer' agree
      refine ⟨Event.fire reference, state'.fire timer, by simp only [Config.stepOf, timerFound']; rfl, ?_,
        within'.fire timer, rfl⟩
      simp only [Config.effectOf, timerFound]; rw [← effect]; exact Realizes.fire state' timer
    · simp at found

/-! ### Assembling: the state after both steps -/

private theorem State.liveOf_normalized {gone : PID → Bool} {processId : PID} {process : ProcessState} :
    liveOf ((some process).map (normRecord gone processId) |>.filter (!·.finished)) = liveOf (some process) := by
  simp only [Option.map_some, Option.filter]
  have exiting : (normRecord gone processId process).exiting.isSome = process.exiting.isSome := by
    unfold normRecord; split <;> simp_all
  split
  · simp only [liveOf]
    cases equal : process.exiting <;> cases equal' : (normRecord gone processId process).exiting <;> simp_all
  · rename_i finished
    simp only [Bool.not_eq_true', Bool.not_eq_false] at finished
    have := ProcessState.finished_exiting (by simpa using finished)
    simp only [liveOf]
    cases equal : process.exiting <;> simp_all

private theorem Effect.apply_shared (effect : Effect) (state : State) :
    (effect.apply state).persistent = (effect.persistent.getD id) state.persistent := by
  have kept : ∀ (pids : List PID) (start : State), (pids.foldl (fun changed processId =>
      changed.put processId (effect.record processId (state.record processId))) start).persistent = start.persistent := by
    intro pids
    induction pids with
    | nil => intro _; rfl
    | cons head rest ih =>
      intro start
      rw [List.foldl_cons, ih]
      cases effect.record head (state.record head) <;> rfl
  unfold Effect.apply
  rw [kept]

private theorem Effect.apply_elapsed (effect : Effect) (state : State) :
    (effect.apply state).elapsed = state.elapsed := by
  have kept : ∀ (pids : List PID) (start : State), (pids.foldl (fun changed processId =>
      changed.put processId (effect.record processId (state.record processId))) start).elapsed = start.elapsed := by
    intro pids
    induction pids with
    | nil => intro _; rfl
    | cons head rest ih =>
      intro start
      rw [List.foldl_cons, ih]
      cases effect.record head (state.record head) <;> rfl
  unfold Effect.apply
  rw [kept]

private theorem Effect.apply_timerCanceled (effect : Effect) (state : State) :
    (effect.apply state).timerCanceled = (effect.timerCanceled || state.timerCanceled) := by
  have kept : ∀ (pids : List PID) (start : State), (pids.foldl (fun changed processId =>
      changed.put processId (effect.record processId (state.record processId))) start).timerCanceled =
        start.timerCanceled := by
    intro pids
    induction pids with
    | nil => intro _; rfl
    | cons head rest ih =>
      intro start
      rw [List.foldl_cons, ih]
      cases effect.record head (state.record head) <;> rfl
  unfold Effect.apply
  rw [kept]

private theorem Effect.apply_published (effect : Effect) (state : State) :
    (effect.apply state).published = (effect.published.getD id) state.published := by
  have kept : ∀ (pids : List PID) (start : State), (pids.foldl (fun changed processId =>
      changed.put processId (effect.record processId (state.record processId))) start).published =
        start.published := by
    intro pids
    induction pids with
    | nil => intro _; rfl
    | cons head rest ih =>
      intro start
      rw [List.foldl_cons, ih]
      cases effect.record head (state.record head) <;> rfl
  unfold Effect.apply
  rw [kept]

/-- A step apart from a first one, taken after it, normalized, reaches both
effects applied in order, normalized. -/
private theorem Effect.apply_atomics (effect : Effect) (state : State) :
    (effect.apply state).atomics = (effect.atomics.getD id) state.atomics := by
  have kept : ∀ (pids : List PID) (start : State), (pids.foldl (fun changed processId =>
      changed.put processId (effect.record processId (state.record processId))) start).atomics =
        start.atomics := by
    intro pids
    induction pids with
    | nil => intro _; rfl
    | cons head rest ih =>
      intro start
      rw [List.foldl_cons, ih]
      cases effect.record head (state.record head) <;> rfl
  unfold Effect.apply
  rw [kept]

/-- A step apart from a first one, taken after it, normalized, reaches both
effects applied in order, normalized. -/
private theorem Effect.apply_tables (effect : Effect) (state : State) :
    (effect.apply state).tables = (effect.tables.getD id) state.tables := by
  have kept : ∀ (pids : List PID) (start : State), (pids.foldl (fun changed processId =>
      changed.put processId (effect.record processId (state.record processId))) start).tables =
        start.tables := by
    intro pids
    induction pids with
    | nil => intro _; rfl
    | cons head rest ih =>
      intro start
      rw [List.foldl_cons, ih]
      cases effect.record head (state.record head) <;> rfl
  unfold Effect.apply
  rw [kept]

/-- A step apart from a first one, taken after it, normalized, reaches both
effects applied in order, normalized. -/
private theorem State.normalize_after {state raw raw' : State} {first second : Effect} {frames frames' : List Frame}
    (sorted : state.Sorted) (clean : CleanOutside (first.apply state) (WholeOf frames))
    (realizes : Realizes first state raw) (sortedRaw : raw.Sorted)
    (untouched : ∀ processId, WholeOf frames processId → ∀ bit, bit < 17 →
      readsOf frames' processId bit = false ∧ writesOf frames' processId bit = false)
    (framed' : second.InFrames frames' state) (revives : second.NoRevive)
    (realizes' : Realizes second raw.normalize raw') (sortedRaw' : raw'.Sorted) :
    raw'.normalize = (second.apply (first.apply state)).normalize := by
  have untouched' : ∀ processId, WholeOf frames processId → second.record processId = id :=
    fun processId whole => framed'.untouched (untouched processId whole)
  have recordsRaw : ∀ processId, raw.record processId = (first.apply state).record processId := realizes.records
  have goneRaw : raw.gone = (first.apply state).gone := by funext processId; simp only [State.gone, State.alive, recordsRaw]
  -- Each record after both steps, as normalizing early leaves it.
  have records : ∀ processId, raw'.record processId = (second.apply (first.apply state)).record processId ∨
      ∃ fewer : PID → Bool, (∀ other, fewer other → (second.apply (first.apply state)).gone other) ∧
        raw'.record processId = (((second.apply (first.apply state)).record processId).map
          (normRecord fewer processId)).filter (!·.finished) := by
    intro processId
    rw [realizes'.records processId, Effect.record_apply, Effect.record_apply (second)]
    by_cases whole : WholeOf frames processId
    · right
      refine ⟨(first.apply state).gone, fun other gone => revives.gone _ other gone, ?_⟩
      rw [untouched' processId whole, State.record_normalize' sortedRaw, recordsRaw, goneRaw]; rfl
    · left
      have kept : raw.normalize.record processId = raw.record processId :=
        State.record_normalize_clean sortedRaw fun process found => by
          rw [recordsRaw] at found; rw [goneRaw]; exact clean processId whole process found
      rw [kept, recordsRaw]
  have live : ∀ processId, liveOf (raw'.record processId) = liveOf ((second.apply (first.apply state)).record processId) := by
    intro processId
    rcases records processId with equal | ⟨fewer, -, equal⟩
    · rw [equal]
    · rw [equal]
      cases (second.apply (first.apply state)).record processId with
      | none => rfl
      | some process => exact State.liveOf_normalized
  refine State.normalize_absorbs (Effect.apply_sorted _ (Effect.apply_sorted _ sorted)) sortedRaw' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ records
  · rw [realizes'.timers, Effect.apply_timers, Effect.apply_timers]
    show (second.timers.getD id) raw.timers = _
    rw [realizes.timers]
  · rw [realizes'.elapsed, Effect.apply_elapsed, Effect.apply_elapsed]
    exact realizes.elapsed
  · rw [realizes'.persistent, Effect.apply_shared, Effect.apply_shared]
    show (second.persistent.getD id) raw.persistent = _
    rw [realizes.persistent]
  · rw [realizes'.timerCanceled, Effect.apply_timerCanceled, Effect.apply_timerCanceled]
    show (second.timerCanceled || raw.timerCanceled) = _
    rw [realizes.timerCanceled]
  · rw [realizes'.published, Effect.apply_published, Effect.apply_published]
    show (second.published.getD id) raw.published = _
    rw [realizes.published]
  · rw [realizes'.atomics, Effect.apply_atomics, Effect.apply_atomics]
    show (second.atomics.getD id) raw.atomics = _
    rw [realizes.atomics]
  · rw [realizes'.tables, Effect.apply_tables, Effect.apply_tables]
    show (second.tables.getD id) raw.tables = _
    rw [realizes.tables]
  · funext processId
    simp only [State.gone, State.alive]
    have := live processId
    cases found : raw'.record processId <;> cases found' : (second.apply (first.apply state)).record processId <;>
      simp_all [liveOf]

/-- A process's own step that neither ends it nor spawns leaves it one task. -/
private theorem Task.own_single {state : State} {processId : PID} {task : Task α} {transition : Transition α}
    (mem : transition ∈ task.own state processId) (continues : ∀ value, task.computation ≠ .ok value)
    (raises : ∀ exception, task.computation ≠ .error exception)
    (spawns : ∀ options child next, task.computation ≠ .schedule options child next) :
    ∃ task', transition.tasks = [(processId, task')] := by
  obtain ⟨computation, finish, wait, loop⟩ := task
  cases wait with
  | some => simp [Task.own] at mem
  | none =>
    simp only at continues raises spawns
    cases computation with
    | ok value => exact absurd rfl (continues value)
    | error exception => exact absurd rfl (raises exception)
    | schedule options child next => exact absurd rfl (spawns options child next)
    | receive =>
      simp only [Task.own] at mem
      split at mem
      · simp only [List.mem_singleton] at mem; subst mem; exact ⟨_, rfl⟩
      · repeat' split at mem
        all_goals first
          | simp at mem; done
          | (simp only [List.mem_singleton] at mem; subst mem; exact ⟨_, rfl⟩)
    | request =>
      simp only [Task.own] at mem
      (repeat' split at mem) <;> simp only [List.mem_singleton, List.not_mem_nil] at mem <;> subst mem <;> exact ⟨_, rfl⟩
    | _ => simp only [Task.own, List.mem_singleton] at mem; subst mem; exact ⟨_, rfl⟩

private theorem lookup_rewriteTask_self {processId : PID} {task : Task α} :
    ∀ {tasks : List (PID × Task α)} {original : Task α}, Kernel.lookup processId tasks = some original →
      Kernel.lookup processId (rewriteTask processId (fun _ => [(processId, task)]) tasks) = some task
  | [], _, found => by simp [Kernel.lookup_eq] at found
  | (key, task') :: rest, original, found => by
    simp only [Kernel.lookup_eq, List.lookup_cons] at found
    by_cases same : key = processId
    · subst same; simp [rewriteTask, Kernel.lookup_eq]
    · have differ : (processId == key) = false := by simp [Ne.symm same]
      simp only [differ] at found
      have := lookup_rewriteTask_self (task := task) (by simpa [Kernel.lookup_eq] using found)
      simp only [Kernel.lookup_eq] at this
      simp [rewriteTask, same, Kernel.lookup_eq, List.lookup_cons, differ, this]

/-- Frames apart are apart in either order. -/
private theorem framesApart_symm {frames frames' : List Frame} (apart : framesApart frames frames' = true) :
    framesApart frames' frames = true := by
  simp only [framesApart, Kernel.all_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true,
    beq_iff_eq] at apart ⊢
  intro entry mem entry' mem'
  rcases apart entry' mem' entry mem with differ | ⟨zero, zero'⟩
  · exact .inl (Ne.symm differ)
  · right
    rw [Nat.and_or_distrib_left, Nat.or_eq_zero_iff] at zero ⊢
    obtain ⟨one, two⟩ := zero
    exact ⟨⟨zero', Nat.and_comm _ _ ▸ two⟩, Nat.and_comm _ _ ▸ one⟩

/-- After a confined step, normalized, the state agrees with the one before on
the persistent terms that a step apart from it reads. -/
private theorem Config.sharedAgree_after {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {key : Key} {frames frames' : List Frame}
    {raw : State} (confined : Config.confined (.running state tasks finished false) key = true)
    (found : (Config.running state tasks finished false).frames key = some frames)
    (apart : framesApart frames frames' = true)
    (realizes : Realizes ((Config.running state tasks finished false).effectOf key) state raw) :
    SharedAgree frames' state raw.normalize := by
  have framed := Config.sharedFramed confined found
  have shared := realizes.persistent
  refine ⟨fun read => ?_, fun read => ?_, fun reference read => ?_, fun reference read => ?_,
    fun reference read => ?_⟩
  · have kept : writesOf frames clock tableBit = false := by
      cases written : writesOf frames clock tableBit
      · rfl
      · exact ((apart_of_framesApart apart clock).1 tableBit written (.inl read)).elim
    have table := congrArg PersistentTerms.table shared
    rw [framed.1 kept] at table
    exact table
  · have kept : writesOf frames clock stagedBit = false := by
      cases written : writesOf frames clock stagedBit
      · rfl
      · exact ((apart_of_framesApart apart clock).1 stagedBit written (.inl read)).elim
    have staged := congrArg PersistentTerms.staged shared
    rw [framed.2.1 kept] at staged
    exact staged
  · -- The step changes no array other than one whose bit its frames write.
    show entryOf (·.reference) reference raw.atomics = entryOf (·.reference) reference state.atomics
    rw [realizes.atomics]
    exact (Config.atomicsFramed confined found).entryOf_after apart read
  · -- The step changes no table other than one whose bit its frames write, and a
    -- process ending owns none.
    show entryOf (·.reference) reference raw.tables = entryOf (·.reference) reference state.tables
    rw [realizes.tables]
    exact (Config.tablesFramed confined found).entryOf_after apart read
  · -- The step changes no timer other than one whose bit its frames write.
    show entryOf (·.reference) reference raw.timers = entryOf (·.reference) reference state.timers
    rw [realizes.timers]
    exact (Config.timersKeyed confined found).entryOf_after apart read

/-! ### Steps apart commute -/

/-- A confined step apart from a first, taken after it, is enabled, has the same
effect from the state reached, and reads the same view. -/
private theorem Config.step_after {elapsed : PID → Nat → Nat} {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {key other : Key} {event event' : Event} {next' : Config α}
    {raw : State} {tasks₁ : List (PID × Task α)} {finished₁ : Option (Except Exception α)}
    {frames frames' : List Frame}
    (within : state.Within elapsed) (normalized : state.normalize = state)
    (owners : (!(key.owner.isSome && key.owner == other.owner && key.isOwn == other.isOwn)) = true)
    (fresh : (Config.running state tasks finished false).spawnsFresh key = true)
    (confined : Config.confined (.running state tasks finished false) key = true)
    (confined' : Config.confined (.running state tasks finished false) other = true)
    (found : (Config.running state tasks finished false).frames key = some frames)
    (found' : (Config.running state tasks finished false).frames other = some frames')
    (apartFrames : framesApart frames frames' = true)
    (step : (Config.running state tasks finished false).stepOf key =
      some (event, .running raw.normalize tasks₁ finished₁ false))
    (realizes : Realizes ((Config.running state tasks finished false).effectOf key) state raw)
    (rawWithin : raw.Within elapsed)
    (step' : (Config.running state tasks finished false).stepOf other = some (event', next')) :
    ∃ event₃ raw₃ tasks₃ finished₃,
      (Config.running raw.normalize tasks₁ finished₁ false).stepOf other =
        some (event₃, .running raw₃.normalize tasks₃ finished₃ false) ∧
      Realizes ((Config.running state tasks finished false).effectOf other) raw.normalize raw₃ ∧
      raw₃.Within elapsed ∧
      (Config.running state tasks finished false).sameView (.running raw.normalize tasks₁ finished₁ false) other = true := by
  have within₁ : raw.normalize.Within elapsed := rawWithin.normalize
  have normalized₁ : raw.normalize.normalize = raw.normalize := State.normalize_normalize rawWithin.1
  have agree := Config.agree_after within.1 normalized confined found confined' found' apartFrames realizes rawWithin.1
  have shared := Config.sharedAgree_after confined found apartFrames realizes
  cases other with
  | choose => simp [Config.confined] at confined'
  | own processId =>
    obtain ⟨task, transition, lookup, head, -⟩ := Config.stepOf_own step'
    have notOwn : key ≠ .own processId := fun same => by subst same; simp [Key.owner, Key.isOwn] at owners
    obtain ⟨state', tasks', finished', equal, lookup'⟩ := Config.lookup_after confined fresh step lookup notOwn
    simp only [Config.running.injEq] at equal
    obtain ⟨rfl, rfl, rfl, -⟩ := equal
    have timedTo : state.endFrames processId = frames' →
        Kernel.any state.timers (·.destination == processId) = false →
          Kernel.any raw.normalize.timers (·.destination == processId) = false := fun ending none => by
      have frames'' : frames' = state.endFrames processId := by rw [ending]
      exact Config.timersTo_after confined found (frames'' ▸ apartFrames) notOwn realizes none
    have ownedTo : state.endFrames processId = frames' →
        Kernel.any state.tables (·.owner == processId) = false →
          Kernel.any raw.normalize.tables (·.owner == processId) = false := fun ending none => by
      have frames'' : frames' = state.endFrames processId := by rw [ending]
      exact Config.tablesTo_after confined found (frames'' ▸ apartFrames) notOwn realizes none
    have eager : state.endFrames processId = frames' → ∀ target reason,
        (target, none) ∈ (state.process processId).links → target ≠ processId →
        raw.normalize.eagerLink processId target reason = state.eagerLink processId target reason := by
      intro ending target reason linked _
      have frames'' : frames' = state.endFrames processId := by rw [ending]
      subst frames''
      exact Config.eager_after within.1 normalized confined found confined' found' apartFrames realizes rawWithin.1
        reason linked
    exact Config.own_after within normalized within₁ normalized₁ confined' found' step' lookup lookup' agree shared
      timedTo ownedTo eager
  | handle processId =>
    obtain ⟨task, transition, lookup, head, -⟩ := Config.stepOf_handle step'
    -- The process still has a task after the first step.
    obtain ⟨task', lookup'⟩ : ∃ task', Kernel.lookup processId tasks₁ = some task' := by
      by_cases same : key = .own processId
      · subst same
        obtain ⟨ownTask, transition₀, ownLookup, ownHead, equal⟩ := Config.stepOf_own step
        rw [ownLookup] at lookup; simp only [Option.some.injEq] at lookup; subst lookup
        have handleRead : readsOf frames' processId headBit = true := by
          simp only [Config.frames, ownLookup, Option.bind_some, Task.handleFrames] at found'
          cases queue : (state.process processId).queue with
          | nil => simp [Task.handle, queue] at head
          | cons entry rest =>
            simp only [queue] at found'
            simp only [Config.confined, queue, Bool.and_eq_true] at confined'
            obtain ⟨source, signal⟩ := entry
            cases signal <;> simp at confined' <;> simp only [Option.some.injEq] at found' <;>
              rw [← found'] <;> simp [readsOf] <;> first | decide | exact .inl (by decide)
        have ownFound : ownTask.ownFrames state processId = some frames := by
          simp only [Config.frames, ownLookup, Option.bind_some] at found; exact found
        -- An ending writes the whole record, whose head handling reads, so it is not apart.
        have notEnding : state.endFrames processId ≠ frames := fun ending => by
          have written : writesOf frames processId headBit = true := by
            rw [show frames = (state.endFrames processId) by rw [ending], endFrames_eq]
            exact List.any_eq_true.mpr ⟨_, List.mem_cons_self, by simp [all_testBit (show headBit < 17 by decide)]⟩
          exact (apart_of_framesApart apartFrames processId).1 headBit written (.inl handleRead)
        obtain ⟨computation, finish, wait⟩ := ownTask
        have waiting : wait = none := Task.own_waiting ownHead
        subst waiting
        obtain ⟨single, singleTasks⟩ := Task.own_single (List.mem_of_head? ownHead)
          (fun value same => by
            simp only at same
            simp only [Task.ownFrames, same, Option.some.injEq] at ownFound; exact notEnding ownFound)
          (fun exception same => by
            simp only at same
            cases exception <;> simp only [Task.ownFrames, same, Option.some.injEq] at ownFound <;>
              first
                | exact notEnding ownFound
                | simp only [Config.confined, ownLookup, same, Bool.and_false, Bool.false_eq_true] at confined)
          (fun options child next same => by
            simp only at same
            simp only [Config.confined, ownLookup, same, Bool.and_false, Bool.false_eq_true] at confined)
        have exhausted := Config.own_not_exhausted confined ownLookup ownHead
        rw [exhausted] at equal
        simp only [Bool.false_eq_true, ↓reduceIte, Config.running.injEq] at equal
        obtain ⟨-, rfl, -, -⟩ := equal
        rw [singleTasks]
        exact ⟨single, lookup_rewriteTask_self ownLookup⟩
      · obtain ⟨state', tasks', finished', equal, lookup'⟩ := Config.lookup_after confined fresh step lookup same
        simp only [Config.running.injEq] at equal
        obtain ⟨rfl, rfl, rfl, -⟩ := equal
        exact ⟨task, lookup'⟩
    obtain ⟨event₃, raw₃, tasks₃, finished₃, step₃, realizes₃, within₃, view⟩ :=
      Config.handle_after within₁ confined' found' step' lookup' agree
    exact ⟨event₃, raw₃, tasks₃, finished₃, step₃, realizes₃, within₃, view⟩
  | phase | unpark | fire | commit =>
    obtain ⟨event₃, raw₃, step₃, realizes₃, within₃, view⟩ :=
      Config.keeps_after (tasks' := tasks₁) (finished' := finished₁) within₁ rfl confined' found' step' agree shared
    exact ⟨event₃, raw₃, tasks₁, finished₁, step₃, realizes₃, within₃, view⟩
  | link => simp [Config.confined] at confined'
  | release => simp [Config.confined] at confined'

/-- Choices are never confined. -/
private theorem Config.chooser_of_confined {config : Config α} {key : Key} (confined : config.confined key = true) :
    key.chooser = none := by
  cases key with
  | choose =>
    match config with
    | .start .. | .running _ _ _ true | .running _ _ _ false => simp [Config.confined] at confined
  | _ => rfl

/-- Two steps whose frames decide that they commute, at a reachable
configuration, reach the same configuration in either order. -/
private theorem Config.commutes_of_apart {elapsed : PID → Nat → Nat} {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {key other : Key} {event event' : Event} {next next' : Config α}
    (within : state.Within elapsed) (normalized : state.normalize = state)
    (once : (Config.running state tasks finished false).FinishesOnce)
    (owners : (!(key.owner.isSome && key.owner == other.owner && key.isOwn == other.isOwn)) = true)
    (fresh : (Config.running state tasks finished false).spawnsFresh key = true)
    (fresh' : (Config.running state tasks finished false).spawnsFresh other = true)
    (distinct : (Config.running state tasks finished false).distinctTasks = true)
    (apart : (Config.running state tasks finished false).apart key other = true)
    (step : (Config.running state tasks finished false).stepOf key = some (event, next))
    (step' : (Config.running state tasks finished false).stepOf other = some (event', next')) :
    ∃ event₃ event₄ last, next.stepOf other = some (event₃, last) ∧ next'.stepOf key = some (event₄, last) := by
  simp only [Config.apart, Bool.and_eq_true] at apart
  obtain ⟨⟨confined, confined'⟩, apart⟩ := apart
  cases found : (Config.running state tasks finished false).frames key with
  | none => simp [found] at apart
  | some frames =>
  cases found' : (Config.running state tasks finished false).frames other with
  | none => simp [found, found'] at apart
  | some frames' =>
  simp only [found, found'] at apart
  have apartFrames := apart
  have owners' : (!(other.owner.isSome && other.owner == key.owner && other.isOwn == key.isOwn)) = true := by
    rw [Bool.beq_comm (a := other.isOwn)]
    cases equal : (key.owner == other.owner)
    · rw [Bool.beq_comm (a := other.owner), equal]; simp
    · rw [Bool.beq_comm (a := other.owner), equal, ← eq_of_beq equal]
      rw [equal] at owners; exact owners
  obtain ⟨raw, tasks₁, finished₁, realizes, rawWithin, rfl⟩ := Config.stepOf_effect within confined step
  obtain ⟨raw', tasks₂, finished₂, realizes', rawWithin', rfl⟩ := Config.stepOf_effect within confined' step'
  obtain ⟨event₃, raw₃, tasks₃, finished₃, step₃, realizes₃, within₃, view'⟩ :=
    Config.step_after within normalized owners fresh confined confined' found found' apartFrames step
      realizes rawWithin step'
  obtain ⟨event₄, raw₄, tasks₄, finished₄, step₄, realizes₄, within₄, view⟩ :=
    Config.step_after within normalized owners' fresh' confined' confined found' found
      (framesApart_symm apartFrames) step' realizes' rawWithin' step
  obtain ⟨tasks', finished', state₁, state₂, equal, equal'⟩ :=
    Config.processes_of_fallback within once owners (Config.chooser_of_confined confined)
      (Config.chooser_of_confined confined') fresh fresh' distinct step step' step₃ step₄ view view'
  simp only [Config.running.injEq] at equal equal'
  obtain ⟨-, rfl, rfl, -⟩ := equal
  obtain ⟨-, rfl, rfl, -⟩ := equal'
  refine ⟨event₃, event₄, _, step₃, ?_⟩
  rw [step₄]
  -- Both orders reach both effects, normalized.
  let first := (Config.running state tasks finished false).effectOf key
  let second := (Config.running state tasks finished false).effectOf other
  have framed : first.InFrames frames state := Config.inFrames confined found
  have framed' : second.InFrames frames' state := Config.inFrames confined' found'
  have untouched : ∀ {frames frames' : List Frame}, framesApart frames frames' = true →
      ∀ processId, WholeOf frames processId → ∀ bit, bit < 17 →
        readsOf frames' processId bit = false ∧ writesOf frames' processId bit = false := by
    intro frames frames' apart processId whole bit lower
    have conflict := (apart_of_framesApart apart processId).1 bit (whole bit lower)
    constructor
    · cases read : readsOf frames' processId bit
      · rfl
      · exact (conflict (.inl read)).elim
    · cases written : writesOf frames' processId bit
      · rfl
      · exact (conflict (.inr written)).elim
  have one : raw₃.normalize = (second.apply (first.apply state)).normalize :=
    State.normalize_after within.1 (Config.clean within.1 normalized confined found) realizes rawWithin.1
      (untouched apartFrames) framed' (Config.noRevive confined') realizes₃ within₃.1
  have two : raw₄.normalize = (first.apply (second.apply state)).normalize :=
    State.normalize_after within.1 (Config.clean within.1 normalized confined' found') realizes'
      rawWithin'.1 (untouched (framesApart_symm apartFrames)) framed (Config.noRevive confined) realizes₄ within₄.1
  have records : ∀ processId, (second.apply (first.apply state)).record processId =
      (first.apply (second.apply state)).record processId := by
    intro processId
    simp only [Effect.record_apply]
    exact (Effect.record_comm framed framed' (fun processId => (apart_of_framesApart apartFrames processId).1)
      (fun processId => (apart_of_framesApart apartFrames processId).2) processId).symm
  have states : (second.apply (first.apply state)).normalize = (first.apply (second.apply state)).normalize := by
    refine State.normalize_absorbs (Effect.apply_sorted _ (Effect.apply_sorted _ within.1))
      (Effect.apply_sorted _ (Effect.apply_sorted _ within.1)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      fun processId => .inl (records processId)
    · simp only [Effect.apply_timers]
      -- Two steps apart change different timers, and a process ending has none.
      exact (Config.timersKeyed confined found).comm (Config.timersKeyed confined' found') apartFrames
        (fun processId mine mine' => by subst mine; subst mine'; simp [Key.owner, Key.isOwn] at owners)
        within.2.2.2.timers
    · simp only [Effect.apply_elapsed]
    · simp only [Effect.apply_shared]
      -- Only one of two steps apart writes the staged update, and only it changes the persistent terms.
      rcases (Config.sharedFramed confined found).2.2 with unshared | writes
      · have one : first.persistent.getD id = id := unshared.persistent_getD
        rw [one]; rfl
      · rcases (Config.sharedFramed confined' found').2.2 with unshared' | writes'
        · have two : second.persistent.getD id = id := unshared'.persistent_getD
          rw [two]; rfl
        · exact ((apart_of_framesApart apartFrames clock).1 stagedBit writes (.inr writes')).elim
    · simp only [Effect.apply_timerCanceled]
      cases first.timerCanceled <;> cases second.timerCanceled <;> rfl
    · simp only [Effect.apply_published]
      -- Two steps apart publish the states of distinct processes, if any.
      rcases Config.publishedFramed confined found with none | ⟨processId, published, equal, writes⟩
      · rw [none.published_getD]; rfl
      · rcases Config.publishedFramed confined' found' with none' | ⟨processId', published', equal', writes'⟩
        · rw [none'.published_getD]; rfl
        · have differ : processId ≠ processId' := by
            intro same; subst same
            exact (apart_of_framesApart apartFrames processId).1 liveBit writes (.inr writes')
          rw [equal, equal']
          exact (Lynx.Concurrent.Kernel.Sorted.insertRecord_comm within.2.2.1 differ published published').symm
    · simp only [Effect.apply_atomics]
      -- Two steps apart change the arrays of different references, if any.
      exact (Config.atomicsFramed confined found).comm (Config.atomicsFramed confined' found') apartFrames
        (fun processId mine mine' => by subst mine; subst mine'; simp [Key.owner, Key.isOwn] at owners)
        within.2.2.2.atomics
    · simp only [Effect.apply_tables]
      -- Two steps apart change different tables, and a process ending owns none.
      exact (Config.tablesFramed confined found).comm (Config.tablesFramed confined' found') apartFrames
        (fun processId mine mine' => by subst mine; subst mine'; simp [Key.owner, Key.isOwn] at owners)
        within.2.2.2.tables
    · funext processId
      simp only [State.gone, State.alive, records]
  rw [one, two, states]

/-- Two steps that `Config.commutesAfter` accepts, by their frames or by
evaluating both orders, reach the same configuration in either order. -/
private theorem Config.commutes_of_commutesAfter {elapsed : PID → Nat → Nat} {state : State}
    {tasks : List (PID × Task α)} {finished : Option (Except Exception α)} {key other : Key} {event event' : Event}
    {next next' : Config α} (within : state.Within elapsed) (normalized : state.normalize = state)
    (once : (Config.running state tasks finished false).FinishesOnce)
    (commutes : (Config.running state tasks finished false).commutesAfter key next other next' = true)
    (step : (Config.running state tasks finished false).stepOf key = some (event, next))
    (step' : (Config.running state tasks finished false).stepOf other = some (event', next')) :
    ∃ event₃ event₄ last, next.stepOf other = some (event₃, last) ∧ next'.stepOf key = some (event₄, last) := by
  simp only [Config.commutesAfter, Bool.and_eq_true, Bool.or_eq_true] at commutes
  obtain ⟨⟨⟨⟨⟨⟨owners, alone⟩, alone'⟩, fresh⟩, fresh'⟩, distinct⟩, apart | evaluated⟩ := commutes
  · exact Config.commutes_of_apart within normalized once owners fresh fresh' distinct apart step step'
  · cases after : next.stepOf other with
    | none => simp [after] at evaluated
    | some third =>
    cases after' : next'.stepOf key with
    | none => simp [after, after'] at evaluated
    | some fourth =>
    obtain ⟨event₃, last⟩ := third
    obtain ⟨event₄, last'⟩ := fourth
    simp only [after, after', Bool.and_eq_true] at evaluated
    obtain ⟨⟨view, view'⟩, same⟩ := evaluated
    have equal := Config.commutes_of_fallback within once owners (Option.isNone_iff_eq_none.mp alone)
      (Option.isNone_iff_eq_none.mp alone') fresh fresh' distinct step step' after after' view view' same
    subst equal
    exact ⟨_, _, _, rfl, rfl⟩

/-! ### Canceling timers yet to fire -/

private theorem Realizes.keepsTimerCanceled {effect : Effect} {before after : State} (realizes : Realizes effect before after)
    (timerCanceled : before.timerCanceled = true) : after.timerCanceled = true := by
  rw [realizes.timerCanceled, timerCanceled, Bool.or_true]

/-- Whether a run canceled a timer yet to fire, whose reply depends on the
time elapsed, or did not return, which ends it without a state. -/
@[expose] def Config.TimerCanceled : Config α → Prop
  | .start .. => False
  | .running state _ _ false => state.timerCanceled = true
  | .running _ _ _ true => True

/-- Once a run cancelsTimer the time elapsed, it stays timerCanceled. -/
theorem Config.TimerCanceled.step {config next : Config α} {event : Event} (timerCanceled : config.TimerCanceled)
    (step : Step config event next) : next.TimerCanceled := by
  cases config with
  | start => exact timerCanceled.elim
  | running state tasks finished exhausted =>
    cases exhausted
    case true => simp [Step, Config.successors] at step
    have timerCanceled : state.timerCanceled = true := timerCanceled
    simp only [Step, Config.successors, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
      List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap, Prod.exists, Option.mem_toList] at step
    rcases step with (((⟨before, processId, task, after, -, transition, possible, same⟩ |
      ⟨processId, process, -, phased⟩) | ⟨processId, process, -, unparked⟩) | ⟨timer, -, fired⟩) |
      ⟨update, -, -, rfl⟩
    · simp only [Prod.mk.injEq] at same
      obtain ⟨-, rfl⟩ := same
      have : transition.state.timerCanceled = true := by
        simp only [Task.transitions, Kernel.append_eq, List.mem_append] at possible
        rcases possible with (possible | possible) | possible
        · exact (Realizes.own possible).keepsTimerCanceled timerCanceled
        · exact (Realizes.handleStep possible).keepsTimerCanceled timerCanceled
        · rw [Task.choices_state possible]; exact timerCanceled
      unfold Transition.apply
      split
      · trivial
      · exact this
    · obtain ⟨next', phase, same⟩ := phased
      simp only [Prod.mk.injEq] at same
      obtain ⟨-, rfl⟩ := same
      show next'.normalize.timerCanceled = true
      simp only [State.phases, Kernel.append_eq, Kernel.filterMap_eq, List.mem_append, List.mem_filterMap] at phase
      rcases phase with (⟨target, -, linked⟩ | phased) | ⟨reference, -, released⟩
      · unfold State.linkPhase at linked
        split at linked
        · rename_i process found
          split at linked
          · split at linked
            · simp only [Option.some.injEq] at linked; subst linked
              exact (Realizes.linkExit (state.set _ _) _ _ _).keepsTimerCanceled timerCanceled
            · simp at linked
          · simp at linked
        · simp at linked
      · split at phased
        · rename_i next phase
          simp only [List.mem_singleton] at phased; subst phased
          exact (Realizes.phase phase).keepsTimerCanceled timerCanceled
        · simp at phased
      · unfold State.releasePhase at released
        repeat' split at released
        all_goals first
          | (simp only [Option.some.injEq] at released; subst released
             unfold State.bequeath State.release
             repeat' split
             all_goals first
               | exact timerCanceled
               | exact (Realizes.send _ _ _ _).keepsTimerCanceled timerCanceled)
          | simp at released
    · cases parked : (state.process processId).parked with
      | none => simp [parked] at unparked
      | some _ =>
        simp only [parked, Option.map_some, Option.some.injEq, Prod.mk.injEq] at unparked
        obtain ⟨-, rfl⟩ := unparked
        exact (Realizes.unpark _ _).keepsTimerCanceled timerCanceled
    · simp only [Prod.mk.injEq] at fired
      obtain ⟨-, rfl⟩ := fired
      exact (Realizes.fire _ _).keepsTimerCanceled timerCanceled
    · exact (Realizes.commit _).keepsTimerCanceled timerCanceled

end Lynx.Concurrent.Kernel
