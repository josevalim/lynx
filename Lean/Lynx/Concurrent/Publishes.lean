module

public import Lynx.Concurrent.Reduction
import all Lynx.Concurrent.Sleep
import all Lynx.Concurrent.Diamond

public section

/-! Every state a process records or publishes satisfies a property of its
PID, along every run, when the code of every process says so
(`Result.Publishes`). -/

namespace Lynx.Concurrent.Kernel

open Lynx

attribute [local instance high] Kernel.pidBEq

/-- The values a request may be answered with: one of a choice's values, or
any. -/
@[expose] def _root_.Lynx.Request.replies : Request → Term → Prop
  | .choose domain, reply => reply ∈ domain
  | _, _ => True

/-- The states a request records. -/
@[expose] def _root_.Lynx.Request.states : Request → Term → Prop
  | .record recorded, state => state = recorded
  | _, _ => False

/-- What the processes of a run may do: record states, which they publish as
they end, and receive messages, by PID. Every process may receive the `EXIT`
and `DOWN` messages the runtime sends, as it does when they trap exits or
monitor processes. -/
structure _root_.Lynx.Concurrent.Allowed where
  records : PID → Term → Prop
  receives : PID → Term → Prop
  exits : ∀ target source reason, receives target (.tuple #[.atom "EXIT", .pid source, reason])
  downs : ∀ target reference source reason,
    receives target (.tuple #[.atom "DOWN", .reference reference, .atom "process", .pid source, reason])
  /-- What a process may carry from one turn of its loop to the next
  (`Request.iterate`): its loop's turns publish only what is allowed from any
  of it. -/
  iterates : PID → Term → Prop := fun _ _ => True

/-- Allowing processes to record states, to receive any message, and to carry
what `iterates` allows between turns of their loops. -/
@[expose] def _root_.Lynx.Concurrent.Allowed.ofRecords (records : PID → Term → Prop) (iterates : PID → Term → Prop := fun _ _ => True) :
    Allowed :=
  { records, receives := fun _ _ => True, exits := fun _ _ _ => trivial, downs := fun _ _ _ _ => trivial,
    iterates }

/-- Allowing processes to record states, to receive any message but a system
message, `{system, From, Request}`, which only `GenServer.stop` sends, and to
carry what `iterates` allows between turns of their loops. A server allowed
no system message is never stopped, so it answers none. -/
@[expose] def _root_.Lynx.Concurrent.Allowed.withoutSystem (records : PID → Term → Prop)
    (iterates : PID → Term → Prop := fun _ _ => True) : Allowed :=
  { records, receives := fun _ message => ∀ caller request, message ≠ .tuple #[.atom "system", caller, request],
    exits := fun _ _ _ _ _ same => by simp at same, downs := fun _ _ _ _ _ _ same => by simp at same,
    iterates }

/-- A system message is not allowed. -/
theorem _root_.Lynx.Concurrent.Allowed.withoutSystem_system {records : PID → Term → Prop}
    {iterates : PID → Term → Prop} {pid : PID} {caller request : Term} :
    ¬(Allowed.withoutSystem records iterates).receives pid (.tuple #[.atom "system", caller, request]) :=
  fun allowed => allowed caller request rfl

instance _root_.Lynx.Concurrent.Allowed.instCoeFun : CoeFun Allowed (fun _ => PID → Term → Prop) := ⟨Allowed.records⟩

/-- The messages a request of a process sends, to the process that receives
them: through an alias, to the alias's owner, as a timer, to its destination,
or giving a table away, the `ETS-TRANSFER` message to its new owner. Naming
an heir with data may send the heir that message from whichever process owns
the table as it exits. Exit and monitor signals reach processes as the `EXIT`
and `DOWN` messages every `Allowed` allows. -/
@[expose] def _root_.Lynx.Request.messages : Request → PID → PID → Term → Prop
  | .sendAlias alias sent, _, target, message => target = alias.dropLast ∧ message = sent
  | .startTimer destination sent _, _, target, message => target = destination ∧ message = sent
  | .etsGiveAway reference destination gift, self, target, message =>
      target = destination ∧ message = Table.transfer reference self gift
  | .etsNew _ _ _ (some (heir, some data)), _, target, message =>
      target = heir ∧ ∃ reference giver, message = Table.transfer reference giver data
  | .ets reference (.protect _ (some (some (heir, some data)))), _, target, message =>
      target = heir ∧ ∃ giver, message = Table.transfer reference giver data
  | _, _, _, _ => False

/-- A value a receive selects from a message `ok` allows its process to receive. -/
@[expose] def Received {β : Type} (ok : Allowed) (self : PID) (select : Environment → Sender → Term → Option β)
    (reply : Option β) : Prop :=
  ∀ value, reply = some value →
    ∃ env sender message, env.currentPid = self ∧ ok.receives self message ∧ select env sender message = some value

/-- Code that records and publishes, as `self`, only states `ok self` holds
of, and sends only messages `ok` allows their receivers to receive, whatever
the replies it gets, and whose receives may assume the messages they select
are ones `ok` allows `self` to receive, keeping in its environment only such
a recorded state, and spawning code that does the same as its child. With a
`count` of the children the process spawned so far, its next child is the
one after them; without one, it may be any child. A loop only starts without
one, as its turns spawn children whatever count they start from. -/
inductive _root_.Lynx.Result.Publishes (ok : Allowed) :
    (self : PID) → (count : Option Nat) → {β : Type} → Result β → Prop where
  | ok {self : PID} {count : Option Nat} {β : Type} {value : β} : Result.Publishes ok self count (.ok value)
  | error {self : PID} {count : Option Nat} {β : Type} {exception : Exception} :
      Result.Publishes ok self count (.error (α := β) exception)
  | get (next : ∀ env : Environment, env.currentPid = self → (∀ state, env.recorded = some state → ok self state) →
      Result.Publishes ok self count (continuation env)) :
      Result.Publishes ok self count (.get continuation)
  | set (recorded : ∀ state, env.recorded = some state → ok self state)
      (next : Result.Publishes ok self count continuation) :
      Result.Publishes ok self count (.set env continuation)
  | schedule (child : ∀ index, (∀ spawned, count = some spawned → index = spawned + 1) →
        Result.Publishes ok (self ++ [index]) none spawned)
      (next : ∀ pid, Result.Publishes ok self (count.map (· + 1)) (continuation pid)) :
      Result.Publishes ok self count (.schedule options spawned continuation)
  | send (sent : ok.receives destination message) (next : Result.Publishes ok self count continuation) :
      Result.Publishes ok self count (.send destination message continuation)
  | receive (next : ∀ reply, Received ok self select reply → Result.Publishes ok self count (continuation reply)) :
      Result.Publishes ok self count (.receive timeout select continuation)
  | request (states : ∀ state, query.states state → ok self state)
      (messages : ∀ target message, query.messages self target message → ok.receives target message)
      (unlooped : ∀ fuel argument, query ≠ .iterate fuel argument)
      (next : ∀ reply, query.replies reply → Result.Publishes ok self count (continuation reply)) :
      Result.Publishes ok self count (.request query continuation)
  /-- A turn of a loop carries what `ok` allows, and the loop goes on from
  anything it allows: once the loop starts, its later turns go on with the
  continuation of the first. A loop is reused whatever children it spawned. -/
  | iterate (unknown : count = none) (carried : ok.iterates self argument)
      (next : ∀ argument', ok.iterates self argument' →
        Result.Publishes ok self none (continuation argument')) :
      Result.Publishes ok self count (.request (.iterate fuel argument) continuation)

/-- Any code publishes only what `ok` allows, when it allows anything of the
process and every process it may spawn, the PIDs extending its own. -/
theorem _root_.Lynx.Result.Publishes.of_any {ok : Allowed} {self : PID}
    (any : ∀ suffix state, ok (self ++ suffix) state) (receives : ∀ target message, ok.receives target message)
    (iterates : ∀ suffix argument, ok.iterates (self ++ suffix) argument)
    {β : Type} (code : Result β) :
    Result.Publishes ok self none code := by
  induction code generalizing self with
  | ok => exact .ok
  | error => exact .error
  | get _ ih => exact .get fun env _ _ => ih env any iterates
  | set env _ ih =>
    exact .set (fun state _ => by simpa using any [] state) (ih any iterates)
  | schedule options spawned continuation ihSpawned ih =>
    exact .schedule (fun index _ => ihSpawned (fun suffix state => by simpa using any (index :: suffix) state)
        fun suffix argument => by simpa using iterates (index :: suffix) argument)
      fun pid => ih pid any iterates
  | send _ _ _ ih => exact .send (receives _ _) (ih any iterates)
  | receive _ _ _ ih => exact .receive fun reply _ => ih reply any iterates
  | request query _ ih =>
    cases query
    case iterate => exact .iterate rfl (by simpa using iterates [] _) fun _ _ => ih _ any iterates
    all_goals
      exact .request (fun state _ => by simpa using any [] state) (fun _ _ _ => receives _ _)
        (fun _ _ same => by cases same) fun reply _ => ih reply any iterates

/-- Binding code that publishes only what `ok` allows to continuations that do. -/
theorem _root_.Lynx.Result.Publishes.bind {ok : Allowed} {self : PID} {β γ : Type}
    {code : Result β} {next : β → Result γ} (first : Result.Publishes ok self none code)
    (rest : ∀ value, Result.Publishes ok self none (next value)) :
    Result.Publishes ok self none (Result.bind code next) := by
  generalize unknown : (none : Option Nat) = known at first
  induction first with
  | ok => subst unknown; exact rest _
  | error => exact .error
  | get _ ih => exact .get fun env pid recorded => ih env pid recorded rest unknown
  | set recorded _ ih => exact .set recorded (ih rest unknown)
  | schedule child _ _ ih =>
    subst unknown
    exact .schedule child fun pid => ih pid rest rfl
  | send sent _ ih => exact .send sent (ih rest unknown)
  | receive _ ih => exact .receive fun reply received => ih reply received rest unknown
  | request states messages unlooped _ ih =>
    exact .request states messages unlooped fun reply replies => ih reply replies rest unknown
  | iterate isNone carried _ ih =>
    exact .iterate isNone carried fun argument allowed => ih argument allowed rest rfl

/-- Code that publishes only what `ok` allows (`Result.Publishes`), returning
only values `returns` holds of and throwing only values `throwing` holds of. -/
inductive _root_.Lynx.Result.Yields (ok : Allowed) :
    (self : PID) → {β : Type} → (β → Prop) → (Term → Prop) → Result β → Prop where
  | ok {self : PID} {β : Type} {returns : β → Prop} {throwing : Term → Prop} {value : β}
      (returned : returns value) : Result.Yields ok self returns throwing (.ok value)
  | error {self : PID} {β : Type} {returns : β → Prop} {throwing : Term → Prop} {exception : Exception}
      (thrown : ∀ value, exception = .throw value → throwing value) :
      Result.Yields ok self returns throwing (.error (α := β) exception)
  | get (next : ∀ env : Environment, env.currentPid = self → (∀ state, env.recorded = some state → ok self state) →
      Result.Yields ok self returns throwing (continuation env)) :
      Result.Yields ok self returns throwing (.get continuation)
  | set (recorded : ∀ state, env.recorded = some state → ok self state)
      (next : Result.Yields ok self returns throwing continuation) :
      Result.Yields ok self returns throwing (.set env continuation)
  | schedule (child : ∀ index, Result.Publishes ok (self ++ [index]) none spawned)
      (next : ∀ pid, Result.Yields ok self returns throwing (continuation pid)) :
      Result.Yields ok self returns throwing (.schedule options spawned continuation)
  | send (sent : ok.receives destination message) (next : Result.Yields ok self returns throwing continuation) :
      Result.Yields ok self returns throwing (.send destination message continuation)
  | receive (next : ∀ reply, Received ok self select reply →
      Result.Yields ok self returns throwing (continuation reply)) :
      Result.Yields ok self returns throwing (.receive timeout select continuation)
  | request (states : ∀ state, query.states state → ok self state)
      (messages : ∀ target message, query.messages self target message → ok.receives target message)
      (unlooped : ∀ fuel argument, query ≠ .iterate fuel argument)
      (next : ∀ reply, query.replies reply → Result.Yields ok self returns throwing (continuation reply)) :
      Result.Yields ok self returns throwing (.request query continuation)
  | iterate (carried : ok.iterates self argument)
      (next : ∀ argument', ok.iterates self argument' →
        Result.Yields ok self returns throwing (continuation argument')) :
      Result.Yields ok self returns throwing (.request (.iterate fuel argument) continuation)

end Lynx.Concurrent.Kernel

namespace Lynx.Result.Yields

open Lynx.Concurrent Lynx.Concurrent.Kernel

variable {ok : Allowed} {self : PID}

theorem publishes {β : Type} {returns : β → Prop} {throwing : Term → Prop} {code : Result β}
    (yields : Result.Yields ok self returns throwing code) : Result.Publishes ok self none code := by
  induction yields with
  | ok => exact .ok
  | error => exact .error
  | get _ ih => exact .get ih
  | set recorded _ ih => exact .set recorded ih
  | schedule child _ ih => exact .schedule (fun index _ => child index) ih
  | send sent _ ih => exact .send sent ih
  | receive _ ih => exact .receive ih
  | request states messages unlooped _ ih => exact .request states messages unlooped ih
  | iterate carried _ ih => exact .iterate rfl carried ih

theorem of_publishes {β : Type} {code : Result β} (publishes : Result.Publishes ok self none code) :
    Result.Yields ok self (fun _ => True) (fun _ => True) code := by
  generalize unknown : (none : Option Nat) = known at publishes
  induction publishes with
  | ok => exact .ok trivial
  | error => exact .error fun _ _ => trivial
  | get _ ih => exact .get fun env pid recorded => ih env pid recorded unknown
  | set recorded _ ih => exact .set recorded (ih unknown)
  | schedule child _ _ ih =>
    subst unknown
    exact .schedule (fun index => child index fun _ found => by cases found) fun pid => ih pid rfl
  | send sent _ ih => exact .send sent (ih unknown)
  | receive _ ih => exact .receive fun reply received => ih reply received unknown
  | request states messages unlooped _ ih => exact .request states messages unlooped fun reply replies => ih reply replies unknown
  | iterate _ carried _ ih => exact .iterate carried fun argument allowed => ih argument allowed rfl

theorem bind {β γ : Type} {returns : β → Prop} {returns' : γ → Prop} {throwing : Term → Prop}
    {code : Result β} {next : β → Result γ} (first : Result.Yields ok self returns throwing code)
    (rest : ∀ value, returns value → Result.Yields ok self returns' throwing (next value)) :
    Result.Yields ok self returns' throwing (Result.bind code next) := by
  induction first with
  | ok returned => exact rest _ returned
  | error thrown => exact .error thrown
  | get _ ih => exact .get fun env pid recorded => ih env pid recorded rest
  | set recorded _ ih => exact .set recorded (ih rest)
  | schedule child _ ih => exact .schedule child fun pid => ih pid rest
  | send sent _ ih => exact .send sent (ih rest)
  | receive _ ih => exact .receive fun reply received => ih reply received rest
  | request states messages unlooped _ ih => exact .request states messages unlooped fun reply replies => ih reply replies rest
  | iterate carried _ ih => exact .iterate carried fun argument allowed => ih argument allowed rest

/-- Handling the exceptions of code with a handler. -/
theorem handle {β : Type} {returns : β → Prop} {throwing throwing' : Term → Prop}
    {code : Result β} {handler : Exception → Result β} (first : Result.Yields ok self returns throwing code)
    (handled : ∀ exception, (∀ value, exception = .throw value → throwing value) →
      Result.Yields ok self returns throwing' (handler exception)) :
    Result.Yields ok self returns throwing' (Result.handle code handler) := by
  induction first with
  | ok returned => exact .ok returned
  | error thrown =>
    rename_i exception
    cases exception with
    | exhausted => exact .error fun _ found => by cases found
    | _ => exact handled _ thrown
  | get _ ih => exact .get fun env pid recorded => ih env pid recorded handled
  | set recorded _ ih => exact .set recorded (ih handled)
  | schedule child _ ih => exact .schedule child fun pid => ih pid handled
  | send sent _ ih => exact .send sent (ih handled)
  | receive _ ih => exact .receive fun reply received => ih reply received handled
  | request states messages unlooped _ ih => exact .request states messages unlooped fun reply replies => ih reply replies handled
  | iterate carried _ ih => exact .iterate carried fun argument allowed => ih argument allowed handled

theorem tryWith {β γ : Type} {returns : β → Prop} {returns' : γ → Prop} {throwing throwing' : Term → Prop}
    {code : Result β} {next : β → Result γ} {handler : Exception → Result γ}
    (first : Result.Yields ok self returns throwing code)
    (rest : ∀ value, returns value → Result.Yields ok self returns' throwing' (next value))
    (handled : ∀ exception, (∀ value, exception = .throw value → throwing value) →
      Result.Yields ok self returns' throwing' (handler exception)) :
    Result.Yields ok self returns' throwing' (Result.tryWith code next handler) := by
  unfold Result.tryWith
  refine bind (returns := fun
      | .ok value => returns value
      | .error exception => ∀ value, exception = .throw value → throwing value) ?_ ?_
  · refine handle (throwing' := throwing') ?_ fun exception thrown => .ok thrown
    exact bind (throwing := throwing) first fun value returned => .ok returned
  · intro reply holds
    cases reply with
    | ok value => exact rest value holds
    | error exception => exact handled exception holds

end Lynx.Result.Yields

namespace Lynx.Concurrent.Kernel

attribute [local instance high] Kernel.pidBEq

/-- Pure code publishes nothing. -/
theorem _root_.Lynx.Result.Publishes.ofExcept {ok : Allowed} {self : PID} {count : Option Nat} {β : Type}
    (reply : Except Exception β) : Result.Publishes ok self count (Result.ofExcept reply) := by
  cases reply
  · exact .error
  · exact .ok

/-- `Result.Publishes.bind`, through the monad's `bind`. -/
theorem _root_.Lynx.Result.Publishes.bind' {ok : Allowed} {self : PID} {β γ : Type}
    {code : Result β} {next : β → Result γ} (first : Result.Publishes ok self none code)
    (rest : ∀ value, Result.Publishes ok self none (next value)) :
    Result.Publishes ok self none (code >>= next) := first.bind rest

/-! ### States -/

/-- A signal `ok` allows its receiver to receive: a message, or anything else,
which no process receives as a message as it is sent, as exit and monitor
signals become the `EXIT` and `DOWN` messages every `Allowed` allows. -/
@[expose, reducible] def SignalOk (ok : Allowed) (processId : PID) : Signal → Prop
  | .message message => ok.receives processId message
  | .aliasMessage _ message => ok.receives processId message
  | _ => True

/-- A record whose recorded state, if any, `ok` holds of, and whose queued
signals and handled messages `ok` allows its process to receive. -/
@[expose] def RecordOk (ok : Allowed) (processId : PID) (process : ProcessState) : Prop :=
  (∀ state, process.recorded = some state → ok processId state) ∧
    (∀ entry ∈ process.queue, SignalOk ok processId entry.signal) ∧
    ∀ message ∈ process.mailbox, ok.receives processId message.2

/-- Tables whose heirs, if given data, may receive it as any owner leaves
them the table. -/
@[expose] def HeirsOk (ok : Allowed) (tables : List Table) : Prop :=
  ∀ table ∈ tables, ∀ heir data, table.heir = some (heir, some data) →
    ∀ giver, ok.receives heir (Table.transfer table.reference giver data)

/-- Every published state, every state a record keeps, every signal queued,
every message handled, every timer's message, and every message a table's heir
may receive, satisfies `ok`. -/
@[expose] def State.Publishes (ok : Allowed) (state : State) : Prop :=
  (∀ processId published, (processId, published) ∈ state.published → ok processId published) ∧
    (∀ processId process, (processId, process) ∈ state.processes → RecordOk ok processId process) ∧
    (∀ timer ∈ state.timers, ok.receives timer.destination timer.message) ∧
    HeirsOk ok state.tables

/-- Every record, but those of processes `except` holds of, has as many children
as it had at `base`. -/
private def State.Steady (base state : State) (except : PID → Prop) : Prop :=
  ∀ processId process, ¬except processId → (processId, process) ∈ state.processes →
    ∃ before, (processId, before) ∈ base.processes ∧ process.children = before.children

/-- A state reached from `base` that publishes only what `ok` allows and keeps
the children of every record but those of processes `except` holds of. -/
private def State.Kept (state : State) (ok : Allowed) (base : State) (except : PID → Prop) : Prop :=
  state.Publishes ok ∧ State.Steady base state except

private theorem State.Kept.refl {ok : Allowed} {base : State} (good : base.Publishes ok) (except : PID → Prop) :
    base.Kept ok base except :=
  ⟨good, fun _ process _ mem => ⟨process, mem, rfl⟩⟩

private theorem mem_insertRecord' {β : Type} {processId : PID} {process : β} {record : PID × β}
    {records : List (PID × β)} (mem : record ∈ insertRecord processId process records) :
    record = (processId, process) ∨ record ∈ records := by
  unfold insertRecord at mem
  rw [Kernel.kernelInsertSorted_eq] at mem
  rcases mem_insertSorted mem with eq | mem
  · exact .inl eq
  · simp only [Kernel.filter_eq, List.mem_filter] at mem
    exact .inr mem.1

private theorem State.mem_of_record {state : State} {processId : PID} {process : ProcessState}
    (found : state.record processId = some process) : (processId, process) ∈ state.processes := by
  unfold State.record at found
  exact mem_of_lookup found

/-- The empty record keeps nothing `ok` could disallow. -/
private theorem RecordOk.empty (ok : Allowed) (processId : PID) (senders : Bool := false) :
    RecordOk ok processId { senders } :=
  ⟨fun _ found => (by cases found), fun _ mem => (by cases mem), fun _ mem => (by cases mem)⟩

/-- A record keeping some of the signals and messages of one `ok` allows. -/
private theorem RecordOk.sub {ok : Allowed} {processId : PID} {process process' : ProcessState}
    (good : RecordOk ok processId process) (recorded : process'.recorded = process.recorded ∨ process'.recorded = none)
    (queue : ∀ entry ∈ process'.queue, entry ∈ process.queue)
    (mailbox : ∀ message ∈ process'.mailbox, message ∈ process.mailbox) : RecordOk ok processId process' := by
  refine ⟨fun state found => ?_, fun entry mem => good.2.1 _ (queue _ mem), fun message mem => good.2.2 _ (mailbox _ mem)⟩
  rcases recorded with same | none
  · exact good.1 state (same ▸ found)
  · rw [none] at found; cases found

/-- A record queueing one more signal `ok` allows. -/
private theorem RecordOk.enqueue {ok : Allowed} {processId : PID} {process : ProcessState}
    (good : RecordOk ok processId process) {entry : Entry} (allowed : SignalOk ok processId entry.signal) :
    RecordOk ok processId { process with queue := Kernel.append process.queue [entry] } := by
  refine ⟨good.1, fun entry' mem => ?_, good.2.2⟩
  simp only [Kernel.append_eq, List.mem_append, List.mem_singleton] at mem
  rcases mem with mem | rfl
  · exact good.2.1 _ mem
  · exact allowed

/-- A record handling one more message `ok` allows. -/
private theorem RecordOk.append {ok : Allowed} {processId : PID} {process : ProcessState}
    (good : RecordOk ok processId process) {sender : Sender} {message : Term}
    (allowed : ok.receives processId message) :
    RecordOk ok processId { process with mailbox := Kernel.append process.mailbox [(sender, message)] } := by
  refine ⟨good.1, good.2.1, fun message' mem => ?_⟩
  simp only [Kernel.append_eq, List.mem_append, List.mem_singleton] at mem
  rcases mem with mem | rfl
  · exact good.2.2 _ mem
  · exact allowed

private theorem State.Kept.process {ok : Allowed} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (processId : PID) : RecordOk ok processId (state.process processId) := by
  unfold State.process
  cases record : state.record processId with
  | none => exact RecordOk.empty ok processId
  | some process => exact good.1.2.1 processId process (State.mem_of_record record)

private theorem State.Kept.set {ok : Allowed} {base : State} {except : PID → Prop} {state : State}
    (good : state.Kept ok base except)
    {processId : PID} {process : ProcessState} (record : RecordOk ok processId process)
    (children : except processId ∨ ∃ before, (processId, before) ∈ state.processes ∧ process.children = before.children) :
    (state.set processId process).Kept ok base except := by
  refine ⟨⟨good.1.1, fun other found mem => ?_, good.1.2.2⟩, fun other found excepted mem => ?_⟩
  · rcases mem_insertRecord' mem with eq | mem
    · cases eq; exact record
    · exact good.1.2.1 other found mem
  · rcases mem_insertRecord' mem with eq | mem
    · cases eq
      rcases children with excepted' | ⟨before, mem', same⟩
      · exact absurd excepted' excepted
      · obtain ⟨first, mem'', same'⟩ := good.2 _ _ excepted mem'
        exact ⟨first, mem'', same.trans same'⟩
    · exact good.2 _ _ excepted mem

private theorem State.Kept.modify {ok : Allowed} {base : State} {except : PID → Prop} {state : State}
    (good : state.Kept ok base except)
    {processId : PID} {change : ProcessState → ProcessState}
    (keeps : ∀ process, RecordOk ok processId process → RecordOk ok processId (change process))
    (children : ∀ process, (change process).children = process.children) :
    (state.modify processId change).Kept ok base except := by
  unfold State.modify
  split
  · rename_i process found
    refine good.set (keeps _ ?_) (.inr ⟨process, State.mem_of_record found, children _⟩)
    have := good.process processId
    simpa [State.process, found] using this
  · exact good

/-- Changing the record of a process, which `ok` keeps allowing. -/
private theorem State.Kept.modifyProcess {ok : Allowed} {base : State} {except : PID → Prop} {state : State}
    (good : state.Kept ok base except) {processId : PID} {change : ProcessState → ProcessState}
    (keeps : RecordOk ok processId (state.process processId) →
      RecordOk ok processId (change (state.process processId)))
    (children : (change (state.process processId)).children = (state.process processId).children := by rfl) :
    (state.modify processId change).Kept ok base except := by
  unfold State.modify
  split
  · rename_i process found
    have same : state.process processId = process := by simp [State.process, found]
    rw [same] at keeps children
    exact good.set (keeps (good.1.2.1 _ _ (State.mem_of_record found))) (.inr ⟨process, State.mem_of_record found, children⟩)
  · exact good

private theorem State.Kept.publish {ok : Allowed} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    {processId : PID} {published : Term} (allowed : ok processId published) :
    (state.publish processId published).Kept ok base except := by
  refine ⟨⟨fun other found mem => ?_, good.1.2⟩, good.2⟩
  rcases mem_insertRecord' mem with eq | mem
  · cases eq; exact allowed
  · exact good.1.1 other found mem

private theorem State.Kept.remove {ok : Allowed} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (processId : PID) : (state.remove processId).Kept ok base except := by
  refine ⟨⟨good.1.1, fun other found mem => ?_, good.1.2.2⟩, fun other found excepted' mem => ?_⟩
  · simp only [State.remove, Kernel.filter_eq, List.mem_filter] at mem
    exact good.1.2.1 other found mem.1
  · simp only [State.remove, Kernel.filter_eq, List.mem_filter] at mem
    exact good.2 other found excepted' mem.1

/-- Changing neither the records, the published states, the timers nor the
tables' heirs. -/
private theorem State.Kept.same {ok : Allowed} {base : State} {except : PID → Prop} {state state' : State} (good : state.Kept ok base except)
    (processes : state'.processes = state.processes) (published : state'.published = state.published)
    (timers : state'.timers = state.timers)
    (tables : ∀ table ∈ state'.tables, ∃ before ∈ state.tables,
      before.reference = table.reference ∧ before.heir = table.heir := by
      intro table mem; exact ⟨table, mem, rfl, rfl⟩) :
    state'.Kept ok base except := by
  refine ⟨⟨fun processId found mem => ?_, fun processId found mem => ?_, fun timer mem => ?_,
    fun table mem heir data found giver => ?_⟩, fun processId found excepted mem => ?_⟩
  · rw [published] at mem; exact good.1.1 _ _ mem
  · rw [processes] at mem; exact good.1.2.1 _ _ mem
  · rw [timers] at mem; exact good.1.2.2.1 _ mem
  · obtain ⟨before, mem, reference, heir'⟩ := tables table mem
    rw [← reference]
    exact good.1.2.2.2 before mem heir data (heir'.trans found) giver
  · rw [processes] at mem; exact good.2 _ _ excepted mem

/-- Changing the tables, keeping the heir of each. -/
private theorem State.Kept.retable {ok : Allowed} {base : State} {except : PID → Prop} {state : State}
    (good : state.Kept ok base except) {tables : List Table}
    (keeps : ∀ table ∈ tables, ∃ before ∈ state.tables, before.reference = table.reference ∧ before.heir = table.heir) :
    ({ state with tables }).Kept ok base except :=
  good.same rfl rfl rfl keeps

/-- Changing some of the tables, keeping their references and heirs. -/
private theorem State.Kept.mapTables {ok : Allowed} {base : State} {except : PID → Prop} {state : State}
    (good : state.Kept ok base except) (change : Table → Table)
    (keeps : ∀ table, (change table).reference = table.reference ∧ (change table).heir = table.heir) :
    ({ state with tables := Kernel.map change state.tables }).Kept ok base except :=
  good.retable fun table mem => by
    simp only [Kernel.map_eq, List.mem_map] at mem
    obtain ⟨before, mem, rfl⟩ := mem
    exact ⟨before, mem, (keeps before).1.symm, (keeps before).2.symm⟩

/-- Keeping some of the tables. -/
private theorem State.Kept.filterTables {ok : Allowed} {base : State} {except : PID → Prop} {state : State}
    (good : state.Kept ok base except) (keep : Table → Bool) :
    ({ state with tables := Kernel.filter keep state.tables }).Kept ok base except :=
  good.retable fun table mem => by
    simp only [Kernel.filter_eq, List.mem_filter] at mem
    exact ⟨table, mem.1, rfl, rfl⟩

/-- Keeping some of the timers. -/
private theorem State.Kept.timers {ok : Allowed} {base : State} {except : PID → Prop} {state : State}
    (good : state.Kept ok base except) {timers : List Timer} (sub : ∀ timer ∈ timers, timer ∈ state.timers) :
    ({ state with timers }).Kept ok base except :=
  ⟨⟨good.1.1, good.1.2.1, fun _ mem => good.1.2.2.1 _ (sub _ mem), good.1.2.2.2⟩, good.2⟩

private theorem State.Kept.record {ok : Allowed} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    {processId : PID} {process : ProcessState} (found : state.record processId = some process) :
    RecordOk ok processId process :=
  good.1.2.1 _ _ (State.mem_of_record found)

/-- Changing a record keeping its recorded state, signals, messages and children. -/
private theorem State.Kept.modify' {ok : Allowed} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    {processId : PID} {change : ProcessState → ProcessState}
    (keeps : ∀ process, (change process).recorded = process.recorded ∧ (change process).queue = process.queue ∧
      (change process).mailbox = process.mailbox ∧ (change process).children = process.children) :
    (state.modify processId change).Kept ok base except :=
  good.modify (fun process record => by
      obtain ⟨recorded, queue, mailbox, -⟩ := keeps process
      exact ⟨fun state found => record.1 state (recorded ▸ found), fun entry mem => record.2.1 entry (queue ▸ mem),
        fun message mem => record.2.2 message (mailbox ▸ mem)⟩)
    fun process => (keeps process).2.2.2

private theorem State.Kept.fallback {ok : Allowed} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (source target : PID) (signal : Signal) : (state.fallback source target signal).Kept ok base except := by
  unfold State.fallback
  split
  all_goals first
    | exact good
    | exact good.modify' fun _ => ⟨rfl, rfl, rfl, rfl⟩
    | exact good.modify (fun process record => record.enqueue trivial) fun _ => rfl

private theorem State.Kept.enqueue {ok : Allowed} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (source target : PID) (signal : Signal) (allowed : SignalOk ok target signal) :
    (state.enqueue source target signal).Kept ok base except := by
  unfold State.enqueue
  split
  · rename_i process found
    split
    · exact good.set ((good.record found).enqueue allowed) (.inr ⟨process, State.mem_of_record found, rfl⟩)
    · exact good.fallback _ _ _
  · exact good.fallback _ _ _

private theorem State.Kept.unpark {ok : Allowed} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (processId : PID) : (state.unpark processId).Kept ok base except := by
  unfold State.unpark
  split
  · refine State.Kept.enqueue ?_ _ _ _ trivial
    exact good.modify' fun _ => ⟨rfl, rfl, rfl, rfl⟩
  · exact good

private theorem State.Kept.send {ok : Allowed} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (source target : PID) (signal : Signal) (allowed : SignalOk ok target signal) :
    (state.send source target signal).Kept ok base except := by
  unfold State.send
  split
  · split
    · exact (good.unpark _).enqueue _ _ _ allowed
    · exact good.enqueue _ _ _ allowed
  · exact good.enqueue _ _ _ allowed

private theorem State.Kept.linkExit {ok : Allowed} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (processId target : PID) (reason : Term) : (state.linkExit processId target reason).Kept ok base except := by
  unfold State.linkExit
  split
  · exact good.modify' fun _ => ⟨rfl, rfl, rfl, rfl⟩
  · exact good.send _ _ _ trivial

private theorem RecordOk.down {ok : Allowed} {processId : PID} {process : ProcessState}
    (good : RecordOk ok processId process) (source : PID) (reference : List Nat) (reason : Term) :
    RecordOk ok processId (process.down source reference reason) := by
  have queue := (ProcessState.down_keeps source reference reason process).1
  have recorded : (process.down source reference reason).recorded = process.recorded := by
    unfold ProcessState.down; dsimp only; (repeat' split) <;> rfl
  refine ⟨fun state found => good.1 state (recorded ▸ found), fun entry mem => good.2.1 entry (queue ▸ mem),
    fun message mem => ?_⟩
  · unfold ProcessState.down at mem; dsimp only at mem
    split at mem
    · simp only [Kernel.append_eq, List.mem_append, List.mem_singleton] at mem
      rcases mem with mem | rfl
      · exact good.2.2 _ (by split at mem <;> exact mem)
      · exact ok.downs _ _ _ _
    · exact good.2.2 _ (by split at mem <;> exact mem)

private theorem RecordOk.demonitor {ok : Allowed} {processId : PID} {process : ProcessState}
    (good : RecordOk ok processId process) (reference : List Nat) (flush info : Bool) :
    RecordOk ok processId (process.demonitor reference flush info) := by
  have queue := (ProcessState.demonitor_keeps reference flush info process).1
  obtain ⟨mailbox, recorded⟩ := ProcessState.demonitor_mailbox reference flush info process
  exact ⟨fun state found => good.1 state (recorded ▸ found), fun entry mem => good.2.1 entry (queue entry mem),
    fun message mem => good.2.2 message (mailbox message mem)⟩

private theorem RecordOk.forget {ok : Allowed} {processId : PID} {process : ProcessState}
    (good : RecordOk ok processId process) (watcher : PID) (reference : List Nat) :
    RecordOk ok processId (process.forgetFrom watcher reference) := by
  obtain ⟨queue, -, -, -, -, -, -, -, mailbox, recorded⟩ := ProcessState.forgetFrom_keeps watcher reference process
  exact ⟨fun state found => good.1 state (recorded ▸ found), fun entry mem => good.2.1 entry (queue entry mem),
    fun message mem => good.2.2 message (mailbox ▸ mem)⟩

private theorem State.Kept.append {ok : Allowed} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (processId source : PID) {message : Term} (allowed : ok.receives processId message) :
    (state.append processId source message).Kept ok base except :=
  good.modify (fun _ record => record.append allowed) fun _ => rfl

private theorem State.Kept.allocate {ok : Allowed} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (processId : PID) : (state.allocate processId).2.Kept ok base except :=
  good.modify' fun _ => ⟨rfl, rfl, rfl, rfl⟩

private theorem foldl_preserves {γ : Type} {P : State → Prop} {f : State → γ → State}
    (preserves : ∀ state item, P state → P (f state item)) :
    ∀ (items : List γ) (state : State), P state → P (items.foldl f state)
  | [], _, holds => holds
  | item :: rest, state, holds => foldl_preserves preserves rest _ (preserves state item holds)

private theorem State.Kept.terminate {ok : Allowed} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (processId : PID) (reason : Term) (excepted : except processId) :
    (state.terminate processId reason).Kept ok base except := by
  unfold State.terminate
  simp only [Kernel.foldl_eq]
  refine foldl_preserves (P := (·.Kept ok base except)) (fun state target holds => ?_) _ _ ?_
  · split
    · refine State.Kept.linkExit ?_ _ _ _
      exact holds.modify' fun _ => ⟨rfl, rfl, rfl, rfl⟩
    · exact holds
  · refine ((good.filterTables (·.owner != processId)).timers fun timer mem => ?_).set
      ((good.process processId).sub (.inl rfl) (fun entry mem => ?_) (fun _ mem => by cases mem)) (.inl excepted)
    · simp only [Kernel.filter_eq, List.mem_filter] at mem; exact mem.1
    · simp only [Kernel.filter_eq, List.mem_filter] at mem; exact mem.1

/-- A process that ended, which has a record, ends once its tables are gone. -/
private theorem State.Kept.terminateFound {ok : Allowed} {base : State} {except : PID → Prop} {state : State}
    (good : state.Kept ok base except) {processId : PID} {process : ProcessState}
    (found : state.record processId = some process) (reason : Term) :
    (state.terminate processId reason).Kept ok base except := by
  have processOf : state.process processId = process := by
    simp [State.process, found]
  unfold State.terminate
  simp only [Kernel.foldl_eq]
  refine foldl_preserves (P := (·.Kept ok base except)) (fun state target holds => ?_) _ _ ?_
  · split
    · refine State.Kept.linkExit ?_ _ _ _
      exact holds.modify' fun _ => ⟨rfl, rfl, rfl, rfl⟩
    · exact holds
  · refine ((good.filterTables (·.owner != processId)).timers fun timer mem => ?_).set
      ((good.process processId).sub (.inl rfl) (fun entry mem => ?_) (fun _ mem => by cases mem)) (.inr ⟨process, State.mem_of_record found, by rw [processOf]⟩)
    · simp only [Kernel.filter_eq, List.mem_filter] at mem; exact mem.1
    · simp only [Kernel.filter_eq, List.mem_filter] at mem; exact mem.1

/-- Adding a table whose heir, if given data, may receive it. -/
private theorem State.Kept.insertTable {ok : Allowed} {base : State} {except : PID → Prop} {state : State}
    (good : state.Kept ok base except) (table : Table)
    (allowed : ∀ heir data, table.heir = some (heir, some data) →
      ∀ giver, ok.receives heir (Table.transfer table.reference giver data)) :
    ({ state with tables := SortBy.insert (·.reference) refBefore table state.tables }).Kept ok base except :=
  ⟨⟨good.1.1, good.1.2.1, good.1.2.2.1, fun other mem => by
    rcases SortBy.mem_insert mem with rfl | mem
    · exact allowed
    · exact good.1.2.2.2 other mem⟩, good.2⟩

/-- Setting the options of a table, naming an heir that may receive its data. -/
private theorem State.Kept.setopts {ok : Allowed} {base : State} {except : PID → Prop} {state : State}
    (good : state.Kept ok base except) (reference : List Nat) (access : Option TableAccess)
    (heir : Option (Option (PID × Option Term)))
    (allowed : ∀ pid data, heir = some (some (pid, some data)) →
      ∀ giver, ok.receives pid (Table.transfer reference giver data)) :
    ({ state with tables := Kernel.map (fun other =>
      if other.reference == reference then other.setopts access heir else other : Table → Table) state.tables }).Kept
        ok base except := by
  refine ⟨⟨good.1.1, good.1.2.1, good.1.2.2.1, fun table mem pid data found giver => ?_⟩, good.2⟩
  simp only [Kernel.map_eq, List.mem_map] at mem
  obtain ⟨before, mem, rfl⟩ := mem
  rw [show (if before.reference == reference then before.setopts access heir else before).reference =
    before.reference by split <;> rfl]
  split at found
  · rename_i same
    simp only [beq_iff_eq] at same
    cases heir with
    | none => exact good.1.2.2.2 before mem pid data found giver
    | some heir =>
      simp only [Table.setopts, Option.getD_some] at found
      rw [same]
      exact allowed pid data (by rw [found]) giver
  · exact good.1.2.2.2 before mem pid data found giver

/-- A process ending gives a table it owns to its heir, which may receive its
data, or deletes it. -/
private theorem State.Kept.bequeath {ok : Allowed} {base : State} {except : PID → Prop} {state : State}
    (good : state.Kept ok base except) (processId : PID) (reference : List Nat) :
    (state.bequeath processId reference).Kept ok base except := by
  unfold State.bequeath State.release
  split
  · rename_i table found
    have mem : table ∈ state.tables := List.mem_of_find?_eq_some (by simpa [Kernel.find?_eq] using found)
    split
    · rename_i heir gift heirOf
      split
      · have inherited := good.mapTables (fun other : Table =>
            if other.reference == reference then other.inherit processId else other)
          (fun other => by
            split
            · rw [Table.inherit_eq]; exact ⟨rfl, rfl⟩
            · exact ⟨rfl, rfl⟩)
        split
        · rename_i data
          have same : table.reference = reference := by
            have := List.find?_some (by simpa [Kernel.find?_eq] using found)
            simpa using this
          refine inherited.send processId heir _ ?_
          rw [← same]
          exact good.1.2.2.2 table mem heir data heirOf processId
        · exact inherited
      · exact good.filterTables _
    · exact good.filterTables _
  · exact good

/-- A process starting to end owning tables keeps what it queued, and no message. -/
private theorem State.Kept.die {ok : Allowed} {base : State} {except : PID → Prop} {state : State}
    (good : state.Kept ok base except) (processId : PID) (reason : Term) :
    (state.die processId reason).Kept ok base except := by
  unfold State.die
  exact (good.timers fun timer mem => by simp only [Kernel.filter_eq, List.mem_filter] at mem; exact mem.1).modify
    (fun process record => record.sub (.inr rfl) (fun entry mem => by
      simp only [ProcessState.ending, Kernel.filter_eq, List.mem_filter] at mem; exact mem.1)
      fun _ mem => by cases mem) fun _ => rfl

private theorem State.Kept.stop {ok : Allowed} {base : State} {except : PID → Prop} {state : State}
    (good : state.Kept ok base except) (processId : PID) (reason : Term) (excepted : except processId) :
    (state.stop processId reason).Kept ok base except := by
  unfold State.stop
  split
  · exact good.die processId reason
  · exact good.terminate processId reason excepted

private theorem State.Kept.answer {ok : Allowed} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (processId : PID) (entry : Entry) : (state.answer processId entry).Kept ok base except := by
  unfold State.answer
  split <;> first | exact good | exact good.send _ _ _ trivial

private theorem State.Kept.phases {ok : Allowed} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (processId : PID) {next : State} (mem : next ∈ state.phases processId) : next.Kept ok base except := by
  unfold State.phases at mem
  simp only [Kernel.append_eq, Kernel.filterMap_eq, List.mem_append, List.mem_filterMap] at mem
  rcases mem with (⟨target, -, phase⟩ | mem) | ⟨reference, -, phase⟩
  · unfold State.linkPhase at phase
    split at phase
    · rename_i process found
      split at phase
      · split at phase
        · cases phase
          refine State.Kept.linkExit ?_ _ _ _
          exact good.set ((good.record found).sub (.inl rfl) (fun _ mem => mem) fun _ mem => mem)
            (.inr ⟨process, State.mem_of_record found, rfl⟩)
        · cases phase
      · cases phase
    · cases phase
  · split at mem
    · rename_i phased
      simp only [List.mem_singleton] at mem
      subst mem
      unfold State.phase at phased
      split at phased
      · rename_i process found
        split at phased
        · split at phased
          · cases phased
          · cases phased
            refine State.Kept.send ?_ _ _ _ trivial
            exact good.set ((good.record found).sub (.inl rfl) (fun _ mem => mem) fun _ mem => mem)
              (.inr ⟨process, State.mem_of_record found, rfl⟩)
          · split at phased
            · rename_i entry rest queue
              cases phased
              refine State.Kept.answer ?_ _ _
              exact good.set ((good.record found).sub (.inl rfl) (fun entry mem => by rw [queue]; exact .tail _ mem)
                fun _ mem => mem) (.inr ⟨process, State.mem_of_record found, rfl⟩)
            · cases phased
        · split at phased
          · split at phased
            · cases phased
            · cases phased
              exact good.terminateFound found _
          · cases phased
      · cases phased
    · cases mem
  · unfold State.releasePhase at phase
    split at phase
    · split at phase
      · cases phase
        exact good.bequeath _ _
      · cases phase
    · cases phase

private theorem State.Kept.normalize {ok : Allowed} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except) : state.normalize.Kept ok base except := by
  have source : ∀ processId process, (processId, process) ∈ state.normalize.processes →
      ∃ before, (processId, before) ∈ state.processes ∧ process.children = before.children ∧
        (process.recorded = before.recorded ∨ process.recorded = none) ∧
        (∀ entry ∈ process.queue, entry ∈ before.queue) ∧ ∀ message ∈ process.mailbox, message ∈ before.mailbox := by
    intro processId process mem
    simp only [State.normalize, Kernel.filterMap_eq, List.mem_filterMap] at mem
    obtain ⟨⟨other, record⟩, mem, kept⟩ := mem
    cases keeps : state.keepsRecord other record
    · simp only [keeps, Bool.cond_false] at kept
      cases finished : (state.normalizeRecord other record).finished
      · simp only [finished, Bool.cond_false, Option.some.injEq, Prod.mk.injEq] at kept
        obtain ⟨rfl, rfl⟩ := kept
        refine ⟨record, mem, ?_, ?_, ?_, ?_⟩
        · unfold State.normalizeRecord; split <;> rfl
        · unfold State.normalizeRecord; split
          · exact .inr rfl
          · exact .inl rfl
        · intro entry mem'
          unfold State.normalizeRecord at mem'; split at mem' <;>
            (simp only [Kernel.filter_eq, List.mem_filter] at mem'; exact mem'.1)
        · intro message mem'
          unfold State.normalizeRecord at mem'; split at mem'
          · cases mem'
          · exact mem'
      · simp [finished] at kept
    · simp only [keeps, Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at kept
      obtain ⟨rfl, rfl⟩ := kept
      exact ⟨_, mem, rfl, .inl rfl, fun _ mem => mem, fun _ mem => mem⟩
  refine ⟨⟨good.1.1, fun processId process mem => ?_, good.1.2.2⟩, fun processId process excepted mem => ?_⟩
  · obtain ⟨before, mem, -, recorded, queue, mailbox⟩ := source processId process mem
    exact (good.1.2.1 _ _ mem).sub recorded queue mailbox
  · obtain ⟨before, mem, children, -⟩ := source processId process mem
    obtain ⟨first, mem', children'⟩ := good.2 _ _ excepted mem
    exact ⟨first, mem', children.trans children'⟩

private theorem State.Kept.allocated {ok : Allowed} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    {processId : PID} {reference : List Nat} {next : State}
    (allocated : state.allocate processId = (reference, next)) : next.Kept ok base except := by
  have := good.allocate processId
  rw [allocated] at this
  exact this

/-- Replace a record with one built from it, keeping its recorded state,
signals and messages. -/
private theorem State.Kept.setFrom {ok : Allowed} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    {processId : PID} {process : ProcessState}
    (same : process.recorded = (state.process processId).recorded ∧ process.queue = (state.process processId).queue ∧
      process.mailbox = (state.process processId).mailbox)
    (children : except processId ∨ ∃ before, (processId, before) ∈ state.processes ∧ process.children = before.children) :
    (state.set processId process).Kept ok base except :=
  good.set ((good.process processId).sub (.inl same.1) (fun _ mem => same.2.1 ▸ mem) fun _ mem => same.2.2 ▸ mem)
    children

private theorem State.Kept.withPersistent {ok : Allowed} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (persistent : PersistentTerms) : ({ state with persistent }).Kept ok base except := good.same rfl rfl rfl

private theorem State.Kept.setEmpty {ok : Allowed} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    {processId : PID} (excepted : except processId) {senders : Bool} :
    (state.set processId { senders }).Kept ok base except :=
  good.set (RecordOk.empty ok processId senders) (.inl excepted)

/-- An answer whose state, if any, keeps every published and recorded state
`ok`, and whose computation, if any, publishes only what `ok` allows. -/
private def Answer.Kept {β : Type} (ok : Allowed) (base : State) (except : PID → Prop) (processId : PID)
    (count : Option Nat) : Answer β → Prop
  | .reply _ state | .wait _ state => state.Kept ok base except
  | .continue computation state => state.Kept ok base except ∧ Result.Publishes ok processId count computation
  | .suspended => True

/-- Walk a state built by the operations above. -/
local syntax "publishes" : tactic

local macro_rules
  | `(tactic| publishes) => `(tactic| repeat (with_reducible first
    | assumption
    | exact State.Kept.allocated (by publishes) ‹_ = (_, _)›
    | refine State.Kept.modify' ?_ (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
    | refine State.Kept.allocate ?_ _
    | refine State.Kept.setFrom ?_ ⟨rfl, rfl, rfl⟩ (.inl ‹_›)
    | refine State.Kept.setEmpty ?_ ‹_›
    | refine State.Kept.send ?_ _ _ _ trivial
    | refine State.Kept.enqueue ?_ _ _ _ trivial
    | refine State.Kept.unpark ?_ _
    | refine State.Kept.linkExit ?_ _ _ _
    | refine State.Kept.answer ?_ _ _
    | split
    | simp only [Answer.Kept]))

private theorem State.Kept.spawnWith {ok : Allowed} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (processId : PID) (options : SpawnOptions) (parent : except processId)
    (child : except (Kernel.append processId [(state.process processId).children + 1])) :
    (state.spawnWith processId options).2.Kept ok base except := by
  unfold State.spawnWith
  dsimp only
  publishes

private theorem State.Kept.store {ok : Allowed} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    {processId : PID} {env : Environment} (recorded : ∀ state, env.recorded = some state → ok processId state) :
    (state.store processId env).Kept ok base except :=
  good.modify (fun _ record => ⟨recorded, record.2.1, record.2.2⟩) fun _ => rfl

private theorem State.Kept.exitSignal {ok : Allowed} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (target source : PID) (reason : Term) (linked normalKills : Bool) :
    (state.exitSignal target source reason linked normalKills).1.Kept ok base except := by
  unfold State.exitSignal
  dsimp only
  have changed : State.Kept (if linked then state.modify target fun process =>
      { process with links := Kernel.filter (·.1 != source) process.links } else state) ok base except := by
    split
    · exact good.modify' fun _ => ⟨rfl, rfl, rfl, rfl⟩
    · exact good
  split
  · exact good
  · split
    · exact changed
    · split
      · exact changed.append _ _ (ok.exits _ _ _)
      · split <;> exact changed

/-- Handling a signal `ok` allows its process to receive. -/
private theorem State.Kept.handle {ok : Allowed} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (processId : PID) (waiting : Option Wait) (entry : Entry) (allowed : SignalOk ok processId entry.signal) :
    (state.handle processId waiting entry).1.Kept ok base except := by
  unfold State.handle
  dsimp only
  split
  case h_1 => rename_i message same; rw [same] at allowed; exact good.append _ _ allowed
  case h_2 =>
    rename_i alias message same
    rw [same] at allowed
    split
    · exact good.append _ _ allowed
    · exact good
  case h_3 => exact good.exitSignal _ _ _ _ _
  case h_8 =>
    rename_i reference reason _
    exact good.modify (fun process record => record.down _ reference reason)
      fun process => (ProcessState.down_keeps _ reference reason process).2.2.2.1
  all_goals publishes

private theorem State.Kept.fire {ok : Allowed} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (timer : Timer) (allowed : ok.receives timer.destination timer.message) :
    (state.fire timer).Kept ok base except := by
  unfold State.fire
  refine (good.timers fun timer mem => ?_).enqueue _ _ _ allowed
  simp only [Kernel.filter_eq, List.mem_filter] at mem
  exact mem.1

private theorem State.Kept.commit {ok : Allowed} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except) :
    state.commit.Kept ok base except := by
  unfold State.commit
  split
  · exact good.same rfl rfl rfl
  · exact good

private theorem State.Kept.publishRecorded {ok : Allowed} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    {processId : PID} {recorded : Option Term} (allowed : ∀ state, recorded = some state → ok processId state) :
    (state.publishRecorded processId recorded).Kept ok base except := by
  unfold State.publishRecorded
  split
  · exact good.publish (allowed _ rfl)
  · exact good

private theorem State.Kept.stage {ok : Allowed} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    {β : Type} {processId : PID} {key : Term} {value : Option Term} {next : Term → Result β} {reply : Term}
    {count : Option Nat} (code : ∀ reply, Result.Publishes ok processId count (next reply)) :
    (state.stage processId key value next reply).Kept ok base except processId count := by
  unfold State.stage
  exact ⟨(good.unpark processId).withPersistent _,
    .request (fun _ states => by cases states) (fun _ _ sent => by cases sent) (fun _ _ same => by cases same)
      fun _ _ => code _⟩

/-- A request answered at once is not one to choose. -/
theorem _root_.Lynx.Concurrent.Kernel.State.request_replies {β : Type} {state state' : State} {processId : PID}
    {next : Term → Result β} {query : Request} {value : Term}
    (answered : state.request processId next query = .reply value state') : query.replies value := by
  cases query <;> simp only [Request.replies]
  simp [State.request] at answered

/-- A request answered by continuing is not one to choose. -/
theorem _root_.Lynx.Concurrent.Kernel.State.request_continue_replies {β : Type} {state state' : State}
    {processId : PID} {next : Term → Result β} {query : Request} {computation : Result β} {value : Term}
    (answered : state.request processId next query = .continue computation state') : query.replies value := by
  cases query <;> simp only [Request.replies]
  simp [State.request] at answered

/-- A request answered by waiting allows what its wait does: a value of the
domain when it waits to choose. -/
theorem _root_.Lynx.Concurrent.Kernel.State.request_wait_replies {β : Type} {state state' : State}
    {processId : PID} {next : Term → Result β} {query : Request} {wait : Wait} {value : Term}
    (answered : state.request processId next query = .wait wait state')
    (chosen : ∀ domain, wait = .choose domain → value ∈ domain) : query.replies value := by
  cases query <;> simp only [Request.replies]
  simp only [State.request] at answered
  cases answered
  exact chosen _ rfl

/-- Handling a signal never resumes a choice. -/
theorem _root_.Lynx.Concurrent.Kernel.State.handle_unchosen {state : State} {processId : PID}
    {domain : List Term} {entry : Entry} : (state.handle processId (some (.choose domain)) entry).2.1 = none := by
  unfold State.handle
  split <;> rfl

private theorem State.Kept.request {ok : Allowed} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    {β : Type} {processId : PID} {next : Term → Result β} {query : Request}
    (allowed : ∀ state, query.states state → ok processId state)
    (sends : ∀ target message, query.messages processId target message → ok.receives target message)
    {count : Option Nat} (code : ∀ reply, query.replies reply → Result.Publishes ok processId count (next reply)) :
    (state.request processId next query).Kept ok base except processId count := by
  cases query with
  | record recorded =>
    exact good.modify (fun _ record => ⟨fun state found => by cases found; exact allowed _ rfl, record.2.1, record.2.2⟩)
      fun _ => rfl
  | sendAlias alias message =>
    exact good.send _ _ _ (sends _ _ ⟨rfl, rfl⟩)
  | demonitor reference flush info =>
    have demonitored : (state.modify processId (·.demonitor reference flush info)).Kept ok base except :=
      good.modify (fun process record => record.demonitor reference flush info)
        fun process => (ProcessState.demonitor_keeps reference flush info process).2.2.2.1
    -- The target forgets the monitor.
    have ended : ((state.modify processId (·.demonitor reference flush info)).forgetMonitor processId
        ((state.process processId).monitorTarget reference) reference).Kept ok base except :=
      State.forgetMonitor_cases (holds := (·.Kept ok base except)) _ _ _ demonitored fun _ =>
        demonitored.modify (fun process record => record.forget processId reference)
          fun process => (ProcessState.forgetFrom_keeps processId reference process).2.2.2.1
    unfold State.request
    dsimp only
    repeat' split
    all_goals first | exact ended | exact ⟨ended, .error⟩
  | trapExit enabled =>
    unfold State.request
    dsimp only
    split
    · exact ⟨good, .error⟩
    · publishes
  | persistentPut key value new =>
    unfold State.request
    dsimp only
    split
    · trivial
    · split
      · split
        · exact good
        · split
          · exact good
          · exact good.stage fun reply => code reply trivial
      · exact good.stage fun reply => code reply trivial
  | persistentErase key =>
    unfold State.request
    dsimp only
    split
    · trivial
    · split
      · exact good.stage fun reply => code reply trivial
      · exact good
  | persistentAwait =>
    unfold State.request
    dsimp only
    split
    · split
      · trivial
      · exact good
    · exact good
  | startTimer destination message duration =>
    unfold State.request
    dsimp only
    show State.Kept _ ok base except
    split
    · have allocated := good.allocate processId
      refine ⟨⟨allocated.1.1, allocated.1.2.1, fun timer mem => ?_, allocated.1.2.2.2⟩, allocated.2⟩
      rcases SortBy.mem_insert mem with rfl | mem
      · exact sends _ _ ⟨rfl, rfl⟩
      · exact allocated.1.2.2.1 _ mem
    · exact good.allocate processId
  | cancelTimer reference =>
    unfold State.request
    dsimp only
    split
    · refine State.Kept.modify' ?_ fun _ => ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨⟨good.1.1, good.1.2.1, fun timer mem => good.1.2.2.1 _ (by
        simp only [Kernel.filter_eq, List.mem_filter] at mem; exact mem.1), good.1.2.2.2⟩, good.2⟩
    · exact good
  | dropTimer reference =>
    unfold State.request
    dsimp only
    exact ⟨⟨good.1.1, good.1.2.1, fun timer mem => good.1.2.2.1 _ (by
      simp only [Kernel.filter_eq, List.mem_filter] at mem; exact mem.1), good.1.2.2.2⟩, good.2⟩
  | atomicsNew signed size =>
    unfold State.request
    dsimp only
    exact good.allocate processId
  | atomics reference op =>
    unfold State.request
    dsimp only
    repeat' split
    all_goals exact good
  | etsNew name type access heir =>
    unfold State.request
    dsimp only
    refine (good.allocate processId).insertTable _ fun heir' data found giver => sends _ _ ?_
    simp only at found
    subst found
    exact ⟨rfl, _, giver, rfl⟩
  | ets reference op =>
    unfold State.request
    dsimp only
    repeat' split
    all_goals first
      | exact good
      | (refine good.setopts _ _ _ fun pid data found giver => sends _ _ ?_
         subst found
         exact ⟨rfl, giver, rfl⟩)
      | exact good.mapTables _ fun _ => by split <;> exact ⟨rfl, rfl⟩
      | exact good.filterTables _
  | etsGiveAway reference target gift =>
    unfold State.request
    dsimp only
    repeat' split
    all_goals first
      | exact good
      | (refine State.Kept.send ?_ processId target (.message (Table.transfer reference processId gift))
          (sends _ _ ⟨rfl, rfl⟩)
         exact good.mapTables _ fun _ => by split <;> exact ⟨rfl, rfl⟩)
  | _ =>
    unfold State.request
    dsimp only
    publishes

/-! ### Runs -/

private theorem mem_insertRecord_same {β : Type} {processId : PID} {process before : β}
    {records : List (PID × β)} (mem : (processId, before) ∈ insertRecord processId process records) :
    before = process := by
  unfold insertRecord at mem
  rw [Kernel.kernelInsertSorted_eq] at mem
  rcases mem_insertSorted mem with eq | mem
  · cases eq; rfl
  · simp [Kernel.filter_eq, List.mem_filter] at mem

/-- The record of a process in sorted records is the one they hold. -/
private theorem State.process_of_mem {state : State} (sorted : state.Sorted) {processId : PID} {process : ProcessState}
    (mem : (processId, process) ∈ state.processes) : state.process processId = process := by
  unfold State.process State.record
  rw [Kernel.lookup_eq]
  have := Sorted.lookup_of_mem sorted mem
  simp [this]

/-- A live process has a record. -/
private theorem State.mem_of_alive {state : State} {processId : PID} (alive : state.alive processId = true) :
    (processId, state.process processId) ∈ state.processes := by
  obtain ⟨process, found, -⟩ := State.alive_iff.mp alive
  have := State.mem_of_record found
  simpa [State.process, found] using this

/-- A record after normalizing comes from one with as many children. -/
private theorem State.normalize_source {state : State} {processId : PID} {process : ProcessState}
    (mem : (processId, process) ∈ state.normalize.processes) :
    ∃ before, (processId, before) ∈ state.processes ∧ process.children = before.children := by
  simp only [State.normalize, Kernel.filterMap_eq, List.mem_filterMap] at mem
  obtain ⟨⟨other, record⟩, mem, kept⟩ := mem
  cases keeps : state.keepsRecord other record
  · simp only [keeps, Bool.cond_false] at kept
    cases finished : (state.normalizeRecord other record).finished
    · simp only [finished, Bool.cond_false, Option.some.injEq, Prod.mk.injEq] at kept
      obtain ⟨rfl, rfl⟩ := kept
      exact ⟨record, mem, by unfold State.normalizeRecord; split <;> rfl⟩
    · simp [finished] at kept
  · simp only [keeps, Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at kept
    obtain ⟨rfl, rfl⟩ := kept
    exact ⟨_, mem, rfl⟩

/-- The state a process recorded satisfies `ok`. -/
theorem State.Publishes.recorded {ok : Allowed} {state : State} (good : state.Publishes ok)
    {processId : PID} {recorded : Term} (found : (state.process processId).recorded = some recorded) :
    ok processId recorded :=
  ((State.Kept.refl good fun _ => False).process processId).1 recorded found

/-- A state that publishes only what `ok` allows publishes only what any laxer
`ok'` allows. -/
theorem State.Publishes.weaken {ok ok' : Allowed} {state : State} (good : state.Publishes ok)
    (records : ∀ processId recorded, ok processId recorded → ok' processId recorded)
    (receives : ∀ processId message, ok.receives processId message → ok'.receives processId message) :
    state.Publishes ok' := by
  refine ⟨fun processId published mem => records _ _ (good.1 _ _ mem), fun processId process mem => ?_,
    fun timer mem => receives _ _ (good.2.2.1 _ mem),
    fun table mem heir data found giver => receives _ _ (good.2.2.2 table mem heir data found giver)⟩
  obtain ⟨recorded, queue, mailbox⟩ := good.2.1 _ _ mem
  refine ⟨fun state found => records _ _ (recorded _ found), fun entry mem => ?_,
    fun message mem => receives _ _ (mailbox _ mem)⟩
  have := queue entry mem
  revert this
  cases entry.signal <;> first | exact receives _ _ | exact fun _ => trivial

/-- A loop whose turns publish only what `ok` allows, whatever children they
start from. -/
private def Loop.Publishes {β : Type} (ok : Allowed) (processId : PID) : Loop β → Prop
  | .turns _ body _ => ∀ argument, ok.iterates processId argument →
      Result.Publishes ok processId none (body argument)
  | _ => True

/-- A task whose code, whatever it waits to continue with, and its loop's
turns, publish only what `ok` allows, having spawned `count` children if known. -/
private def Task.Publishes {α : Type} (ok : Allowed) (processId : PID) (count : Option Nat) (task : Task α) :
    Prop :=
  Result.Publishes ok processId count task.computation ∧
    (∀ wait next, task.wait = some (wait, next) → ∀ reply, (∀ domain, wait = .choose domain → reply ∈ domain) →
      Result.Publishes ok processId count (next reply)) ∧
    Loop.Publishes ok processId task.loop

/-- A task that publishes only what `ok` allows, with as many children as its
record says, if it counts them. -/
private def Task.Counted {α : Type} (ok : Allowed) (state : State) (entry : PID × Task α) : Prop :=
  ∃ count, Task.Publishes ok entry.1 count entry.2 ∧
    ∀ spawned, count = some spawned → ∀ process, (entry.1, process) ∈ state.processes → process.children = spawned

/-- A transition of a process from `state` that publishes only what `ok`
allows, keeping the children of every record but the process's and its next
child's, and whose tasks count their children. -/
private def Transition.Publishes {α : Type} (ok : Allowed) (state : State) (processId : PID)
    (transition : Transition α) : Prop :=
  ∃ except : PID → Prop,
    (∀ other, except other → other = processId ∨
      other = Kernel.append processId [(state.process processId).children + 1]) ∧
    transition.state.Kept ok state except ∧ ∀ entry ∈ transition.tasks, Task.Counted ok transition.state entry

/-- Code that keeps the PID its environment names before its first request,
as the computation that starts a run reads and replaces its environment
directly until then. -/
inductive StartsAs {α : Type} (self : PID) : Result α → Prop where
  | get (next : ∀ env : Environment, env.currentPid = self → StartsAs self (continuation env)) :
      StartsAs self (.get continuation)
  | set (pid : env.currentPid = self) (next : StartsAs self continuation) : StartsAs self (.set env continuation)
  | run (notGet : ∀ next, computation ≠ .get next) (notSet : ∀ env next, computation ≠ .set env next) :
      StartsAs self computation

/-- A configuration whose states and code keep every recorded and published
state, and every message sent, `ok`, which a run reaches with the given time
elapsed. -/
private def Config.Publishes {α : Type} (ok : Allowed) (elapsed : PID → Nat → Nat) (config : Config α) : Prop :=
  config.Within elapsed ∧ config.Fresh ∧ match config with
  | .start env computation _ _ =>
      Result.Publishes ok env.currentPid (some 0) computation ∧ StartsAs env.currentPid computation ∧
        ∀ state, env.recorded = some state → ok env.currentPid state
  | .running state tasks _ _ => state.Publishes ok ∧ ∀ entry ∈ tasks, Task.Counted ok state entry

private theorem Task.publishes_returned {α γ : Type} {ok : Allowed} {state : State} (good : state.Publishes ok)
    (finish : Except Exception γ → Option (Except Exception α)) (event : Event) (processId : PID)
    (reason : Term) (result : Except Exception γ) :
    (Task.returned finish event state processId reason result).Publishes ok state processId := by
  refine ⟨fun other => other = processId, fun _ same => .inl same, ?_, by simp [Task.returned, Task.ended]⟩
  show ((state.stop processId reason).publishRecorded processId (state.process processId).recorded).Kept
    ok state fun other => other = processId
  exact ((State.Kept.refl good fun other => other = processId).stop processId reason rfl).publishRecorded
    ((State.Kept.refl good fun other => other = processId).process processId).1

/-- A process's count of children carries over to a state where its record kept them. -/
private theorem counted_of_steady {state next : State} (sorted : state.Sorted) {except : PID → Prop}
    (steady : State.Steady state next except) {processId : PID} (kept : ¬except processId) {count : Option Nat}
    (counted : ∀ spawned, count = some spawned → (state.process processId).children = spawned) :
    ∀ spawned, count = some spawned → ∀ process, (processId, process) ∈ next.processes →
      process.children = spawned := by
  intro spawned found process mem
  obtain ⟨before, mem', same⟩ := steady _ _ kept mem
  rw [same, ← State.process_of_mem sorted mem']
  exact counted _ found

/-- A process that spawns has one more child. -/
private theorem spawnWith_children {ok : Allowed} {state : State} (good : state.Publishes ok)
    (processId : PID) (options : SpawnOptions) {process : ProcessState}
    (mem : (processId, process) ∈ (state.spawnWith processId options).2.processes) :
    process.children = (state.process processId).children + 1 := by
  have first : (state.set processId { state.process processId with
      children := (state.process processId).children + 1 }).Publishes ok :=
    (State.Kept.setFrom (State.Kept.refl good fun _ => True) (processId := processId)
      (process := { state.process processId with children := (state.process processId).children + 1 })
      ⟨rfl, rfl, rfl⟩ (.inl trivial)).1
  have base := State.Kept.refl first fun other => other = Kernel.append processId [(state.process processId).children + 1]
  have kept : (state.spawnWith processId options).2.Kept ok (state.set processId { state.process processId with
      children := (state.process processId).children + 1 })
      (fun other => other = Kernel.append processId [(state.process processId).children + 1]) := by
    unfold State.spawnWith
    dsimp only
    have empty := base.setEmpty (processId := Kernel.append processId [(state.process processId).children + 1]) rfl
      (senders := options.senders)
    publishes
  have differ : processId ≠ Kernel.append processId [(state.process processId).children + 1] := by
    rw [Kernel.append_eq]; intro same; have := congrArg List.length same; simp at this
  obtain ⟨before, mem', same⟩ := kept.2 _ _ differ mem
  rw [mem_insertRecord_same mem'] at same
  exact same

/-- A timer that can fire is one yet to fire. -/
private theorem firstOfEach_mem {timer : Timer} :
    ∀ {seen : List (List Nat)} {timers : List Timer}, timer ∈ firstOfEach seen timers → timer ∈ timers
  | _, [], mem => by simp [firstOfEach] at mem
  | seen, head :: rest, mem => by
    simp only [firstOfEach] at mem
    split at mem
    · exact .tail _ (firstOfEach_mem mem)
    · simp only [List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact .head _
      · exact .tail _ (firstOfEach_mem mem)

/-- The message a receive selects comes from the mailbox, which keeps the others. -/
private theorem selectMessage_mem {β : Type} {select : Sender → Term → Option β} :
    ∀ {mailbox : List Mail} {message : Mail} {value : β} {remaining : List Mail},
    selectMessage select mailbox = some (message, value, remaining) →
      message ∈ mailbox ∧ select message.1 message.2 = some value ∧ ∀ other ∈ remaining, other ∈ mailbox
  | [], _, _, _, selected => by simp [selectMessage] at selected
  | head :: rest, message, value, remaining, selected => by
    simp only [selectMessage] at selected
    split at selected
    · rename_i value' found
      simp only [Option.some.injEq, Prod.mk.injEq] at selected
      obtain ⟨rfl, rfl, rfl⟩ := selected
      exact ⟨.head _, found, fun _ mem => .tail _ mem⟩
    · cases found : selectMessage select rest with
      | none => rw [found] at selected; cases selected
      | some selected' =>
        obtain ⟨message', value', remaining'⟩ := selected'
        rw [found] at selected
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at selected
        obtain ⟨rfl, rfl, rfl⟩ := selected
        obtain ⟨inside, matched, kept⟩ := selectMessage_mem found
        refine ⟨.tail _ inside, matched, fun other mem => ?_⟩
        simp only [List.mem_cons] at mem
        rcases mem with rfl | mem
        · exact .head _
        · exact .tail _ (kept _ mem)

/-- A step keeping the process with the same code count, to a state kept with no exception. -/
private theorem Transition.publishes_proceed {α β : Type} {ok : Allowed} {state next : State}
    (sorted : state.Sorted) {processId : PID} {count : Option Nat}
    (counted : ∀ spawned, count = some spawned → (state.process processId).children = spawned)
    (kept : next.Kept ok state fun _ => False) (event : Event) {code : Result β}
    (publishes : Result.Publishes ok processId count code) (finish : Except Exception β → Option (Except Exception α))
    {loop : Loop β} (looped : Loop.Publishes ok processId loop) :
    Transition.Publishes ok state processId
      ({ event, state := next, tasks := [(processId, ⟨code, finish, none, loop⟩)] } : Transition α) := by
  refine ⟨fun _ => False, fun _ excepted => excepted.elim, kept, ?_⟩
  simp only [List.mem_singleton]
  rintro entry rfl
  exact ⟨count, ⟨publishes, by simp, looped⟩, counted_of_steady sorted kept.2 id counted⟩

/-- A request other than `Request.iterate` continues with its continuation and
leaves the loop as it is. -/
private theorem continue_unlooped {β : Type} {loop : Loop β} {query : Request} {next : Term → Result β}
    {value : Term} (unlooped : ∀ fuel argument, query ≠ .iterate fuel argument) :
    loop.continue query next value = (next value, loop) := by
  cases query
  case iterate fuel argument => exact absurd rfl (unlooped fuel argument)
  all_goals rfl

/-- A loop out of turns publishes nothing, as it waits forever. -/
private theorem idle_publishes {β : Type} {ok : Allowed} {processId : PID} :
    Result.Publishes ok processId none (Loop.idle : Result β) :=
  .request (fun _ states => by cases states) (fun _ _ messages => by cases messages)
    (fun _ _ same => by cases same) fun _ _ => .error

/-- What a process continues with once a turn of its loop starts publishes only
what `ok` allows, as do its loop's later turns. -/
private theorem continue_iterate_publishes {β : Type} {ok : Allowed} {processId : PID} {loop : Loop β}
    {fuel : Nat} {argument value : Term} {next : Term → Result β} (carried : ok.iterates processId argument)
    (code : ∀ argument', ok.iterates processId argument' →
      Result.Publishes ok processId none (next argument'))
    (looped : Loop.Publishes ok processId loop) :
    Result.Publishes ok processId none (loop.continue (.iterate fuel argument) next value).1 ∧
      Loop.Publishes ok processId (loop.continue (.iterate fuel argument) next value).2 := by
  cases loop with
  | top => exact ⟨code _ carried, code⟩
  | turns remaining body _ =>
    cases remaining with
    | zero => exact ⟨idle_publishes, looped⟩
    | succ remaining => exact ⟨looped _ carried, looped⟩
  | within remaining =>
    rcases remaining with _ | _ | remaining
    · exact ⟨code _ carried, trivial⟩
    · exact ⟨idle_publishes, trivial⟩
    · exact ⟨code _ carried, trivial⟩

private theorem Task.publishes_own {α : Type} {ok : Allowed} {state : State} (good : state.Publishes ok)
    (sorted : state.Sorted) {processId : PID} {task : Task α} {count : Option Nat}
    (code : Task.Publishes ok processId count task)
    (counted : ∀ spawned, count = some spawned → (state.process processId).children = spawned)
    {transition : Transition α} (mem : transition ∈ task.own state processId) :
    transition.Publishes ok state processId := by
  obtain ⟨computation, finish, wait, loop⟩ := task
  cases wait with
  | some => simp [Task.own] at mem
  | none =>
  obtain ⟨code, -, looped⟩ := code
  simp only at code looped
  have steady := State.Kept.refl good fun _ => False
  cases code with
  | ok =>
    simp only [Task.own, List.mem_singleton] at mem; subst mem
    exact Task.publishes_returned good _ _ _ _ _
  | error =>
    rename_i exception
    cases exception <;> simp only [Task.own, List.mem_singleton] at mem <;> subst mem <;>
      first
        | exact Task.publishes_returned good _ _ _ _ _
        | exact ⟨fun other => other = processId, fun _ same => .inl same,
            (State.Kept.refl good _).remove _, by simp⟩
  | get next =>
    rename_i continuation
    simp only [Task.own, List.mem_singleton] at mem; subst mem
    have code := next (state.view processId) rfl (steady.process processId).1
    rcases State.read_cases (continuation (state.view processId)) with ⟨updated, after, set⟩ | kept
    · rw [set] at code ⊢
      simp only [State.read]
      cases code with
      | set recorded code =>
        exact Transition.publishes_proceed sorted counted (steady.store recorded) _ code _ looped
    · rw [kept]
      exact Transition.publishes_proceed sorted counted steady _ code _ looped
  | set recorded next =>
    simp only [Task.own, List.mem_singleton] at mem; subst mem
    exact Transition.publishes_proceed sorted counted (steady.store recorded) _ next _ looped
  | schedule child next =>
    simp only [Task.own, List.mem_singleton] at mem; subst mem
    let childPid := Kernel.append processId [(state.process processId).children + 1]
    refine ⟨fun other => other = processId ∨ other = childPid, fun _ excepted => excepted,
      (State.Kept.refl good _).spawnWith processId _ (.inl rfl) (.inr rfl), ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro entry (rfl | rfl)
    · refine ⟨count.map (· + 1), ⟨next _, by simp, looped⟩, fun spawned found process mem => ?_⟩
      rw [spawnWith_children good processId _ mem]
      cases count with
      | none => cases found
      | some count =>
        simp only [Option.map_some, Option.some.injEq] at found
        rw [counted _ rfl, found]
    · refine ⟨none, ⟨?_, by simp [Task.child], by cases loop <;> trivial⟩, fun _ found => by cases found⟩
      simp only [State.spawnWith, Task.child, Kernel.append_eq]
      exact child _ fun spawned found => by rw [counted _ found]
  | send sent next =>
    simp only [Task.own, List.mem_singleton] at mem; subst mem
    exact Transition.publishes_proceed sorted counted (steady.send _ _ _ sent) _ next _ looped
  | receive next =>
    simp only [Task.own] at mem
    split at mem
    · rename_i message value remaining selected
      simp only [List.mem_singleton] at mem; subst mem
      obtain ⟨inside, matched, kept⟩ := selectMessage_mem selected
      refine Transition.publishes_proceed sorted counted ?_ _ (next _ fun value' same => ?_) _ looped
      · exact steady.modifyProcess fun record => record.sub (.inl rfl) (fun _ mem => mem) fun _ mem => kept _ mem
      · cases same
        exact ⟨state.view processId, message.1, message.2, rfl, (steady.process processId).2.2 _ inside, matched⟩
    · repeat' split at mem
      all_goals first
        | simp at mem; done
        | (simp only [List.mem_singleton] at mem; subst mem
           exact Transition.publishes_proceed sorted counted steady _ (next _ fun _ found => by cases found) _ looped)
        | (simp only [List.mem_singleton] at mem; subst mem
           exact Transition.publishes_proceed sorted counted (steady.unpark processId) _
             (next _ fun _ found => by cases found) _ looped)
  | iterate unknown carried next =>
    rename_i argument _ _
    subst unknown
    simp only [Task.own, State.request, State.fusedSend, List.mem_singleton] at mem; subst mem
    obtain ⟨published, looped'⟩ := continue_iterate_publishes (value := argument) carried next looped
    exact Transition.publishes_proceed sorted counted steady _ published _ looped'
  | request states messages unlooped next =>
    rename_i query continuation
    have answered := steady.request (processId := processId) (next := continuation) (query := query) states messages
      next
    simp only [Task.own] at mem
    split at mem
    · rename_i value state' answer
      rw [answer] at answered
      split at mem
      · rename_i alias target message rest fused
        simp only [List.mem_singleton] at mem; subst mem
        rw [continue_unlooped unlooped] at fused ⊢
        obtain ⟨-, sent, -, -⟩ := State.fusedSend_eq_some fused
        have code := next value (State.request_replies answer)
        simp only at sent
        rw [sent] at code
        cases code with
        | send delivered code =>
          exact Transition.publishes_proceed sorted counted (answered.send _ _ _ delivered) _ code _ looped
      · simp only [List.mem_singleton] at mem; subst mem
        rw [continue_unlooped unlooped]
        exact Transition.publishes_proceed sorted counted answered _ (next value (State.request_replies answer)) _ looped
    · rename_i computation' state' answer
      rw [answer] at answered
      simp only [List.mem_singleton] at mem; subst mem
      exact Transition.publishes_proceed sorted counted answered.1 _ answered.2 _ looped
    · rename_i wait state' answer
      rw [answer] at answered
      simp only [List.mem_singleton] at mem; subst mem
      refine ⟨fun _ => False, fun _ excepted => excepted.elim, answered, ?_⟩
      simp only [List.mem_singleton]
      rintro entry rfl
      refine ⟨count, ⟨.request states messages unlooped next, ?_, looped⟩, counted_of_steady sorted answered.2 id counted⟩
      simp only [Option.some.injEq, Prod.mk.injEq]
      rintro _ _ ⟨rfl, rfl⟩
      exact fun reply chosen => next reply (State.request_wait_replies answer chosen)
    · simp at mem

private theorem Task.publishes_handle {α : Type} {ok : Allowed} {state : State} (good : state.Publishes ok)
    (sorted : state.Sorted) {processId : PID} {task : Task α} {count : Option Nat}
    (present : (processId, state.process processId) ∈ state.processes)
    (code : Task.Publishes ok processId count task)
    (counted : ∀ spawned, count = some spawned → (state.process processId).children = spawned)
    {transition : Transition α} (mem : transition ∈ task.handle state processId) :
    transition.Publishes ok state processId := by
  unfold Task.handle at mem
  dsimp only at mem
  split at mem
  · simp at mem
  · rename_i entry rest queue
    have handled : ∀ except : PID → Prop, ((state.set processId { state.process processId with queue := rest }).handle
        processId (task.wait.map (·.1)) entry).1.Kept ok state except := fun except =>
      ((State.Kept.refl good except).set (process := { state.process processId with queue := rest })
        ((good.2.1 _ _ present).sub (.inl rfl) (fun entry' mem => by rw [queue]; exact .tail _ mem) fun _ mem => mem)
        (.inr ⟨_, present, rfl⟩)).handle processId _ entry ((good.2.1 _ _ present).2.1 entry (by rw [queue]; exact .head _))
    split at mem
    · simp only [List.mem_singleton] at mem; subst mem
      exact ⟨fun other => other = processId, fun _ same => .inl same,
        (handled _).stop _ _ rfl, by simp [Task.ended]⟩
    · split at mem
      · simp only [List.mem_singleton] at mem; subst mem
        refine ⟨fun _ => False, fun _ excepted => excepted.elim, handled _, ?_⟩
        simp only [List.mem_singleton]
        rintro entry rfl
        refine ⟨count, ⟨code.2.1 _ _ rfl _ fun domain same => ?_, by simp, code.2.2⟩,
          counted_of_steady sorted (handled fun _ => False).2 id counted⟩
        -- Handling a signal never resumes a choice.
        subst same
        rename_i resumed
        simp [State.handle_unchosen] at resumed
      · simp only [List.mem_singleton] at mem; subst mem
        refine ⟨fun _ => False, fun _ excepted => excepted.elim, handled _, ?_⟩
        simp only [List.mem_singleton]
        rintro entry rfl
        exact ⟨count, code, counted_of_steady sorted (handled fun _ => False).2 id counted⟩

private theorem Task.publishes_choices {α : Type} {ok : Allowed} {state : State}
    (good : state.Publishes ok) (sorted : state.Sorted) {processId : PID} {task : Task α} {count : Option Nat}
    (code : Task.Publishes ok processId count task)
    (counted : ∀ spawned, count = some spawned → (state.process processId).children = spawned)
    {transition : Transition α} (mem : transition ∈ task.choices state processId) :
    transition.Publishes ok state processId := by
  unfold Task.choices at mem
  split at mem
  · simp only [Kernel.map_eq, List.mem_map] at mem
    obtain ⟨value, inside, rfl⟩ := mem
    exact Transition.publishes_proceed sorted counted (State.Kept.refl good _) _
      (code.2.1 _ _ rfl value fun _ same => by cases same; exact inside) _ code.2.2
  · simp at mem

private theorem Task.publishes_transitions {α : Type} {ok : Allowed} {state : State}
    (good : state.Publishes ok) (sorted : state.Sorted) {processId : PID} {task : Task α} {count : Option Nat}
    (present : (processId, state.process processId) ∈ state.processes)
    (code : Task.Publishes ok processId count task)
    (counted : ∀ spawned, count = some spawned → (state.process processId).children = spawned)
    {transition : Transition α} (mem : transition ∈ task.transitions state processId) :
    transition.Publishes ok state processId := by
  simp only [Task.transitions, Kernel.append_eq, List.mem_append] at mem
  rcases mem with (mem | mem) | mem
  · exact Task.publishes_own good sorted code counted mem
  · exact Task.publishes_handle good sorted present code counted mem
  · exact Task.publishes_choices good sorted code counted mem

/-- A counted task stays counted over a state that kept its record's children. -/
private theorem Task.Counted.steady {α : Type} {ok : Allowed} {state next : State} {except : PID → Prop}
    {entry : PID × Task α} (counted : Task.Counted ok state entry) (steady : State.Steady state next except)
    (kept : ¬except entry.1) : Task.Counted ok next entry := by
  obtain ⟨count, code, children⟩ := counted
  refine ⟨count, code, fun spawned found process mem => ?_⟩
  obtain ⟨before, mem', same⟩ := steady _ _ kept mem
  rw [same]; exact children _ found _ mem'

private theorem Task.Counted.normalize {α : Type} {ok : Allowed} {state : State}
    {entry : PID × Task α} (counted : Task.Counted ok state entry) : Task.Counted ok state.normalize entry := by
  obtain ⟨count, code, children⟩ := counted
  refine ⟨count, code, fun spawned found process mem => ?_⟩
  obtain ⟨before, mem', same⟩ := State.normalize_source mem
  rw [same]; exact children _ found _ mem'

private theorem pairwise_before {γ : Type _} {R : γ → γ → Prop} {before after : List γ} {item entry : γ}
    (pairwise : (before ++ item :: after).Pairwise R) (mem : entry ∈ before) : R entry item := by
  rw [List.pairwise_append] at pairwise
  exact pairwise.2.2 _ mem _ (.head _)

private theorem pairwise_after {γ : Type _} {R : γ → γ → Prop} {before after : List γ} {item entry : γ}
    (pairwise : (before ++ item :: after).Pairwise R) (mem : entry ∈ after) : R item entry := by
  rw [List.pairwise_append, List.pairwise_cons] at pairwise
  exact pairwise.2.1.1 _ mem

/-- Every step keeps every recorded and published state `ok`, when the code of
every process says so. -/
private theorem Config.publishes_step {α : Type} {ok : Allowed} {elapsed : PID → Nat → Nat}
    {first next : Config α} {event : Event}
    (good : first.Publishes ok elapsed) (step : Step first event next) : next.Publishes ok elapsed := by
  obtain ⟨within, fresh, good⟩ := good
  refine ⟨Config.Within.step within step, Config.Fresh.step within fresh step, ?_⟩
  unfold Step Config.successors at step
  cases first with
  | start env computation elapsed' turns =>
    obtain ⟨code, starts, recorded⟩ := good
    cases starts with
    | get next' =>
      cases code with
      | get next =>
        simp only [List.mem_singleton, Prod.mk.injEq] at step
        obtain ⟨-, rfl⟩ := step
        exact ⟨next env rfl recorded, next' env rfl, recorded⟩
    | set pid next' =>
      cases code with
      | set recorded' next =>
        simp only [List.mem_singleton, Prod.mk.injEq] at step
        obtain ⟨-, rfl⟩ := step
        rw [← pid] at next recorded'
        exact ⟨next, pid ▸ next', recorded'⟩
    | run notGet notSet =>
      cases code with
      | get => exact absurd rfl (notGet _)
      | set => exact absurd rfl (notSet _ _)
      | ok | error => simp [isRequest] at step
      | iterate unknown => cases unknown
      | schedule | send | receive | request =>
        simp only [isRequest, ite_true, List.mem_singleton, Prod.mk.injEq] at step
        obtain ⟨-, rfl⟩ := step
        refine ⟨⟨fun _ _ mem => (by cases mem), fun processId process mem => ?_, fun _ mem => (by cases mem),
          fun _ mem => (by cases mem)⟩, ?_⟩
        · simp only [State.initial, List.mem_singleton, Prod.mk.injEq] at mem
          obtain ⟨rfl, rfl⟩ := mem
          exact ⟨recorded, fun _ mem => (by cases mem), fun _ mem => (by cases mem)⟩
        · simp only [List.mem_singleton]
          rintro entry rfl
          refine ⟨some 0, ⟨by constructor <;> assumption, by simp [Task.root], trivial⟩,
            fun spawned found process mem => ?_⟩
          simp only [State.initial, List.mem_singleton, Prod.mk.injEq] at mem
          obtain ⟨-, rfl⟩ := mem
          cases found; rfl
  | running state tasks finished exhausted =>
    cases exhausted with
    | true => simp at step
    | false =>
    obtain ⟨good, codes⟩ := good
    have sorted : state.Sorted := within.1
    have fresh : TasksFresh state tasks := fresh
    simp only [Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq, List.mem_append,
      List.mem_flatMap, List.mem_map, List.mem_filterMap] at step
    have steadyTasks : ∀ next : State, next.Kept ok state (fun _ => False) →
        next.normalize.Publishes ok ∧ ∀ entry ∈ tasks, Task.Counted ok next.normalize entry :=
      fun next kept => ⟨kept.normalize.1, fun entry mem => ((codes entry mem).steady kept.2 id).normalize⟩
    rcases step with (((⟨⟨before, ⟨processId, task⟩, after⟩, split, transition, mem, eq⟩ |
      ⟨⟨processId, _⟩, -, next', phase, eq⟩) | ⟨⟨processId, task⟩, -, unparked⟩) |
      ⟨timer, firing, eq⟩) | ⟨update, -, eq⟩
    · cases eq
      have whole := eq_of_mem_splits split
      subst whole
      obtain ⟨count, code, children⟩ := codes (processId, task) (by simp)
      have present := State.mem_of_alive (fresh.2.1 (processId, task) (by simp))
      have counted : ∀ spawned, count = some spawned → (state.process processId).children = spawned :=
        fun spawned found => children spawned found _ present
      obtain ⟨except, excepted, kept, entries⟩ := Task.publishes_transitions good sorted present code counted mem
      have others : ∀ entry ∈ before ++ after, ¬except entry.1 := by
        intro entry mem' exceptedEntry
        have inside : entry ∈ before ++ (processId, task) :: after := by
          rcases List.mem_append.mp mem' with mem' | mem' <;> simp [mem']
        rcases excepted _ exceptedEntry with same | same
        · rcases List.mem_append.mp mem' with mem' | mem'
          · exact pairwise_before fresh.1 mem' same
          · exact pairwise_after fresh.1 mem' same.symm
        · exact fresh.2.2.1 (processId, task) (by simp) entry inside _ (Nat.lt_succ_self _)
            (same ▸ List.prefix_refl _)
      unfold Transition.apply
      by_cases exhausted : transition.exhausted = true
      · rw [ite_eq_left exhausted]
        exact ⟨⟨fun _ _ mem => (by cases mem), fun _ _ mem => (by cases mem), fun _ mem => (by cases mem),
          fun _ mem => (by cases mem)⟩, by simp⟩
      · rw [ite_eq_right exhausted]
        refine ⟨kept.normalize.1, fun entry mem' => ?_⟩
        simp only [Kernel.append_eq, List.mem_append] at mem'
        rcases mem' with (mem' | mem') | mem'
        · exact ((codes entry (by simp [mem'])).steady kept.2 (others entry (by simp [mem']))).normalize
        · exact (entries entry mem').normalize
        · exact ((codes entry (by simp [mem'])).steady kept.2 (others entry (by simp [mem']))).normalize
    · cases eq
      exact steadyTasks _ ((State.Kept.refl good _).phases processId phase)
    · simp only [Option.map_eq_some_iff] at unparked
      obtain ⟨-, -, eq⟩ := unparked
      cases eq
      exact steadyTasks _ ((State.Kept.refl good _).unpark processId)
    · cases eq
      exact steadyTasks _ ((State.Kept.refl good _).fire timer (good.2.2.1 _ (firstOfEach_mem firing)))
    · cases eq
      exact steadyTasks _ (State.Kept.refl good _).commit

/-- Every run from code that publishes only what `ok` allows keeps every
recorded and published state `ok`, and every message queued, handled or
waiting in a timer one `ok` allows its receiver to receive. -/
theorem Run.publishes {α : Type} {ok : Allowed} {env : Environment} {computation : Result α}
    {elapsed : PID → Nat → Nat} (code : Result.Publishes ok env.currentPid (some 0) computation)
    (starts : StartsAs env.currentPid computation)
    (recorded : ∀ state, env.recorded = some state → ok env.currentPid state)
    {events : List Event} {state : State} {tasks : List (PID × Task α)} {finished : Option (Except Exception α)}
    {exhausted : Bool} (run : Run (.start env computation elapsed) events (.running state tasks finished exhausted)) :
    state.Publishes ok := by
  have last := Run.invariant (invariant := Config.Publishes ok elapsed)
    (fun _ _ _ good step => Config.publishes_step good step) run ⟨rfl, trivial, code, starts, recorded⟩
  exact last.2.2.1


/-- Code that publishes only what `ok` allows (`Result.Publishes`) and spawns
nothing, so it keeps the count of children of the code it runs in. -/
inductive _root_.Lynx.Result.Childless (ok : Allowed) (self : PID) : {β : Type} → Result β → Prop where
  | ok {β : Type} {value : β} : Result.Childless ok self (.ok value)
  | error {β : Type} {exception : Exception} : Result.Childless ok self (.error (α := β) exception)
  | get (next : ∀ env : Environment, env.currentPid = self → (∀ state, env.recorded = some state → ok self state) →
      Result.Childless ok self (continuation env)) :
      Result.Childless ok self (.get continuation)
  | set (recorded : ∀ state, env.recorded = some state → ok self state)
      (next : Result.Childless ok self continuation) :
      Result.Childless ok self (.set env continuation)
  | send (sent : ok.receives destination message) (next : Result.Childless ok self continuation) :
      Result.Childless ok self (.send destination message continuation)
  | receive (next : ∀ reply, Received ok self select reply → Result.Childless ok self (continuation reply)) :
      Result.Childless ok self (.receive timeout select continuation)
  | request (states : ∀ state, query.states state → ok self state)
      (messages : ∀ target message, query.messages self target message → ok.receives target message)
      (unlooped : ∀ fuel argument, query ≠ .iterate fuel argument)
      (next : ∀ reply, Result.Childless ok self (continuation reply)) :
      Result.Childless ok self (.request query continuation)

end Lynx.Concurrent.Kernel

namespace Lynx.Result.Childless

open Lynx.Concurrent Lynx.Concurrent.Kernel

variable {ok : Allowed} {self : PID}

/-- Childless code followed by code that publishes only what `ok` allows, with the
same count of children. -/
theorem andThen {β γ : Type} {code : Result β} (childless : Result.Childless ok self code) {count : Option Nat}
    {next : β → Result γ} (rest : ∀ value, Result.Publishes ok self count (next value)) :
    Result.Publishes ok self count (code >>= next) := by
  induction childless with
  | ok => exact rest _
  | error => exact .error
  | get _ ih => exact .get fun env pid recorded => ih env pid recorded rest
  | set recorded _ ih => exact .set recorded (ih rest)
  | send sent _ ih => exact .send sent (ih rest)
  | receive _ ih => exact .receive fun reply received => ih reply received rest
  | request states messages unlooped _ ih => exact .request states messages unlooped fun reply _ => ih reply rest

theorem bind {β γ : Type} {code : Result β} (childless : Result.Childless ok self code)
    {next : β → Result γ} (rest : ∀ value, Result.Childless ok self (next value)) :
    Result.Childless ok self (code >>= next) := by
  induction childless with
  | ok => exact rest _
  | error => exact .error
  | get _ ih => exact .get fun env pid recorded => ih env pid recorded rest
  | set recorded _ ih => exact .set recorded (ih rest)
  | send sent _ ih => exact .send sent (ih rest)
  | receive _ ih => exact .receive fun reply received => ih reply received rest
  | request states messages unlooped _ ih => exact .request states messages unlooped fun reply => ih reply rest

end Lynx.Result.Childless
