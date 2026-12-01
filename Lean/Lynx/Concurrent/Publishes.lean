module

public import Lynx.Concurrent.Reduction
import all Lynx.Concurrent.Sleep
import all Lynx.Concurrent.Diamond

public section

/-! Every state a process records or publishes satisfies a property of its
PID, along every run, when the code of every process says so
(`Result.Publishes`). -/

namespace Lynx.Concurrent

open Lynx

attribute [local instance high] Kernel.pidBEq

/-- The states a request records or publishes. -/
@[expose] def _root_.Lynx.Request.states : Request → Term → Prop
  | .record recorded, state => state = recorded
  | .publish published _, state => state = published
  | _, _ => False

/-- Code that records and publishes, as `self`, only states `ok self` holds
of, whatever the replies it gets, keeping in its environment only such a
recorded state, and spawning code that does the same as its child. With a
`count` of the children the process spawned so far, its next child is the
one after them; without one, it may be any child. -/
inductive _root_.Lynx.Result.Publishes (ok : PID → Term → Prop) :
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
  | send (next : Result.Publishes ok self count continuation) :
      Result.Publishes ok self count (.send destination message continuation)
  | receive (next : ∀ reply, Result.Publishes ok self count (continuation reply)) :
      Result.Publishes ok self count (.receive timeout select continuation)
  | request (states : ∀ state, query.states state → ok self state)
      (next : ∀ reply, Result.Publishes ok self count (continuation reply)) :
      Result.Publishes ok self count (.request query continuation)

/-- Any code publishes only what `ok` allows, when it allows anything of the
process and every process it may spawn, the PIDs extending its own. -/
theorem _root_.Lynx.Result.Publishes.of_any {ok : PID → Term → Prop} {self : PID}
    (any : ∀ suffix state, ok (self ++ suffix) state) {β : Type} (count : Option Nat) (code : Result β) :
    Result.Publishes ok self count code := by
  induction code generalizing self count with
  | ok => exact .ok
  | error => exact .error
  | get _ ih => exact .get fun env _ _ => ih env any count
  | set env _ ih =>
    exact .set (fun state _ => by simpa using any [] state) (ih any count)
  | schedule options spawned continuation ihSpawned ih =>
    exact .schedule (fun index _ => ihSpawned (fun suffix state => by simpa using any (index :: suffix) state) none)
      fun pid => ih pid any _
  | send _ _ _ ih => exact .send (ih any count)
  | receive _ _ _ ih => exact .receive fun reply => ih reply any count
  | request _ _ ih => exact .request (fun state _ => by simpa using any [] state) fun reply => ih reply any count

/-- Binding code that publishes only what `ok` allows to continuations that do. -/
theorem _root_.Lynx.Result.Publishes.bind {ok : PID → Term → Prop} {self : PID} {β γ : Type}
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
  | send _ ih => exact .send (ih rest unknown)
  | receive _ ih => exact .receive fun reply => ih reply rest unknown
  | request states _ ih => exact .request states fun reply => ih reply rest unknown

/-- Code that publishes only what `ok` allows (`Result.Publishes`), returning
only values `returns` holds of and throwing only values `throwing` holds of. -/
inductive _root_.Lynx.Result.Yields (ok : PID → Term → Prop) :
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
  | send (next : Result.Yields ok self returns throwing continuation) :
      Result.Yields ok self returns throwing (.send destination message continuation)
  | receive (next : ∀ reply, Result.Yields ok self returns throwing (continuation reply)) :
      Result.Yields ok self returns throwing (.receive timeout select continuation)
  | request (states : ∀ state, query.states state → ok self state)
      (next : ∀ reply, Result.Yields ok self returns throwing (continuation reply)) :
      Result.Yields ok self returns throwing (.request query continuation)

end Lynx.Concurrent

namespace Lynx.Result.Yields

open Lynx.Concurrent

variable {ok : PID → Term → Prop} {self : PID}

theorem publishes {β : Type} {returns : β → Prop} {throwing : Term → Prop} {code : Result β}
    (yields : Result.Yields ok self returns throwing code) : Result.Publishes ok self none code := by
  induction yields with
  | ok => exact .ok
  | error => exact .error
  | get _ ih => exact .get ih
  | set recorded _ ih => exact .set recorded ih
  | schedule child _ ih => exact .schedule (fun index _ => child index) ih
  | send _ ih => exact .send ih
  | receive _ ih => exact .receive ih
  | request states _ ih => exact .request states ih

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
  | send _ ih => exact .send (ih unknown)
  | receive _ ih => exact .receive fun reply => ih reply unknown
  | request states _ ih => exact .request states fun reply => ih reply unknown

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
  | send _ ih => exact .send (ih rest)
  | receive _ ih => exact .receive fun reply => ih reply rest
  | request states _ ih => exact .request states fun reply => ih reply rest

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
  | send _ ih => exact .send (ih handled)
  | receive _ ih => exact .receive fun reply => ih reply handled
  | request states _ ih => exact .request states fun reply => ih reply handled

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

namespace Lynx.Concurrent

attribute [local instance high] Kernel.pidBEq

/-- `Result.Publishes.bind`, through the monad's `bind`. -/
theorem _root_.Lynx.Result.Publishes.bind' {ok : PID → Term → Prop} {self : PID} {β γ : Type}
    {code : Result β} {next : β → Result γ} (first : Result.Publishes ok self none code)
    (rest : ∀ value, Result.Publishes ok self none (next value)) :
    Result.Publishes ok self none (code >>= next) := first.bind rest

/-! ### States -/

/-- A record whose recorded state, if any, `ok` holds of. -/
@[expose] def RecordOk (ok : PID → Term → Prop) (processId : PID) (process : ProcessState) : Prop :=
  ∀ state, process.recorded = some state → ok processId state

/-- Every published state, and every state a record keeps, satisfies `ok`. -/
@[expose] def State.Publishes (ok : PID → Term → Prop) (state : State) : Prop :=
  (∀ processId published, (processId, published) ∈ state.published → ok processId published) ∧
    ∀ processId process, (processId, process) ∈ state.processes → RecordOk ok processId process

/-- Every record, but those of processes `except` holds of, has as many children
as it had at `base`. -/
private def State.Steady (base state : State) (except : PID → Prop) : Prop :=
  ∀ processId process, ¬except processId → (processId, process) ∈ state.processes →
    ∃ before, (processId, before) ∈ base.processes ∧ process.children = before.children

/-- A state reached from `base` that publishes only what `ok` allows and keeps
the children of every record but those of processes `except` holds of. -/
private def State.Kept (state : State) (ok : PID → Term → Prop) (base : State) (except : PID → Prop) : Prop :=
  state.Publishes ok ∧ State.Steady base state except

private theorem State.Kept.refl {ok : PID → Term → Prop} {base : State} (good : base.Publishes ok) (except : PID → Prop) :
    base.Kept ok base except :=
  ⟨good, fun _ process _ mem => ⟨process, mem, rfl⟩⟩

private theorem mem_insertRecord' {β : Type} {processId : PID} {process : β} {record : PID × β}
    {records : List (PID × β)} (mem : record ∈ insertRecord processId process records) :
    record = (processId, process) ∨ record ∈ records := by
  unfold insertRecord at mem
  rw [Kernel.insertSorted_eq] at mem
  rcases mem_insertSorted mem with eq | mem
  · exact .inl eq
  · simp only [Kernel.filter_eq, List.mem_filter] at mem
    exact .inr mem.1

private theorem State.mem_of_record {state : State} {processId : PID} {process : ProcessState}
    (found : state.record processId = some process) : (processId, process) ∈ state.processes := by
  unfold State.record at found
  exact mem_of_lookup found

private theorem State.Kept.process {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (processId : PID) : RecordOk ok processId (state.process processId) := by
  intro recorded found
  unfold State.process at found
  cases record : state.record processId with
  | none => rw [record] at found; simp at found
  | some process =>
    rw [record] at found
    exact good.1.2 processId process (State.mem_of_record record) recorded found

private theorem State.Kept.set {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State}
    (good : state.Kept ok base except)
    {processId : PID} {process : ProcessState} (record : RecordOk ok processId process)
    (children : except processId ∨ ∃ before, (processId, before) ∈ state.processes ∧ process.children = before.children) :
    (state.set processId process).Kept ok base except := by
  refine ⟨⟨good.1.1, fun other found mem => ?_⟩, fun other found excepted mem => ?_⟩
  · rcases mem_insertRecord' mem with eq | mem
    · cases eq; exact record
    · exact good.1.2 other found mem
  · rcases mem_insertRecord' mem with eq | mem
    · cases eq
      rcases children with excepted' | ⟨before, mem', same⟩
      · exact absurd excepted' excepted
      · obtain ⟨first, mem'', same'⟩ := good.2 _ _ excepted mem'
        exact ⟨first, mem'', same.trans same'⟩
    · exact good.2 _ _ excepted mem

private theorem State.Kept.modify {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State}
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

private theorem State.Kept.publish {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    {processId : PID} {published : Term} (allowed : ok processId published) :
    (state.publish processId published).Kept ok base except := by
  refine ⟨⟨fun other found mem => ?_, good.1.2⟩, good.2⟩
  rcases mem_insertRecord' mem with eq | mem
  · cases eq; exact allowed
  · exact good.1.1 other found mem

private theorem State.Kept.remove {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (processId : PID) : (state.remove processId).Kept ok base except := by
  refine ⟨⟨good.1.1, fun other found mem => ?_⟩, fun other found excepted' mem => ?_⟩
  · simp only [State.remove, Kernel.filter_eq, List.mem_filter] at mem
    exact good.1.2 other found mem.1
  · simp only [State.remove, Kernel.filter_eq, List.mem_filter] at mem
    exact good.2 other found excepted' mem.1

/-- Changing neither the records nor the published states. -/
private theorem State.Kept.same {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state state' : State} (good : state.Kept ok base except)
    (processes : state'.processes = state.processes) (published : state'.published = state.published) :
    state'.Kept ok base except := by
  refine ⟨⟨fun processId found mem => ?_, fun processId found mem => ?_⟩, fun processId found excepted mem => ?_⟩
  · rw [published] at mem; exact good.1.1 _ _ mem
  · rw [processes] at mem; exact good.1.2 _ _ mem
  · rw [processes] at mem; exact good.2 _ _ excepted mem

private theorem State.Kept.record {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    {processId : PID} {process : ProcessState} (found : state.record processId = some process) :
    RecordOk ok processId process :=
  good.1.2 _ _ (State.mem_of_record found)

/-- Changing a record keeping its recorded state and its children. -/
private theorem State.Kept.modify' {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    {processId : PID} {change : ProcessState → ProcessState}
    (keeps : ∀ process, (change process).recorded = process.recorded ∧ (change process).children = process.children) :
    (state.modify processId change).Kept ok base except :=
  good.modify (fun process record recorded found => record recorded (by rw [← (keeps process).1]; exact found))
    fun process => (keeps process).2

private theorem State.Kept.fallback {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (source target : PID) (signal : Signal) : (state.fallback source target signal).Kept ok base except := by
  unfold State.fallback
  split <;> first | exact good | exact good.modify' fun _ => ⟨rfl, rfl⟩

private theorem State.Kept.enqueue {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (source target : PID) (signal : Signal) : (state.enqueue source target signal).Kept ok base except := by
  unfold State.enqueue
  split
  · rename_i process found
    split
    · exact good.set (fun recorded found' => good.record found recorded found')
        (.inr ⟨process, State.mem_of_record found, rfl⟩)
    · exact good.fallback _ _ _
  · exact good.fallback _ _ _

private theorem State.Kept.unpark {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (processId : PID) : (state.unpark processId).Kept ok base except := by
  unfold State.unpark
  split
  · refine State.Kept.enqueue ?_ _ _ _
    exact good.modify' fun _ => ⟨rfl, rfl⟩
  · exact good

private theorem State.Kept.send {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (source target : PID) (signal : Signal) : (state.send source target signal).Kept ok base except := by
  unfold State.send
  split
  · split
    · exact (good.unpark _).enqueue _ _ _
    · exact good.enqueue _ _ _
  · exact good.enqueue _ _ _

private theorem State.Kept.linkExit {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (processId target : PID) (reason : Term) : (state.linkExit processId target reason).Kept ok base except := by
  unfold State.linkExit
  split
  · exact good.modify' fun _ => ⟨rfl, rfl⟩
  · exact good.send _ _ _

private theorem State.Kept.append {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (processId : PID) (message : Term) : (state.append processId message).Kept ok base except :=
  good.modify' fun _ => ⟨rfl, rfl⟩

private theorem State.Kept.allocate {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (processId : PID) : (state.allocate processId).2.Kept ok base except :=
  good.modify' fun _ => ⟨rfl, rfl⟩

private theorem foldl_preserves {γ : Type} {P : State → Prop} {f : State → γ → State}
    (preserves : ∀ state item, P state → P (f state item)) :
    ∀ (items : List γ) (state : State), P state → P (items.foldl f state)
  | [], _, holds => holds
  | item :: rest, state, holds => foldl_preserves preserves rest _ (preserves state item holds)

private theorem State.Kept.terminate {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (processId : PID) (reason : Term) (excepted : except processId) :
    (state.terminate processId reason).Kept ok base except := by
  unfold State.terminate
  simp only [Kernel.foldl_eq]
  refine foldl_preserves (P := (·.Kept ok base except)) (fun state target holds => ?_) _ _ ?_
  · split
    · refine State.Kept.linkExit ?_ _ _ _
      exact holds.modify' fun _ => ⟨rfl, rfl⟩
    · exact holds
  · exact (good.same rfl rfl).set (fun recorded found => good.process processId recorded found) (.inl excepted)

private theorem State.Kept.answer {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (processId : PID) (entry : Entry) : (state.answer processId entry).Kept ok base except := by
  unfold State.answer
  split <;> first | exact good | exact good.send _ _ _

private theorem State.Kept.phases {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (processId : PID) {next : State} (mem : next ∈ state.phases processId) : next.Kept ok base except := by
  unfold State.phases at mem
  simp only [Kernel.append_eq, Kernel.filterMap_eq, List.mem_append, List.mem_filterMap] at mem
  rcases mem with ⟨target, -, phase⟩ | mem
  · unfold State.linkPhase at phase
    split at phase
    · rename_i process found
      split at phase
      · split at phase
        · cases phase
          refine State.Kept.linkExit ?_ _ _ _
          exact good.set (fun recorded found' => good.record found recorded found')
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
            refine State.Kept.send ?_ _ _ _
            exact good.set (fun recorded found' => good.record found recorded found')
              (.inr ⟨process, State.mem_of_record found, rfl⟩)
          · split at phased
            · cases phased
              refine State.Kept.answer ?_ _ _
              exact good.set (fun recorded found' => good.record found recorded found')
                (.inr ⟨process, State.mem_of_record found, rfl⟩)
            · cases phased
        · cases phased
      · cases phased
    · cases mem

private theorem State.Kept.normalize {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State}
    (good : state.Kept ok base except) : state.normalize.Kept ok base except := by
  have source : ∀ processId process, (processId, process) ∈ state.normalize.processes →
      ∃ before, (processId, before) ∈ state.processes ∧ process.children = before.children ∧
        (process.recorded = before.recorded ∨ process.recorded = none) := by
    intro processId process mem
    simp only [State.normalize, Kernel.filterMap_eq, List.mem_filterMap] at mem
    obtain ⟨⟨other, record⟩, mem, kept⟩ := mem
    cases keeps : state.keepsRecord other record
    · simp only [keeps, Bool.cond_false] at kept
      cases finished : (state.normalizeRecord other record).finished
      · simp only [finished, Bool.cond_false, Option.some.injEq, Prod.mk.injEq] at kept
        obtain ⟨rfl, rfl⟩ := kept
        refine ⟨record, mem, ?_, ?_⟩
        · unfold State.normalizeRecord; split <;> rfl
        · unfold State.normalizeRecord; split
          · exact .inr rfl
          · exact .inl rfl
      · simp [finished] at kept
    · simp only [keeps, Bool.cond_true, Option.some.injEq, Prod.mk.injEq] at kept
      obtain ⟨rfl, rfl⟩ := kept
      exact ⟨_, mem, rfl, .inl rfl⟩
  refine ⟨⟨good.1.1, fun processId process mem recorded found => ?_⟩, fun processId process excepted mem => ?_⟩
  · obtain ⟨before, mem, -, same⟩ := source processId process mem
    rcases same with same | same
    · exact good.1.2 _ _ mem recorded (same ▸ found)
    · rw [same] at found; cases found
  · obtain ⟨before, mem, children, -⟩ := source processId process mem
    obtain ⟨first, mem', children'⟩ := good.2 _ _ excepted mem
    exact ⟨first, mem', children.trans children'⟩

private theorem State.Kept.allocated {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    {processId : PID} {reference : List Nat} {next : State}
    (allocated : state.allocate processId = (reference, next)) : next.Kept ok base except := by
  have := good.allocate processId
  rw [allocated] at this
  exact this

/-- Keep a record's recorded state when replacing it with one built from it. -/
private theorem State.Kept.setFrom {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    {processId : PID} {process : ProcessState} (same : process.recorded = (state.process processId).recorded)
    (children : except processId ∨ ∃ before, (processId, before) ∈ state.processes ∧ process.children = before.children) :
    (state.set processId process).Kept ok base except :=
  good.set (fun recorded found => good.process processId recorded (same ▸ found)) children

private theorem State.Kept.withTimers {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (timers : List Timer) : ({ state with timers }).Kept ok base except := good.same rfl rfl

private theorem State.Kept.withCanceled {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (timers : List Timer) : ({ state with timers, timerCanceled := true }).Kept ok base except := good.same rfl rfl

private theorem State.Kept.withPersistent {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (persistent : PersistentTerms) : ({ state with persistent }).Kept ok base except := good.same rfl rfl

private theorem State.Kept.setEmpty {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    {processId : PID} (excepted : except processId) : (state.set processId {}).Kept ok base except :=
  good.set (fun _ found => by cases found) (.inl excepted)

/-- An answer whose state, if any, keeps every published and recorded state
`ok`, and whose computation, if any, publishes only what `ok` allows. -/
private def Answer.Kept {β : Type} (ok : PID → Term → Prop) (base : State) (except : PID → Prop) (processId : PID)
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
    | refine State.Kept.modify' ?_ (fun _ => ⟨rfl, rfl⟩)
    | refine State.Kept.allocate ?_ _
    | refine State.Kept.setFrom ?_ rfl (.inl ‹_›)
    | refine State.Kept.setEmpty ?_ ‹_›
    | refine State.Kept.send ?_ _ _ _
    | refine State.Kept.enqueue ?_ _ _ _
    | refine State.Kept.unpark ?_ _
    | refine State.Kept.linkExit ?_ _ _ _
    | refine State.Kept.append ?_ _ _
    | refine State.Kept.answer ?_ _ _
    | split
    | simp only [Answer.Kept]))

private theorem State.Kept.spawnWith {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (processId : PID) (options : SpawnOptions) (parent : except processId)
    (child : except (Kernel.append processId [(state.process processId).children + 1])) :
    (state.spawnWith processId options).2.Kept ok base except := by
  unfold State.spawnWith
  dsimp only
  publishes

private theorem State.Kept.store {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    {processId : PID} {env : Environment} (recorded : ∀ state, env.recorded = some state → ok processId state) :
    (state.store processId env).Kept ok base except :=
  good.modify (fun _ _ => recorded) fun _ => rfl

private theorem State.Kept.exitSignal {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (target source : PID) (reason : Term) (linked normalKills : Bool) :
    (state.exitSignal target source reason linked normalKills).1.Kept ok base except := by
  unfold State.exitSignal
  dsimp only
  have changed : State.Kept (if linked then state.modify target fun process =>
      { process with links := Kernel.filter (·.1 != source) process.links } else state) ok base except := by
    split
    · exact good.modify' fun _ => ⟨rfl, rfl⟩
    · exact good
  split
  · exact good
  · split
    · exact changed
    · split
      · exact changed.append _ _
      · split <;> exact changed

private theorem State.Kept.handle {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (processId : PID) (waiting : Option Wait) (entry : Entry) :
    (state.handle processId waiting entry).1.Kept ok base except := by
  unfold State.handle
  dsimp only
  split
  case h_3 => exact good.exitSignal _ _ _ _ _
  all_goals publishes

private theorem State.Kept.fire {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    (timer : Timer) : (state.fire timer).Kept ok base except := by
  unfold State.fire
  exact (good.withTimers _).enqueue _ _ _

private theorem State.Kept.commit {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except) :
    state.commit.Kept ok base except := by
  unfold State.commit
  split
  · exact good.same rfl rfl
  · exact good

private theorem State.Kept.publishRecorded {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    {processId : PID} {recorded : Option Term} (allowed : ∀ state, recorded = some state → ok processId state) :
    (state.publishRecorded processId recorded).Kept ok base except := by
  unfold State.publishRecorded
  split
  · exact good.publish (allowed _ rfl)
  · exact good

private theorem State.Kept.stage {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    {β : Type} {processId : PID} {key : Term} {value : Option Term} {next : Term → Result β} {reply : Term}
    {count : Option Nat} (code : ∀ reply, Result.Publishes ok processId count (next reply)) :
    (state.stage processId key value next reply).Kept ok base except processId count := by
  unfold State.stage
  exact ⟨(good.unpark processId).withPersistent _, .request (fun _ states => by cases states) fun _ => code _⟩

private theorem State.Kept.request {ok : PID → Term → Prop} {base : State} {except : PID → Prop} {state : State} (good : state.Kept ok base except)
    {β : Type} {processId : PID} {next : Term → Result β} {query : Request}
    (allowed : ∀ state, query.states state → ok processId state)
    {count : Option Nat} (code : ∀ reply, Result.Publishes ok processId count (next reply)) :
    (state.request processId next query).Kept ok base except processId count := by
  cases query with
  | publish published check =>
    exact good.publish (allowed _ rfl)
  | record recorded =>
    exact good.modify (fun _ _ state found => by cases found; exact allowed _ rfl) fun _ => rfl
  | demonitor reference flush =>
    unfold State.request
    dsimp only
    split
    · refine ⟨?_, .receive fun reply => code _⟩
      publishes
    · publishes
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
          · exact good.stage code
      · exact good.stage code
  | persistentErase key =>
    unfold State.request
    dsimp only
    split
    · trivial
    · split
      · exact good.stage code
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
    · exact (good.allocate processId).withTimers _
    · exact good.allocate processId
  | cancelTimer reference =>
    unfold State.request
    dsimp only
    split
    · exact (good.withCanceled _).modify' fun _ => ⟨rfl, rfl⟩
    · exact good
  | _ =>
    unfold State.request
    dsimp only
    publishes

/-! ### Runs -/

private theorem mem_insertRecord_same {β : Type} {processId : PID} {process before : β}
    {records : List (PID × β)} (mem : (processId, before) ∈ insertRecord processId process records) :
    before = process := by
  unfold insertRecord at mem
  rw [Kernel.insertSorted_eq] at mem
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
theorem State.Publishes.recorded {ok : PID → Term → Prop} {state : State} (good : state.Publishes ok)
    {processId : PID} {recorded : Term} (found : (state.process processId).recorded = some recorded) :
    ok processId recorded :=
  (State.Kept.refl good fun _ => False).process processId recorded found

/-- A task whose code, and whatever it waits to continue with, publishes only
what `ok` allows, having spawned `count` children if known. -/
private def Task.Publishes {α : Type} (ok : PID → Term → Prop) (processId : PID) (count : Option Nat) (task : Task α) :
    Prop :=
  Result.Publishes ok processId count task.computation ∧
    ∀ wait next, task.wait = some (wait, next) → ∀ reply, Result.Publishes ok processId count (next reply)

/-- A task that publishes only what `ok` allows, with as many children as its
record says, if it counts them. -/
private def Task.Counted {α : Type} (ok : PID → Term → Prop) (state : State) (entry : PID × Task α) : Prop :=
  ∃ count, Task.Publishes ok entry.1 count entry.2 ∧
    ∀ spawned, count = some spawned → ∀ process, (entry.1, process) ∈ state.processes → process.children = spawned

/-- A transition of a process from `state` that publishes only what `ok`
allows, keeping the children of every record but the process's and its next
child's, and whose tasks count their children. -/
private def Transition.Publishes {α : Type} (ok : PID → Term → Prop) (state : State) (processId : PID)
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
state `ok`, which a run reaches with the given time elapsed. -/
private def Config.Publishes {α : Type} (ok : PID → Term → Prop) (elapsed : PID → Nat → Nat) (config : Config α) : Prop :=
  config.Within elapsed ∧ config.Fresh ∧ match config with
  | .start env computation _ =>
      Result.Publishes ok env.currentPid (some 0) computation ∧ StartsAs env.currentPid computation ∧
        ∀ state, env.recorded = some state → ok env.currentPid state
  | .running state tasks _ _ => state.Publishes ok ∧ ∀ entry ∈ tasks, Task.Counted ok state entry

private theorem Task.publishes_returned {α γ : Type} {ok : PID → Term → Prop} {state : State} (good : state.Publishes ok)
    (finish : Except Exception γ → Option (Except Exception α)) (event : Event) (processId : PID)
    (reason : Term) (result : Except Exception γ) :
    (Task.returned finish event state processId reason result).Publishes ok state processId := by
  refine ⟨fun other => other = processId, fun _ same => .inl same, ?_, by simp [Task.returned, Task.ended]⟩
  show ((state.terminate processId reason).publishRecorded processId (state.process processId).recorded).Kept
    ok state fun other => other = processId
  exact ((State.Kept.refl good fun other => other = processId).terminate processId reason rfl).publishRecorded
    ((State.Kept.refl good fun other => other = processId).process processId)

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
private theorem spawnWith_children {ok : PID → Term → Prop} {state : State} (good : state.Publishes ok)
    (processId : PID) (options : SpawnOptions) {process : ProcessState}
    (mem : (processId, process) ∈ (state.spawnWith processId options).2.processes) :
    process.children = (state.process processId).children + 1 := by
  have first : (state.set processId { state.process processId with
      children := (state.process processId).children + 1 }).Publishes ok :=
    (State.Kept.setFrom (State.Kept.refl good fun _ => True) (processId := processId)
      (process := { state.process processId with children := (state.process processId).children + 1 })
      rfl (.inl trivial)).1
  have base := State.Kept.refl first fun other => other = Kernel.append processId [(state.process processId).children + 1]
  have kept : (state.spawnWith processId options).2.Kept ok (state.set processId { state.process processId with
      children := (state.process processId).children + 1 })
      (fun other => other = Kernel.append processId [(state.process processId).children + 1]) := by
    unfold State.spawnWith
    dsimp only
    have empty := base.setEmpty (processId := Kernel.append processId [(state.process processId).children + 1]) rfl
    publishes
  have differ : processId ≠ Kernel.append processId [(state.process processId).children + 1] := by
    rw [Kernel.append_eq]; intro same; have := congrArg List.length same; simp at this
  obtain ⟨before, mem', same⟩ := kept.2 _ _ differ mem
  rw [mem_insertRecord_same mem'] at same
  exact same

/-- A step keeping the process with the same code count, to a state kept with no exception. -/
private theorem Transition.publishes_proceed {α β : Type} {ok : PID → Term → Prop} {state next : State}
    (sorted : state.Sorted) {processId : PID} {count : Option Nat}
    (counted : ∀ spawned, count = some spawned → (state.process processId).children = spawned)
    (kept : next.Kept ok state fun _ => False) (event : Event) {code : Result β}
    (publishes : Result.Publishes ok processId count code) (finish : Except Exception β → Option (Except Exception α)) :
    Transition.Publishes ok state processId
      ({ event, state := next, tasks := [(processId, ⟨code, finish, none⟩)] } : Transition α) := by
  refine ⟨fun _ => False, fun _ excepted => excepted.elim, kept, ?_⟩
  simp only [List.mem_singleton]
  rintro entry rfl
  exact ⟨count, ⟨publishes, by simp⟩, counted_of_steady sorted kept.2 id counted⟩

private theorem Task.publishes_own {α : Type} {ok : PID → Term → Prop} {state : State} (good : state.Publishes ok)
    (sorted : state.Sorted) {processId : PID} {task : Task α} {count : Option Nat}
    (code : Task.Publishes ok processId count task)
    (counted : ∀ spawned, count = some spawned → (state.process processId).children = spawned)
    {transition : Transition α} (mem : transition ∈ task.own state processId) :
    transition.Publishes ok state processId := by
  obtain ⟨computation, finish, wait⟩ := task
  cases wait with
  | some => simp [Task.own] at mem
  | none =>
  obtain ⟨code, -⟩ := code
  simp only at code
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
    simp only [Task.own, List.mem_singleton] at mem; subst mem
    exact Transition.publishes_proceed sorted counted steady _ (next (state.view processId) rfl (steady.process processId)) _
  | set recorded next =>
    simp only [Task.own, List.mem_singleton] at mem; subst mem
    exact Transition.publishes_proceed sorted counted (steady.store recorded) _ next _
  | schedule child next =>
    simp only [Task.own, List.mem_singleton] at mem; subst mem
    let childPid := Kernel.append processId [(state.process processId).children + 1]
    refine ⟨fun other => other = processId ∨ other = childPid, fun _ excepted => excepted,
      (State.Kept.refl good _).spawnWith processId _ (.inl rfl) (.inr rfl), ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro entry (rfl | rfl)
    · refine ⟨count.map (· + 1), ⟨next _, by simp⟩, fun spawned found process mem => ?_⟩
      rw [spawnWith_children good processId _ mem]
      cases count with
      | none => cases found
      | some count =>
        simp only [Option.map_some, Option.some.injEq] at found
        rw [counted _ rfl, found]
    · refine ⟨none, ⟨?_, by simp [Task.child]⟩, fun _ found => by cases found⟩
      simp only [State.spawnWith, Task.child, Kernel.append_eq]
      exact child _ fun spawned found => by rw [counted _ found]
  | send next =>
    simp only [Task.own, List.mem_singleton] at mem; subst mem
    exact Transition.publishes_proceed sorted counted (steady.send _ _ _) _ next _
  | receive next =>
    simp only [Task.own] at mem
    split at mem
    · simp only [List.mem_singleton] at mem; subst mem
      refine Transition.publishes_proceed sorted counted ?_ _ (next _) _
      exact steady.modify' fun _ => ⟨rfl, rfl⟩
    · split at mem
      · simp at mem
      · split at mem
        · simp at mem
        · simp only [List.mem_singleton] at mem; subst mem
          exact Transition.publishes_proceed sorted counted steady _ (next _) _
  | request states next =>
    rename_i query continuation
    have answered := steady.request (processId := processId) (next := continuation) (query := query) states next
    simp only [Task.own] at mem
    split at mem
    · rename_i value state' answer
      rw [answer] at answered
      simp only [List.mem_singleton] at mem; subst mem
      exact Transition.publishes_proceed sorted counted answered _ (next _) _
    · rename_i computation' state' answer
      rw [answer] at answered
      simp only [List.mem_singleton] at mem; subst mem
      exact Transition.publishes_proceed sorted counted answered.1 _ answered.2 _
    · rename_i wait state' answer
      rw [answer] at answered
      simp only [List.mem_singleton] at mem; subst mem
      refine ⟨fun _ => False, fun _ excepted => excepted.elim, answered, ?_⟩
      simp only [List.mem_singleton]
      rintro entry rfl
      refine ⟨count, ⟨.request states next, ?_⟩, counted_of_steady sorted answered.2 id counted⟩
      simp only [Option.some.injEq, Prod.mk.injEq]
      rintro _ _ ⟨rfl, rfl⟩
      exact next
    · simp at mem

private theorem Task.publishes_handle {α : Type} {ok : PID → Term → Prop} {state : State} (good : state.Publishes ok)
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
      ((State.Kept.refl good except).setFrom (process := { state.process processId with queue := rest }) rfl
        (.inr ⟨_, present, rfl⟩)).handle processId _ entry
    split at mem
    · simp only [List.mem_singleton] at mem; subst mem
      exact ⟨fun other => other = processId, fun _ same => .inl same,
        (handled _).terminate _ _ rfl, by simp [Task.ended]⟩
    · split at mem
      · simp only [List.mem_singleton] at mem; subst mem
        refine ⟨fun _ => False, fun _ excepted => excepted.elim, handled _, ?_⟩
        simp only [List.mem_singleton]
        rintro entry rfl
        exact ⟨count, ⟨code.2 _ _ rfl _, by simp⟩, counted_of_steady sorted (handled fun _ => False).2 id counted⟩
      · simp only [List.mem_singleton] at mem; subst mem
        refine ⟨fun _ => False, fun _ excepted => excepted.elim, handled _, ?_⟩
        simp only [List.mem_singleton]
        rintro entry rfl
        exact ⟨count, code, counted_of_steady sorted (handled fun _ => False).2 id counted⟩

private theorem Task.publishes_choices {α : Type} {ok : PID → Term → Prop} {state : State}
    (good : state.Publishes ok) (sorted : state.Sorted) {processId : PID} {task : Task α} {count : Option Nat}
    (code : Task.Publishes ok processId count task)
    (counted : ∀ spawned, count = some spawned → (state.process processId).children = spawned)
    {transition : Transition α} (mem : transition ∈ task.choices state processId) :
    transition.Publishes ok state processId := by
  unfold Task.choices at mem
  split at mem
  · simp only [Kernel.map_eq, List.mem_map] at mem
    obtain ⟨value, -, rfl⟩ := mem
    exact Transition.publishes_proceed sorted counted (State.Kept.refl good _) _ (code.2 _ _ rfl value) _
  · simp at mem

private theorem Task.publishes_transitions {α : Type} {ok : PID → Term → Prop} {state : State}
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
private theorem Task.Counted.steady {α : Type} {ok : PID → Term → Prop} {state next : State} {except : PID → Prop}
    {entry : PID × Task α} (counted : Task.Counted ok state entry) (steady : State.Steady state next except)
    (kept : ¬except entry.1) : Task.Counted ok next entry := by
  obtain ⟨count, code, children⟩ := counted
  refine ⟨count, code, fun spawned found process mem => ?_⟩
  obtain ⟨before, mem', same⟩ := steady _ _ kept mem
  rw [same]; exact children _ found _ mem'

private theorem Task.Counted.normalize {α : Type} {ok : PID → Term → Prop} {state : State}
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
private theorem Config.publishes_step {α : Type} {ok : PID → Term → Prop} {elapsed : PID → Nat → Nat}
    {first next : Config α} {event : Event}
    (good : first.Publishes ok elapsed) (step : Step first event next) : next.Publishes ok elapsed := by
  obtain ⟨within, fresh, good⟩ := good
  refine ⟨Config.Within.step within step, Config.Fresh.step within fresh step, ?_⟩
  unfold Step Config.successors at step
  cases first with
  | start env computation elapsed' =>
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
      | schedule | send | receive | request =>
        simp only [isRequest, ite_true, List.mem_singleton, Prod.mk.injEq] at step
        obtain ⟨-, rfl⟩ := step
        refine ⟨⟨fun _ _ mem => (by cases mem), fun processId process mem => ?_⟩, ?_⟩
        · simp only [State.initial, List.mem_singleton, Prod.mk.injEq] at mem
          obtain ⟨rfl, rfl⟩ := mem
          exact recorded
        · simp only [List.mem_singleton]
          rintro entry rfl
          refine ⟨some 0, ⟨by constructor <;> assumption, by simp [Task.root]⟩, fun spawned found process mem => ?_⟩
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
      ⟨timer, -, eq⟩) | ⟨update, -, eq⟩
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
        · exact fresh.2.2 (processId, task) (by simp) entry inside _ (Nat.lt_succ_self _)
            (same ▸ List.prefix_refl _)
      unfold Transition.apply
      by_cases exhausted : transition.exhausted = true
      · rw [ite_eq_left exhausted]
        exact ⟨⟨fun _ _ mem => (by cases mem), fun _ _ mem => (by cases mem)⟩, by simp⟩
      · rw [ite_eq_right exhausted]
        refine ⟨kept.normalize.1, fun entry mem' => ?_⟩
        simp only [Kernel.append_eq, List.mem_append] at mem'
        rcases mem' with (mem' | mem') | mem'
        · exact ((codes entry (by simp [mem'])).steady kept.2 (others entry (by simp [mem']))).normalize
        · exact (entries entry mem').normalize
        · exact ((codes entry (by simp [mem'])).steady kept.2 (others entry (by simp [mem']))).normalize
    · cases eq
      exact steadyTasks _ ((State.Kept.refl good _).phases processId phase)
    · split at unparked
      · simp only [Option.map_eq_some_iff] at unparked
        obtain ⟨-, -, eq⟩ := unparked
        cases eq
        exact steadyTasks _ ((State.Kept.refl good _).unpark processId)
      · cases unparked
    · cases eq
      exact steadyTasks _ ((State.Kept.refl good _).fire timer)
    · cases eq
      exact steadyTasks _ (State.Kept.refl good _).commit

/-- Every run from code that publishes only what `ok` allows keeps every
recorded and published state `ok`. -/
theorem Run.publishes {α : Type} {ok : PID → Term → Prop} {env : Environment} {computation : Result α}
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
inductive _root_.Lynx.Result.Childless (ok : PID → Term → Prop) (self : PID) : {β : Type} → Result β → Prop where
  | ok {β : Type} {value : β} : Result.Childless ok self (.ok value)
  | error {β : Type} {exception : Exception} : Result.Childless ok self (.error (α := β) exception)
  | get (next : ∀ env : Environment, env.currentPid = self → (∀ state, env.recorded = some state → ok self state) →
      Result.Childless ok self (continuation env)) :
      Result.Childless ok self (.get continuation)
  | set (recorded : ∀ state, env.recorded = some state → ok self state)
      (next : Result.Childless ok self continuation) :
      Result.Childless ok self (.set env continuation)
  | send (next : Result.Childless ok self continuation) :
      Result.Childless ok self (.send destination message continuation)
  | receive (next : ∀ reply, Result.Childless ok self (continuation reply)) :
      Result.Childless ok self (.receive timeout select continuation)
  | request (states : ∀ state, query.states state → ok self state)
      (next : ∀ reply, Result.Childless ok self (continuation reply)) :
      Result.Childless ok self (.request query continuation)

end Lynx.Concurrent

namespace Lynx.Result.Childless

open Lynx.Concurrent

variable {ok : PID → Term → Prop} {self : PID}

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
  | send _ ih => exact .send (ih rest)
  | receive _ ih => exact .receive fun reply => ih reply rest
  | request states _ ih => exact .request states fun reply => ih reply rest

theorem bind {β γ : Type} {code : Result β} (childless : Result.Childless ok self code)
    {next : β → Result γ} (rest : ∀ value, Result.Childless ok self (next value)) :
    Result.Childless ok self (code >>= next) := by
  induction childless with
  | ok => exact rest _
  | error => exact .error
  | get _ ih => exact .get fun env pid recorded => ih env pid recorded rest
  | set recorded _ ih => exact .set recorded (ih rest)
  | send _ ih => exact .send (ih rest)
  | receive _ ih => exact .receive fun reply => ih reply rest
  | request states _ ih => exact .request states fun reply => ih reply rest

end Lynx.Result.Childless
