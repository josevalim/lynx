module

public import Lynx.Concurrent.Publishes
import all Lynx.Concurrent.Publishes
import all Lynx.Concurrent.Sleep
import all Lynx.Concurrent.Diamond

public section

/-! What each process does, as the events of its own code, along every run,
when its code says so (`Always.Traced`): every event a process's code takes
satisfies a guarantee of the history of the process's own events before it
(`Guarantee.Valid`), and every message a process receives was delivered by an
earlier event of the run (`Causal`). Guarantees about one process thus only
read what that process did, and facts relating processes follow from the
messages between them. -/

namespace Lynx.Concurrent.Always

open Lynx.Concurrent.Kernel

open Lynx

attribute [local instance high] Kernel.pidBEq

/-! ### Own histories -/

/-- Whether a request is `Request.persistentAwait`, which a process takes as
a step of its own only to wait for a staged update to become visible. -/
@[expose] def _root_.Lynx.Request.isPersistentAwait : Request → Bool
  | .persistentAwait => true
  | _ => false

/-- The events a step contributes to the history of `self`'s own code, oldest
first: what its code sent, received, spawned and requested, with the reply. A
monitor taken with the send after it (`Event.monitorSend`) is the request and
the send. Reading or writing the environment, waiting, waiting for a staged
update, handling signals, and ending contribute none. -/
@[expose] def _root_.Lynx.Concurrent.Event.own (self : PID) : Event → List Event
  | .send sender receiver message =>
    if sender == self then [.send sender receiver message] else []
  | .monitorSend sender receiver alias reference message =>
    if sender == self then
      [.request sender (.monitor receiver alias) (some reference), .send sender receiver message]
    else []
  | .receive receiver sender message =>
    if receiver == self then [.receive receiver sender message] else []
  | .timeout processId => if processId == self then [.timeout processId] else []
  | .spawn parent child => if parent == self then [.spawn parent child] else []
  | .request processId query (some reply) =>
    if processId == self && !query.isPersistentAwait then [.request processId query (some reply)] else []
  | _ => []

/-- A process's own history, most recent first, after an event. -/
@[expose] def ownAfter (self : PID) (event : Event) (history : List Event) : List Event :=
  (event.own self).reverse ++ history

/-- The history of `self`'s own code in a history of a run, both most recent
first. -/
@[expose] def ownHistory (self : PID) : List Event → List Event
  | [] => []
  | event :: past => ownAfter self event (ownHistory self past)

/-- What every process guarantees of the events of its own code, given its own
history before each (`holds`), and what it carries from one turn of a loop to
the next (`iterates`), given its own history up to the turn's start. -/
structure Guarantee where
  holds : PID → List Event → Event → Prop
  iterates : PID → List Event → Term → Prop

/-- Events, oldest first, each satisfying `g` at the own history before it,
starting from `history`. -/
@[expose] def Guarantee.Holds (g : Guarantee) (self : PID) : List Event → List Event → Prop
  | _, [] => True
  | history, event :: events => g.holds self history event ∧ g.Holds self (event :: history) events

/-- An own history, most recent first, whose every event satisfied `g` at the
own history before it. -/
@[expose] def Guarantee.Valid (g : Guarantee) (self : PID) : List Event → Prop
  | [] => True
  | event :: history => g.holds self history event ∧ g.Valid self history

/-- Whether a process may go on from a request without an event of its own
replying to it: it waits for the reply, which handling a signal or choosing
resumes it with, or continues without one, once a staged update is visible
or as it runs out of steps. Every other request is answered at once, by its
event. -/
@[expose] def _root_.Lynx.Request.defers : Request → Bool
  | .demonitor .. | .exit .. | .trapExit _ | .alive _ | .processInfo _ | .persistentPut .. | .persistentErase _
  | .persistentAwait | .choose _ => true
  | _ => false

/-- Code that publishes only what `ok` allows, as `Result.Publishes` does, and
whose every event satisfies `g` at the own history before it, given that its
own history so far is `history`, most recent first. Receives may assume the
messages they select are ones `ok` allows. Its children start with no history. -/
inductive Traced (ok : Allowed) (g : Guarantee) :
    (self : PID) → (count : Option Nat) → (history : List Event) → {β : Type} → Result β → Prop where
  | ok {self : PID} {count : Option Nat} {history : List Event} {β : Type} {value : β} :
      Always.Traced ok g self count history (.ok value)
  | error {self : PID} {count : Option Nat} {history : List Event} {β : Type} {exception : Exception} :
      Always.Traced ok g self count history (.error (α := β) exception)
  | get (next : ∀ env : Environment, env.currentPid = self → (∀ state, env.recorded = some state → ok self state) →
      Always.Traced ok g self count history (continuation env)) :
      Always.Traced ok g self count history (.get continuation)
  | set (recorded : ∀ state, env.recorded = some state → ok self state)
      (next : Always.Traced ok g self count history continuation) :
      Always.Traced ok g self count history (.set env continuation)
  | schedule (child : ∀ index, (∀ spawned, count = some spawned → index = spawned + 1) →
        Always.Traced ok g (self ++ [index]) none [] spawned)
      (guarantee : ∀ pid, g.holds self history (.spawn self pid))
      (next : ∀ pid, Always.Traced ok g self (count.map (· + 1)) (.spawn self pid :: history) (continuation pid)) :
      Always.Traced ok g self count history (.schedule options spawned continuation)
  | send (sent : ok.receives destination message)
      (guarantee : g.holds self history (.send self destination message))
      (next : Always.Traced ok g self count (.send self destination message :: history) continuation) :
      Always.Traced ok g self count history (.send destination message continuation)
  | receive {self : PID} {count : Option Nat} {history : List Event} {β γ : Type}
      {timeout : ReceiveTimeout} {select : Environment → Sender → Term → Option γ}
      {continuation : Option γ → Result β}
      (guarantee : ∀ sender message, ok.receives self message → g.holds self history (.receive self sender message))
      (next : ∀ env sender message value, env.currentPid = self → ok.receives self message →
        select env sender message = some value →
        Always.Traced ok g self count (.receive self sender message :: history) (continuation (some value)))
      (timeoutGuarantee : g.holds self history (.timeout self))
      (timedOut : Always.Traced ok g self count (.timeout self :: history) (continuation none)) :
      Always.Traced ok g self count history (.receive timeout select continuation)
  | request (states : ∀ state, query.states state → ok self state)
      (messages : ∀ target message, query.messages self target message → ok.receives target message)
      (unlooped : ∀ fuel argument, query ≠ .iterate fuel argument)
      (guarantee : ∀ reply, query.replies reply → g.Holds self history ((Event.request self query (some reply)).own self))
      (next : ∀ reply history', query.replies reply → (history' = history ∧ query.defers ∨
          history' = ownAfter self (.request self query (some reply)) history) →
        Always.Traced ok g self count history' (continuation reply)) :
      Always.Traced ok g self count history (.request query continuation)
  /-- A turn of a loop carries what `g` allows of the own history up to its
  start, and the loop goes on from anything it allows: once the loop starts,
  its later turns go on with the continuation of the first. -/
  | iterate (unknown : count = none)
      (guarantee : g.holds self history (.request self (.iterate fuel argument) (some argument)))
      (carried : g.iterates self (.request self (.iterate fuel argument) (some argument) :: history) argument)
      (next : ∀ argument' history', g.iterates self history' argument' →
        Always.Traced ok g self none history' (continuation argument')) :
      Always.Traced ok g self count history (.request (.iterate fuel argument) continuation)

/-- Binding traced code to continuations that are traced from any history the
code returns at. -/
theorem Traced.bind {ok : Allowed} {g : Guarantee} {self : PID} {β γ : Type}
    {history : List Event} {code : Result β} {next : β → Result γ}
    (first : Always.Traced ok g self none history code)
    (rest : ∀ (value : β) (history' : List Event), Always.Traced ok g self none history' (next value)) :
    Always.Traced ok g self none history (Result.bind code next) := by
  generalize unknown : (none : Option Nat) = known at first
  induction first with
  | ok => subst unknown; exact rest _ _
  | error => exact .error
  | get _ ih => exact .get fun env pid recorded => ih env pid recorded rest unknown
  | set recorded _ ih => exact .set recorded (ih rest unknown)
  | schedule child guarantee _ _ ih =>
    subst unknown
    exact .schedule child guarantee fun pid => ih pid rest rfl
  | send sent guarantee _ ih => exact .send sent guarantee (ih rest unknown)
  | receive guarantee _ timeoutGuarantee _ ih ihTimeout =>
    exact .receive guarantee (fun env sender message value pid allowed selected =>
      ih env sender message value pid allowed selected rest unknown) timeoutGuarantee (ihTimeout rest unknown)
  | request states messages unlooped guarantee _ ih =>
    exact .request states messages unlooped guarantee fun reply history' replies same => ih reply history' replies same rest unknown
  | iterate isNone guarantee carried _ ih =>
    exact .iterate isNone guarantee carried fun argument history' allowed => ih argument history' allowed rest rfl

end Lynx.Concurrent.Always

namespace Lynx.Concurrent.Always

open Lynx.Concurrent.Kernel

open Lynx

attribute [local instance high] Kernel.pidBEq

/-! ### Causality -/

/-- What an event delivers to a process: what it sends, directly, with a
monitor, or as a request answered at once does (`Request.messages`), as every
request that sends is (`State.request_sends_reply`). -/
@[expose] def _root_.Lynx.Concurrent.Event.Delivers : Event → PID → Term → Prop
  | .send _ receiver message, target, delivered => receiver = target ∧ message = delivered
  | .monitorSend _ receiver _ _ message, target, delivered => receiver = target ∧ message = delivered
  | .request processId query (some _), target, delivered => query.messages processId target delivered
  | _, _, _ => False

/-- A message an event of a history delivered to a process, or an `EXIT` or
`DOWN` message, which the runtime makes. -/
@[expose] def Sent (past : List Event) (target : PID) (message : Term) : Prop :=
  (∃ source reason, message = .tuple #[.atom "EXIT", .pid source, reason]) ∨
  (∃ reference source reason,
    message = .tuple #[.atom "DOWN", .reference reference, .atom "process", .pid source, reason]) ∨
  ∃ event ∈ past, event.Delivers target message

theorem Sent.cons {past : List Event} {target : PID} {message : Term} (sent : Sent past target message)
    (event : Event) : Sent (event :: past) target message := by
  rcases sent with exit | down | ⟨found, mem, delivers⟩
  · exact .inl exit
  · exact .inr (.inl down)
  · exact .inr (.inr ⟨found, .tail _ mem, delivers⟩)

/-- What `ok` allows, of messages also delivered by an event of a history. -/
private def _root_.Lynx.Concurrent.Allowed.sentIn (ok : Allowed) (past : List Event) : Allowed where
  records := ok.records
  receives target message := ok.receives target message ∧ Sent past target message
  exits target source reason := ⟨ok.exits target source reason, .inl ⟨source, reason, rfl⟩⟩
  downs target reference source reason :=
    ⟨ok.downs target reference source reason, .inr (.inl ⟨reference, source, reason, rfl⟩)⟩
  iterates := ok.iterates

/-- A history, most recent first, whose every message received was delivered
by an earlier event (`Sent`). -/
@[expose] def Causal : List Event → Prop
  | [] => True
  | event :: past => (∀ receiver sender message, event = .receive receiver sender message →
      Sent past receiver message) ∧ Causal past

end Lynx.Concurrent.Always

namespace Lynx.Concurrent.Always

open Lynx.Concurrent.Kernel

open Lynx

attribute [local instance high] Kernel.pidBEq

/-! ### Soundness -/

/-- Two answers to a request, the first with continuation `next`, the second
with another: they differ only in a computation they continue with, which is
the first's continuation after a staged update, or an exhaustion. -/
private def _root_.Lynx.Concurrent.Kernel.Answer.Alike {β : Type} (next : Term → Result β) (query : Request) : Answer β → Answer β → Prop
  | .reply value state, .reply value' state' => value = value' ∧ state = state'
  | .wait waited state, .wait waited' state' => waited = waited' ∧ state = state'
  | .continue computation state, .continue _ state' => state = state' ∧
      (computation = .error .exhausted ∨ computation = .request .persistentAwait fun _ => next
        (match query with | .persistentErase _ => .atom "true" | _ => .atom "ok"))
  | .suspended, .suspended => True
  | _, _ => False

/-- A request is answered alike whatever the process continues with. -/
private theorem _root_.Lynx.Concurrent.Kernel.State.request_alike {β : Type} (state : State) (processId : PID) (next : Term → Result β)
    (query : Request) :
    Answer.Alike next query (state.request processId next query)
      (state.request processId (fun _ => .error .exhausted) query) := by
  cases query <;> simp only [State.request, State.stage] <;> (repeat' split) <;> simp_all [Answer.Alike]

theorem ownHistory_cons (self : PID) (event : Event) (past : List Event) :
    ownHistory self (event :: past) = ownAfter self event (ownHistory self past) := rfl

/-- A loop whose turns are traced from any own history its invariant holds of. -/
private def _root_.Lynx.Concurrent.Kernel.Loop.Traced {β : Type} (ok : Allowed) (g : Guarantee) (processId : PID) : Loop β → Prop
  | .turns _ body _ => ∀ argument history, g.iterates processId history argument →
      Always.Traced ok g processId none history (body argument)
  | _ => True

/-- A task traced from its own history: its code, what it continues with
once resumed, by a signal, which never resumes a choice, or with a value it
chooses, and its loop. -/
private def _root_.Lynx.Concurrent.Kernel.Task.Traced {α : Type} (ok : Allowed) (g : Guarantee) (processId : PID) (count : Option Nat)
    (history : List Event) (task : Kernel.Task α) : Prop :=
  Always.Traced ok g processId count history task.computation ∧
    (∀ wait next, task.wait = some (wait, next) →
      ((∀ domain, wait ≠ .choose domain) → ∀ reply, Always.Traced ok g processId count history (next reply)) ∧
      ∀ domain, wait = .choose domain → ∀ value ∈ domain,
        g.holds processId history (.request processId (.choose domain) (some value)) ∧
        Always.Traced ok g processId count (.request processId (.choose domain) (some value) :: history)
          (next value)) ∧
    Loop.Traced ok g processId task.loop

/-- A task traced from its process's own history in `past`, with as many
children as its record says, if it counts them. -/
private def _root_.Lynx.Concurrent.Kernel.Task.TracedCounted {α : Type} (ok : Allowed) (g : Guarantee) (state : State) (past : List Event)
    (entry : PID × Kernel.Task α) : Prop :=
  ∃ count, Task.Traced ok g entry.1 count (ownHistory entry.1 past) entry.2 ∧
    ∀ spawned, count = some spawned → ∀ process, (entry.1, process) ∈ state.processes → process.children = spawned

/-- A transition of a process from `state`, after the history `past`, that
keeps what `ok` allows, of messages delivered, the children of every record
but the process's and its next child's, and the process's own children at
least, whose tasks are traced, whose own events satisfy `g`, which no other
process's history takes in, and whose receive takes a message delivered
earlier. -/
private def _root_.Lynx.Concurrent.Kernel.Transition.Traced {α : Type} (ok : Allowed) (g : Guarantee) (state : State) (past : List Event)
    (processId : PID) (transition : Transition α) : Prop :=
  (∃ except : PID → Prop,
    (∀ other, except other → other = processId ∨
      other = Kernel.append processId [(state.process processId).children + 1]) ∧
    transition.state.Kept (ok.sentIn (transition.event :: past)) state except ∧
    ∀ entry ∈ transition.tasks, Task.TracedCounted ok g transition.state (transition.event :: past) entry ∧
      ∀ process, (entry.1, process) ∈ transition.state.processes → entry.1 = processId →
        (state.process processId).children ≤ process.children) ∧
  g.Holds processId (ownHistory processId past) (transition.event.own processId) ∧
  (∀ other, other ≠ processId → transition.event.own other = []) ∧
  (∀ receiver sender message, transition.event = .receive receiver sender message → Sent past receiver message) ∧
  ∀ entry ∈ transition.tasks, entry.1 = processId ∨
    entry.1 = Kernel.append processId [(state.process processId).children + 1]

/-- A step keeping the process with the same count, to a state kept with no exception. -/
private theorem _root_.Lynx.Concurrent.Kernel.Transition.traced_proceed {α β : Type} {ok : Allowed} {g : Guarantee} {state next : State}
    {past : List Event} (sorted : state.Sorted) {processId : PID} {count : Option Nat}
    (counted : ∀ spawned, count = some spawned → (state.process processId).children = spawned)
    {event : Event} (kept : next.Kept (ok.sentIn (event :: past)) state fun _ => False) {code : Result β}
    (traced : Always.Traced ok g processId count (ownAfter processId event (ownHistory processId past)) code)
    (finish : Except Exception β → Option (Except Exception α)) {loop : Loop β}
    (looped : Loop.Traced ok g processId loop)
    (holds : g.Holds processId (ownHistory processId past) (event.own processId))
    (others : ∀ other, other ≠ processId → event.own other = [])
    (causal : ∀ receiver sender message, event = .receive receiver sender message → Sent past receiver message) :
    Transition.Traced ok g state past processId
      ({ event, state := next, tasks := [(processId, ⟨code, finish, none, loop⟩)] } : Transition α) := by
  refine ⟨⟨fun _ => False, fun _ excepted => excepted.elim, kept, ?_⟩, holds, others, causal,
    fun entry mem => (by simp only [List.mem_singleton] at mem; subst mem; exact .inl rfl)⟩
  simp only [List.mem_singleton]
  rintro entry rfl
  refine ⟨⟨count, ⟨traced, by simp, looped⟩, counted_of_steady sorted kept.2 id counted⟩,
    fun process mem _ => ?_⟩
  obtain ⟨before, mem', same⟩ := kept.2 _ _ id mem
  rw [same, ← State.process_of_mem sorted mem']
  exact Nat.le_refl _

end Lynx.Concurrent.Always

namespace Lynx.Concurrent.Always

open Lynx.Concurrent.Kernel

open Lynx

attribute [local instance high] Kernel.pidBEq

/-- An event of one process contributes nothing to another's history. -/
private theorem _root_.Lynx.Concurrent.Event.own_ne {self other : PID} (different : other ≠ self) :
    (∀ receiver message, (Event.send self receiver message).own other = []) ∧
    (∀ receiver alias reference message, (Event.monitorSend self receiver alias reference message).own other = []) ∧
    (∀ sender message, (Event.receive self sender message).own other = []) ∧
    (Event.timeout self).own other = [] ∧
    (∀ child, (Event.spawn self child).own other = []) ∧
    (∀ query reply, (Event.request self query reply).own other = []) ∧
    (Event.internal self).own other = [] ∧
    (∀ reason, (Event.exit self reason).own other = []) := by
  have : (self == other) = false := by simpa [beq_iff_eq] using fun same => different same.symm
  refine ⟨fun _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ => ?_, ?_, fun _ => ?_, fun _ reply => ?_, rfl, fun _ => rfl⟩
  · simp [Event.own, this]
  · simp [Event.own, this]
  · simp [Event.own, this]
  · simp [Event.own, this]
  · simp [Event.own, this]
  · cases reply <;> simp [Event.own, this]

/-- A request that sends a message is answered at once. -/
private theorem _root_.Lynx.Concurrent.Kernel.State.request_sends_reply {β : Type} {state : State} {processId target : PID}
    {next : Term → Result β} {query : Request} {message : Term} (sends : query.messages processId target message) :
    (∀ waited state', state.request processId next query ≠ .wait waited state') ∧
      ∀ computation state', state.request processId next query ≠ .continue computation state' := by
  cases query <;> simp only [Request.messages] at sends <;> simp only [State.request] <;>
    (try split) <;> (try split) <;> (try split) <;> (try split) <;> simp

/-- A request that waits to choose waits for a choice request. -/
private theorem _root_.Lynx.Concurrent.Kernel.State.request_choose {β : Type} {state state' : State} {processId : PID} {next : Term → Result β}
    {query : Request} {domain : List Term}
    (answered : state.request processId next query = .wait (.choose domain) state') : query = .choose domain := by
  cases query <;> simp only [State.request, State.stage] at answered <;> (repeat' split at answered) <;>
    simp_all

/-- A request answered by waiting or continuing is one that defers. -/
private theorem _root_.Lynx.Concurrent.Kernel.State.request_defers {β : Type} {state : State} {processId : PID} {next : Term → Result β}
    {query : Request} (unreplied : ∀ value state', state.request processId next query ≠ .reply value state') :
    query.defers := by
  cases query <;> simp only [Request.defers] <;> simp only [State.request] at unreplied <;>
    (repeat' split at unreplied) <;> simp_all

private theorem Guarantee.holds_single {g : Guarantee} {self : PID} {history : List Event} {event : Event} :
    g.Holds self history [event] ↔ g.holds self history event := by
  simp [Guarantee.Holds]

end Lynx.Concurrent.Always

namespace Lynx.Concurrent.Always

open Lynx.Concurrent.Kernel

open Lynx

attribute [local instance high] Kernel.pidBEq

/-- A state reached by a request with any continuation, kept as by one with a
continuation that only exhausts. -/
private theorem _root_.Lynx.Concurrent.Kernel.State.Kept.requestAlike {β : Type} {ok : Allowed} {base state : State} {except : PID → Prop}
    (good : state.Kept ok base except) {processId : PID} {next : Term → Result β} {query : Request}
    (allowed : ∀ state, query.states state → ok processId state)
    (sends : ∀ target message, query.messages processId target message → ok.receives target message)
    {count : Option Nat} :
    match state.request processId next query with
    | .reply _ state' | .wait _ state' | .continue _ state' => state'.Kept ok base except
    | .suspended => True := by
  have kept := good.request (next := fun _ => (.error .exhausted : Result β)) (count := count) allowed sends
    fun _ _ => .error
  have alike := State.request_alike state processId next query
  revert kept alike
  cases state.request processId next query <;>
    cases state.request processId (fun _ => (.error .exhausted : Result β)) query <;>
    simp only [Answer.Alike, Answer.Kept, false_implies, implies_true] <;>
    first
      | (rintro kept ⟨-, rfl⟩; exact kept)
      | (rintro kept ⟨rfl, -⟩; exact kept.1)
      | trivial

/-- A process's own request step, traced. -/
private theorem _root_.Lynx.Concurrent.Kernel.Task.traced_request {α β : Type} {ok : Allowed} {g : Guarantee} {state : State}
    {past : List Event} (good : ∀ event : Event, state.Publishes (ok.sentIn (event :: past)))
    (sorted : state.Sorted) {processId : PID} {count : Option Nat}
    (counted : ∀ spawned, count = some spawned → (state.process processId).children = spawned)
    {query : Request} {next : Term → Result β}
    (code : Always.Traced ok g processId count (ownHistory processId past) (.request query next))
    {finish : Except Exception β → Option (Except Exception α)} {loop : Loop β}
    (looped : Loop.Traced ok g processId loop)
    {transition : Transition α} (mem : transition ∈ (⟨.request query next, finish, none, loop⟩ : Kernel.Task α).own state processId) :
    transition.Traced ok g state past processId := by
  generalize history : ownHistory processId past = own at code
  cases code with
  | request states messages unlooped guarantee code =>
    simp only [Task.own] at mem
    split at mem
    · rename_i value replied answered
      have replies := State.request_replies answered
      split at mem
      · -- A monitor taken with the send after it.
        rename_i alias target message rest fused
        simp only [List.mem_singleton] at mem; subst mem
        rw [continue_unlooped unlooped] at fused ⊢
        obtain ⟨rfl, sent, -, -⟩ := State.fusedSend_eq_some fused
        have traced := code value _ replies (.inr rfl)
        have sent : next value = .send target message rest := sent
        rw [sent] at traced
        cases traced with
        | send delivered sendGuarantee rest' =>
          have steady := State.Kept.refl (good (.monitorSend processId target alias value message)) fun _ => False
          have kept := steady.requestAlike (processId := processId) (next := next) (query := .monitor target alias) (count := count)
            (fun _ found => by cases found) (fun _ _ found => by cases found)
          rw [answered] at kept
          refine Transition.traced_proceed sorted counted
            (kept.send processId target (.message message) ⟨delivered, .inr (.inr ⟨_, .head _, rfl, rfl⟩)⟩)
            ?_ _ looped ?_ ?_ (fun _ _ _ same => by cases same)
          · rw [← history] at rest'
            simpa [ownAfter, Event.own, Request.isPersistentAwait] using rest'
          · have := guarantee value replies
            simp only [Event.own, beq_self_eq_true, Request.isPersistentAwait, Bool.not_false, Bool.and_self, ite_true,
              Guarantee.Holds] at this ⊢
            rw [← history] at sendGuarantee this
            exact ⟨this.1, by simpa [ownAfter, Event.own, Request.isPersistentAwait] using sendGuarantee, trivial⟩
          · intro other different
            exact (Event.own_ne different).2.1 _ _ _ _
      · simp only [List.mem_singleton] at mem; subst mem
        rw [continue_unlooped unlooped]
        have steady := State.Kept.refl (good (.request processId query (some value))) fun _ => False
        have kept := steady.requestAlike (processId := processId) (next := next) (query := query) (count := count) states
          fun target message found => ⟨messages _ _ found, .inr (.inr ⟨_, .head _, found⟩)⟩
        rw [answered] at kept
        refine Transition.traced_proceed sorted counted kept ?_ _ looped ?_ ?_ (fun _ _ _ same => by cases same)
        · rw [← history] at code
          exact code value _ replies (.inr rfl)
        · rw [history]; exact guarantee value replies
        · intro other different
          exact (Event.own_ne different).2.2.2.2.2.1 _ _
    · rename_i computation replied answered
      simp only [List.mem_singleton] at mem; subst mem
      have steady := State.Kept.refl (good (.request processId query none)) fun _ => False
      have kept := steady.requestAlike (processId := processId) (next := next) (query := query) (count := count) states
        fun target message found => absurd answered ((State.request_sends_reply found).2 _ _)
      rw [answered] at kept
      refine Transition.traced_proceed sorted counted kept ?_ _ looped ?_ ?_ (fun _ _ _ same => by cases same)
      · have unchanged : ownAfter processId (.request processId query none) (ownHistory processId past) =
            ownHistory processId past := rfl
        rw [unchanged, history]
        have alike := State.request_alike state processId next query
        rw [answered] at alike
        revert alike
        cases state.request processId (fun _ => (.error .exhausted : Result β)) query <;>
          simp only [Answer.Alike, false_implies]
        rintro ⟨-, rfl | rfl⟩
        · exact .error
        · refine .request (fun _ found => by cases found) (fun _ _ found => by cases found)
            (fun _ _ same => by cases same) (fun _ _ => by simp [Event.own, Request.isPersistentAwait, Guarantee.Holds])
            fun _ history' replies same => ?_
          have : history' = own := by
            rcases same with ⟨rfl, -⟩ | rfl
            · rfl
            · simp [ownAfter, Event.own, Request.isPersistentAwait]
          subst this
          exact code _ _ (State.request_continue_replies answered)
            (.inl ⟨rfl, State.request_defers fun _ _ same => by rw [answered] at same; cases same⟩)
      · simp [Event.own, Guarantee.Holds]
      · intro other different
        exact (Event.own_ne different).2.2.2.2.2.1 _ _
    · rename_i waited replied answered
      simp only [List.mem_singleton] at mem; subst mem
      have steady := State.Kept.refl (good (.request processId query none)) fun _ => False
      have kept := steady.requestAlike (processId := processId) (next := next) (query := query) (count := count) states
        fun target message found => absurd answered ((State.request_sends_reply found).1 _ _)
      rw [answered] at kept
      refine ⟨⟨fun _ => False, fun _ excepted => excepted.elim, kept, ?_⟩, by simp [Event.own, Guarantee.Holds],
        fun other different => (Event.own_ne different).2.2.2.2.2.1 _ _, fun _ _ _ same => (by cases same),
        fun entry mem => (by simp only [List.mem_singleton] at mem; subst mem; exact .inl rfl)⟩
      simp only [List.mem_singleton]
      rintro entry rfl
      have unchanged : ownAfter processId (.request processId query none) (ownHistory processId past) =
          ownHistory processId past := rfl
      refine ⟨⟨count, ⟨?_, ?_, looped⟩, counted_of_steady sorted kept.2 id counted⟩, fun process mem _ => ?_⟩
      · show Always.Traced ok g processId count (ownHistory processId (_ :: past)) (.request query next)
        rw [ownHistory_cons, unchanged, history]
        exact .request states messages unlooped guarantee code
      · simp only [Option.some.injEq, Prod.mk.injEq]
        rintro _ _ ⟨rfl, rfl⟩
        rw [ownHistory_cons, unchanged, history]
        refine ⟨fun unchosen reply => code reply _ (State.request_wait_replies answered fun domain same => absurd same (unchosen domain))
          (.inl ⟨rfl, State.request_defers fun _ _ same => by rw [answered] at same; cases same⟩),
          fun domain same value mem => ?_⟩
        subst same
        have := State.request_choose answered
        subst this
        exact ⟨by simpa [Event.own, Request.isPersistentAwait, Guarantee.Holds] using guarantee value mem,
          code value _ mem (.inr (by simp [ownAfter, Event.own, Request.isPersistentAwait]))⟩
      · obtain ⟨before, mem', same⟩ := kept.2 _ _ id mem
        rw [same, ← State.process_of_mem sorted mem']
        exact Nat.le_refl _
    · simp at mem
  | iterate unknown guarantee carried code =>
    rename_i fuel argument
    subst unknown
    simp only [Task.own, State.request, State.fusedSend, List.mem_singleton] at mem; subst mem
    have steady := State.Kept.refl (good (.request processId (.iterate fuel argument) (some argument))) fun _ => False
    rw [← history] at carried guarantee
    have own : ownAfter processId (.request processId (.iterate fuel argument) (some argument))
        (ownHistory processId past) =
        .request processId (.iterate fuel argument) (some argument) :: ownHistory processId past := by
      simp [ownAfter, Event.own, Request.isPersistentAwait]
    have idle : ∀ history', Always.Traced ok g processId none history' (Loop.idle : Result β) := fun _ =>
      .request (fun _ found => by cases found) (fun _ _ found => by cases found) (fun _ _ same => by cases same)
        (fun _ mem => by cases mem) fun _ _ _ _ => .error
    have continued : Always.Traced ok g processId none
          (ownAfter processId (.request processId (.iterate fuel argument) (some argument)) (ownHistory processId past))
          (loop.continue (.iterate fuel argument) next argument).1 ∧
        Loop.Traced ok g processId (loop.continue (.iterate fuel argument) next argument).2 := by
      rw [own]
      cases loop with
      | top => exact ⟨code _ _ carried, fun _ _ allowed => code _ _ allowed⟩
      | turns remaining body _ =>
        cases remaining with
        | zero => exact ⟨idle _, looped⟩
        | succ remaining => exact ⟨looped _ _ carried, looped⟩
      | within remaining =>
        rcases remaining with _ | _ | remaining
        · exact ⟨code _ _ carried, trivial⟩
        · exact ⟨idle _, trivial⟩
        · exact ⟨code _ _ carried, trivial⟩
    refine Transition.traced_proceed sorted (fun _ found => by cases found) steady continued.1 _ continued.2
      (by simpa [Event.own, Request.isPersistentAwait, Guarantee.Holds] using guarantee)
      (fun other different => (Event.own_ne different).2.2.2.2.2.1 _ _) fun _ _ _ same => by cases same

end Lynx.Concurrent.Always

namespace Lynx.Concurrent.Always

open Lynx.Concurrent.Kernel

open Lynx

attribute [local instance high] Kernel.pidBEq

/-- A process that returns or raises, traced: it takes no event of its own. -/
private theorem _root_.Lynx.Concurrent.Kernel.Task.traced_returned {α γ : Type} {ok : Allowed} {g : Guarantee} {state : State}
    {past : List Event} (good : ∀ event : Event, state.Publishes (ok.sentIn (event :: past)))
    (finish : Except Exception γ → Option (Except Exception α)) (processId : PID)
    (reason : Term) (result : Except Exception γ) :
    (Task.returned finish (.exit processId reason) state processId reason result).Traced ok g state past processId := by
  have base := State.Kept.refl (good (.exit processId reason)) fun other => other = processId
  refine ⟨⟨fun other => other = processId, fun _ same => .inl same, ?_, by simp [Task.returned, Task.ended]⟩,
    by simp [Task.returned, Task.ended, Event.own, Guarantee.Holds],
    fun other different => (Event.own_ne different).2.2.2.2.2.2.2 _,
    fun _ _ _ same => (by simp [Task.returned, Task.ended] at same),
    fun _ mem => (by simp [Task.returned, Task.ended] at mem)⟩
  show ((state.stop processId reason).publishRecorded processId (state.process processId).recorded).Kept
    (ok.sentIn (.exit processId reason :: past)) state fun other => other = processId
  exact (base.stop processId reason rfl).publishRecorded (base.process processId).1

/-- A process's own step, traced, when the child it may spawn has no history yet. -/
private theorem _root_.Lynx.Concurrent.Kernel.Task.traced_own {α : Type} {ok : Allowed} {g : Guarantee} {state : State} {past : List Event}
    (good : ∀ event : Event, state.Publishes (ok.sentIn (event :: past)))
    (current : state.Publishes (ok.sentIn past))
    (sorted : state.Sorted) {processId : PID} {task : Kernel.Task α} {count : Option Nat}
    (code : Task.Traced ok g processId count (ownHistory processId past) task)
    (counted : ∀ spawned, count = some spawned → (state.process processId).children = spawned)
    (unborn : ownHistory (Kernel.append processId [(state.process processId).children + 1]) past = [])
    {transition : Transition α} (mem : transition ∈ task.own state processId) :
    transition.Traced ok g state past processId := by
  obtain ⟨computation, finish, wait, loop⟩ := task
  cases wait with
  | some => simp [Task.own] at mem
  | none =>
  obtain ⟨code, -, looped⟩ := code
  simp only at code looped
  have ownOf : ∀ event : Event, Event.own processId event = [] →
      ownAfter processId event (ownHistory processId past) = ownHistory processId past := fun event none => by
    simp [ownAfter, none]
  cases code with
  | ok =>
    simp only [Task.own, List.mem_singleton] at mem; subst mem
    exact Task.traced_returned good _ _ _ _
  | error =>
    rename_i exception
    cases exception <;> simp only [Task.own, List.mem_singleton] at mem <;> subst mem <;>
      first
        | exact Task.traced_returned good _ _ _ _
        | exact ⟨⟨fun other => other = processId, fun _ same => .inl same,
            (State.Kept.refl (good _) _).remove _, by simp⟩, by simp [Event.own, Guarantee.Holds],
            fun other different => (Event.own_ne different).2.2.2.2.2.2.2 _, fun _ _ _ same => (by cases same),
            fun _ mem => (by simp at mem)⟩
  | get next =>
    rename_i continuation
    simp only [Task.own, List.mem_singleton] at mem; subst mem
    have steady := State.Kept.refl (good (.internal processId)) fun _ => False
    have traced := next (state.view processId) rfl (steady.process processId).1
    rw [← ownOf (.internal processId) rfl] at traced
    have others := fun other (different : other ≠ processId) => (Event.own_ne different).2.2.2.2.2.2.1
    rcases State.read_cases (continuation (state.view processId)) with ⟨updated, after, set⟩ | kept
    · rw [set] at traced ⊢
      simp only [State.read]
      cases traced with
      | set recorded traced =>
        exact Transition.traced_proceed sorted counted (steady.store recorded) traced _ looped
          (by simp [Event.own, Guarantee.Holds]) others fun _ _ _ same => by cases same
    · rw [kept]
      exact Transition.traced_proceed sorted counted steady traced _ looped
        (by simp [Event.own, Guarantee.Holds]) others fun _ _ _ same => by cases same
  | set recorded next =>
    simp only [Task.own, List.mem_singleton] at mem; subst mem
    have steady := State.Kept.refl (good (.internal processId)) fun _ => False
    rw [← ownOf (.internal processId) rfl] at next
    exact Transition.traced_proceed sorted counted (steady.store recorded) next _ looped
      (by simp [Event.own, Guarantee.Holds]) (fun other different => (Event.own_ne different).2.2.2.2.2.2.1)
      fun _ _ _ same => by cases same
  | schedule child guarantee next =>
    simp only [Task.own, List.mem_singleton] at mem; subst mem
    simp only [State.spawnWith_child]
    let childPid := Kernel.append processId [(state.process processId).children + 1]
    have base := State.Kept.refl (good (.spawn processId childPid)) fun other => other = processId ∨ other = childPid
    have own : ownAfter processId (.spawn processId childPid) (ownHistory processId past) =
        .spawn processId childPid :: ownHistory processId past := by simp [ownAfter, Event.own]
    have parent : processId ≠ childPid := by
      simp only [childPid, Kernel.append_eq]; intro same; have := congrArg List.length same; simp at this
    refine ⟨⟨fun other => other = processId ∨ other = childPid, fun _ excepted => excepted,
      base.spawnWith processId _ (.inl rfl) (.inr rfl), ?_⟩, by simpa [Event.own, Guarantee.Holds] using guarantee _,
      fun other different => (Event.own_ne different).2.2.2.2.1 _, fun _ _ _ same => (by cases same),
      fun entry mem => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at mem
        rcases mem with rfl | rfl
        · exact .inl rfl
        · exact .inr rfl⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro entry (rfl | rfl)
    · refine ⟨⟨count.map (· + 1), ⟨?_, by simp, looped⟩, fun spawned found process mem => ?_⟩, fun process mem _ => ?_⟩
      · show Always.Traced ok g processId _ (ownHistory processId (_ :: past)) _
        rw [ownHistory_cons, own]
        exact next _
      · rw [spawnWith_children current processId _ mem]
        cases count with
        | none => cases found
        | some count =>
          simp only [Option.map_some, Option.some.injEq] at found
          rw [counted _ rfl, found]
      · rw [spawnWith_children current processId _ mem]
        exact Nat.le_succ _
    · refine ⟨⟨none, ⟨?_, by simp [Task.child], by cases loop <;> trivial⟩, fun _ found => by cases found⟩,
        fun _ _ same => absurd same.symm parent⟩
      show Always.Traced ok g _ _ (ownHistory childPid (_ :: past)) _
      rw [ownHistory_cons, show ownAfter childPid (.spawn processId childPid) (ownHistory childPid past) =
        ownHistory childPid past by simp [ownAfter, (Event.own_ne (Ne.symm parent)).2.2.2.2.1 childPid], unborn]
      simp only [Task.child, Kernel.append_eq]
      exact child _ fun spawned found => by rw [counted _ found]
  | send sent guarantee next =>
    rename_i destination message _
    simp only [Task.own, List.mem_singleton] at mem; subst mem
    have steady := State.Kept.refl (good (.send processId destination message)) fun _ => False
    exact Transition.traced_proceed sorted counted
      (steady.send processId destination (.message message) ⟨sent, .inr (.inr ⟨_, .head _, rfl, rfl⟩)⟩)
      (by simpa [ownAfter, Event.own] using next) _ looped (by simpa [Event.own, Guarantee.Holds] using guarantee)
      (fun other different => (Event.own_ne different).1 _ _) fun _ _ _ same => by cases same
  | receive guarantee next timeoutGuarantee timedOut =>
    simp only [Task.own] at mem
    split at mem
    · rename_i message value remaining selected
      simp only [List.mem_singleton] at mem; subst mem
      obtain ⟨inside, matched, kept⟩ := selectMessage_mem selected
      have steady := State.Kept.refl (good (.receive processId message.1 message.2)) fun _ => False
      have allowed := ((State.Kept.refl current fun _ => False).process processId).2.2 _ inside
      refine Transition.traced_proceed sorted counted ?_ ?_ _ looped ?_
        (fun other different => (Event.own_ne different).2.2.1 _ _) ?_
      · exact steady.modifyProcess fun record => record.sub (.inl rfl) (fun _ mem => mem) fun _ mem => kept _ mem
      · simpa [ownAfter, Event.own] using next (state.view processId) message.1 message.2 value rfl allowed.1 matched
      · simpa [Event.own, Guarantee.Holds] using guarantee message.1 message.2 allowed.1
      · intro receiver sender message' same
        cases same
        exact allowed.2
    · repeat' split at mem
      all_goals first
        | simp at mem; done
        | (simp only [List.mem_singleton] at mem; subst mem
           exact Transition.traced_proceed sorted counted (State.Kept.refl (good _) _)
             (by simpa [ownAfter, Event.own] using timedOut) _ looped
             (by simpa [Event.own, Guarantee.Holds] using timeoutGuarantee)
             (fun other different => (Event.own_ne different).2.2.2.1) fun _ _ _ same => by cases same)
        | (simp only [List.mem_singleton] at mem; subst mem
           exact Transition.traced_proceed sorted counted ((State.Kept.refl (good _) _).unpark processId)
             (by simpa [ownAfter, Event.own] using timedOut) _ looped
             (by simpa [Event.own, Guarantee.Holds] using timeoutGuarantee)
             (fun other different => (Event.own_ne different).2.2.2.1) fun _ _ _ same => by cases same)
  | request states messages unlooped guarantee next =>
    exact Task.traced_request good sorted counted (.request states messages unlooped guarantee next) looped mem
  | iterate unknown guarantee carried next =>
    exact Task.traced_request good sorted counted (.iterate unknown guarantee carried next) looped mem

end Lynx.Concurrent.Always

namespace Lynx.Concurrent.Always

open Lynx.Concurrent.Kernel

open Lynx

attribute [local instance high] Kernel.pidBEq

private theorem _root_.Lynx.Concurrent.Kernel.Task.traced_handle {α : Type} {ok : Allowed} {g : Guarantee} {state : State} {past : List Event}
    (good : ∀ event : Event, state.Publishes (ok.sentIn (event :: past)))
    (sorted : state.Sorted) {processId : PID} {task : Kernel.Task α} {count : Option Nat}
    (present : (processId, state.process processId) ∈ state.processes)
    (code : Task.Traced ok g processId count (ownHistory processId past) task)
    (counted : ∀ spawned, count = some spawned → (state.process processId).children = spawned)
    {transition : Transition α} (mem : transition ∈ task.handle state processId) :
    transition.Traced ok g state past processId := by
  unfold Task.handle at mem
  dsimp only at mem
  split at mem
  · simp at mem
  · rename_i entry rest queue
    have event := good (.handle processId entry)
    have handled : ∀ except : PID → Prop, ((state.set processId { state.process processId with queue := rest }).handle
        processId (task.wait.map (·.1)) entry).1.Kept (ok.sentIn (.handle processId entry :: past)) state except :=
      fun except =>
      ((State.Kept.refl event except).set (process := { state.process processId with queue := rest })
        ((event.2.1 _ _ present).sub (.inl rfl) (fun entry' mem => by rw [queue]; exact .tail _ mem)
          fun _ mem => mem) (.inr ⟨_, present, rfl⟩)).handle processId _ entry
        ((event.2.1 _ _ present).2.1 entry (by rw [queue]; exact .head _))
    have unchanged : ownAfter processId (.handle processId entry) (ownHistory processId past) =
        ownHistory processId past := rfl
    have holds : g.Holds processId (ownHistory processId past) ((Event.handle processId entry).own processId) := by
      simp [Event.own, Guarantee.Holds]
    have others : ∀ other, other ≠ processId → (Event.handle processId entry).own other = [] := fun _ _ => rfl
    split at mem
    · simp only [List.mem_singleton] at mem; subst mem
      exact ⟨⟨fun other => other = processId, fun _ same => .inl same,
        (handled _).stop _ _ rfl, by simp [Task.ended]⟩, holds, others, fun _ _ _ same => (by cases same),
        fun _ mem => (by simp [Task.ended] at mem)⟩
    · split at mem
      · simp only [List.mem_singleton] at mem; subst mem
        refine ⟨⟨fun _ => False, fun _ excepted => excepted.elim, handled _, ?_⟩, holds, others,
          fun _ _ _ same => (by cases same),
          fun entry mem => (by simp only [List.mem_singleton] at mem; subst mem; exact .inl rfl)⟩
        simp only [List.mem_singleton]
        rintro entry' rfl
        refine ⟨⟨count, ⟨?_, by simp, code.2.2⟩, counted_of_steady sorted (handled fun _ => False).2 id counted⟩,
          fun process mem _ => ?_⟩
        · show Always.Traced ok g processId count (ownHistory processId (_ :: past)) _
          rw [ownHistory_cons, unchanged]
          refine (code.2.1 _ _ rfl).1 (fun domain same => ?_) _
          subst same
          rename_i resumed
          simp [State.handle_unchosen] at resumed
        · obtain ⟨before, mem', same⟩ := (handled fun _ => False).2 _ _ id mem
          rw [same, ← State.process_of_mem sorted mem']
          exact Nat.le_refl _
      · simp only [List.mem_singleton] at mem; subst mem
        refine ⟨⟨fun _ => False, fun _ excepted => excepted.elim, handled _, ?_⟩, holds, others,
          fun _ _ _ same => (by cases same),
          fun entry mem => (by simp only [List.mem_singleton] at mem; subst mem; exact .inl rfl)⟩
        simp only [List.mem_singleton]
        rintro entry' rfl
        refine ⟨⟨count, ?_, counted_of_steady sorted (handled fun _ => False).2 id counted⟩,
          fun process mem _ => ?_⟩
        · show Task.Traced ok g processId count (ownHistory processId (_ :: past)) _
          rw [ownHistory_cons, unchanged]
          exact code
        · obtain ⟨before, mem', same⟩ := (handled fun _ => False).2 _ _ id mem
          rw [same, ← State.process_of_mem sorted mem']
          exact Nat.le_refl _

private theorem _root_.Lynx.Concurrent.Kernel.Task.traced_choices {α : Type} {ok : Allowed} {g : Guarantee} {state : State} {past : List Event}
    (good : ∀ event : Event, state.Publishes (ok.sentIn (event :: past))) (sorted : state.Sorted)
    {processId : PID} {task : Kernel.Task α} {count : Option Nat}
    (code : Task.Traced ok g processId count (ownHistory processId past) task)
    (counted : ∀ spawned, count = some spawned → (state.process processId).children = spawned)
    {transition : Transition α} (mem : transition ∈ task.choices state processId) :
    transition.Traced ok g state past processId := by
  unfold Task.choices at mem
  split at mem
  · simp only [Kernel.map_eq, List.mem_map] at mem
    obtain ⟨value, inside, rfl⟩ := mem
    obtain ⟨holds, traced⟩ := (code.2.1 _ _ rfl).2 _ rfl value inside
    exact Transition.traced_proceed sorted counted (State.Kept.refl (good _) _)
      (by simpa [ownAfter, Event.own, Request.isPersistentAwait] using traced) _ code.2.2
      (by simpa [Event.own, Request.isPersistentAwait, Guarantee.Holds] using holds)
      (fun other different => (Event.own_ne different).2.2.2.2.2.1 _ _) fun _ _ _ same => by cases same
  · simp at mem

private theorem _root_.Lynx.Concurrent.Kernel.Task.traced_transitions {α : Type} {ok : Allowed} {g : Guarantee} {state : State}
    {past : List Event} (good : ∀ event : Event, state.Publishes (ok.sentIn (event :: past)))
    (current : state.Publishes (ok.sentIn past)) (sorted : state.Sorted) {processId : PID} {task : Kernel.Task α}
    {count : Option Nat} (present : (processId, state.process processId) ∈ state.processes)
    (code : Task.Traced ok g processId count (ownHistory processId past) task)
    (counted : ∀ spawned, count = some spawned → (state.process processId).children = spawned)
    (unborn : ownHistory (Kernel.append processId [(state.process processId).children + 1]) past = [])
    {transition : Transition α} (mem : transition ∈ task.transitions state processId) :
    transition.Traced ok g state past processId := by
  simp only [Task.transitions, Kernel.append_eq, List.mem_append] at mem
  rcases mem with (mem | mem) | mem
  · exact Task.traced_own good current sorted code counted unborn mem
  · exact Task.traced_handle good sorted present code counted mem
  · exact Task.traced_choices good sorted code counted mem

end Lynx.Concurrent.Always

namespace Lynx.Concurrent.Always

open Lynx.Concurrent.Kernel

open Lynx

attribute [local instance high] Kernel.pidBEq

/-- An own history after events, oldest first, each satisfying `g`, is valid. -/
private theorem Guarantee.valid_append {g : Guarantee} {self : PID} :
    ∀ {events history : List Event}, g.Valid self history → g.Holds self history events →
      g.Valid self (events.reverse ++ history)
  | [], _, valid, _ => valid
  | event :: events, history, valid, ⟨holds, rest⟩ => by
    rw [List.reverse_cons, List.append_assoc]
    exact Guarantee.valid_append (events := events) (history := event :: history) ⟨holds, valid⟩ rest

/-- No process with a history of its own extends a child some task has yet to
spawn, so a child starts with no history. -/
private def OwnersFresh {α : Type} (state : State) (tasks : List (PID × Kernel.Task α)) (past : List Event) : Prop :=
  ∀ processId, ownHistory processId past ≠ [] → ∀ entry ∈ tasks, ∀ index,
    (state.process entry.1).children < index → ¬Kernel.append entry.1 [index] <+: processId

/-- A configuration reached by the history `past`, most recent first, whose
own events so far satisfied `g`, whose receives took messages delivered
earlier, whose states keep what `ok` allows of messages delivered, and whose
tasks are traced from their own histories. -/
private def _root_.Lynx.Concurrent.Kernel.Config.TracedInv {α : Type} (ok : Allowed) (g : Guarantee) (elapsed : PID → Nat → Nat)
    (past : List Event) (config : Config α) : Prop :=
  config.Within elapsed ∧ config.Fresh ∧ (∀ processId, g.Valid processId (ownHistory processId past)) ∧
    Causal past ∧ match config with
  | .start env computation _ _ =>
      Always.Traced ok g env.currentPid (some 0) [] computation ∧ StartsAs env.currentPid computation ∧
        (∀ state, env.recorded = some state → ok env.currentPid state) ∧ ∀ processId, ownHistory processId past = []
  | .running state tasks _ _ => state.Publishes (ok.sentIn past) ∧
      (∀ entry ∈ tasks, Task.TracedCounted ok g state past entry) ∧ OwnersFresh state tasks past

private theorem _root_.Lynx.Concurrent.Kernel.Task.TracedCounted.steady {α : Type} {ok : Allowed} {g : Guarantee} {state next : State}
    {past past' : List Event} {except : PID → Prop} {entry : PID × Kernel.Task α}
    (counted : Task.TracedCounted ok g state past entry) (steady : State.Steady state next except)
    (kept : ¬except entry.1) (same : ownHistory entry.1 past' = ownHistory entry.1 past) :
    Task.TracedCounted ok g next past' entry := by
  obtain ⟨count, code, children⟩ := counted
  refine ⟨count, same ▸ code, fun spawned found process mem => ?_⟩
  obtain ⟨before, mem', same⟩ := steady _ _ kept mem
  rw [same]; exact children _ found _ mem'

private theorem _root_.Lynx.Concurrent.Kernel.Task.TracedCounted.normalize {α : Type} {ok : Allowed} {g : Guarantee} {state : State}
    {past : List Event} {entry : PID × Kernel.Task α} (counted : Task.TracedCounted ok g state past entry) :
    Task.TracedCounted ok g state.normalize past entry := by
  obtain ⟨count, code, children⟩ := counted
  refine ⟨count, code, fun spawned found process mem => ?_⟩
  obtain ⟨before, mem', same⟩ := State.normalize_source mem
  rw [same]; exact children _ found _ mem'

/-- An event no process takes as its own leaves every own history as it is. -/
private theorem ownHistory_of_nil {event : Event} (none : ∀ processId, event.own processId = [])
    (processId : PID) (past : List Event) : ownHistory processId (event :: past) = ownHistory processId past := by
  simp [ownHistory_cons, ownAfter, none]

private theorem not_extends_self (processId : PID) (index : Nat) : ¬Kernel.append processId [index] <+: processId :=
  fun extended => by have := extended.length_le; simp [Kernel.append_eq] at this; omega

/-- A step of one task keeps every process with a history of its own from
extending a child yet to be spawned. -/
private theorem OwnersFresh.step {α : Type} {state : State} {before after : List (PID × Kernel.Task α)} {processId : PID}
    {task : Kernel.Task α} {past : List Event} (sorted : state.Sorted)
    (owners : OwnersFresh state (before ++ (processId, task) :: after) past)
    (fresh : TasksFresh state (before ++ (processId, task) :: after))
    {transition : Transition α} {except : PID → Prop}
    (steady : State.Steady state transition.state except)
    (excepted : ∀ other, except other → other = processId ∨
      other = Kernel.append processId [(state.process processId).children + 1])
    (outside : ∀ entry ∈ before ++ after, ¬except entry.1)
    (grows : ∀ entry ∈ transition.tasks, ∀ process, (entry.1, process) ∈ transition.state.processes →
      entry.1 = processId → (state.process processId).children ≤ process.children)
    (pids : ∀ entry ∈ transition.tasks, entry.1 = processId ∨
      entry.1 = Kernel.append processId [(state.process processId).children + 1])
    (others : ∀ other, other ≠ processId → transition.event.own other = [])
    (alive : ∀ entry ∈ Kernel.append (Kernel.append before transition.tasks) after,
      transition.state.normalize.alive entry.1 = true) :
    OwnersFresh transition.state.normalize (Kernel.append (Kernel.append before transition.tasks) after)
      (transition.event :: past) := by
  have mine : (processId, task) ∈ before ++ (processId, task) :: after := by simp
  intro owner nonempty entry mem index lt extended
  -- An owner with no history before the step is the process that stepped.
  have owned : ownHistory owner past ≠ [] ∨ owner = processId := by
    by_cases had : ownHistory owner past = []
    · refine .inr (Classical.byContradiction fun different => ?_)
      exact nonempty (by rw [ownHistory_cons, ownAfter, others _ different]; simpa using had)
    · exact .inl had
  obtain ⟨record, recordMem, recordChildren⟩ := State.normalize_source (State.mem_of_alive (alive entry mem))
  rw [recordChildren] at lt
  simp only [Kernel.append_eq, List.mem_append] at mem
  rcases mem with (mem | mem) | mem
  rotate_left
  · exact (by
      rcases pids entry mem with same | same
      · -- The process that stepped, with at least as many children.
        have lt := Nat.lt_of_le_of_lt (grows entry mem record recordMem same) lt
        rw [same] at extended
        rcases owned with had | rfl
        · exact owners owner had (processId, task) mine index lt extended
        · exact not_extends_self _ _ extended
      · -- Its child, whose own children extend the step's process's next child.
        rw [same] at extended
        have extended : Kernel.append processId [(state.process processId).children + 1] <+: owner := by
          simp only [Kernel.append_eq] at extended ⊢
          exact (List.prefix_append _ _).trans extended
        rcases owned with had | rfl
        · exact owners owner had (processId, task) mine _ (Nat.lt_succ_self _) extended
        · exact not_extends_self _ _ extended)
  all_goals
    have old : entry ∈ before ++ (processId, task) :: after := by
      simp only [List.mem_append, List.mem_cons]; first | exact .inl mem | exact .inr (.inr mem)
    obtain ⟨previous, previousMem, previousChildren⟩ := steady _ _ (outside entry (by simp [mem])) recordMem
    rw [previousChildren, ← State.process_of_mem sorted previousMem] at lt
    rcases owned with had | rfl
    · exact owners owner had entry old index lt extended
    · exact fresh.2.2.1 entry old _ mine index lt extended

end Lynx.Concurrent.Always

namespace Lynx.Concurrent.Always

open Lynx.Concurrent.Kernel

open Lynx

attribute [local instance high] Kernel.pidBEq

/-- A state that keeps what `ok` allows of messages delivered keeps it after
any later event. -/
private theorem _root_.Lynx.Concurrent.Kernel.State.Publishes.sentLater {ok : Allowed} {state : State} {past : List Event}
    (good : state.Publishes (ok.sentIn past)) (event : Event) : state.Publishes (ok.sentIn (event :: past)) :=
  good.weaken (fun _ _ found => found) fun _ _ found => ⟨found.1, found.2.cons event⟩

/-- A step that changes no task keeps the invariant, given what it keeps of
the state. -/
private theorem _root_.Lynx.Concurrent.Kernel.Config.traced_steady {α : Type} {ok : Allowed} {g : Guarantee} {state next : State}
    {tasks : List (PID × Kernel.Task α)} {past : List Event} {event : Event} (sorted : state.Sorted)
    (none : ∀ processId, event.own processId = [])
    (kept : next.Kept (ok.sentIn (event :: past)) state fun _ => False)
    (codes : ∀ entry ∈ tasks, Task.TracedCounted ok g state past entry) (owners : OwnersFresh state tasks past)
    (alive : ∀ entry ∈ tasks, next.normalize.alive entry.1 = true) :
    next.normalize.Publishes (ok.sentIn (event :: past)) ∧
      (∀ entry ∈ tasks, Task.TracedCounted ok g next.normalize (event :: past) entry) ∧
      OwnersFresh next.normalize tasks (event :: past) := by
  refine ⟨kept.normalize.1, fun entry mem => ((codes entry mem).steady kept.2 id
    (ownHistory_of_nil none _ _)).normalize, fun owner nonempty entry mem index lt extended => ?_⟩
  rw [ownHistory_of_nil none] at nonempty
  obtain ⟨record, recordMem, recordChildren⟩ := State.normalize_source (State.mem_of_alive (alive entry mem))
  obtain ⟨previous, previousMem, previousChildren⟩ := kept.2 _ _ id recordMem
  rw [recordChildren, previousChildren, ← State.process_of_mem sorted previousMem] at lt
  exact owners owner nonempty entry mem index lt extended

/-- Every step keeps the invariant. -/
private theorem _root_.Lynx.Concurrent.Kernel.Config.traced_step {α : Type} {ok : Allowed} {g : Guarantee} {elapsed : PID → Nat → Nat}
    {past : List Event} {first next : Config α} {event : Event}
    (good : first.TracedInv ok g elapsed past) (step : Step first event next) :
    next.TracedInv ok g elapsed (event :: past) := by
  obtain ⟨within, fresh, valid, causal, good⟩ := good
  have within' := Config.Within.step within step
  have fresh' := Config.Fresh.step within fresh step
  refine ⟨within', fresh', ?_⟩
  unfold Step Config.successors at step
  cases first with
  | start env computation elapsed' turns =>
    obtain ⟨code, starts, recorded, empty⟩ := good
    have internal : ∀ processId, ownHistory processId (.internal env.currentPid :: past) = [] := fun processId => by
      rw [ownHistory_of_nil (fun _ => rfl)]; exact empty processId
    have kept : ∀ processId, g.Valid processId (ownHistory processId (.internal env.currentPid :: past)) :=
      fun processId => by rw [internal]; trivial
    have causal' : Causal (.internal env.currentPid :: past) := ⟨fun _ _ _ same => (by cases same), causal⟩
    cases starts with
    | get next' =>
      cases code with
      | get next =>
        simp only [List.mem_singleton, Prod.mk.injEq] at step
        obtain ⟨rfl, rfl⟩ := step
        exact ⟨kept, causal', next env rfl recorded, next' env rfl, recorded, internal⟩
    | set pid next' =>
      cases code with
      | set recorded' next =>
        simp only [List.mem_singleton, Prod.mk.injEq] at step
        obtain ⟨rfl, rfl⟩ := step
        rw [← pid] at next recorded'
        exact ⟨kept, causal', next, pid ▸ next', recorded', internal⟩
    | run notGet notSet =>
      cases code with
      | get => exact absurd rfl (notGet _)
      | set => exact absurd rfl (notSet _ _)
      | ok | error => simp [isRequest] at step
      | iterate unknown => cases unknown
      | schedule | send | receive | request =>
        simp only [isRequest, ite_true, List.mem_singleton, Prod.mk.injEq] at step
        obtain ⟨rfl, rfl⟩ := step
        refine ⟨kept, causal', ⟨fun _ _ mem => (by cases mem), fun processId process mem => ?_,
          fun _ mem => (by cases mem), fun _ mem => (by cases mem)⟩, ?_, fun owner nonempty => absurd (internal owner)
          nonempty⟩
        · simp only [State.initial, List.mem_singleton, Prod.mk.injEq] at mem
          obtain ⟨rfl, rfl⟩ := mem
          exact ⟨recorded, fun _ mem => (by cases mem), fun _ mem => (by cases mem)⟩
        · simp only [List.mem_singleton]
          rintro entry rfl
          refine ⟨some 0, ⟨?_, by simp [Task.root], trivial⟩, fun spawned found process mem => ?_⟩
          · show Always.Traced ok g env.currentPid (some 0) (ownHistory env.currentPid _) _
            rw [internal]
            constructor <;> assumption
          · simp only [State.initial, List.mem_singleton, Prod.mk.injEq] at mem
            obtain ⟨-, rfl⟩ := mem
            cases found; rfl
  | running state tasks finished exhausted =>
    cases exhausted with
    | true => simp at step
    | false =>
    obtain ⟨current, codes, owners⟩ := good
    have sorted : state.Sorted := within.1
    have tasksFresh : TasksFresh state tasks := fresh
    simp only [Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq, List.mem_append,
      List.mem_flatMap, List.mem_map, List.mem_filterMap] at step
    have untouched : ∀ processId, ∀ event : Event, (∀ other, event.own other = []) →
        g.Valid processId (ownHistory processId (event :: past)) := fun processId event none => by
      rw [ownHistory_of_nil none]; exact valid processId
    have steadyTasks : ∀ (next : State) (event : Event), (∀ other, event.own other = []) →
        (∀ receiver sender message, event ≠ .receive receiver sender message) →
        next.Kept (ok.sentIn (event :: past)) state (fun _ => False) →
        (∀ entry ∈ tasks, next.normalize.alive entry.1 = true) →
        (∀ processId, g.Valid processId (ownHistory processId (event :: past))) ∧ Causal (event :: past) ∧
          next.normalize.Publishes (ok.sentIn (event :: past)) ∧
          (∀ entry ∈ tasks, Task.TracedCounted ok g next.normalize (event :: past) entry) ∧
          OwnersFresh next.normalize tasks (event :: past) :=
      fun next event none differs kept alive =>
        ⟨fun processId => untouched processId event none,
          ⟨fun _ _ _ same => absurd same (differs _ _ _), causal⟩,
          Config.traced_steady sorted none kept codes owners alive⟩
    have aliveOf : ∀ {state' : State} {finished' : Option (Except Exception α)},
        Config.Fresh (.running state' tasks finished' false) → ∀ entry ∈ tasks, state'.alive entry.1 = true :=
      fun fresh' entry mem => fresh'.2.1 entry mem
    rcases step with (((⟨⟨before, ⟨processId, task⟩, after⟩, split, transition, mem, eq⟩ |
      ⟨⟨processId, _⟩, -, next', phase, eq⟩) | ⟨⟨processId, task⟩, -, unparked⟩) |
      ⟨timer, firing, eq⟩) | ⟨update, -, eq⟩
    · cases eq
      have whole := eq_of_mem_splits split
      subst whole
      obtain ⟨count, code, children⟩ := codes (processId, task) (by simp)
      have present := State.mem_of_alive (tasksFresh.2.1 (processId, task) (by simp))
      have counted : ∀ spawned, count = some spawned → (state.process processId).children = spawned :=
        fun spawned found => children spawned found _ present
      have unborn : ownHistory (Kernel.append processId [(state.process processId).children + 1]) past = [] :=
        Classical.byContradiction fun had =>
          owners _ had (processId, task) (by simp) _ (Nat.lt_succ_self _) (List.prefix_refl _)
      obtain ⟨⟨except, excepted, kept, entries⟩, holds, others, received, pids⟩ :=
        Task.traced_transitions current.sentLater current sorted present code counted unborn mem
      have outside : ∀ entry ∈ before ++ after, ¬except entry.1 := by
        intro entry mem' exceptedEntry
        have inside : entry ∈ before ++ (processId, task) :: after := by
          rcases List.mem_append.mp mem' with mem' | mem' <;> simp [mem']
        rcases excepted _ exceptedEntry with same | same
        · rcases List.mem_append.mp mem' with mem' | mem'
          · exact pairwise_before tasksFresh.1 mem' same
          · exact pairwise_after tasksFresh.1 mem' same.symm
        · exact tasksFresh.2.2.1 (processId, task) (by simp) entry inside _ (Nat.lt_succ_self _)
            (same ▸ List.prefix_refl _)
      have valid' : ∀ other, g.Valid other (ownHistory other (transition.event :: past)) := fun other => by
        by_cases same : other = processId
        · subst same
          rw [ownHistory_cons]
          exact Guarantee.valid_append (valid other) holds
        · rw [ownHistory_cons, ownAfter, others _ same]
          exact valid other
      have causal' : Causal (transition.event :: past) := ⟨received, causal⟩
      unfold Transition.apply
      by_cases exhausted : transition.exhausted = true
      · rw [ite_eq_left exhausted]
        exact ⟨valid', causal', ⟨fun _ _ mem => (by cases mem), fun _ _ mem => (by cases mem),
          fun _ mem => (by cases mem), fun _ mem => (by cases mem)⟩, by simp,
          fun _ _ _ mem => (by cases mem)⟩
      · rw [ite_eq_right exhausted]
        rw [Transition.apply, ite_eq_right exhausted] at fresh'
        have alive : ∀ entry ∈ Kernel.append (Kernel.append before transition.tasks) after,
            transition.state.normalize.alive entry.1 = true := fun entry mem => fresh'.2.1 entry mem
        refine ⟨valid', causal', kept.normalize.1, fun entry mem' => ?_,
          OwnersFresh.step sorted owners tasksFresh kept.2 excepted outside
            (fun entry mem => (entries entry mem).2) pids others alive⟩
        simp only [Kernel.append_eq, List.mem_append] at mem'
        have same : ∀ entry ∈ before ++ after,
            ownHistory entry.1 (transition.event :: past) = ownHistory entry.1 past := fun entry mem => by
          have different : entry.1 ≠ processId := by
            intro same
            rcases List.mem_append.mp mem with mem | mem
            · exact pairwise_before tasksFresh.1 mem same
            · exact pairwise_after tasksFresh.1 mem same.symm
          rw [ownHistory_cons, ownAfter, others _ different]; rfl
        rcases mem' with (mem' | mem') | mem'
        · exact ((codes entry (by simp [mem'])).steady kept.2 (outside entry (by simp [mem']))
            (same entry (by simp [mem']))).normalize
        · exact (entries entry mem').1.normalize
        · exact ((codes entry (by simp [mem'])).steady kept.2 (outside entry (by simp [mem']))
            (same entry (by simp [mem']))).normalize
    · cases eq
      exact steadyTasks _ (.phase processId) (fun _ => rfl) (fun _ _ _ same => by cases same)
        ((State.Kept.refl (current.sentLater _) _).phases processId phase) (aliveOf fresh')
    · simp only [Option.map_eq_some_iff] at unparked
      obtain ⟨-, -, eq⟩ := unparked
      cases eq
      exact steadyTasks _ (.unpark processId) (fun _ => rfl) (fun _ _ _ same => by cases same)
        ((State.Kept.refl (current.sentLater _) _).unpark processId) (aliveOf fresh')
    · cases eq
      exact steadyTasks _ (.fire timer.reference) (fun _ => rfl) (fun _ _ _ same => by cases same)
        ((State.Kept.refl (current.sentLater _) _).fire timer
          ((current.sentLater (.fire timer.reference)).2.2.1 _ (firstOfEach_mem firing))) (aliveOf fresh')
    · cases eq
      exact steadyTasks _ (.commit update.owner) (fun _ => rfl) (fun _ _ _ same => by cases same)
        (State.Kept.refl (current.sentLater _) _).commit (aliveOf fresh')

/-- The invariant along a run, after a history of its earlier events. -/
private theorem _root_.Lynx.Concurrent.Kernel.Run.tracedInv {α : Type} {ok : Allowed} {g : Guarantee} {elapsed : PID → Nat → Nat}
    {first last : Config α} {events : List Event} (run : Run first events last) :
    ∀ {past : List Event}, first.TracedInv ok g elapsed past →
      last.TracedInv ok g elapsed (events.reverse ++ past) := by
  induction run with
  | refl => intro past good; simpa using good
  | step step _ ih =>
    intro past good
    have := ih (Config.traced_step good step)
    simpa [List.reverse_cons, List.append_assoc] using this

/-- Every run from code traced from no history (`Always.Traced`) has every own
event of every process satisfy `g` at the process's own history before it, and
every message received delivered by an earlier event. -/
theorem _root_.Lynx.Concurrent.Kernel.Run.traced {α : Type} {ok : Allowed} {g : Guarantee} {env : Environment} {computation : Result α}
    {elapsed : PID → Nat → Nat} (code : Always.Traced ok g env.currentPid (some 0) [] computation)
    (starts : StartsAs env.currentPid computation)
    (recorded : ∀ state, env.recorded = some state → ok env.currentPid state)
    {events : List Event} {last : Config α} (run : Run (.start env computation elapsed) events last) :
    (∀ processId, g.Valid processId (ownHistory processId events.reverse)) ∧ Causal events.reverse := by
  have good : (Config.start env computation elapsed).TracedInv ok g elapsed [] :=
    ⟨rfl, trivial, fun _ => trivial, trivial, code, starts, recorded, fun _ => rfl⟩
  have last := Run.tracedInv run good
  simp only [List.append_nil] at last
  exact ⟨last.2.2.1, last.2.2.2.1⟩

end Lynx.Concurrent.Always

namespace Lynx.Concurrent.Always

open Lynx.Concurrent.Kernel

/-- Traced code (`Always.Traced`) that spawns or loops in none of its own
steps, returning only values `returns` holds of, and raising only exceptions
`raising` holds of, at the own history it ends with. -/
inductive Returns (ok : Allowed) (g : Guarantee) :
    (self : PID) → (history : List Event) → {β : Type} → (List Event → β → Prop) →
      (List Event → Exception → Prop) → Result β → Prop where
  | ok {self : PID} {history : List Event} {β : Type} {returns : List Event → β → Prop}
      {raising : List Event → Exception → Prop} {value : β}
      (returned : returns history value) : Returns ok g self history returns raising (.ok value)
  | error {self : PID} {history : List Event} {β : Type} {returns : List Event → β → Prop}
      {raising : List Event → Exception → Prop} {exception : Exception}
      (raised : raising history exception) :
      Returns ok g self history returns raising (.error (α := β) exception)
  | get (next : ∀ env : Environment, env.currentPid = self → (∀ state, env.recorded = some state → ok self state) →
      Returns ok g self history returns raising (continuation env)) :
      Returns ok g self history returns raising (.get continuation)
  | set (recorded : ∀ state, env.recorded = some state → ok self state)
      (next : Returns ok g self history returns raising continuation) :
      Returns ok g self history returns raising (.set env continuation)
  | send (sent : ok.receives destination message)
      (guarantee : g.holds self history (.send self destination message))
      (next : Returns ok g self (.send self destination message :: history) returns raising continuation) :
      Returns ok g self history returns raising (.send destination message continuation)
  | receive {self : PID} {history : List Event} {β γ : Type} {returns : List Event → β → Prop}
      {raising : List Event → Exception → Prop} {timeout : ReceiveTimeout}
      {select : Environment → Sender → Term → Option γ} {continuation : Option γ → Result β}
      (guarantee : ∀ sender message, ok.receives self message → g.holds self history (.receive self sender message))
      (next : ∀ env sender message value, env.currentPid = self → ok.receives self message →
        select env sender message = some value →
        Returns ok g self (.receive self sender message :: history) returns raising (continuation (some value)))
      (timeoutGuarantee : g.holds self history (.timeout self))
      (timedOut : Returns ok g self (.timeout self :: history) returns raising (continuation none)) :
      Returns ok g self history returns raising (.receive timeout select continuation)
  | request (states : ∀ state, query.states state → ok self state)
      (messages : ∀ target message, query.messages self target message → ok.receives target message)
      (unlooped : ∀ fuel argument, query ≠ .iterate fuel argument)
      (guarantee : ∀ reply, query.replies reply → g.Holds self history ((Event.request self query (some reply)).own self))
      (next : ∀ reply history', query.replies reply → (history' = history ∧ query.defers ∨
          history' = ownAfter self (.request self query (some reply)) history) →
        Returns ok g self history' returns raising (continuation reply)) :
      Returns ok g self history returns raising (.request query continuation)

/-- Code that spawns nothing returns anything at any history, for a process
whose every event `g` holds of. -/
theorem _root_.Lynx.Result.Childless.returns {ok : Allowed} {g : Guarantee} {self : PID} {β : Type}
    {code : Result β} (childless : Result.Childless ok self code) (holds : ∀ history event, g.holds self history event)
    (history : List Event) :
    Returns ok g self history (fun _ _ => True) (fun _ _ => True) code := by
  have all : ∀ history events, g.Holds self history events := by
    intro history events
    induction events generalizing history with
    | nil => trivial
    | cons event events ih => exact ⟨holds _ _, ih _⟩
  induction childless generalizing history with
  | ok => exact .ok trivial
  | error => exact .error trivial
  | get _ ih => exact .get fun env pid recorded => ih env pid recorded _
  | set recorded _ ih => exact .set recorded (ih _)
  | send sent _ ih => exact .send sent (holds _ _) (ih _)
  | receive _ ih =>
    exact .receive (fun _ _ _ => holds _ _) (fun env sender message value pid allowed selected =>
      ih _ (fun value' same => by cases same; exact ⟨env, sender, message, pid, allowed, selected⟩) _)
      (holds _ _) (ih _ (fun _ found => by cases found) _)
  | request states messages unlooped _ ih =>
    exact .request states messages unlooped (fun _ _ => all _ _) fun reply history' _ _ => ih reply _

end Lynx.Concurrent.Always

namespace Lynx.Concurrent.Always.Returns

open Lynx.Concurrent Lynx.Concurrent.Kernel

variable {ok : Allowed} {g : Guarantee} {self : PID}

/-- Code that returns at some history, followed by traced code from it. -/
theorem traced {β γ : Type} {history : List Event} {returns : List Event → β → Prop}
    {raising : List Event → Exception → Prop} {code : Result β} {next : β → Result γ} {count : Option Nat}
    (first : Returns ok g self history returns raising code)
    (rest : ∀ history' value, returns history' value → Always.Traced ok g self count history' (next value)) :
    Always.Traced ok g self count history (Result.bind code next) := by
  induction first with
  | ok returned => exact rest _ _ returned
  | error => exact .error
  | get _ ih => exact .get fun env pid recorded => ih env pid recorded rest
  | set recorded _ ih => exact .set recorded (ih rest)
  | send sent guarantee _ ih => exact .send sent guarantee (ih rest)
  | receive guarantee _ timeoutGuarantee _ ih ihTimeout =>
    exact .receive guarantee (fun env sender message value pid allowed selected =>
      ih env sender message value pid allowed selected rest) timeoutGuarantee (ihTimeout rest)
  | request states messages unlooped guarantee _ ih =>
    exact .request states messages unlooped guarantee fun reply history' replies same => ih reply history' replies same rest

theorem bind {β γ : Type} {history : List Event} {returns : List Event → β → Prop}
    {returns' : List Event → γ → Prop} {raising : List Event → Exception → Prop} {code : Result β}
    {next : β → Result γ} (first : Returns ok g self history returns raising code)
    (rest : ∀ history' value, returns history' value → Returns ok g self history' returns' raising (next value)) :
    Returns ok g self history returns' raising (Result.bind code next) := by
  induction first with
  | ok returned => exact rest _ _ returned
  | error raised => exact .error raised
  | get _ ih => exact .get fun env pid recorded => ih env pid recorded rest
  | set recorded _ ih => exact .set recorded (ih rest)
  | send sent guarantee _ ih => exact .send sent guarantee (ih rest)
  | receive guarantee _ timeoutGuarantee _ ih ihTimeout =>
    exact .receive guarantee (fun env sender message value pid allowed selected =>
      ih env sender message value pid allowed selected rest) timeoutGuarantee (ihTimeout rest)
  | request states messages unlooped guarantee _ ih =>
    exact .request states messages unlooped guarantee fun reply history' replies same => ih reply history' replies same rest

/-- Handling the exceptions of code with a handler, which `Exception.exhausted` skips. -/
theorem handle {β : Type} {history : List Event} {returns : List Event → β → Prop}
    {raising raising' : List Event → Exception → Prop} {code : Result β} {handler : Exception → Result β}
    (first : Returns ok g self history returns raising code)
    (exhausted : ∀ history', raising history' .exhausted → raising' history' .exhausted)
    (handled : ∀ history' exception, exception ≠ .exhausted → raising history' exception →
      Returns ok g self history' returns raising' (handler exception)) :
    Returns ok g self history returns raising' (Result.handle code handler) := by
  induction first with
  | ok returned => exact .ok returned
  | error raised =>
    rename_i exception
    cases exception with
    | exhausted => exact .error (exhausted _ raised)
    | _ => exact handled _ _ (by simp) raised
  | get _ ih => exact .get fun env pid recorded => ih env pid recorded exhausted handled
  | set recorded _ ih => exact .set recorded (ih exhausted handled)
  | send sent guarantee _ ih => exact .send sent guarantee (ih exhausted handled)
  | receive guarantee _ timeoutGuarantee _ ih ihTimeout =>
    exact .receive guarantee (fun env sender message value pid allowed selected =>
      ih env sender message value pid allowed selected exhausted handled) timeoutGuarantee
      (ihTimeout exhausted handled)
  | request states messages unlooped guarantee _ ih =>
    exact .request states messages unlooped guarantee fun reply history' replies same =>
      ih reply history' replies same exhausted handled

theorem tryWith {β γ : Type} {history : List Event} {returns : List Event → β → Prop}
    {returns' : List Event → γ → Prop} {raising raising' : List Event → Exception → Prop}
    {code : Result β} {next : β → Result γ} {handler : Exception → Result γ}
    (first : Returns ok g self history returns raising code)
    (exhausted : ∀ history', raising history' .exhausted → raising' history' .exhausted)
    (rest : ∀ history' value, returns history' value → Returns ok g self history' returns' raising' (next value))
    (handled : ∀ history' exception, exception ≠ .exhausted → raising history' exception →
      Returns ok g self history' returns' raising' (handler exception)) :
    Returns ok g self history returns' raising' (Result.tryWith code next handler) := by
  unfold Result.tryWith
  refine bind (returns := fun history' reply => match reply with
      | .ok value => returns history' value
      | .error exception => exception ≠ .exhausted ∧ raising history' exception) ?_ ?_
  · refine handle (raising := raising) ?_ exhausted fun _ exception other raised => .ok ⟨other, raised⟩
    exact bind first fun _ value returned => .ok returned
  · intro history' reply holds
    cases reply with
    | ok value => exact rest _ value holds
    | error exception => exact handled _ exception holds.1 holds.2

/-- Code that returns is traced, at any count. -/
theorem toTraced {β : Type} {history : List Event} {returns : List Event → β → Prop}
    {raising : List Event → Exception → Prop} {code : Result β} {count : Option Nat}
    (first : Returns ok g self history returns raising code) :
    Always.Traced ok g self count history code := by
  induction first with
  | ok => exact .ok
  | error => exact .error
  | get _ ih => exact .get ih
  | set recorded _ ih => exact .set recorded ih
  | send sent guarantee _ ih => exact .send sent guarantee ih
  | receive guarantee _ timeoutGuarantee _ ih ihTimeout => exact .receive guarantee ih timeoutGuarantee ihTimeout
  | request states messages unlooped guarantee _ ih => exact .request states messages unlooped guarantee ih

/-- Code that returns, with its exceptions handled, followed by traced code. -/
theorem tryWithTraced {β γ : Type} {history : List Event} {returns : List Event → β → Prop}
    {raising : List Event → Exception → Prop} {code : Result β} {next : β → Result γ}
    {handler : Exception → Result γ} {count : Option Nat}
    (first : Returns ok g self history returns raising code)
    (rest : ∀ history' value, returns history' value → Always.Traced ok g self count history' (next value))
    (handled : ∀ history' exception, exception ≠ .exhausted → raising history' exception →
      Always.Traced ok g self count history' (handler exception)) :
    Always.Traced ok g self count history (Result.tryWith code next handler) := by
  unfold Result.tryWith
  refine traced (raising := raising) (returns := fun history' reply => match reply with
      | .ok value => returns history' value
      | .error exception => exception ≠ .exhausted ∧ raising history' exception) ?_ ?_
  · refine handle (raising := raising) ?_ (fun _ raised => raised) fun _ exception other raised =>
      .ok ⟨other, raised⟩
    exact bind first fun _ value returned => .ok returned
  · intro history' reply holds
    cases reply with
    | ok value => exact rest _ value holds
    | error exception => exact handled _ exception holds.1 holds.2

/-- Code returns and raises what any laxer predicates allow. -/
theorem weaken {β : Type} {history : List Event} {returns returns' : List Event → β → Prop}
    {raising raising' : List Event → Exception → Prop} {code : Result β}
    (first : Returns ok g self history returns raising code)
    (returned : ∀ history' value, returns history' value → returns' history' value)
    (raised : ∀ history' exception, raising history' exception → raising' history' exception) :
    Returns ok g self history returns' raising' code := by
  induction first with
  | ok holds => exact .ok (returned _ _ holds)
  | error holds => exact .error (raised _ _ holds)
  | get _ ih => exact .get fun env pid recorded => ih env pid recorded returned raised
  | set recorded _ ih => exact .set recorded (ih returned raised)
  | send sent guarantee _ ih => exact .send sent guarantee (ih returned raised)
  | receive guarantee _ timeoutGuarantee _ ih ihTimeout =>
    exact .receive guarantee (fun env sender message value pid allowed selected =>
      ih env sender message value pid allowed selected returned raised) timeoutGuarantee
      (ihTimeout returned raised)
  | request states messages unlooped guarantee _ ih =>
    exact .request states messages unlooped guarantee fun reply history' replies same =>
      ih reply history' replies same returned raised

/-- Code followed by more code, whose exceptions the second's admit. -/
theorem bindWeaken {β γ : Type} {history : List Event} {returns : List Event → β → Prop}
    {returns' : List Event → γ → Prop} {raising raising' : List Event → Exception → Prop} {code : Result β}
    {next : β → Result γ} (first : Returns ok g self history returns raising code)
    (raised : ∀ history' exception, raising history' exception → raising' history' exception)
    (rest : ∀ history' value, returns history' value → Returns ok g self history' returns' raising' (next value)) :
    Returns ok g self history returns' raising' (Result.bind code next) :=
  bind (weaken first (fun _ _ returned => returned) raised) rest

/-- Pure code returns its value, or raises its exception, at once. -/
theorem ofExcept {β : Type} {history : List Event} {returns : List Event → β → Prop}
    {raising : List Event → Exception → Prop} {reply : Except Exception β}
    (returned : ∀ value, reply = .ok value → returns history value)
    (raised : ∀ exception, reply = .error exception → raising history exception) :
    Returns ok g self history returns raising (Result.ofExcept reply) := by
  cases reply with
  | ok value => exact .ok (returned value rfl)
  | error exception => exact .error (raised exception rfl)

end Lynx.Concurrent.Always.Returns

namespace Lynx.Concurrent.Always

open Lynx.Concurrent.Kernel

open Lynx

attribute [local instance high] Kernel.pidBEq

/-! ### Histories

Where an event of a process's own history comes from in a run, what its
guarantee says there, and which of two events came first. -/

theorem ownHistory_append (self : PID) :
    ∀ (later rest : List Event), ∃ extra, ownHistory self (later ++ rest) = extra ++ ownHistory self rest
  | [], rest => ⟨[], rfl⟩
  | event :: later, rest => by
    obtain ⟨extra, same⟩ := ownHistory_append self later rest
    refine ⟨(event.own self).reverse ++ extra, ?_⟩
    show ownAfter self event (ownHistory self (later ++ rest)) = _
    rw [same, ownAfter, List.append_assoc]

theorem Guarantee.valid_suffix {g : Guarantee} {self : PID} :
    ∀ {extra history : List Event}, g.Valid self (extra ++ history) → g.Valid self history
  | [], _, valid => valid
  | _ :: extra, _, valid => Guarantee.valid_suffix (extra := extra) valid.2

theorem Guarantee.holds_of_valid {g : Guarantee} {self : PID} :
    ∀ {events history : List Event}, g.Valid self (events.reverse ++ history) → g.Holds self history events
  | [], _, _ => trivial
  | event :: events, history, valid => by
    rw [List.reverse_cons, List.append_assoc] at valid
    have rest := Guarantee.holds_of_valid (events := events) (history := event :: history) valid
    exact ⟨(Guarantee.valid_suffix (extra := events.reverse) valid).1, rest⟩

/-- The guarantee at an event of a run, for the process taking it. -/
theorem Guarantee.at_split {g : Guarantee} {self : PID} {past later earlier : List Event} {event : Event}
    (valid : g.Valid self (ownHistory self past)) (split : past = later ++ event :: earlier) :
    g.Holds self (ownHistory self earlier) (event.own self) := by
  subst split
  obtain ⟨extra, same⟩ := ownHistory_append self later (event :: earlier)
  rw [same] at valid
  have valid := Guarantee.valid_suffix valid
  exact Guarantee.holds_of_valid valid

/-- A message received at an event of a causal run was delivered earlier. -/
theorem Causal.at_split {later earlier : List Event} {receiver : PID} {sender : Sender} {message : Term} :
    Causal (later ++ .receive receiver sender message :: earlier) → Sent earlier receiver message := by
  induction later with
  | nil => exact fun causal => causal.1 _ _ _ rfl
  | cons _ later ih => exact fun causal => ih causal.2

/-- An event of a process's own history comes from an event of the run, at
some point of it. -/
theorem ownHistory_mem {self : PID} {event : Event} :
    ∀ {past : List Event}, event ∈ ownHistory self past →
      ∃ later global earlier, past = later ++ global :: earlier ∧ event ∈ global.own self
  | [], mem => by cases mem
  | global :: past, mem => by
    rw [ownHistory_cons, ownAfter, List.mem_append, List.mem_reverse] at mem
    rcases mem with mem | mem
    · exact ⟨[], global, past, rfl, mem⟩
    · obtain ⟨later, found, earlier, rfl, inside⟩ := ownHistory_mem mem
      exact ⟨global :: later, found, earlier, rfl, inside⟩

/-- The own events of an event of a run are in the own history from any
point after it. -/
theorem own_mem_ownHistory {self : PID} {event global : Event} {middle earlier : List Event}
    (mem : event ∈ global.own self) : event ∈ ownHistory self (middle ++ global :: earlier) := by
  obtain ⟨extra, same⟩ := ownHistory_append self middle (global :: earlier)
  rw [same, ownHistory_cons, ownAfter]
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_reverse.mpr mem))

end Lynx.Concurrent.Always

namespace Lynx.Concurrent.Always

open Lynx.Concurrent.Kernel

open Lynx

attribute [local instance high] Kernel.pidBEq

/-! ### Senders -/

/-- A message an event of a process delivers: one it sends, or one a request
of its, answered, delivers. -/
@[expose] def Sends (self : PID) (event : Event) (message : Term) : Prop :=
  (∃ target, event = .send self target message) ∨
  ∃ query reply target, event = .request self query (some reply) ∧ query.messages self target message

/-- The message of a request that sends: one it names, or a table's transfer. -/
theorem messages_shape {query : Request} {self target : PID} {message : Term}
    (sends : query.messages self target message) :
    (∃ alias, query = .sendAlias alias message) ∨ (∃ destination duration, query = .startTimer destination message duration) ∨
      ∃ reference giver gift, message = Table.transfer reference giver gift := by
  unfold Request.messages at sends
  split at sends
  · exact .inl ⟨_, by rw [sends.2]⟩
  · exact .inr (.inl ⟨_, _, by rw [sends.2]⟩)
  · exact .inr (.inr ⟨_, _, _, sends.2⟩)
  · obtain ⟨-, reference, giver, same⟩ := sends
    exact .inr (.inr ⟨_, _, _, same⟩)
  · obtain ⟨-, giver, same⟩ := sends
    exact .inr (.inr ⟨_, _, _, same⟩)
  · cases sends

/-- A message an event delivers to a process was sent to it by an own event
of some process, whose guarantee held at its own history before it, which
takes in every own event of that process before the delivering one. -/
theorem delivered_by {g : Guarantee} {past later earlier : List Event} {delivering : Event}
    (valid : ∀ pid, g.Valid pid (ownHistory pid past)) (split : past = later ++ delivering :: earlier)
    {target : PID} {message : Term} (delivers : delivering.Delivers target message) :
    ∃ sender event before, g.holds sender before event ∧ Sends sender event message ∧
      event.Delivers target message ∧ event ∈ delivering.own sender ∧ (before = ownHistory sender earlier ∨
        ∃ query reply, before = .request sender query reply :: ownHistory sender earlier) := by
  cases delivering with
  | send sender receiver sent =>
    obtain ⟨same, rfl⟩ := delivers
    have holds := Guarantee.at_split (valid sender) split
    simp only [Event.own, beq_self_eq_true, ite_true, Guarantee.Holds] at holds
    exact ⟨sender, _, _, holds.1, .inl ⟨_, rfl⟩, ⟨same, rfl⟩, by simp [Event.own], .inl rfl⟩
  | monitorSend sender receiver alias reference sent =>
    obtain ⟨same, rfl⟩ := delivers
    have holds := Guarantee.at_split (valid sender) split
    simp only [Event.own, beq_self_eq_true, ite_true, Guarantee.Holds] at holds
    exact ⟨sender, _, _, holds.2.1, .inl ⟨_, rfl⟩, ⟨same, rfl⟩, by simp [Event.own], .inr ⟨_, _, rfl⟩⟩
  | request sender query reply =>
    cases reply with
    | none => cases delivers
    | some reply =>
      have awaits : query.isPersistentAwait = false := by cases query <;> first | rfl | cases delivers
      have holds := Guarantee.at_split (valid sender) split
      simp only [Event.own, beq_self_eq_true, awaits, Bool.not_false, Bool.and_self, ite_true,
        Guarantee.Holds] at holds
      exact ⟨sender, _, _, holds.1, .inr ⟨_, _, _, rfl, delivers⟩, delivers, by simp [Event.own, awaits], .inl rfl⟩
  | _ => cases delivers

/-- A receive in a process's own history is an event of the run. -/
theorem receive_split {self : PID} {sender : Sender} {message : Term} {earlier : List Event}
    (mem : .receive self sender message ∈ ownHistory self earlier) :
    ∃ later' earlier', earlier = later' ++ .receive self sender message :: earlier' := by
  obtain ⟨later', found, earlier', rfl, inside⟩ := ownHistory_mem mem
  cases found with
  | receive receiver sender' message' =>
    simp only [Event.own, beq_iff_eq] at inside
    split at inside
    · simp only [List.mem_singleton, Event.receive.injEq] at inside
      obtain ⟨rfl, rfl, rfl⟩ := inside
      exact ⟨later', earlier', rfl⟩
    · cases inside
  | request _ _ reply => cases reply <;> simp [Event.own] at inside
  | _ => simp [Event.own] at inside

/-- A message received by a process in a causal run was delivered by an
earlier event, unless it is an exit or monitor message. -/
theorem received_delivered {past later earlier : List Event} {self : PID} {sender : Sender} {message : Term}
    (causal : Causal past) (split : past = later ++ .receive self sender message :: earlier)
    (plain : ∀ source reason, message ≠ .tuple #[.atom "EXIT", .pid source, reason])
    (unmonitored : ∀ reference source reason,
      message ≠ .tuple #[.atom "DOWN", .reference reference, .atom "process", .pid source, reason]) :
    ∃ later' delivering earlier', earlier = later' ++ delivering :: earlier' ∧ delivering.Delivers self message := by
  subst split
  rcases Causal.at_split causal with ⟨source, reason, same⟩ | ⟨reference, source, reason, same⟩ |
    ⟨delivering, mem, delivers⟩
  · exact absurd same (plain _ _)
  · exact absurd same (unmonitored _ _ _)
  · obtain ⟨later', earlier', rfl⟩ := List.append_of_mem mem
    exact ⟨later', delivering, earlier', rfl, delivers⟩

end Lynx.Concurrent.Always

namespace Lynx.Concurrent.Always

open Lynx.Concurrent.Kernel

open Lynx

attribute [local instance high] Kernel.pidBEq

/-! ### Positions

Where an event is in a process's own history, and what holds there. A law
over several processes compares events of one process at a time, each found
in the own history of that process at the same point of a run, and follows
each message received to the event that sent it (`received_from`). -/

/-- An event of a history, most recent first, with the history before it. -/
@[expose] def Occurs (history : List Event) (event : Event) (before : List Event) : Prop :=
  ∃ later, history = later ++ event :: before

/-- An event before another occurs before it, in the same history. -/
theorem Occurs.earlier {history before : List Event} {event found : Event} (occurs : Occurs history event before)
    (mem : found ∈ before) : ∃ before', Occurs history found before' ∧ Occurs before found before' := by
  obtain ⟨later, rfl⟩ := occurs
  obtain ⟨middle, before', rfl⟩ := List.append_of_mem mem
  exact ⟨before', ⟨later ++ event :: middle, by simp⟩, middle, rfl⟩

/-- Of two events of a history, one is the other, or occurs before it. -/
theorem Occurs.order {history before before' : List Event} {event event' : Event}
    (occurs : Occurs history event before) (occurs' : Occurs history event' before') :
    (event = event' ∧ before = before') ∨ Occurs before event' before' ∨ Occurs before' event before := by
  obtain ⟨later, rfl⟩ := occurs
  obtain ⟨later', same⟩ := occurs'
  rcases List.append_eq_append_iff.mp same with ⟨_ | ⟨_, middle⟩, rfl, shape⟩ | ⟨_ | ⟨_, middle⟩, rfl, shape⟩
  · simp only [List.nil_append, List.cons.injEq] at shape
    exact .inl shape
  · simp only [List.cons_append, List.cons.injEq] at shape
    exact .inr (.inl ⟨middle, shape.2⟩)
  · simp only [List.nil_append, List.cons.injEq] at shape
    exact .inl ⟨shape.1.symm, shape.2.symm⟩
  · simp only [List.cons_append, List.cons.injEq] at shape
    exact .inr (.inr ⟨middle, shape.2⟩)

/-- What a valid history guarantees of each of its events, at the history
before it. -/
theorem Guarantee.Valid.holds {g : Guarantee} {self : PID} {history before : List Event} {event : Event}
    (valid : g.Valid self history) (occurs : Occurs history event before) : g.holds self before event := by
  obtain ⟨later, rfl⟩ := occurs
  exact (Guarantee.valid_suffix (extra := later) valid).1

/-- Every event of a valid history satisfied the guarantee at some history
before it. -/
theorem Guarantee.Valid.mem {g : Guarantee} {self : PID} {history : List Event} {event : Event}
    (valid : g.Valid self history) (mem : event ∈ history) : ∃ before, g.holds self before event :=
  let ⟨later, before, split⟩ := List.append_of_mem mem
  ⟨before, valid.holds ⟨later, split⟩⟩

/-- The own events of an event of a run occur in the own history of the run. -/
theorem own_occurs {self : PID} {past later earlier : List Event} {global event : Event}
    (split : past = later ++ global :: earlier) (mem : event ∈ global.own self) :
    ∃ before, Occurs (ownHistory self past) event before := by
  subst split
  obtain ⟨extra, same⟩ := ownHistory_append self later (global :: earlier)
  obtain ⟨pre, post, shape⟩ := List.append_of_mem (List.mem_reverse.mpr mem)
  refine ⟨post ++ ownHistory self earlier, extra ++ pre, ?_⟩
  rw [same, ownHistory_cons, ownAfter, shape]
  simp

/-- A message a process received, other than an exit or monitor message, was
sent to it by an event of some process, which occurs in its own history at
the same point of the run and satisfies its guarantee there. -/
theorem received_from {g : Guarantee} {past before : List Event} {self : PID} {sender : Sender} {message : Term}
    (valid : ∀ pid, g.Valid pid (ownHistory pid past)) (causal : Causal past)
    (occurs : Occurs (ownHistory self past) (.receive self sender message) before)
    (plain : ∀ source reason, message ≠ .tuple #[.atom "EXIT", .pid source, reason])
    (unmonitored : ∀ reference source reason,
      message ≠ .tuple #[.atom "DOWN", .reference reference, .atom "process", .pid source, reason]) :
    ∃ source event before', Occurs (ownHistory source past) event before' ∧ g.holds source before' event ∧
      Sends source event message ∧ event.Delivers self message := by
  obtain ⟨front, same⟩ := occurs
  obtain ⟨later, earlier, split⟩ := receive_split (same ▸ List.mem_append_right front (.head _) :
    .receive self sender message ∈ ownHistory self past)
  obtain ⟨later', delivering, earlier', rfl, delivers⟩ := received_delivered causal split plain unmonitored
  have split' : past = (later ++ .receive self sender message :: later') ++ delivering :: earlier' := by
    rw [split]; simp
  obtain ⟨source, event, -, -, sends, delivered, own, -⟩ := delivered_by valid split' delivers
  obtain ⟨before', found⟩ := own_occurs split' own
  exact ⟨source, event, before', found, (valid source).holds found, sends, delivered⟩

/-! ### What histories hold

Facts of the form "some event of a history sent or received a message",
which every later event keeps, and the messages each kind of event sends. -/

variable {self : PID} {message : Term}

@[simp] theorem sends_send {sender receiver : PID} {sent : Term} :
    Sends self (.send sender receiver sent) message ↔ sender = self ∧ message = sent := by
  constructor
  · rintro (⟨_, same⟩ | ⟨_, _, _, same, -⟩) <;> cases same
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .inl ⟨_, rfl⟩

@[simp] theorem sends_request {processId : PID} {query : Request} {reply : Term} :
    Sends self (.request processId query (some reply)) message ↔
      processId = self ∧ ∃ target, query.messages self target message := by
  constructor
  · rintro (⟨_, same⟩ | ⟨_, _, target, same, delivers⟩) <;> cases same
    exact ⟨rfl, target, delivers⟩
  · rintro ⟨rfl, target, delivers⟩
    exact .inr ⟨_, _, target, rfl, delivers⟩

@[simp] theorem sends_waiting {processId : PID} {query : Request} : ¬Sends self (.request processId query none) message := by
  rintro (⟨_, same⟩ | ⟨_, _, _, same, -⟩) <;> cases same

@[simp] theorem sends_receive {receiver : PID} {sender : Sender} {received : Term} :
    ¬Sends self (.receive receiver sender received) message := by
  rintro (⟨_, same⟩ | ⟨_, _, _, same, -⟩) <;> cases same

@[simp] theorem sends_timeout {processId : PID} : ¬Sends self (.timeout processId) message := by
  rintro (⟨_, same⟩ | ⟨_, _, _, same, -⟩) <;> cases same

@[simp] theorem sends_spawn {parent child : PID} : ¬Sends self (.spawn parent child) message := by
  rintro (⟨_, same⟩ | ⟨_, _, _, same, -⟩) <;> cases same

/-- Whether an event of a history, most recent first, sent `message` as
`self` (`Sends`). -/
@[expose] def SentIn (self : PID) (message : Term) (history : List Event) : Prop :=
  ∃ event ∈ history, Sends self event message

@[simp] theorem sentIn_nil : ¬SentIn self message [] := fun ⟨_, mem, _⟩ => absurd mem List.not_mem_nil

@[simp] theorem sentIn_cons {event : Event} {history : List Event} :
    SentIn self message (event :: history) ↔ Sends self event message ∨ SentIn self message history := by
  simp only [SentIn, List.mem_cons, exists_eq_or_imp]

/-- Whether `self` received `message`, from anyone, in a history. -/
@[expose] def ReceivedIn (self : PID) (message : Term) (history : List Event) : Prop :=
  ∃ sender, .receive self sender message ∈ history

@[simp] theorem receivedIn_nil : ¬ReceivedIn self message [] := fun ⟨_, mem⟩ => absurd mem List.not_mem_nil

@[simp] theorem receivedIn_cons {event : Event} {history : List Event} :
    ReceivedIn self message (event :: history) ↔
      (∃ sender, event = .receive self sender message) ∨ ReceivedIn self message history := by
  simp only [ReceivedIn, List.mem_cons]
  constructor
  · rintro ⟨sender, same | mem⟩
    · exact .inl ⟨sender, same.symm⟩
    · exact .inr ⟨sender, mem⟩
  · rintro (⟨sender, rfl⟩ | ⟨sender, mem⟩)
    · exact ⟨sender, .inl rfl⟩
    · exact ⟨sender, .inr mem⟩

end Lynx.Concurrent.Always
