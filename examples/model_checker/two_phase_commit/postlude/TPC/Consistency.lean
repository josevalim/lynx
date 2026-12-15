module

public import Lynx.Modules.Erlang.erlang

@[expose] public section

/-! Two-phase commit's consistency from what each process guarantees of its
own events: no resource manager carries `committed` while another carries
`aborted`, in any run whose processes keep their guarantees and receive only
messages delivered earlier. -/

namespace TPC

open Lynx Lynx.Concurrent Lynx.Servers

attribute [local instance high] Concurrent.Kernel.pidBEq

/-- A call `prepared`, `{'$gen_call', {Pid, Tag}, prepared}`. -/
def IsPrepared (message : Term) : Prop :=
  ∃ pid tag, message = .tuple #[.atom "$gen_call", .tuple #[pid, tag], .atom "prepared"]

/-- A reply with an outcome, `{Tag, Outcome}`. -/
def IsOutcome (outcome : String) (message : Term) : Prop := ∃ tag, message = .tuple #[tag, .atom outcome]

/-- Whether a process sent a reply with an outcome. -/
def SentOutcome (self : PID) (history : List Event) (outcome : String) : Prop :=
  ∃ event ∈ history, ∃ message, Sends self event message ∧ IsOutcome outcome message

/-- The transaction manager received a call `prepared` from `pid`. -/
def ReceivedPrepared (history : List Event) (pid : Term) : Prop :=
  ∃ sender tag, .receive [1] sender (.tuple #[.atom "$gen_call", .tuple #[pid, tag], .atom "prepared"]) ∈ history

/-- The transaction manager received calls `prepared` from as many distinct
callers as `rms` counts. -/
def Commitable (rms : Term) (history : List Event) : Prop :=
  ∃ pids : List Term, pids.Nodup ∧ (∀ pid ∈ pids, ReceivedPrepared history pid) ∧
    Erlang.erlang.«==/2» (.integer pids.length) rms = .ok Term.true

/-- The transaction manager's guarantee: it sends no call `prepared`, a
`commit` only once committable and never after an `abort`, and an `abort`
never after a `commit`. -/
def TMHolds (rms : Term) (history : List Event) (event : Event) : Prop :=
  ∀ message, Sends [1] event message → ¬IsPrepared message ∧
    (IsOutcome "commit" message → Commitable rms history ∧ ¬SentOutcome [1] history "abort") ∧
    (IsOutcome "abort" message → ¬SentOutcome [1] history "commit")

/-- A resource manager's state is `name`. -/
def RMState (state : Term) (name : String) : Prop := Term.getMapKeys [.atom "state"] state = [.atom name]

/-- An event carries a client's state: a turn of its loop starts with it, or
it records it as it ends (`Lynx.Servers.clientCarried`). -/
def CarriesState (self : PID) (event : Event) (state : Term) : Prop :=
  (∃ fuel remaining reply, event = .request self (.iterate fuel (.tuple #[remaining, state])) (some reply)) ∨
  ∃ recorded reply, event = .request self (.record recorded) (some reply) ∧ clientState recorded = state

def NoNonWorking (self : PID) (history : List Event) : Prop :=
  ∀ event ∈ history, ∀ state, CarriesState self event state → RMState state "working"

def NoPreparedSend (self : PID) (history : List Event) : Prop :=
  ∀ event ∈ history, ∀ message, Sends self event message → ¬IsPrepared message

def ReceivedOutcome (self : PID) (history : List Event) (outcome : String) : Prop :=
  ∃ sender tag, .receive self sender (.tuple #[tag, .atom outcome]) ∈ history

/-- What a state a resource manager carries says of its history: it
committed once it received `commit`, and aborted once it received `abort`, or
without preparing. -/
def CarriedOk (self : PID) (history : List Event) (state : Term) : Prop :=
  (RMState state "committed" → ReceivedOutcome self history "commit") ∧
  (RMState state "aborted" → ReceivedOutcome self history "abort" ∨ NoPreparedSend self history)

/-- A resource manager's guarantee: it sends only calls `prepared` naming
itself, while it carried only `working` states, and carries only states its
history explains. -/
def RMHolds (self : PID) (history : List Event) (event : Event) : Prop :=
  (∀ message, Sends self event message →
    (∃ tag, message = .tuple #[.atom "$gen_call", .tuple #[.pid self, tag], .atom "prepared"]) ∧
    NoNonWorking self history) ∧
  ∀ state, CarriesState self event state → CarriedOk self history state

/-- The resource managers of a law with `instances` of them: the clients after
the transaction manager. -/
def IsRM (instances : Term) (pid : PID) : Prop := ∃ index, pid = [index + 2] ∧ index < count instances

/-- The guarantee of every process of a run of two-phase commit, given what
the transaction manager and the resource managers carry between turns. -/
def guarantee (instances : Term) (tmIterates rmIterates : PID → List Event → Term → Prop) : Guarantee where
  holds pid history event := (pid = [1] → TMHolds instances history event) ∧
    (IsRM instances pid → RMHolds pid history event) ∧
    (pid ≠ [1] → ¬IsRM instances pid → ∀ message, ¬Sends pid event message)
  iterates pid history argument := (pid = [1] → tmIterates pid history argument) ∧
    (IsRM instances pid → rmIterates pid history argument)

/-! ### Who sent what -/

variable {instances : Term} {tmIterates rmIterates : PID → List Event → Term → Prop}

/-- A process that sends a reply with an outcome is the transaction manager. -/
theorem outcome_sender {sender : PID} {before : List Event} {event : Event} {message : Term} {outcome : String}
    (holds : (guarantee instances tmIterates rmIterates).holds sender before event)
    (sends : Sends sender event message) (shape : IsOutcome outcome message) :
    sender = [1] ∧ TMHolds instances before event := by
  obtain ⟨tm, rm, other⟩ := holds
  by_cases same : sender = [1]
  · exact ⟨same, tm same⟩
  · by_cases isRM : IsRM instances sender
    · obtain ⟨⟨tag, rfl⟩, -⟩ := (rm isRM).1 _ sends
      obtain ⟨_, shape⟩ := shape
      simp at shape
    · exact absurd sends (other same isRM _)

/-- A process that sends a call `prepared` naming `pid` is a resource
manager, `pid` itself, which carried only `working` states before. -/
theorem prepared_sender {sender : PID} {before : List Event} {event : Event} {pid tag : Term}
    (holds : (guarantee instances tmIterates rmIterates).holds sender before event)
    (sends : Sends sender event (.tuple #[.atom "$gen_call", .tuple #[pid, tag], .atom "prepared"])) :
    IsRM instances sender ∧ pid = .pid sender ∧ NoNonWorking sender before := by
  obtain ⟨tm, rm, other⟩ := holds
  by_cases same : sender = [1]
  · exact absurd ⟨_, _, rfl⟩ ((tm same) _ (same ▸ sends)).1
  · by_cases isRM : IsRM instances sender
    · obtain ⟨⟨tag', shape⟩, noNonWorking⟩ := (rm isRM).1 _ sends
      simp only [Term.tuple.injEq, List.cons.injEq, Array.mk.injEq, and_true, true_and] at shape
      exact ⟨isRM, shape.1, noNonWorking⟩
    · exact absurd sends (other same isRM _)

/-! ### Counting -/

theorem count_le_of_equal {length : Nat} {rms : Term}
    (equal : Erlang.erlang.«==/2» (.integer length) rms = .ok Term.true) : count rms ≤ length := by
  cases rms <;> simp only [count, Nat.zero_le]
  rename_i value
  simp [Erlang.erlang.«==/2», Term.true, Term.false] at equal
  omega

/-- Of two points of a run, one is the other, or before it. -/
private theorem split_order {past later earlier later' earlier' : List Event} {event event' : Event}
    (split : past = later ++ event :: earlier) (split' : past = later' ++ event' :: earlier') :
    (later = later' ∧ event = event' ∧ earlier = earlier') ∨
    (∃ middle, earlier = middle ++ event' :: earlier') ∨ (∃ middle, earlier' = middle ++ event :: earlier) := by
  rcases List.append_eq_append_iff.mp (split.symm.trans split') with ⟨_ | ⟨_, middle⟩, rfl, same⟩ | ⟨_ | ⟨_, middle⟩, rfl, same⟩ <;>
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at same
  · exact .inl ⟨(List.append_nil _).symm, same.1, same.2⟩
  · exact .inr (.inl ⟨middle, same.2⟩)
  · exact .inl ⟨List.append_nil _, same.1.symm, same.2.symm⟩
  · exact .inr (.inr ⟨middle, same.2⟩)

/-- The pids of the resource managers of a law with `count` of them. -/
def rmTerms (count : Nat) : List Term := (List.range count).map fun index => .pid [index + 2]

theorem before_superset {self : PID} {before earlier : List Event}
    (shape : before = ownHistory self earlier ∨ ∃ query reply, before = .request self query reply :: ownHistory self earlier) :
    ∀ found ∈ ownHistory self earlier, found ∈ before := by
  rcases shape with rfl | ⟨_, _, rfl⟩
  · exact fun _ mem => mem
  · exact fun _ mem => .tail _ mem

theorem receive_of_before {self : PID} {before earlier : List Event} {sender : Sender} {message : Term}
    (shape : before = ownHistory self earlier ∨ ∃ query reply, before = .request self query reply :: ownHistory self earlier)
    (mem : .receive self sender message ∈ before) : .receive self sender message ∈ ownHistory self earlier := by
  rcases shape with rfl | ⟨_, _, rfl⟩
  · exact mem
  · rcases List.mem_cons.mp mem with same | mem
    · cases same
    · exact mem

theorem carries_own {self : PID} {event : Event} {state : Term} (carries : CarriesState self event state) :
    event.own self = [event] := by
  rcases carries with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl, -⟩ <;> simp [Event.own, Request.isPersistentAwait]

theorem carried_ok {past later earlier : List Event} {self : PID} {event : Event} {state : Term}
    (valid : ∀ pid, (guarantee instances tmIterates rmIterates).Valid pid (ownHistory pid past))
    (split : past = later ++ event :: earlier) (isRM : IsRM instances self) (carries : CarriesState self event state) :
    CarriedOk self (ownHistory self earlier) state := by
  have holds := Guarantee.at_split (valid self) split
  rw [carries_own carries] at holds
  exact ((holds.1).2.1 isRM).2 state carries

/-- One event delivers no `commit` and `abort` replies both. -/
theorem delivers_one_outcome {delivering : Event} {target target' : PID} {message message' : Term}
    (delivers : delivering.Delivers target message) (delivers' : delivering.Delivers target' message')
    (commit : IsOutcome "commit" message) (abort : IsOutcome "abort" message') : False := by
  obtain ⟨tag, rfl⟩ := commit
  obtain ⟨tag', rfl⟩ := abort
  cases delivering with
  | send _ _ sent =>
    obtain ⟨-, rfl⟩ := delivers; obtain ⟨-, same⟩ := delivers'; simp at same
  | monitorSend _ _ _ _ sent =>
    obtain ⟨-, rfl⟩ := delivers; obtain ⟨-, same⟩ := delivers'; simp at same
  | request _ query reply =>
    cases reply with
    | none => cases delivers
    | some reply =>
      rcases messages_shape (query := query) delivers with ⟨alias, rfl⟩ | ⟨destination, duration, rfl⟩ |
        ⟨_, _, _, same⟩
      · obtain ⟨-, same⟩ := delivers'; simp at same
      · obtain ⟨-, same⟩ := delivers'; simp at same
      · simp [Table.transfer] at same
  | _ => cases delivers

/-- The transaction manager's reply with an outcome, received by a process. -/
theorem outcome_sent {past later earlier : List Event} {self : PID} {sender : Sender} {tag : Term} {outcome : String}
    (valid : ∀ pid, (guarantee instances tmIterates rmIterates).Valid pid (ownHistory pid past)) (causal : Causal past)
    (split : past = later ++ .receive self sender (.tuple #[tag, .atom outcome]) :: earlier) :
    ∃ later' delivering earlier' event before, past = later' ++ delivering :: earlier' ∧
      delivering.Delivers self (.tuple #[tag, .atom outcome]) ∧ TMHolds instances before event ∧
      Sends [1] event (.tuple #[tag, .atom outcome]) ∧ event ∈ delivering.own [1] ∧
      (before = ownHistory [1] earlier' ∨ ∃ query reply, before = .request [1] query reply :: ownHistory [1] earlier') := by
  obtain ⟨middle, delivering, earlier', rfl, delivers⟩ := received_delivered causal split
    (fun _ _ same => by simp at same) fun _ _ _ same => by simp at same
  have split' : past = (later ++ .receive self sender (.tuple #[tag, .atom outcome]) :: middle) ++ delivering :: earlier' := by
    rw [split]; simp
  obtain ⟨tm, event, before, holds, sends, own, shape⟩ := delivered_by valid split' delivers
  obtain ⟨rfl, tmHolds⟩ := outcome_sender holds sends ⟨tag, rfl⟩
  exact ⟨_, delivering, earlier', event, before, split', delivers, tmHolds, sends, own, shape⟩

/-- No resource manager carries `committed` while another carries `aborted`,
in a run whose processes keep their guarantees and receive only messages
delivered earlier. -/
theorem never_both {past : List Event}
    (valid : ∀ pid, (guarantee instances tmIterates rmIterates).Valid pid (ownHistory pid past)) (causal : Causal past)
    {a b : PID} (ra : IsRM instances a) (rb : IsRM instances b) {laterA earlierA laterB earlierB : List Event}
    {eventA eventB : Event} {stateA stateB : Term}
    (splitA : past = laterA ++ eventA :: earlierA) (carriesA : CarriesState a eventA stateA)
    (committed : RMState stateA "committed")
    (splitB : past = laterB ++ eventB :: earlierB) (carriesB : CarriesState b eventB stateB)
    (aborted : RMState stateB "aborted") : False := by
  haveI : DecidableEq Term := fun first second => Classical.propDecidable (first = second)
  -- The resource manager that committed received `commit`, which the
  -- transaction manager sent once committable and before any `abort`.
  obtain ⟨senderA, tagA, receivedA⟩ := (carried_ok valid splitA ra carriesA).1 committed
  obtain ⟨middleA, earlierR, rfl⟩ := receive_split receivedA
  obtain ⟨laterD, delivering, earlierD, commitEvent, beforeC, splitD, deliversD, tmCommit, sendsC, ownC, shapeC⟩ :=
    outcome_sent valid causal (later := laterA ++ eventA :: middleA) (earlier := earlierR) (self := a)
      (sender := senderA) (tag := tagA) (outcome := "commit") (by rw [splitA]; simp)
  obtain ⟨⟨pids, nodup, received, equal⟩, noAbort⟩ := (tmCommit _ sendsC).2.1 ⟨tagA, rfl⟩
  -- Every caller it counted is a resource manager that prepared.
  have prepared : ∀ pid ∈ pids, ∃ rm laterP deliveringP earlierP event before tag, pid = .pid rm ∧
      IsRM instances rm ∧ past = laterP ++ deliveringP :: earlierP ∧ event ∈ deliveringP.own rm ∧
      Sends rm event (.tuple #[.atom "$gen_call", .tuple #[pid, tag], .atom "prepared"]) ∧
      NoNonWorking rm before ∧
      (before = ownHistory rm earlierP ∨ ∃ query reply, before = .request rm query reply :: ownHistory rm earlierP) := by
    intro pid mem
    obtain ⟨sender, tag, inBefore⟩ := received pid mem
    obtain ⟨middle, earlier2, rfl⟩ := receive_split (receive_of_before shapeC inBefore)
    have split2 : past = (laterD ++ delivering :: middle) ++
        .receive [1] sender (.tuple #[.atom "$gen_call", .tuple #[pid, tag], .atom "prepared"]) :: earlier2 := by
      rw [splitD]; simp
    obtain ⟨middle2, deliveringP, earlierP, rfl, delivers⟩ := received_delivered causal split2
      (fun _ _ same => by simp at same) fun _ _ _ same => by simp at same
    have splitP : past = ((laterD ++ delivering :: middle) ++
        .receive [1] sender (.tuple #[.atom "$gen_call", .tuple #[pid, tag], .atom "prepared"]) :: middle2) ++
        deliveringP :: earlierP := by rw [split2]; simp
    obtain ⟨rm, event, before, holds, sends, own, shape⟩ := delivered_by valid splitP delivers
    obtain ⟨isRM, rfl, noNonWorking⟩ := prepared_sender holds sends
    exact ⟨rm, _, deliveringP, earlierP, event, before, tag, rfl, isRM, splitP, own, sends, noNonWorking, shape⟩
  -- By counting, they include the resource manager that aborted.
  have inside : ∀ pid ∈ pids, pid ∈ rmTerms (count instances) := by
    intro pid mem
    obtain ⟨rm, -, -, -, -, -, -, rfl, ⟨index, rfl, below⟩, -⟩ := prepared pid mem
    exact List.mem_map.mpr ⟨index, List.mem_range.mpr below, rfl⟩
  have bIn : Term.pid b ∈ pids := Classical.byContradiction fun missing => by
    obtain ⟨index, rfl, below⟩ := rb
    have found : Term.pid [index + 2] ∈ rmTerms (count instances) := List.mem_map.mpr ⟨index, List.mem_range.mpr below, rfl⟩
    -- Erasing with equality, which `Term`'s own `BEq` is not lawful for.
    letI : BEq Term := instBEqOfDecidableEq
    have shorter := nodup.length_le_of_subset (l₂ := (rmTerms (count instances)).erase (.pid [index + 2]))
      fun pid mem => (List.mem_erase_of_ne fun same => missing (by rw [← same]; exact mem)).2 (inside pid mem)
    have bounded := count_le_of_equal equal
    rw [List.length_erase_of_mem found] at shorter
    simp only [rmTerms, List.length_map, List.length_range] at shorter
    omega
  obtain ⟨rm, laterP, deliveringP, earlierP, prepareEvent, beforeP, tagP, same, -, splitP, ownP, sendsP, noNonWorking,
    shapeP⟩ := prepared _ bIn
  cases same
  -- It aborted after receiving `abort`, or without preparing.
  rcases (carried_ok valid splitB rb carriesB).2 aborted with ⟨senderB, tagB, receivedB⟩ | noPrepared
  · obtain ⟨middleB, earlierR', rfl⟩ := receive_split receivedB
    obtain ⟨laterE, deliveringE, earlierE, abortEvent, beforeE, splitE, deliversE, tmAbort, sendsE, ownE, shapeE⟩ :=
      outcome_sent valid causal (later := laterB ++ eventB :: middleB) (earlier := earlierR') (self := b)
        (sender := senderB) (tag := tagB) (outcome := "abort") (by rw [splitB]; simp)
    have noCommit := (tmAbort _ sendsE).2.2 ⟨tagB, rfl⟩
    rcases split_order splitD splitE with ⟨-, rfl, -⟩ | ⟨middle, rfl⟩ | ⟨middle, rfl⟩
    · exact delivers_one_outcome deliversD deliversE ⟨tagA, rfl⟩ ⟨tagB, rfl⟩
    · exact noAbort ⟨abortEvent, before_superset shapeC _ (own_mem_ownHistory ownE), _, sendsE, tagB, rfl⟩
    · exact noCommit ⟨commitEvent, before_superset shapeE _ (own_mem_ownHistory ownC), _, sendsC, tagA, rfl⟩
  · rcases split_order splitB splitP with ⟨-, rfl, -⟩ | ⟨middle, rfl⟩ | ⟨middle, rfl⟩
    · rw [carries_own carriesB] at ownP
      rcases List.mem_singleton.mp ownP with rfl
      rcases carriesB with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl, -⟩ <;>
        rcases sendsP with ⟨_, same⟩ | ⟨_, _, _, same, sends⟩ <;>
        first | (cases same; simp [Request.messages] at sends; done) | cases same
    · exact noPrepared prepareEvent (own_mem_ownHistory ownP) _ sendsP ⟨_, _, rfl⟩
    · have working := noNonWorking eventB (before_superset shapeP _ (own_mem_ownHistory (by
        rw [carries_own carriesB]; exact List.mem_singleton_self _))) stateB carriesB
      unfold RMState at working aborted
      rw [working] at aborted
      simp at aborted

end TPC
