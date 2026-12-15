module

public import Lynx.Modules.Erlang.erlang

@[expose] public section

/-! Two-phase commit's consistency from what each process guarantees of its
own events: no resource manager carries `committed` while another carries
`aborted`, at any point of a run whose processes keep their guarantees and
receive only messages delivered earlier. -/

namespace TPC

open Lynx Lynx.Concurrent Lynx.Servers

/-- A cast `prepared`, `{'$gen_cast', {prepared, Pid}}`. -/
def prepared (pid : Term) : Term := .tuple #[.atom "$gen_cast", .tuple #[.atom "prepared", pid]]

/-- An outcome, `{outcome, Outcome}`. -/
def outcome (name : String) : Term := .tuple #[.atom "outcome", .atom name]

/-- The resource managers of a law with `instances` of them: the clients after
the transaction manager. -/
def IsRM (instances : Term) (pid : PID) : Prop := ∃ index, pid = [index + 2] ∧ index < count instances

/-- Whether a process sent an outcome. -/
def SentOutcome (self : PID) (history : List Event) (name : String) : Prop :=
  ∃ event ∈ history, Sends self event (outcome name)

/-- The transaction manager received a cast `prepared` naming `pid`. -/
def ReceivedPrepared (history : List Event) (pid : Term) : Prop :=
  ∃ sender, .receive [1] sender (prepared pid) ∈ history

/-- The transaction manager received casts `prepared` naming as many distinct
pids as `rms` counts. -/
def Commitable (rms : Term) (history : List Event) : Prop :=
  ∃ pids : List Term, pids.Nodup ∧ (∀ pid ∈ pids, ReceivedPrepared history pid) ∧
    Erlang.erlang.«==/2» (.integer pids.length) rms = .ok Term.true

/-- What the transaction manager sends: no cast `prepared`, `commit` only once
committable and never after `abort`, and `abort` never after `commit`. -/
def TMSends (rms : Term) (history : List Event) (message : Term) : Prop :=
  (∀ pid, message ≠ prepared pid) ∧
  (message = outcome "commit" → Commitable rms history ∧ ¬SentOutcome [1] history "abort") ∧
  (message = outcome "abort" → ¬SentOutcome [1] history "commit")

/-- A resource manager's state is `name`. -/
def RMState (state : Term) (name : String) : Prop := Term.getMapKeys [.atom "state"] state = [.atom name]

def NoNonWorking (self : PID) (history : List Event) : Prop :=
  ∀ event ∈ history, ∀ state, Client.Carries self event state → RMState state "working"

def NoPreparedSend (self : PID) (history : List Event) : Prop :=
  ∀ event ∈ history, ¬Sends self event (prepared (.pid self))

def ReceivedOutcome (self : PID) (history : List Event) (name : String) : Prop :=
  ∃ sender, .receive self sender (outcome name) ∈ history

/-- What a state a resource manager carries says of its history: it
committed once it received `commit`, and aborted once it received `abort`, or
without preparing. -/
def CarriedOk (self : PID) (history : List Event) (state : Term) : Prop :=
  (RMState state "committed" → ReceivedOutcome self history "commit") ∧
  (RMState state "aborted" → ReceivedOutcome self history "abort" ∨ NoPreparedSend self history)

/-- The guarantee of every process of a run of two-phase commit, given what
the transaction manager and the resource managers carry between turns: the
transaction manager sends as `TMSends` says, each resource manager only casts
`prepared` naming itself, while it carried only `working` states, and carries
only states its history explains, and no other process sends. -/
def guarantee (instances : Term) (tmIterates rmIterates : PID → List Event → Term → Prop) : Guarantee :=
  .ofSends
    (fun pid history message => (pid = [1] → TMSends instances history message) ∧
      (IsRM instances pid → message = prepared (.pid pid) ∧ NoNonWorking pid history) ∧
      (pid ≠ [1] → ¬IsRM instances pid → False))
    (fun pid history state => IsRM instances pid → CarriedOk pid history state)
    (fun pid history argument => (pid = [1] → tmIterates pid history argument) ∧
      (IsRM instances pid → rmIterates pid history argument))

variable {instances : Term} {tmIterates rmIterates : PID → List Event → Term → Prop}

/-! ### Who sent what -/

theorem tm_not_rm : ¬IsRM instances [1] := by
  rintro ⟨index, same, -⟩
  simp at same

/-- A process that sends an outcome is the transaction manager. -/
theorem outcome_sender {sender : PID} {before : List Event} {event : Event} {name : String}
    (holds : (guarantee instances tmIterates rmIterates).holds sender before event)
    (sends : Sends sender event (outcome name)) : sender = [1] ∧ TMSends instances before (outcome name) := by
  obtain ⟨tm, rm, other⟩ := holds.1 _ sends
  by_cases same : sender = [1]
  · exact ⟨same, tm same⟩
  · by_cases isRM : IsRM instances sender
    · have shape := (rm isRM).1
      simp [prepared, outcome] at shape
    · exact (other same isRM).elim

/-- A process that casts `prepared` naming `pid` is a resource manager, `pid`
itself, which carried only `working` states before. -/
theorem prepared_sender {sender : PID} {before : List Event} {event : Event} {pid : Term}
    (holds : (guarantee instances tmIterates rmIterates).holds sender before event)
    (sends : Sends sender event (prepared pid)) :
    IsRM instances sender ∧ pid = .pid sender ∧ NoNonWorking sender before := by
  obtain ⟨tm, rm, other⟩ := holds.1 _ sends
  by_cases same : sender = [1]
  · exact absurd rfl ((tm same).1 pid)
  · by_cases isRM : IsRM instances sender
    · obtain ⟨shape, noNonWorking⟩ := rm isRM
      simp only [prepared, Term.tuple.injEq, List.cons.injEq, Array.mk.injEq, and_true, true_and] at shape
      exact ⟨isRM, shape, noNonWorking⟩
    · exact (other same isRM).elim

/-- No event sends both outcomes. -/
theorem sends_one_outcome {self : PID} {event : Event} (commit : Sends self event (outcome "commit"))
    (abort : Sends self event (outcome "abort")) : False := by
  rcases commit with ⟨_, rfl⟩ | ⟨query, reply, target, rfl, delivers⟩
  · rcases abort with ⟨_, same⟩ | ⟨_, _, _, same, -⟩ <;> simp [outcome] at same
  · rcases abort with ⟨_, same⟩ | ⟨_, _, _, same, delivers'⟩
    · cases same
    · cases same
      rcases messages_shape delivers with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, same⟩
      · simp [Request.messages, outcome] at delivers'
      · simp [Request.messages, outcome] at delivers'
      · simp [Table.transfer, outcome] at same

/-- What a resource manager carries at a point of a run says of its history. -/
theorem carried_ok {past before : List Event} {self : PID} {event : Event} {state : Term}
    (valid : ∀ pid, (guarantee instances tmIterates rmIterates).Valid pid (ownHistory pid past))
    (occurs : Occurs (ownHistory self past) event before) (isRM : IsRM instances self)
    (carries : Client.Carries self event state) : CarriedOk self before state :=
  ((valid self).holds occurs).2 _ carries isRM

theorem plain_outcome {name : String} : ∀ source reason, outcome name ≠ .tuple #[.atom "EXIT", .pid source, reason] := by
  intro _ _ same; simp [outcome] at same

theorem unmonitored_outcome {name : String} : ∀ reference source reason,
    outcome name ≠ .tuple #[.atom "DOWN", .reference reference, .atom "process", .pid source, reason] := by
  intro _ _ _ same; simp [outcome] at same

/-- The outcome a process received was sent by the transaction manager, at
an event of its own history. -/
theorem outcome_sent {past before : List Event} {self : PID} {name : String}
    (valid : ∀ pid, (guarantee instances tmIterates rmIterates).Valid pid (ownHistory pid past)) (causal : Causal past)
    (occurs : Occurs (ownHistory self past) event before) (received : ReceivedOutcome self before name) :
    ∃ sent before', Occurs (ownHistory [1] past) sent before' ∧ Sends [1] sent (outcome name) ∧
      TMSends instances before' (outcome name) := by
  obtain ⟨sender, mem⟩ := received
  obtain ⟨_, receiving, -⟩ := occurs.earlier mem
  obtain ⟨source, sent, before', found, holds, sends⟩ :=
    received_from valid causal receiving plain_outcome unmonitored_outcome
  obtain ⟨rfl, tm⟩ := outcome_sender holds sends
  exact ⟨sent, before', found, sends, tm⟩

/-! ### Counting -/

theorem count_le_of_equal {length : Nat} {rms : Term}
    (equal : Erlang.erlang.«==/2» (.integer length) rms = .ok Term.true) : count rms ≤ length := by
  cases rms <;> simp only [count, Nat.zero_le]
  rename_i value
  simp [Erlang.erlang.«==/2», Term.true, Term.false] at equal
  omega

/-- The pids of the resource managers of a law with `count` of them. -/
def rmTerms (count : Nat) : List Term := (List.range count).map fun index => .pid [index + 2]

/-- Distinct pids within the resource managers, as many as there are, include
every resource manager. -/
theorem mem_of_count {pids : List Term} {rms : Term} {pid : PID} (nodup : pids.Nodup)
    (inside : ∀ pid ∈ pids, pid ∈ rmTerms (count rms)) (equal : Erlang.erlang.«==/2» (.integer pids.length) rms = .ok Term.true)
    (isRM : IsRM rms pid) : Term.pid pid ∈ pids := by
  haveI : DecidableEq Term := fun first second => Classical.propDecidable (first = second)
  refine Classical.byContradiction fun missing => ?_
  obtain ⟨index, rfl, below⟩ := isRM
  have found : Term.pid [index + 2] ∈ rmTerms (count rms) := List.mem_map.mpr ⟨index, List.mem_range.mpr below, rfl⟩
  -- Erasing with equality, which `Term`'s own `BEq` is not lawful for.
  letI : BEq Term := instBEqOfDecidableEq
  have shorter := nodup.length_le_of_subset (l₂ := (rmTerms (count rms)).erase (.pid [index + 2]))
    fun pid mem => (List.mem_erase_of_ne fun same => missing (by rw [← same]; exact mem)).2 (inside pid mem)
  have bounded := count_le_of_equal equal
  rw [List.length_erase_of_mem found] at shorter
  simp only [rmTerms, List.length_map, List.length_range] at shorter
  omega

/-- Once committable, the transaction manager received `prepared` from every
resource manager, which each cast while it carried only `working` states. -/
theorem all_prepared {past before : List Event} {sent : Event}
    (valid : ∀ pid, (guarantee instances tmIterates rmIterates).Valid pid (ownHistory pid past)) (causal : Causal past)
    (occurs : Occurs (ownHistory [1] past) sent before) (commitable : Commitable instances before)
    {rm : PID} (isRM : IsRM instances rm) :
    ∃ cast before', Occurs (ownHistory rm past) cast before' ∧ Sends rm cast (prepared (.pid rm)) ∧
      NoNonWorking rm before' := by
  obtain ⟨pids, nodup, received, equal⟩ := commitable
  have from_rm : ∀ pid ∈ pids, ∃ source cast before', pid = .pid source ∧ IsRM instances source ∧
      Occurs (ownHistory source past) cast before' ∧ Sends source cast (prepared pid) ∧ NoNonWorking source before' := by
    intro pid mem
    obtain ⟨sender, inside⟩ := received pid mem
    obtain ⟨_, receiving, -⟩ := occurs.earlier inside
    obtain ⟨source, cast, before', found, holds, sends⟩ := received_from valid causal receiving
      (fun _ _ same => by simp [prepared] at same) fun _ _ _ same => by simp [prepared] at same
    obtain ⟨isRM, rfl, noNonWorking⟩ := prepared_sender holds sends
    exact ⟨source, cast, before', rfl, isRM, found, sends, noNonWorking⟩
  have inside : ∀ pid ∈ pids, pid ∈ rmTerms (count instances) := by
    intro pid mem
    obtain ⟨source, -, -, rfl, ⟨index, rfl, below⟩, -⟩ := from_rm pid mem
    exact List.mem_map.mpr ⟨index, List.mem_range.mpr below, rfl⟩
  obtain ⟨source, cast, before', same, -, found, sends, noNonWorking⟩ := from_rm _ (mem_of_count nodup inside equal isRM)
  cases same
  exact ⟨cast, before', found, sends, noNonWorking⟩

/-- No resource manager carries `committed` while another carries `aborted`,
at a point of a run whose processes keep their guarantees and receive only
messages delivered earlier. -/
theorem never_both {past : List Event}
    (valid : ∀ pid, (guarantee instances tmIterates rmIterates).Valid pid (ownHistory pid past)) (causal : Causal past)
    {a b : PID} (ra : IsRM instances a) (rb : IsRM instances b) {beforeA beforeB : List Event}
    {eventA eventB : Event} {stateA stateB : Term}
    (occursA : Occurs (ownHistory a past) eventA beforeA) (carriesA : Client.Carries a eventA stateA)
    (committed : RMState stateA "committed")
    (occursB : Occurs (ownHistory b past) eventB beforeB) (carriesB : Client.Carries b eventB stateB)
    (aborted : RMState stateB "aborted") : False := by
  -- The resource manager that committed received `commit`, which the
  -- transaction manager sent once committable and before any `abort`.
  obtain ⟨commit, beforeC, occursC, sendsC, tmC⟩ :=
    outcome_sent valid causal occursA ((carried_ok valid occursA ra carriesA).1 committed)
  obtain ⟨commitable, noAbort⟩ := tmC.2.1 rfl
  -- So the one that aborted cast `prepared` while working.
  obtain ⟨cast, beforeP, occursP, sendsP, noNonWorking⟩ := all_prepared valid causal occursC commitable rb
  -- It aborted after receiving `abort`, or without preparing.
  rcases (carried_ok valid occursB rb carriesB).2 aborted with received | noPrepared
  · obtain ⟨abort, beforeE, occursE, sendsE, tmE⟩ := outcome_sent valid causal occursB received
    have noCommit := tmE.2.2 rfl
    rcases occursC.order occursE with ⟨rfl, -⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact sends_one_outcome sendsC sendsE
    · exact noAbort ⟨abort, by simp, sendsE⟩
    · exact noCommit ⟨commit, by simp, sendsC⟩
  · rcases occursB.order occursP with ⟨rfl, -⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact carriesB.not_sends sendsP
    · exact noPrepared cast (by simp) sendsP
    · have working := noNonWorking eventB (by simp) stateB carriesB
      unfold RMState at working aborted
      rw [working] at aborted
      simp at aborted

end TPC
