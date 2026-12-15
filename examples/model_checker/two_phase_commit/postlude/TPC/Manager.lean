module

public import TPC.Consistency
public import Elixir.TransactionManager
import Lynx.Runner.Traced

@[expose] public section

/-! The transaction manager keeps `TMInvariant` of its own history and state:
the pids it counts as prepared are casts it received, without duplicates, and
its outcome says which outcomes it sent so far. -/

namespace TPC

open Lynx Lynx.Concurrent Lynx.Servers Lynx.Servers.GenServer

/-- What the transaction manager's outcome says of the outcomes it sent. -/
def Decided (instances : Term) (history : List Event) (decision : Term) : Prop :=
  (decision = .atom "nil" ∧ ¬SentOutcome [1] history "commit" ∧ ¬SentOutcome [1] history "abort") ∨
  (decision = .atom "commit" ∧ Commitable instances history ∧ ¬SentOutcome [1] history "abort") ∨
  (decision = .atom "abort" ∧ ¬SentOutcome [1] history "commit")

/-- The transaction manager's state, given its own history. -/
def TMInvariant (instances : Term) (history : List Event) (state : Term) : Prop :=
  ∃ entries pids decision, state = .map entries ∧ Term.mapLookup entries (.atom "rms") = some instances ∧
    Term.mapLookup entries (.atom "prepared") = some (Term.list pids) ∧
    Term.mapLookup entries (.atom "outcome") = some decision ∧
    pids.Nodup ∧ (∀ pid ∈ pids, ReceivedPrepared history pid) ∧ Decided instances history decision

/-- What every process may record and receive: anything. The guarantee says
what matters. -/
def okAll : Allowed := .ofRecords (fun _ _ => True)

/-- What the transaction manager carries between the turns of its loop. -/
def tmIterates (instances : Term) (_ : PID) (history : List Event) (argument : Term) : Prop :=
  ∃ state action, argument = .tuple #[state, action.toTerm] ∧ TMInvariant instances history state ∧
    TracedDelivers okAll [1] action

variable {instances : Term} {rmIterates : PID → List Event → Term → Prop}

abbrev tmGuarantee (instances : Term) (rmIterates : PID → List Event → Term → Prop) : Guarantee :=
  guarantee instances (tmIterates instances) rmIterates

/-- An event of the transaction manager whose messages are as `TMSends` says
satisfies its guarantee. -/
theorem tm_holds {history : List Event} {event : Event}
    (sends : ∀ message, Sends [1] event message → TMSends instances history message) :
    (tmGuarantee instances rmIterates).holds [1] history event := by
  simp only [tmGuarantee, guarantee, Guarantee.ofSends]
  exact ⟨fun message found => ⟨fun _ => sends message found, fun isRM => absurd isRM tm_not_rm,
    fun different => absurd rfl different⟩, fun _ _ isRM => absurd isRM tm_not_rm⟩

theorem tm_silent {history : List Event} {event : Event} (silent : sendsMessage event = false) :
    (tmGuarantee instances rmIterates).holds [1] history event :=
  tm_holds fun _ found => absurd (sendsMessage_of_sends found) (by simp [silent])

/-! ### Histories -/

theorem received_cons {history : List Event} {pids : List Term} (event : Event)
    (received : ∀ pid ∈ pids, ReceivedPrepared history pid) : ∀ pid ∈ pids, ReceivedPrepared (event :: history) pid :=
  fun pid mem => let ⟨sender, inside⟩ := received pid mem; ⟨sender, .tail _ inside⟩

theorem sentOutcome_cons {self : PID} {history : List Event} {event : Event} {name : String}
    (sent : SentOutcome self (event :: history) name) (quiet : ¬Sends self event (outcome name)) :
    SentOutcome self history name := by
  obtain ⟨found, mem, sends⟩ := sent
  rcases List.mem_cons.mp mem with rfl | mem
  · exact absurd sends quiet
  · exact ⟨found, mem, sends⟩

theorem decided_cons {history : List Event} {decision : Term} {event : Event}
    (decided : Decided instances history decision) (commit : ¬Sends [1] event (outcome "commit"))
    (abort : ¬Sends [1] event (outcome "abort")) : Decided instances (event :: history) decision := by
  rcases decided with ⟨rfl, noCommit, noAbort⟩ | ⟨rfl, ⟨pids, nodup, received, equal⟩, noAbort⟩ | ⟨rfl, noCommit⟩
  · exact .inl ⟨rfl, fun sent => noCommit (sentOutcome_cons sent commit), fun sent => noAbort (sentOutcome_cons sent abort)⟩
  · exact .inr (.inl ⟨rfl, ⟨pids, nodup, received_cons event received, equal⟩,
      fun sent => noAbort (sentOutcome_cons sent abort)⟩)
  · exact .inr (.inr ⟨rfl, fun sent => noCommit (sentOutcome_cons sent commit)⟩)

/-- An event that sends no outcome keeps the invariant. -/
theorem tm_stable {history : List Event} {state : Term} {event : Event} (holding : TMInvariant instances history state)
    (commit : ¬Sends [1] event (outcome "commit")) (abort : ¬Sends [1] event (outcome "abort")) :
    TMInvariant instances (event :: history) state := by
  obtain ⟨entries, pids, decision, rfl, rms, prepared, outcomes, nodup, received, decided⟩ := holding
  exact ⟨entries, pids, decision, rfl, rms, prepared, outcomes, nodup, received_cons event received,
    decided_cons decided commit abort⟩

theorem tm_stable_silent {history : List Event} {state : Term} {event : Event}
    (holding : TMInvariant instances history state) (silent : sendsMessage event = false) :
    TMInvariant instances (event :: history) state :=
  tm_stable holding (fun found => absurd (sendsMessage_of_sends found) (by simp [silent]))
    fun found => absurd (sendsMessage_of_sends found) (by simp [silent])

/-! ### Callbacks -/

/-- `send_all/2`, traced: each outcome it sends satisfies the guarantee and
keeps `keeps`. -/
theorem sendAll_returns {dispatcher : Dispatcher} (name : String) (keeps : List Event → Prop)
    (sends : ∀ history, keeps history → TMSends instances history (outcome name))
    (step : ∀ history event, keeps history → (∀ message, Sends [1] event message → message = outcome name) →
      keeps (event :: history)) :
    ∀ (pids : Term) {history : List Event}, keeps history →
      Result.Returns okAll (tmGuarantee instances rmIterates) [1] history (fun history' _ => keeps history')
        (fun history' exception => keeps history' ∧ ∀ value, exception ≠ .throw value)
        (Elixir.TransactionManager.«send_all/2» dispatcher pids (.atom name)) := by
  intro pids
  induction pids with
  | nil => intro history holding; exact .ok holding
  | cons pid rest _ ih =>
    intro history holding
    unfold Elixir.TransactionManager.«send_all/2»
    refine Result.Returns.bind (Result.Returns.weaken (send_returns dispatcher pid (outcome name) (fun _ _ => trivial)
      fun event sent => tm_holds fun message found => (SendEvent.sends sent found) ▸ sends _ holding)
      (fun history' _ found => ?_) fun history' _ raised => ?_) fun history' _ holding' => ih holding'
    · rcases found with rfl | ⟨event, sent, rfl⟩
      · exact holding
      · exact step _ _ holding fun message found => SendEvent.sends sent found
    · obtain ⟨rfl, notThrown⟩ := raised
      exact ⟨holding, notThrown⟩
  | _ => intro history holding; unfold Elixir.TransactionManager.«send_all/2»; exact .error ⟨holding, fun _ same => by cases same⟩

/-- Whether some pid of a list is exactly equal to `pid`. -/
def Listed (pid : Term) (pids : List Term) : Prop :=
  ∃ other ∈ pids, Term.compareExact (Term.fuel pid other) pid other = .eq

theorem not_mem_of_unlisted {pid : Term} {pids : List Term} (unlisted : ¬Listed pid pids) : pid ∉ pids :=
  fun mem => unlisted ⟨pid, mem, Term.compareExact_self pid⟩

open Classical in
/-- `member?/2` of a list of pids. -/
theorem member_eq (pid : Term) (pids : List Term) :
    Elixir.TransactionManager.«member?/2» (Term.list pids) pid = .ok (if Listed pid pids then Term.true else Term.false) := by
  induction pids with
  | nil => simp [Elixir.TransactionManager.«member?/2», Listed, Term.false]
  | cons head pids ih =>
    unfold Elixir.TransactionManager.«member?/2»
    simp only [Erlang.erlang.«=:=/2», Term.equalExact_eq_decide, Lynx.Except.guard, Lynx.Except.tryWith, ih]
    by_cases same : Term.compareExact (Term.fuel pid head) pid head = .eq
    · have listed : Listed pid (head :: pids) := ⟨head, .head _, same⟩
      simp [same, listed, Term.true]
    · by_cases found : Listed pid pids
      · have listed : Listed pid (head :: pids) := let ⟨other, mem, eq⟩ := found; ⟨other, .tail _ mem, eq⟩
        simp [same, found, listed, Term.true]
      · have unlisted : ¬Listed pid (head :: pids) := by
          rintro ⟨other, mem, eq⟩
          rcases List.mem_cons.mp mem with rfl | mem
          · exact same eq
          · exact found ⟨other, mem, eq⟩
        simp [same, found, unlisted, Term.false]

/-- A message other than a cast `prepared` and the outcomes. -/
def Other (message : Term) : Prop :=
  (∀ pid, message ≠ prepared pid) ∧ message ≠ outcome "commit" ∧ message ≠ outcome "abort"

/-- An event that sends only another message satisfies the guarantee. -/
theorem tm_other_holds {history : List Event} {event : Event} {message : Term}
    (only : ∀ sent, Sends [1] event sent → sent = message) (other : Other message) :
    (tmGuarantee instances rmIterates).holds [1] history event :=
  tm_holds fun sent found => by
    rw [only _ found]
    exact ⟨other.1, fun same => absurd same other.2.1, fun same => absurd same other.2.2⟩

/-- An event that sends only another message keeps the invariant. -/
theorem tm_other_stable {history : List Event} {state : Term} {event : Event} {message : Term}
    (holding : TMInvariant instances history state) (only : ∀ sent, Sends [1] event sent → sent = message)
    (other : Other message) : TMInvariant instances (event :: history) state :=
  tm_stable holding (fun found => other.2.1 (only _ found).symm) fun found => other.2.2 (only _ found).symm

theorem outcome_name {name other : String} (same : outcome name = outcome other) : name = other := by
  simpa [outcome] using same

/-- Sending the outcome it decided satisfies the guarantee. -/
theorem tm_outcome_holds {history : List Event} {event : Event} {name : String}
    (decided : Decided instances history (.atom name)) (only : ∀ sent, Sends [1] event sent → sent = outcome name) :
    (tmGuarantee instances rmIterates).holds [1] history event :=
  tm_holds fun sent found => by
    rw [only _ found]
    refine ⟨fun _ same => by simp [outcome, prepared] at same, fun same => ?_, fun same => ?_⟩
    · cases outcome_name same
      rcases decided with ⟨same, -⟩ | ⟨-, kept⟩ | ⟨same, -⟩ <;> first | exact kept | simp at same
    · cases outcome_name same
      rcases decided with ⟨same, -⟩ | ⟨same, -⟩ | ⟨-, kept⟩ <;> first | exact kept | simp at same

/-- Sending the outcome it decided keeps it decided. -/
theorem decided_send {history : List Event} {event : Event} {name : String}
    (decided : Decided instances history (.atom name)) (only : ∀ sent, Sends [1] event sent → sent = outcome name) :
    Decided instances (event :: history) (.atom name) := by
  have other : ∀ other, name ≠ other → ¬Sends [1] event (outcome other) :=
    fun other different found => different (outcome_name (only _ found)).symm
  rcases decided with ⟨same, noCommit, noAbort⟩ | ⟨same, ⟨pids, nodup, received, equal⟩, noAbort⟩ | ⟨same, noCommit⟩ <;>
    simp only [Term.atom.injEq] at same <;> subst same
  · exact .inl ⟨rfl, fun sent => noCommit (sentOutcome_cons sent (other _ (by decide))),
      fun sent => noAbort (sentOutcome_cons sent (other _ (by decide)))⟩
  · exact .inr (.inl ⟨rfl, ⟨pids, nodup, received_cons event received, equal⟩,
      fun sent => noAbort (sentOutcome_cons sent (other _ (by decide)))⟩)
  · exact .inr (.inr ⟨rfl, fun sent => noCommit (sentOutcome_cons sent (other _ (by decide)))⟩)

theorem tm_outcome_stable {history : List Event} {event : Event} {entries : List (Term × Term)} {name : String}
    (holding : TMInvariant instances history (.map entries))
    (outcomes : Term.mapLookup entries (.atom "outcome") = some (.atom name))
    (only : ∀ sent, Sends [1] event sent → sent = outcome name) :
    TMInvariant instances (event :: history) (.map entries) := by
  obtain ⟨entries', pids, decision, same, rms, listed, outcomes', nodup, received, decided⟩ := holding
  cases same
  rw [outcomes] at outcomes'
  cases outcomes'
  exact ⟨entries, pids, _, rfl, rms, listed, outcomes, nodup, received_cons event received, decided_send decided only⟩

/-- The state after counting a pid it did not count yet. -/
theorem added_state {history : List Event} {entries : List (Term × Term)} {pids : List Term} {pid : Term}
    (rms : Term.mapLookup entries (.atom "rms") = some instances)
    (outcomes : Term.mapLookup entries (.atom "outcome") = some (.atom "nil")) (nodup : pids.Nodup)
    (unlisted : ¬Listed pid pids) (received : ∀ pid' ∈ pid :: pids, ReceivedPrepared history pid')
    (decided : Decided instances history (.atom "nil")) :
    TMInvariant instances history (.map (Term.mapPut (.atom "prepared") (.cons pid (Term.list pids)) entries)) :=
  ⟨_, pid :: pids, .atom "nil", rfl, by simp [rms], by simp, by simp [outcomes],
    List.nodup_cons.mpr ⟨not_mem_of_unlisted unlisted, nodup⟩, received, decided⟩

theorem list_injective {pids pids' : List Term} (same : Term.list pids = Term.list pids') : pids = pids' := by
  simpa using congrArg Term.properList? same

/-- What the invariant says of the outcome a state holds. -/
theorem tm_decided {history : List Event} {entries : List (Term × Term)} {decision : Term}
    (holding : TMInvariant instances history (.map entries))
    (outcomes : Term.mapLookup entries (.atom "outcome") = some decision) : Decided instances history decision := by
  obtain ⟨entries', pids, decision', same, -, -, outcomes', -, -, decided⟩ := holding
  cases same
  rw [outcomes] at outcomes'
  cases outcomes'
  exact decided

/-- Counting a pid it did not count yet, cast `prepared` in its history. -/
theorem tm_added {history : List Event} {entries : List (Term × Term)} {pids : List Term} {pid : Term}
    (holding : TMInvariant instances history (.map entries))
    (listed : Term.mapLookup entries (.atom "prepared") = some (Term.list pids))
    (outcomes : Term.mapLookup entries (.atom "outcome") = some (.atom "nil")) (unlisted : ¬Listed pid pids)
    (found : ReceivedPrepared history pid) :
    TMInvariant instances history (.map (Term.mapPut (.atom "prepared") (.cons pid (Term.list pids)) entries)) := by
  have decided := tm_decided holding outcomes
  obtain ⟨entries', pids', decision, same, rms, listed', -, nodup, received, -⟩ := holding
  cases same
  rw [listed] at listed'
  cases list_injective (Option.some.inj listed')
  exact added_state rms outcomes nodup unlisted (fun pid' mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact found
    · exact received pid' mem) decided

/-- An atom is another message. -/
theorem other_atom (name : String) : Other (.atom name) :=
  ⟨fun _ same => by simp [prepared] at same, by simp [outcome], by simp [outcome]⟩

theorem equal_result (first second : Term) :
    Erlang.erlang.«==/2» first second = .ok Term.true ∨ Erlang.erlang.«==/2» first second = .ok Term.false := by
  unfold Erlang.erlang.«==/2»
  split
  · exact .inl rfl
  · exact .inr rfl

/-- The transaction manager's state after deciding, from one without an
outcome yet. -/
theorem decided_state {history : List Event} {entries : List (Term × Term)} {pids : List Term} {name : String}
    (rms : Term.mapLookup entries (.atom "rms") = some instances)
    (prepared : Term.mapLookup entries (.atom "prepared") = some (Term.list pids))
    (nodup : pids.Nodup) (received : ∀ pid ∈ pids, ReceivedPrepared history pid)
    (decided : Decided instances history (.atom name)) :
    TMInvariant instances history (.map (Term.mapPut (.atom "outcome") (.atom name) entries)) :=
  ⟨_, pids, .atom name, rfl, by simp [rms], by simp [prepared], by simp, nodup, received, decided⟩

/-- Sending an outcome to the pids it counts as prepared, as `decide/2` does,
from a history where the transaction manager may send it, and after which it
has decided it. -/
theorem decide_returns {dispatcher : Dispatcher} {history : List Event} {entries : List (Term × Term)}
    {pids : List Term} (name : String) (rms : Term.mapLookup entries (.atom "rms") = some instances)
    (listed : Term.mapLookup entries (.atom "prepared") = some (Term.list pids)) (nodup : pids.Nodup)
    (received : ∀ pid ∈ pids, ReceivedPrepared history pid) (keeps : List Event → Prop)
    (sends : ∀ history, keeps history → TMSends instances history (outcome name))
    (step : ∀ history event, keeps history → (∀ message, Sends [1] event message → message = outcome name) →
      keeps (event :: history))
    (decided : ∀ history, keeps history → Decided instances history (.atom name)) (holding : keeps history) :
    Result.Returns okAll (tmGuarantee instances rmIterates) [1] history
      (TracedInfoReturn okAll [1] (TMInvariant instances)) (Throwing (TracedInfoReturn okAll [1] (TMInvariant instances)))
      (do
        let _ ← Elixir.TransactionManager.«send_all/2» dispatcher (Term.list pids) (.atom name)
        Result.ok (Term.tuple #[.atom "noreply", .map (Term.mapPut (.atom "outcome") (.atom name) entries)])) :=
  Result.Returns.bind (Result.Returns.weaken
    (sendAll_returns name (fun history => keeps history ∧ ∀ pid ∈ pids, ReceivedPrepared history pid)
      (fun history kept => sends history kept.1) (fun history event kept only => ⟨step history event kept.1 only,
        received_cons event kept.2⟩) _ ⟨holding, received⟩)
    (fun _ _ kept => kept) fun _ _ raised value same => absurd same (raised.2 value))
    fun _ _ kept => .ok (decided_state rms listed nodup kept.2 (decided _ kept.1))

theorem commitable_cons {history : List Event} (event : Event) (commitable : Commitable instances history) :
    Commitable instances (event :: history) :=
  let ⟨pids, nodup, received, equal⟩ := commitable; ⟨pids, nodup, received_cons event received, equal⟩

theorem other_outcome {event : Event} {name other : String} (only : ∀ message, Sends [1] event message → message = outcome name)
    (different : name ≠ other) : ¬Sends [1] event (outcome other) := fun found => by
  have same := only _ found
  simp only [outcome, Term.tuple.injEq, List.cons.injEq, Array.mk.injEq, Term.atom.injEq, and_true, true_and] at same
  exact different same.symm

/-- Committing, from a committable history where it sent no `abort`. -/
theorem commit_returns {dispatcher : Dispatcher} {history : List Event} {entries : List (Term × Term)}
    {pids : List Term} (rms : Term.mapLookup entries (.atom "rms") = some instances)
    (listed : Term.mapLookup entries (.atom "prepared") = some (Term.list pids)) (nodup : pids.Nodup)
    (received : ∀ pid ∈ pids, ReceivedPrepared history pid) (commitable : Commitable instances history)
    (noAbort : ¬SentOutcome [1] history "abort") :
    Result.Returns okAll (tmGuarantee instances rmIterates) [1] history
      (TracedInfoReturn okAll [1] (TMInvariant instances)) (Throwing (TracedInfoReturn okAll [1] (TMInvariant instances)))
      (do
        let _ ← Elixir.TransactionManager.«send_all/2» dispatcher (Term.list pids) (.atom "commit")
        Result.ok (Term.tuple #[.atom "noreply", .map (Term.mapPut (.atom "outcome") (.atom "commit") entries)])) :=
  decide_returns (dispatcher := dispatcher) (rmIterates := rmIterates) "commit" rms listed nodup received
    (fun history => Commitable instances history ∧ ¬SentOutcome [1] history "abort")
    (fun _ kept => ⟨fun _ same => by simp [outcome, prepared] at same, fun _ => kept,
      fun same => by simp [outcome] at same⟩)
    (fun _ event kept only => ⟨commitable_cons event kept.1,
      fun sent => kept.2 (sentOutcome_cons sent (other_outcome only (by decide)))⟩)
    (fun _ kept => .inr (.inl ⟨rfl, kept⟩)) ⟨commitable, noAbort⟩

/-- Aborting, from a history where it sent no `commit`. -/
theorem abort_returns {dispatcher : Dispatcher} {history : List Event} {entries : List (Term × Term)}
    {pids : List Term} (rms : Term.mapLookup entries (.atom "rms") = some instances)
    (listed : Term.mapLookup entries (.atom "prepared") = some (Term.list pids)) (nodup : pids.Nodup)
    (received : ∀ pid ∈ pids, ReceivedPrepared history pid) (noCommit : ¬SentOutcome [1] history "commit") :
    Result.Returns okAll (tmGuarantee instances rmIterates) [1] history
      (TracedInfoReturn okAll [1] (TMInvariant instances)) (Throwing (TracedInfoReturn okAll [1] (TMInvariant instances)))
      (do
        let _ ← Elixir.TransactionManager.«send_all/2» dispatcher (Term.list pids) (.atom "abort")
        Result.ok (Term.tuple #[.atom "noreply", .map (Term.mapPut (.atom "outcome") (.atom "abort") entries)])) :=
  decide_returns (dispatcher := dispatcher) (rmIterates := rmIterates) "abort" rms listed nodup received
    (fun history => ¬SentOutcome [1] history "commit")
    (fun _ kept => ⟨fun _ same => by simp [outcome, prepared] at same, fun same => by simp [outcome] at same,
      fun _ => kept⟩)
    (fun _ event kept only => fun sent => kept (sentOutcome_cons sent (other_outcome only (by decide))))
    (fun _ kept => .inr (.inr ⟨rfl, kept⟩)) noCommit

theorem handleInfo_returns {dispatcher : Dispatcher} (message state : Term) {history : List Event}
    (holding : TMInvariant instances history state) :
    Result.Returns okAll (tmGuarantee instances rmIterates) [1] history (TracedInfoReturn okAll [1] (TMInvariant instances))
      (Throwing (TracedInfoReturn okAll [1] (TMInvariant instances)))
      (Elixir.TransactionManager.«handle_info/2» dispatcher message state) := by
  have keep := holding
  obtain ⟨entries, pids, decision, rfl, rms, listed, outcomes, nodup, received, decided⟩ := holding
  unfold Elixir.TransactionManager.«handle_info/2»
  rcases decided with ⟨rfl, noCommit, noAbort⟩ | ⟨rfl, commitable, noAbort⟩ | ⟨rfl, noCommit⟩
  all_goals lynx_traced [rms, listed, outcomes, Elixir.TransactionManager.«decide/2»]
  · exact commit_returns rms listed nodup received
      ⟨pids, nodup, received, by simp only [Erlang.erlang.«==/2», ‹Term.equal _ _ _ = true›, ↓reduceIte]⟩ noAbort
  all_goals exact abort_returns rms listed nodup received noCommit

theorem handleCast_returns {dispatcher : Dispatcher} (request state : Term) {history : List Event} (sender : Sender)
    (holding : TMInvariant instances history state) :
    Result.Returns okAll (tmGuarantee instances rmIterates) [1]
      (.receive [1] sender (.tuple #[.atom "$gen_cast", request]) :: history)
      (TracedInfoReturn okAll [1] (TMInvariant instances)) (Throwing (TracedInfoReturn okAll [1] (TMInvariant instances)))
      (Elixir.TransactionManager.«handle_cast/2» dispatcher request state) := by
  have keep := tm_stable_silent (event := .receive [1] sender (.tuple #[.atom "$gen_cast", request])) holding rfl
  obtain ⟨entries, pids, decision, rfl, rms, listed, outcomes, nodup, received, decided⟩ := holding
  unfold Elixir.TransactionManager.«handle_cast/2»
  rcases decided with ⟨rfl, noCommit, noAbort⟩ | ⟨rfl, commitable, noAbort⟩ | ⟨rfl, noCommit⟩
  all_goals lynx_traced [rms, listed, outcomes, member_eq]
  all_goals first
    | exact keep
    | exact tm_added keep listed outcomes ‹¬Listed _ _› ⟨sender, .head _⟩
    | exact tm_other_holds (fun _ found => SendEvent.sends (.inl ⟨_, rfl, rfl⟩) found) (other_atom "commit")
    | exact tm_other_stable (tm_added keep listed outcomes ‹¬Listed _ _› ⟨sender, .head _⟩)
        (fun _ found => SendEvent.sends (.inl ⟨_, rfl, rfl⟩) found) (other_atom "commit")
    | exact tm_outcome_holds (tm_decided keep outcomes) (fun _ found => SendEvent.sends (.inl ⟨_, rfl, rfl⟩) found)
    | exact tm_outcome_holds (tm_decided keep outcomes) (fun _ found => SendEvent.sends (.inr ⟨_, _, rfl, rfl⟩) found)
    | exact tm_outcome_stable keep outcomes (fun _ found => SendEvent.sends (.inl ⟨_, rfl, rfl⟩) found)
    | exact tm_outcome_stable keep outcomes (fun _ found => SendEvent.sends (.inr ⟨_, _, rfl, rfl⟩) found)

/-- What a timer sends is its message. -/
theorem timer_only {destination : PID} {message reply : Term} {duration : Nat} :
    ∀ sent, Sends [1] (.request [1] (.startTimer destination message duration) (some reply)) sent → sent = message := by
  rintro sent (⟨_, same⟩ | ⟨_, _, _, same, delivers⟩) <;> cases same
  exact delivers.2

/-- The state it starts with, after events that send none of the messages the
guarantee is about. -/
theorem tm_initial {history : List Event} (quiet : ∀ event ∈ history, ∀ sent, Sends [1] event sent → Other sent) :
    TMInvariant instances history
      (.map [(.atom "rms", instances), (.atom "prepared", .nil), (.atom "outcome", .atom "nil")]) := by
  have none : ∀ name, name = "commit" ∨ name = "abort" → ¬SentOutcome [1] history name := by
    rintro name named ⟨event, mem, sends⟩
    have other := quiet event mem _ sends
    rcases named with rfl | rfl
    · exact other.2.1 rfl
    · exact other.2.2 rfl
  exact ⟨_, [], .atom "nil", rfl, rfl, rfl, rfl, .nil, fun _ mem => absurd mem List.not_mem_nil,
    .inl ⟨rfl, none _ (.inl rfl), none _ (.inr rfl)⟩⟩

theorem init_returns {dispatcher : Dispatcher} :
    Result.Returns okAll (tmGuarantee instances rmIterates) [1] [] (TracedInitReturn okAll [1] (TMInvariant instances))
      (Throwing (TracedInitReturn okAll [1] (TMInvariant instances)))
      (Elixir.TransactionManager.«init/1» dispatcher instances) := by
  unfold Elixir.TransactionManager.«init/1»
  lynx_traced [Elixir.Process.«send_after/3», Elixir.Process.«send_after/4», Erlang.erlang.«send_after/4»,
    Term.properList?, Term.timerAbsolute, Term.sendAfter]
  all_goals first
    | exact tm_other_holds timer_only (other_atom "abort")
    | exact tm_initial fun _ mem => absurd mem List.not_mem_nil
    | exact tm_initial fun _ mem sent found => (List.mem_singleton.mp mem ▸ timer_only) _ found ▸ other_atom "abort"

/-- The transaction manager's callbacks, as the law starts it. -/
def tmCallbacks (dispatcher : Dispatcher) : Callbacks where
  «init/1» := some fun argument => Elixir.TransactionManager.«init/1» dispatcher argument
  «handle_cast/2» := some fun request state => Elixir.TransactionManager.«handle_cast/2» dispatcher request state
  «handle_info/2» := some fun message state => Elixir.TransactionManager.«handle_info/2» dispatcher message state

/-- A reply `ok` is another message. -/
theorem reply_other {caller : Term} {event : Event} (replies : ReplyEvent [1] caller (.atom "ok") event) :
    ∀ sent, Sends [1] event sent → Other sent := by
  intro sent found
  obtain ⟨tag, rfl⟩ := replies.sends found
  simp [Other, prepared, outcome]

/-- The transaction manager's callbacks keep its invariant. -/
theorem tm_keeps {dispatcher : Dispatcher} (publishes : Bool) :
    TracedKeeps okAll (tmGuarantee instances rmIterates) [1]
      { tmCallbacks dispatcher with publishes, histories := false, collector := none } (TMInvariant instances) where
  allowed _ _ _ := trivial
  replies _ _ _ _ _ := trivial
  neutral _ _ silent := tm_silent silent
  stable _ _ _ holding silent := tm_stable_silent holding silent
  carries history argument :=
    ⟨fun found => found.1 rfl, fun found => ⟨fun _ => found, fun isRM => absurd isRM tm_not_rm⟩⟩
  system history state caller reason holding _ event replies :=
    ⟨tm_holds fun sent found => let other := reply_other replies sent found
      ⟨other.1, fun same => absurd same other.2.1, fun same => absurd same other.2.2⟩,
     tm_stable holding (fun found => (reply_other replies _ found).2.1 rfl)
      fun found => (reply_other replies _ found).2.2 rfl⟩
  cast handleCast found request state history sender holding _ := by
    cases found
    exact handleCast_returns request state sender holding
  info handleInfo found message state history holding _ := by
    cases found
    exact handleInfo_returns message state holding

/-- The transaction manager's answers to its starter satisfy its guarantee. -/
theorem tm_acks (starter : PID) : TracedAcks okAll (tmGuarantee instances rmIterates) [1] starter (TMInvariant instances) := by
  have answer : ∀ kind tag value, (kind = "ack" ∨ kind = "nack") →
      ∀ sent, Sends [1] (.send [1] starter (.tuple #[.atom kind, tag, value])) sent → Other sent := by
    intro kind tag value _ sent found
    rw [SendEvent.sends (.inl ⟨_, rfl, rfl⟩) found]
    simp [Other, prepared, outcome]
  refine ⟨fun _ _ => ⟨trivial, trivial⟩, fun history tag value => tm_other_holds (fun _ found =>
    SendEvent.sends (.inl ⟨_, rfl, rfl⟩) found) (answer _ _ _ (.inr rfl) _ (.inl ⟨_, rfl⟩)),
    fun history state tag value holding => ⟨tm_other_holds (fun _ found => SendEvent.sends (.inl ⟨_, rfl, rfl⟩) found)
      (answer _ _ _ (.inl rfl) _ (.inl ⟨_, rfl⟩)), tm_other_stable holding
      (fun _ found => SendEvent.sends (.inl ⟨_, rfl, rfl⟩) found) (answer _ _ _ (.inl rfl) _ (.inl ⟨_, rfl⟩))⟩⟩

/-- The transaction manager's process, as the law starts it, traced. -/
theorem tm_traced {dispatcher : Dispatcher} (publishes : Bool) (module : Term) (starter : PID) (tag parent ancestors : Term) :
    Result.Traced okAll (tmGuarantee instances rmIterates) [1] none []
      (GenServer.server dispatcher module { tmCallbacks dispatcher with publishes, histories := false, collector := none }
        instances starter tag parent ancestors) :=
  server_traced (tm_keeps publishes) dispatcher module instances init_returns starter (tm_acks starter) tag parent ancestors

end TPC
