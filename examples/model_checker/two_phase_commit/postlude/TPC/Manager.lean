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
  (decision = .atom "nil" ∧ ¬SentIn [1] (outcome "commit") history ∧ ¬SentIn [1] (outcome "abort") history) ∨
  (decision = .atom "commit" ∧ Commitable instances history ∧ ¬SentIn [1] (outcome "abort") history) ∨
  (decision = .atom "abort" ∧ ¬SentIn [1] (outcome "commit") history)

/-- The transaction manager's state, given its own history. -/
def TMInvariant (instances : Term) (history : List Event) (state : Term) : Prop :=
  ∃ entries pids decision, state = .map entries ∧ Term.mapLookup entries (.atom "rms") = some instances ∧
    Term.mapLookup entries (.atom "prepared") = some (Term.list pids) ∧
    Term.mapLookup entries (.atom "outcome") = some decision ∧
    pids.Nodup ∧ (∀ pid ∈ pids, ReceivedIn [1] (prepared pid) history) ∧ Decided instances history decision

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

/-! ### Events -/

/-- An event of the transaction manager that agrees with its decision: it
casts no `prepared`, and sends an outcome only once decided. -/
def Agrees (decision : Term) (event : Event) : Prop :=
  (∀ pid, ¬Sends [1] event (prepared pid)) ∧ (Sends [1] event (outcome "commit") → decision = .atom "commit") ∧
    (Sends [1] event (outcome "abort") → decision = .atom "abort")

/-- A message other than a cast `prepared` and the outcomes. -/
def Other (message : Term) : Prop :=
  (∀ pid, message ≠ prepared pid) ∧ message ≠ outcome "commit" ∧ message ≠ outcome "abort"

theorem Agrees.other {decision message : Term} {event : Event} (only : ∀ sent, Sends [1] event sent → sent = message)
    (other : Other message) : Agrees decision event :=
  ⟨fun pid found => other.1 pid (only _ found).symm, fun found => absurd (only _ found).symm other.2.1,
    fun found => absurd (only _ found).symm other.2.2⟩

theorem Agrees.silent {decision : Term} {event : Event} (silent : sendsMessage event = false) : Agrees decision event :=
  let never := fun {message} (found : Sends [1] event message) => absurd (sendsMessage_of_sends found) (by simp [silent])
  ⟨fun _ found => never found, fun found => (never found).elim, fun found => (never found).elim⟩

theorem Agrees.outcome {name : String} {event : Event} (only : ∀ sent, Sends [1] event sent → sent = outcome name) :
    Agrees (.atom name) event :=
  ⟨fun _ found => by have same := only _ found; simp [TPC.outcome, prepared] at same,
    fun found => by have same := only _ found; simp only [TPC.outcome, Term.tuple.injEq, List.cons.injEq,
      Array.mk.injEq, Term.atom.injEq, true_and, and_true] at same; rw [same],
    fun found => by have same := only _ found; simp only [TPC.outcome, Term.tuple.injEq, List.cons.injEq,
      Array.mk.injEq, Term.atom.injEq, true_and, and_true] at same; rw [same]⟩

/-- An event that agrees with the decision satisfies the guarantee. -/
theorem tm_holds {history : List Event} {event : Event} {decision : Term} (decided : Decided instances history decision)
    (agrees : Agrees decision event) : (tmGuarantee instances rmIterates).holds [1] history event := by
  simp only [tmGuarantee, guarantee, Guarantee.ofSends]
  refine ⟨fun message found => ⟨fun _ => ⟨fun pid same => agrees.1 pid (same ▸ found), fun same => ?_, fun same => ?_⟩,
    fun isRM => absurd isRM tm_not_rm, fun different => absurd rfl different⟩, fun _ _ isRM => absurd isRM tm_not_rm⟩
  · subst same
    rcases decided with ⟨same, -⟩ | ⟨-, kept⟩ | ⟨same, -⟩ <;> first | exact kept | simp [agrees.2.1 found] at same
  · subst same
    rcases decided with ⟨same, -⟩ | ⟨same, -⟩ | ⟨-, kept⟩ <;> first | exact kept | simp [agrees.2.2 found] at same

theorem tm_silent {history : List Event} {event : Event} (silent : sendsMessage event = false) :
    (tmGuarantee instances rmIterates).holds [1] history event := by
  simp only [tmGuarantee, guarantee]
  exact Guarantee.ofSends_silent silent fun _ _ isRM => absurd isRM tm_not_rm

/-- An event that agrees with the decision keeps it decided. -/
theorem decided_cons {history : List Event} {decision : Term} {event : Event}
    (decided : Decided instances history decision) (agrees : Agrees decision event) :
    Decided instances (event :: history) decision := by
  rcases decided with ⟨rfl, noCommit, noAbort⟩ | ⟨rfl, ⟨pids, nodup, received, equal⟩, noAbort⟩ | ⟨rfl, noCommit⟩
  · exact .inl ⟨rfl, by simpa [noCommit] using fun found => by simpa using agrees.2.1 found,
      by simpa [noAbort] using fun found => by simpa using agrees.2.2 found⟩
  · exact .inr (.inl ⟨rfl, ⟨pids, nodup, fun pid mem => receivedIn_cons.mpr (.inr (received pid mem)), equal⟩,
      by simpa [noAbort] using fun found => by simpa using agrees.2.2 found⟩)
  · exact .inr (.inr ⟨rfl, by simpa [noCommit] using fun found => by simpa using agrees.2.1 found⟩)

/-- An event that agrees with the decision keeps the invariant. -/
theorem tm_cons {history : List Event} {event : Event} {entries : List (Term × Term)} {decision : Term}
    (holding : TMInvariant instances history (.map entries))
    (outcomes : Term.mapLookup entries (.atom "outcome") = some decision) (agrees : Agrees decision event) :
    TMInvariant instances (event :: history) (.map entries) := by
  obtain ⟨entries', pids, decision', same, rms, listed, outcomes', nodup, received, decided⟩ := holding
  cases same
  rw [outcomes] at outcomes'
  cases outcomes'
  exact ⟨entries, pids, _, rfl, rms, listed, outcomes, nodup,
    fun pid mem => receivedIn_cons.mpr (.inr (received pid mem)), decided_cons decided agrees⟩

/-- An event that agrees with every decision keeps the invariant. -/
theorem tm_cons_any {history : List Event} {event : Event} {state : Term}
    (holding : TMInvariant instances history state) (agrees : ∀ decision, Agrees decision event) :
    TMInvariant instances (event :: history) state := by
  obtain ⟨entries, pids, decision, rfl, rms, listed, outcomes, nodup, received, decided⟩ := holding
  exact tm_cons ⟨entries, pids, decision, rfl, rms, listed, outcomes, nodup, received, decided⟩ outcomes (agrees _)

/-- What the invariant says of the outcome a state holds. -/
theorem tm_decided {history : List Event} {entries : List (Term × Term)} {decision : Term}
    (holding : TMInvariant instances history (.map entries))
    (outcomes : Term.mapLookup entries (.atom "outcome") = some decision) : Decided instances history decision := by
  obtain ⟨entries', pids, decision', same, -, -, outcomes', -, -, decided⟩ := holding
  cases same
  rw [outcomes] at outcomes'
  cases outcomes'
  exact decided

/-! ### States -/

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

theorem list_injective {pids pids' : List Term} (same : Term.list pids = Term.list pids') : pids = pids' := by
  simpa using congrArg Term.properList? same

/-- Counting a pid it did not count yet, cast `prepared` in its history. -/
theorem tm_added {history : List Event} {entries : List (Term × Term)} {pids : List Term} {pid : Term}
    (holding : TMInvariant instances history (.map entries))
    (listed : Term.mapLookup entries (.atom "prepared") = some (Term.list pids))
    (outcomes : Term.mapLookup entries (.atom "outcome") = some (.atom "nil")) (unlisted : ¬Listed pid pids)
    (found : ReceivedIn [1] (prepared pid) history) :
    TMInvariant instances history (.map (Term.mapPut (.atom "prepared") (.cons pid (Term.list pids)) entries)) := by
  have decided := tm_decided holding outcomes
  obtain ⟨entries', pids', decision, same, rms, listed', -, nodup, received, -⟩ := holding
  cases same
  rw [listed] at listed'
  cases list_injective (Option.some.inj listed')
  exact ⟨_, pid :: pids, .atom "nil", rfl, by simp [rms], by simp, by simp [outcomes],
    List.nodup_cons.mpr ⟨not_mem_of_unlisted unlisted, nodup⟩, fun pid' mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact found
      · exact received pid' mem, decided⟩

/-! ### Callbacks -/

/-- `send_all/2`, traced: each outcome it sends satisfies the guarantee and
keeps `keeps`. -/
theorem sendAll_returns {dispatcher : Dispatcher} (name : String) (keeps : List Event → Prop)
    (step : ∀ history event, keeps history → (∀ message, Sends [1] event message → message = outcome name) →
      (tmGuarantee instances rmIterates).holds [1] history event ∧ keeps (event :: history)) :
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
      fun event sent => (step _ _ holding fun _ found => SendEvent.sends sent found).1)
      (fun history' _ found => ?_) fun history' _ raised => ?_) fun history' _ holding' => ih holding'
    · rcases found with rfl | ⟨event, sent, rfl⟩
      · exact holding
      · exact (step _ _ holding fun _ found => SendEvent.sends sent found).2
    · obtain ⟨rfl, notThrown⟩ := raised
      exact ⟨holding, notThrown⟩
  | _ => intro history holding; unfold Elixir.TransactionManager.«send_all/2»; exact .error ⟨holding, fun _ same => by cases same⟩

/-- Sending the outcome it decided to the pids it counts as prepared, as
`decide/2` does. -/
theorem decide_returns {dispatcher : Dispatcher} {history : List Event} {entries : List (Term × Term)}
    {pids : List Term} (name : String) (rms : Term.mapLookup entries (.atom "rms") = some instances)
    (listed : Term.mapLookup entries (.atom "prepared") = some (Term.list pids)) (nodup : pids.Nodup)
    (received : ∀ pid ∈ pids, ReceivedIn [1] (prepared pid) history) (decided : Decided instances history (.atom name)) :
    Result.Returns okAll (tmGuarantee instances rmIterates) [1] history
      (TracedInfoReturn okAll [1] (TMInvariant instances)) (Throwing (TracedInfoReturn okAll [1] (TMInvariant instances)))
      (do
        let _ ← Elixir.TransactionManager.«send_all/2» dispatcher (Term.list pids) (.atom name)
        Result.ok (Term.tuple #[.atom "noreply", .map (Term.mapPut (.atom "outcome") (.atom name) entries)])) :=
  Result.Returns.bind (Result.Returns.weaken
    (sendAll_returns name (fun history => Decided instances history (.atom name) ∧
        ∀ pid ∈ pids, ReceivedIn [1] (prepared pid) history)
      (fun _ event kept only => ⟨tm_holds kept.1 (.outcome only), decided_cons kept.1 (.outcome only),
        fun pid mem => receivedIn_cons.mpr (.inr (kept.2 pid mem))⟩) _ ⟨decided, received⟩)
    (fun _ _ kept => kept) fun _ _ raised value same => absurd same (raised.2 value))
    fun _ _ kept => .ok ⟨_, pids, .atom name, rfl, by simp [rms], by simp [listed], by simp, nodup, kept.2, kept.1⟩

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
  · exact decide_returns "commit" rms listed nodup received (.inr (.inl ⟨rfl,
      ⟨pids, nodup, received, by simp only [Erlang.erlang.«==/2», ‹Term.equal _ _ _ = true›, ↓reduceIte]⟩, noAbort⟩))
  all_goals exact decide_returns "abort" rms listed nodup received (.inr (.inr ⟨rfl, noCommit⟩))

theorem handleCast_returns {dispatcher : Dispatcher} (request state : Term) {history : List Event} (sender : Sender)
    (holding : TMInvariant instances history state) :
    Result.Returns okAll (tmGuarantee instances rmIterates) [1]
      (.receive [1] sender (.tuple #[.atom "$gen_cast", request]) :: history)
      (TracedInfoReturn okAll [1] (TMInvariant instances)) (Throwing (TracedInfoReturn okAll [1] (TMInvariant instances)))
      (Elixir.TransactionManager.«handle_cast/2» dispatcher request state) := by
  have keep := tm_cons_any (event := .receive [1] sender (.tuple #[.atom "$gen_cast", request])) holding
    fun _ => .silent rfl
  have commit : Other (.atom "commit") := ⟨fun _ same => by simp [prepared] at same, by simp [outcome], by simp [outcome]⟩
  obtain ⟨entries, pids, decision, rfl, rms, listed, outcomes, nodup, received, decided⟩ := holding
  unfold Elixir.TransactionManager.«handle_cast/2»
  rcases decided with ⟨rfl, noCommit, noAbort⟩ | ⟨rfl, commitable, noAbort⟩ | ⟨rfl, noCommit⟩
  all_goals lynx_traced [rms, listed, outcomes, member_eq]
  all_goals first
    | exact keep
    | exact tm_added keep listed outcomes ‹¬Listed _ _› ⟨sender, .head _⟩
    | exact tm_holds (tm_decided keep outcomes) (.other (fun _ found => SendEvent.sends (.inl ⟨_, rfl, rfl⟩) found) commit)
    | exact tm_cons (decision := .atom "nil") (tm_added keep listed outcomes ‹¬Listed _ _› ⟨sender, .head _⟩)
        (by simp [outcomes])
        (.other (fun _ found => SendEvent.sends (.inl ⟨_, rfl, rfl⟩) found) commit)
    | exact tm_holds (tm_decided keep outcomes) (.outcome fun _ found => SendEvent.sends (.inl ⟨_, rfl, rfl⟩) found)
    | exact tm_holds (tm_decided keep outcomes) (.outcome fun _ found => SendEvent.sends (.inr ⟨_, _, rfl, rfl⟩) found)
    | exact tm_cons keep outcomes (.outcome fun _ found => SendEvent.sends (.inl ⟨_, rfl, rfl⟩) found)
    | exact tm_cons keep outcomes (.outcome fun _ found => SendEvent.sends (.inr ⟨_, _, rfl, rfl⟩) found)

/-- What a timer sends is its message. -/
theorem timer_only {destination : PID} {message reply : Term} {duration : Nat} :
    ∀ sent, Sends [1] (.request [1] (.startTimer destination message duration) (some reply)) sent → sent = message := by
  rintro sent (⟨_, same⟩ | ⟨_, _, _, same, delivers⟩) <;> cases same
  exact delivers.2

theorem init_returns {dispatcher : Dispatcher} :
    Result.Returns okAll (tmGuarantee instances rmIterates) [1] [] (TracedInitReturn okAll [1] (TMInvariant instances))
      (Throwing (TracedInitReturn okAll [1] (TMInvariant instances)))
      (Elixir.TransactionManager.«init/1» dispatcher instances) := by
  have initial : TMInvariant instances []
      (.map [(.atom "rms", instances), (.atom "prepared", .nil), (.atom "outcome", .atom "nil")]) :=
    ⟨_, [], .atom "nil", rfl, rfl, rfl, rfl, .nil, fun _ mem => absurd mem List.not_mem_nil, .inl ⟨rfl, by simp, by simp⟩⟩
  have abort : Other (.atom "abort") := ⟨fun _ same => by simp [prepared] at same, by simp [outcome], by simp [outcome]⟩
  unfold Elixir.TransactionManager.«init/1»
  lynx_traced [Elixir.Process.«send_after/3», Elixir.Process.«send_after/4», Erlang.erlang.«send_after/4»,
    Term.properList?, Term.timerAbsolute, Term.sendAfter]
  all_goals first
    | exact tm_holds (.inl ⟨rfl, by simp, by simp⟩) (decision := .atom "nil") (.other timer_only abort)
    | exact initial
    | exact tm_cons_any initial fun _ => .other timer_only abort

/-- The transaction manager's callbacks, as the law starts it. -/
def tmCallbacks (dispatcher : Dispatcher) : Callbacks where
  «init/1» := some fun argument => Elixir.TransactionManager.«init/1» dispatcher argument
  «handle_cast/2» := some fun request state => Elixir.TransactionManager.«handle_cast/2» dispatcher request state
  «handle_info/2» := some fun message state => Elixir.TransactionManager.«handle_info/2» dispatcher message state

/-- Another message, of a tuple whose second element is another atom, or of three elements. -/
theorem other_tagged {tag : Term} {name : String} (notOutcome : name ≠ "commit" ∧ name ≠ "abort") :
    Other (.tuple #[tag, .atom name]) := by
  refine ⟨fun _ same => by simp [prepared] at same, fun same => ?_, fun same => ?_⟩ <;>
    simp only [outcome, Term.tuple.injEq, List.cons.injEq, Array.mk.injEq, Term.atom.injEq, and_true] at same
  · exact notOutcome.1 same.2
  · exact notOutcome.2 same.2

/-- The transaction manager's callbacks keep its invariant. -/
theorem tm_keeps {dispatcher : Dispatcher} (publishes : Bool) :
    TracedKeeps okAll (tmGuarantee instances rmIterates) [1]
      { tmCallbacks dispatcher with publishes, histories := false, collector := none } (TMInvariant instances) where
  allowed _ _ _ := trivial
  replies _ _ _ _ _ := trivial
  neutral _ _ silent := tm_silent silent
  stable _ _ _ holding silent := tm_cons_any holding fun _ => .silent silent
  carries history argument :=
    ⟨fun found => found.1 rfl, fun found => ⟨fun _ => found, fun isRM => absurd isRM tm_not_rm⟩⟩
  system history state caller reason holding _ event replies := by
    have agrees : ∀ decision, Agrees decision event := fun _ => ⟨fun _ found => by
        obtain ⟨tag, same⟩ := replies.sends found; simp [prepared] at same,
      fun found => by obtain ⟨tag, same⟩ := replies.sends found; simp [outcome] at same,
      fun found => by obtain ⟨tag, same⟩ := replies.sends found; simp [outcome] at same⟩
    obtain ⟨entries, pids, decision, rfl, rms, listed, outcomes, nodup, received, decided⟩ := holding
    exact ⟨tm_holds decided (agrees _), tm_cons_any ⟨_, _, _, rfl, rms, listed, outcomes, nodup, received, decided⟩ agrees⟩
  cast handleCast found request state history sender holding _ := by
    cases found
    exact handleCast_returns request state sender holding
  info handleInfo found message state history holding _ := by
    cases found
    exact handleInfo_returns message state holding

/-- The transaction manager's answers to its starter satisfy its guarantee. -/
theorem tm_acks (starter : PID) : TracedAcks okAll (tmGuarantee instances rmIterates) [1] starter (TMInvariant instances) := by
  have answer : ∀ kind tag value decision, Agrees decision (.send [1] starter (.tuple #[.atom kind, tag, value])) :=
    fun _ _ _ _ => .other (fun _ found => SendEvent.sends (.inl ⟨_, rfl, rfl⟩) found)
      ⟨fun _ same => by simp [prepared] at same, by simp [outcome], by simp [outcome]⟩
  refine ⟨fun _ _ => ⟨trivial, trivial⟩, fun history tag value => ?_, fun history state tag value holding => ?_⟩
  · simp only [tmGuarantee, guarantee, Guarantee.ofSends_send]
    exact ⟨fun _ => ⟨fun _ same => by simp [prepared] at same, fun same => by simp [outcome] at same,
      fun same => by simp [outcome] at same⟩, fun isRM => absurd isRM tm_not_rm, fun different => absurd rfl different⟩
  · obtain ⟨entries, pids, decision, rfl, rms, listed, outcomes, nodup, received, decided⟩ := holding
    exact ⟨tm_holds decided (answer _ _ _ _),
      tm_cons_any ⟨_, _, _, rfl, rms, listed, outcomes, nodup, received, decided⟩ (answer _ _ _)⟩

/-- The transaction manager's process, as the law starts it, traced. -/
theorem tm_traced {dispatcher : Dispatcher} (publishes : Bool) (module : Term) (starter : PID) (tag parent ancestors : Term) :
    Result.Traced okAll (tmGuarantee instances rmIterates) [1] none []
      (GenServer.server dispatcher module { tmCallbacks dispatcher with publishes, histories := false, collector := none }
        instances starter tag parent ancestors) :=
  server_traced (tm_keeps publishes) dispatcher module instances init_returns starter (tm_acks starter) tag parent ancestors

end TPC
