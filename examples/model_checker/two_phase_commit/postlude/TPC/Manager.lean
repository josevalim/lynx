module

public import TPC.Consistency
public import Elixir.TransactionManager

@[expose] public section

/-! The transaction manager keeps `TMInvariant` of its own history and state:
the callers it counts as prepared are calls it received, without duplicates,
and its outcome says what it replied so far. -/

namespace TPC

open Lynx Lynx.Concurrent Lynx.Servers Lynx.Servers.GenServer

/-- The transaction manager's state, given its own history: the callers it
counts as prepared, each a call it received, without duplicates, and the
outcome, which says which replies it sent so far. -/
def TMInvariant (instances : Term) (history : List Event) (state : Term) : Prop :=
  ∃ entries pids waiting outcome, state = .map entries ∧
    Term.getMapKeys [.atom "rms"] state = [instances] ∧
    Term.getMapKeys [.atom "prepared"] state = [Term.list pids] ∧
    Term.getMapKeys [.atom "waiting"] state = [waiting] ∧
    Term.getMapKeys [.atom "outcome"] state = [outcome] ∧
    pids.Nodup ∧ (∀ pid ∈ pids, ReceivedPrepared history pid) ∧
    (outcome = .atom "nil" ∧ ¬SentOutcome [1] history "commit" ∧ ¬SentOutcome [1] history "abort" ∨
     outcome = .atom "commit" ∧ Commitable instances history ∧ ¬SentOutcome [1] history "abort" ∨
     outcome = .atom "abort" ∧ ¬SentOutcome [1] history "commit")

/-- Looking up several keys of a map, each found. -/
theorem getMapKeys_cons {key value : Term} {keys values : List Term} {entries : List (Term × Term)}
    (found : Term.getMapKeys [key] (.map entries) = [value]) (rest : Term.getMapKeys keys (.map entries) = values)
    (complete : values.length = keys.length) :
    Term.getMapKeys (key :: keys) (.map entries) = value :: values := by
  simp only [Term.getMapKeys, List.mapM_cons, List.mapM_nil] at found rest ⊢
  cases lookup : (entries.find? fun entry => Term.equalExact (Term.fuel key entry.1) key entry.1).map Prod.snd with
  | none => rw [lookup] at found; simp at found
  | some found' =>
    rw [lookup] at found
    simp only [bind, Option.bind_some, pure, Option.getD_some, List.cons.injEq, and_true] at found
    subst found
    cases mapped : keys.mapM fun key => (entries.find? fun entry => Term.equalExact (Term.fuel key entry.1) key entry.1).map Prod.snd with
    | none =>
      rw [mapped] at rest
      simp only [Option.getD_none] at rest
      subst rest
      cases keys with
      | nil => simp at mapped
      | cons => simp at complete
    | some found'' =>
      rw [mapped] at rest
      simp only [Option.getD_some] at rest
      subst rest
      simp

/-- What every process may record and receive: anything. The guarantee says
what matters. -/
def okAll : Allowed := .ofRecords (fun _ _ => True)

/-- What the transaction manager carries between the turns of its loop. -/
def tmIterates (instances : Term) (_ : PID) (history : List Event) (argument : Term) : Prop :=
  ∃ state action, argument = .tuple #[state, action.toTerm] ∧ TMInvariant instances history state ∧
    TracedDelivers okAll [1] action

/-- Exact equality returns `true`, or `false` of different terms. -/
theorem exact_result (first second : Term) :
    Erlang.erlang.«=:=/2» first second = .ok Term.true ∨
      (Erlang.erlang.«=:=/2» first second = .ok Term.false ∧ first ≠ second) := by
  cases equal : Erlang.erlang.«=:=/2» first second with
  | error => simp [Erlang.erlang.«=:=/2»] at equal
  | ok value =>
    have shape : value = Term.true ∨ value = Term.false := by
      unfold Erlang.erlang.«=:=/2» at equal
      split at equal <;> (cases equal; simp)
    rcases shape with rfl | rfl
    · exact .inl rfl
    · refine .inr ⟨rfl, fun same => ?_⟩
      subst same
      rw [Erlang.erlang.«=:=/2_self»] at equal
      simp [Term.true, Term.false] at equal

/-- `member?/2` of a list of pids: `true`, or `false` when the pid is not in it. -/
theorem member_result (pid : Term) :
    ∀ pids : List Term, Elixir.TransactionManager.«member?/2» (Term.list pids) pid = .ok Term.true ∨
      (Elixir.TransactionManager.«member?/2» (Term.list pids) pid = .ok Term.false ∧ pid ∉ pids)
  | [] => .inr ⟨by simp [Elixir.TransactionManager.«member?/2», Term.false], by simp⟩
  | head :: pids => by
    unfold Elixir.TransactionManager.«member?/2»
    dsimp only
    rcases exact_result pid head with equal | ⟨equal, different⟩
    · rw [equal]
      exact .inl rfl
    · rw [equal]
      rcases member_result pid pids with found | ⟨found, missing⟩
      · exact .inl (by simpa [Except.guard, Except.tryWith, Term.false] using found)
      · refine .inr ⟨by simpa [Except.guard, Except.tryWith, Term.false] using found, ?_⟩
        simp only [List.mem_cons, not_or]
        exact ⟨different, missing⟩

variable {instances : Term} {rmIterates : PID → List Event → Term → Prop}

/-- The guarantee of a run's processes, with what the transaction manager
carries, for any of what the resource managers carry. -/
abbrev tmGuarantee (instances : Term) (rmIterates : PID → List Event → Term → Prop) : Guarantee :=
  guarantee instances (tmIterates instances) rmIterates

theorem tm_not_rm : ¬IsRM instances [1] := by
  rintro ⟨index, same, -⟩
  simp at same

/-- The transaction manager's guarantee is `TMHolds`. -/
theorem tm_holds {history : List Event} {event : Event} (holds : TMHolds instances history event) :
    (tmGuarantee instances rmIterates).holds [1] history event :=
  ⟨fun _ => holds, fun isRM => absurd isRM tm_not_rm, fun different => absurd rfl different⟩

/-- Replying `outcome` to every caller of a list, traced, each reply keeping `keeps`. -/
theorem replyAll_returns {dispatcher : Dispatcher} (plain : dispatcher.histories = false) (outcome : Term)
    (keeps : List Event → Prop)
    (step : ∀ history caller event, keeps history → ReplyEvent [1] caller outcome event →
      TMHolds instances history event ∧ keeps (event :: history))
    (waiting : Term) {history : List Event} (holding : keeps history) :
    Result.Returns okAll (tmGuarantee instances rmIterates) [1] history (fun history' _ => keeps history')
      (fun history' exception => keeps history' ∧ ∀ value, exception ≠ .throw value)
      (Elixir.TransactionManager.«reply_all/2» dispatcher waiting outcome) := by
  induction waiting generalizing history with
  | nil => exact .ok holding
  | cons caller rest _ ih =>
    unfold Elixir.TransactionManager.«reply_all/2»
    unfold Elixir.GenServer.«reply/2»
    rw [respondRecorded_of_plain plain]
    refine Result.Returns.bind (Result.Returns.weaken (respond_returns dispatcher caller outcome
      (fun _ _ _ _ => trivial) fun event sent => tm_holds (step _ _ _ holding sent).1)
      (fun history' _ found => ?_) fun history' _ raised => ?_) fun history' _ holding' => ih holding'
    · rcases found with rfl | ⟨event, sent, rfl⟩
      · exact holding
      · exact (step _ _ _ holding sent).2
    · obtain ⟨rfl, notThrown⟩ := raised
      exact ⟨holding, notThrown⟩
  | _ =>
    unfold Elixir.TransactionManager.«reply_all/2»
    exact .error ⟨holding, fun _ same => by cases same⟩

theorem tm_neutral (history : List Event) (event : Event) (quiet : sendsMessage event = false) :
    TMHolds instances history event := fun _ sends => absurd (sendsMessage_of_sends sends) (by simp [quiet])

theorem sentOutcome_cons {self : PID} {history : List Event} {event : Event} {outcome : String}
    (sent : SentOutcome self (event :: history) outcome) (quiet : ∀ message, Sends self event message → ¬IsOutcome outcome message) :
    SentOutcome self history outcome := by
  obtain ⟨found, mem, message, sends, shape⟩ := sent
  rcases List.mem_cons.mp mem with rfl | mem
  · exact absurd shape (quiet _ sends)
  · exact ⟨found, mem, message, sends, shape⟩

theorem commitable_cons {history : List Event} {event : Event} (commitable : Commitable instances history) :
    Commitable instances (event :: history) := by
  obtain ⟨pids, nodup, received, equal⟩ := commitable
  exact ⟨pids, nodup, fun pid mem => let ⟨sender, tag, inside⟩ := received pid mem; ⟨sender, tag, .tail _ inside⟩, equal⟩

/-- An event that sends no reply with an outcome keeps the invariant, with the
states of the outcome it sent. -/
theorem tm_stable {history : List Event} {state : Term} {event : Event} (holding : TMInvariant instances history state)
    (commit : ∀ message, Sends [1] event message → ¬IsOutcome "commit" message)
    (abort : ∀ message, Sends [1] event message → ¬IsOutcome "abort" message) :
    TMInvariant instances (event :: history) state := by
  obtain ⟨entries, pids, waiting, outcome, same, rms, prepared, waits, outcomes, nodup, received, decided⟩ := holding
  refine ⟨entries, pids, waiting, outcome, same, rms, prepared, waits, outcomes, nodup,
    fun pid mem => let ⟨sender, tag, inside⟩ := received pid mem; ⟨sender, tag, .tail _ inside⟩, ?_⟩
  rcases decided with ⟨rfl, noCommit, noAbort⟩ | ⟨rfl, commitable, noAbort⟩ | ⟨rfl, noCommit⟩
  · exact .inl ⟨rfl, fun sent => noCommit (sentOutcome_cons sent commit),
      fun sent => noAbort (sentOutcome_cons sent abort)⟩
  · exact .inr (.inl ⟨rfl, commitable_cons commitable, fun sent => noAbort (sentOutcome_cons sent abort)⟩)
  · exact .inr (.inr ⟨rfl, fun sent => noCommit (sentOutcome_cons sent commit)⟩)

/-- What a reply event sends: the reply, tagged. -/
theorem reply_sends {caller reply : Term} {event : Event} (replies : ReplyEvent [1] caller reply event) :
    ∀ message, Sends [1] event message → ∃ tag, message = .tuple #[tag, reply] := by
  obtain ⟨to, tag, -, shape⟩ := replies
  have sends : ∀ destination, SendEvent [1] destination (.tuple #[tag, reply]) event →
      ∀ message, Sends [1] event message → ∃ tag, message = .tuple #[tag, reply] := by
    intro destination sent message sends
    rcases sent with ⟨_, -, rfl⟩ | ⟨_, _, -, rfl⟩
    · rcases sends with ⟨_, same⟩ | ⟨_, _, _, same, -⟩
      · cases same; exact ⟨tag, rfl⟩
      · cases same
    · rcases sends with ⟨_, same⟩ | ⟨_, _, _, same, delivers⟩
      · cases same
      · cases same
        obtain ⟨-, rfl⟩ := delivers
        exact ⟨tag, rfl⟩
  rcases shape with ⟨_, -, sent⟩ | sent
  · exact sends _ sent
  · exact sends _ sent

/-- The keys of the transaction manager's state, looked up after `maps:update/3`. -/
theorem key_put (query key value : Term) (entries : List (Term × Term))
    (different : Term.compareExact (Term.fuel query key) query key ≠ .eq) :
    Term.getMapKeys [query] (.map (Term.mapPut key value entries)) = Term.getMapKeys [query] (.map entries) := by
  rw [Term.getMapKeys_mapPut, ite_eq_right_iff.mpr fun same => absurd same different]

theorem key_put_same (key value : Term) (entries : List (Term × Term)) :
    Term.getMapKeys [key] (.map (Term.mapPut key value entries)) = [value] := by
  rw [Term.getMapKeys_mapPut]
  simp

/-- `handle_info/2`, traced: on `timeout` while undecided, it replies `abort`
to every caller waiting, and decides `abort`. -/
theorem handleInfo_returns {dispatcher : Dispatcher} (plain : dispatcher.histories = false) (message state : Term)
    {history : List Event} (holding : TMInvariant instances history state) :
    Result.Returns okAll (tmGuarantee instances rmIterates) [1] history (TracedInfoReturn okAll [1] (TMInvariant instances))
      (Throwing (TracedInfoReturn okAll [1] (TMInvariant instances)))
      (Elixir.TransactionManager.«handle_info/2» dispatcher message state) := by
  obtain ⟨entries, pids, waiting, outcome, rfl, rms, prepared, waits, outcomes, nodup, received, decided⟩ := holding
  unfold Elixir.TransactionManager.«handle_info/2»
  dsimp only
  split
  · rw [getMapKeys_cons outcomes waits rfl]
    rcases decided with ⟨rfl, noCommit, noAbort⟩ | ⟨rfl, commitable, noAbort⟩ | ⟨rfl, noCommit⟩
    · have step : ∀ history caller event, ((∀ pid ∈ pids, ReceivedPrepared history pid) ∧
          ¬SentOutcome [1] history "commit") → ReplyEvent [1] caller (.atom "abort") event →
          TMHolds instances history event ∧ ((∀ pid ∈ pids, ReceivedPrepared (event :: history) pid) ∧
            ¬SentOutcome [1] (event :: history) "commit") := by
        intro history caller event ⟨received, noCommit⟩ replies
        have shape := reply_sends replies
        refine ⟨fun message sends => ?_, fun pid mem => ?_, fun sent => noCommit (sentOutcome_cons sent ?_)⟩
        · obtain ⟨tag, rfl⟩ := shape message sends
          refine ⟨fun ⟨_, _, same⟩ => by simp at same, fun ⟨_, same⟩ => by simp at same, fun _ => noCommit⟩
        · obtain ⟨sender, tag, inside⟩ := received pid mem
          exact ⟨sender, tag, .tail _ inside⟩
        · intro message sends ⟨_, same⟩
          obtain ⟨tag, rfl⟩ := shape message sends
          simp at same
      refine Result.Returns.bind (Result.Returns.weaken (replyAll_returns plain (.atom "abort") _ step _ ⟨received, noCommit⟩)
        (fun _ _ holds => holds) fun _ _ raised value same => absurd same (raised.2 value))
        fun history' _ ⟨received', noCommit'⟩ => ?_
      have outcomes' : Term.getMapKeys [.atom "outcome"] (.map (Term.mapPut (.atom "waiting") .nil entries)) =
          [.atom "nil"] := by rw [key_put _ _ _ _ (by decide)]; exact outcomes
      simp only [Erlang.erlang.«is_map/1», Erlang.maps.update_of_getMapKeys waits,
        Erlang.maps.update_of_getMapKeys outcomes', Result.ofExcept_ok, Result.guard_eq, Result.tryWith_ok, Term.true,
        Result.ok_bind, pure]
      refine .ok ⟨_, pids, .nil, .atom "abort", rfl, ?_, ?_, ?_, ?_, nodup, received', .inr (.inr ⟨rfl, noCommit'⟩)⟩
      · rw [key_put _ _ _ _ (by decide), key_put _ _ _ _ (by decide)]; exact rms
      · rw [key_put _ _ _ _ (by decide), key_put _ _ _ _ (by decide)]; exact prepared
      · rw [key_put _ _ _ _ (by decide), key_put_same]
      · rw [key_put_same]
    · exact .ok ⟨entries, pids, waiting, _, rfl, rms, prepared, waits, outcomes, nodup, received,
        .inr (.inl ⟨rfl, commitable, noAbort⟩)⟩
    · exact .ok ⟨entries, pids, waiting, _, rfl, rms, prepared, waits, outcomes, nodup, received,
        .inr (.inr ⟨rfl, noCommit⟩)⟩
  · split
    · simp_all
    · exact .error fun _ same => by cases same

/-- The invariant at the history after a receive, which sends nothing. -/
theorem tm_after_receive {history : List Event} {state : Term} {sender : Sender} {message : Term}
    (holding : TMInvariant instances history state) :
    TMInvariant instances (.receive [1] sender message :: history) state :=
  tm_stable holding (fun _ sends => absurd (sendsMessage_of_sends sends) (by simp [sendsMessage]))
    fun _ sends => absurd (sendsMessage_of_sends sends) (by simp [sendsMessage])

/-- The callers `handle_call/3` counts as prepared: those before, with the
caller's pid added if missing. -/
theorem prepared_after (pid : Term) (pids : List Term) :
    ∃ pids', (do
        let found ← Result.ofExcept (Elixir.TransactionManager.«member?/2» (Term.list pids) pid)
        (Result.ok (found.isMember [Term.atom "false", Term.atom "nil"])).guard
          (fun _ => pure (pid.cons (Term.list pids))) fun _ => pure (Term.list pids) : Result) =
        Result.ok (Term.list pids') ∧ (pids' = pids ∨ (pids' = pid :: pids ∧ pid ∉ pids)) := by
  rcases member_result pid pids with found | ⟨found, missing⟩
  · refine ⟨pids, ?_, .inl rfl⟩
    rw [found]
    rfl
  · refine ⟨pid :: pids, ?_, .inr ⟨rfl, missing⟩⟩
    rw [found]
    rfl

theorem equal_result (first second : Term) :
    Erlang.erlang.«==/2» first second = .ok Term.true ∨ Erlang.erlang.«==/2» first second = .ok Term.false := by
  unfold Erlang.erlang.«==/2»
  split
  · exact .inl rfl
  · exact .inr rfl

theorem sentOutcome_receive {history : List Event} {sender : Sender} {message : Term} {outcome : String}
    (none : ¬SentOutcome [1] history outcome) : ¬SentOutcome [1] (.receive [1] sender message :: history) outcome :=
  fun sent => none (sentOutcome_cons sent fun _ sends => absurd (sendsMessage_of_sends sends) (by simp [sendsMessage]))

/-- Replying the outcome the transaction manager decided, if any, keeps its
invariant and satisfies its guarantee. -/
theorem reply_outcome {history : List Event} {state caller outcome : Term}
    (holding : TMInvariant instances history state) (outcomes : Term.getMapKeys [.atom "outcome"] state = [outcome]) :
    ReplyOk (tmGuarantee instances rmIterates) [1] (TMInvariant instances) history state caller outcome := by
  intro event replies
  have shape := reply_sends replies
  obtain ⟨entries, pids, waiting, outcome', rfl, rms, prepared, waits, outcomes', nodup, received, decided⟩ := holding
  rw [outcomes'] at outcomes
  simp only [List.cons.injEq, and_true] at outcomes
  subst outcomes
  have received' : ∀ pid ∈ pids, ReceivedPrepared (event :: history) pid := fun pid mem =>
    let ⟨sender, tag, inside⟩ := received pid mem; ⟨sender, tag, .tail _ inside⟩
  have notOther : ∀ (other : String), outcome' ≠ .atom other →
      ∀ message, Sends [1] event message → ¬IsOutcome other message := by
    intro other different message sends ⟨_, same⟩
    obtain ⟨tag, rfl⟩ := shape message sends
    simp only [Term.tuple.injEq, List.cons.injEq, Array.mk.injEq, and_true] at same
    exact different same.2
  have notPrepared : ∀ message, Sends [1] event message → ¬IsPrepared message := by
    intro message sends ⟨_, _, same⟩
    obtain ⟨tag, rfl⟩ := shape message sends
    simp at same
  rcases decided with ⟨rfl, noCommit, noAbort⟩ | ⟨rfl, commitable, noAbort⟩ | ⟨rfl, noCommit⟩
  · refine ⟨tm_holds fun message sends => ⟨notPrepared _ sends, fun commit => absurd commit (notOther "commit"
      (by simp) _ sends), fun abort => absurd abort (notOther "abort" (by simp) _ sends)⟩,
      entries, pids, waiting, _, rfl, rms, prepared, waits, outcomes', nodup, received',
      .inl ⟨rfl, fun sent => noCommit (sentOutcome_cons sent (notOther "commit" (by simp))),
        fun sent => noAbort (sentOutcome_cons sent (notOther "abort" (by simp)))⟩⟩
  · refine ⟨tm_holds fun message sends => ⟨notPrepared _ sends, fun _ => ⟨commitable, noAbort⟩,
      fun abort => absurd abort (notOther "abort" (by simp) _ sends)⟩,
      entries, pids, waiting, _, rfl, rms, prepared, waits, outcomes', nodup, received',
      .inr (.inl ⟨rfl, commitable_cons commitable, fun sent => noAbort (sentOutcome_cons sent (notOther "abort" (by simp)))⟩)⟩
  · refine ⟨tm_holds fun message sends => ⟨notPrepared _ sends, fun commit => absurd commit (notOther "commit"
      (by simp) _ sends), fun _ => noCommit⟩,
      entries, pids, waiting, _, rfl, rms, prepared, waits, outcomes', nodup, received',
      .inr (.inr ⟨rfl, fun sent => noCommit (sentOutcome_cons sent (notOther "commit" (by simp)))⟩)⟩

/-- A reply of the outcome, as `handle_call/3`'s second clause returns it. -/
theorem reply_return {history : List Event} {state caller outcome : Term}
    (holding : TMInvariant instances history state) (outcomes : Term.getMapKeys [.atom "outcome"] state = [outcome]) :
    TracedCallReturn okAll (tmGuarantee instances rmIterates) [1] (TMInvariant instances) caller history
      (.tuple #[.atom "reply", outcome, state]) :=
  ⟨by simp [TracedInfoReturn], holding, fun _ holding' => reply_outcome holding' outcomes⟩

/-- `handle_call/3`, traced, from the history its call was received last at. -/
theorem handleCall_returns {dispatcher : Dispatcher} (plain : dispatcher.histories = false) (request caller state : Term)
    {history : List Event} (sender : Sender) (holding : TMInvariant instances history state) :
    Result.Returns okAll (tmGuarantee instances rmIterates) [1]
      (.receive [1] sender (.tuple #[.atom "$gen_call", caller, request]) :: history)
      (TracedCallReturn okAll (tmGuarantee instances rmIterates) [1] (TMInvariant instances) caller)
      (Throwing (TracedCallReturn okAll (tmGuarantee instances rmIterates) [1] (TMInvariant instances) caller))
      (Elixir.TransactionManager.«handle_call/3» dispatcher request caller state) := by
  have after := tm_after_receive (sender := sender) (message := .tuple #[.atom "$gen_call", caller, request]) holding
  obtain ⟨entries, pids, waiting, outcome, rfl, rms, prepared, waits, outcomes, nodup, received, decided⟩ := holding
  unfold Elixir.TransactionManager.«handle_call/3»
  dsimp only
  split
  · rw [outcomes]
    rename_i pid tag
    rcases decided with ⟨rfl, noCommit, noAbort⟩ | ⟨rfl, commitable, noAbort⟩ | ⟨rfl, noCommit⟩
    · rw [getMapKeys_cons prepared (getMapKeys_cons rms waits rfl) rfl]
      obtain ⟨pids', computed, grown⟩ := prepared_after pid pids
      simp only []
      rw [computed]
      simp only [Result.ok_bind, Erlang.erlang.«length/1_list», Result.ofExcept_ok]
      have nodup' : pids'.Nodup := by
        rcases grown with rfl | ⟨rfl, missing⟩
        · exact nodup
        · exact List.nodup_cons.mpr ⟨missing, nodup⟩
      have received' : ∀ pid' ∈ pids', ReceivedPrepared
          (.receive [1] sender (.tuple #[.atom "$gen_call", .tuple #[pid, tag], .atom "prepared"]) :: history) pid' := by
        intro pid' mem
        have old : pid' ∈ pids → ReceivedPrepared
            (.receive [1] sender (.tuple #[.atom "$gen_call", .tuple #[pid, tag], .atom "prepared"]) :: history) pid' :=
          fun mem => let ⟨sender', tag', inside⟩ := received pid' mem; ⟨sender', tag', .tail _ inside⟩
        rcases grown with rfl | ⟨rfl, -⟩
        · exact old mem
        · rcases List.mem_cons.mp mem with rfl | mem
          · exact ⟨sender, tag, .head _⟩
          · exact old mem
      have waits' : Term.getMapKeys [.atom "waiting"] (.map (Term.mapPut (.atom "prepared") (Term.list pids') entries)) =
          [waiting] := by rw [key_put _ _ _ _ (by decide)]; exact waits
      rcases equal_result (.integer pids'.length) instances with equal | equal
      · rw [equal]
        simp only [pure, Result.ok_bind, Result.ofExcept_ok]
        have step : ∀ history caller event, ((∀ pid' ∈ pids', ReceivedPrepared history pid') ∧
            Commitable instances history ∧ ¬SentOutcome [1] history "abort") →
            ReplyEvent [1] caller (.atom "commit") event →
            TMHolds instances history event ∧ ((∀ pid' ∈ pids', ReceivedPrepared (event :: history) pid') ∧
              Commitable instances (event :: history) ∧ ¬SentOutcome [1] (event :: history) "abort") := by
          intro history caller event ⟨received, commitable, noAbort⟩ replies
          have shape := reply_sends replies
          refine ⟨fun message sends => ?_, fun pid' mem => ?_, commitable_cons commitable,
            fun sent => noAbort (sentOutcome_cons sent ?_)⟩
          · obtain ⟨tag, rfl⟩ := shape message sends
            refine ⟨fun ⟨_, _, same⟩ => by simp at same, fun _ => ⟨commitable, noAbort⟩, fun ⟨_, same⟩ => by simp at same⟩
          · obtain ⟨sender', tag', inside⟩ := received pid' mem
            exact ⟨sender', tag', .tail _ inside⟩
          · intro message sends ⟨_, same⟩
            obtain ⟨tag, rfl⟩ := shape message sends
            simp at same
        refine Result.Returns.bind (Result.Returns.weaken (replyAll_returns plain (.atom "commit") _ step _
          ⟨received', ⟨pids', nodup', received', equal⟩, sentOutcome_receive noAbort⟩)
          (fun _ _ holds => holds) fun _ _ raised value same => absurd same (raised.2 value))
          fun history' _ ⟨received'', commitable', noAbort'⟩ => ?_
        have outcomes' : Term.getMapKeys [.atom "outcome"] (.map (Term.mapPut (.atom "waiting") .nil
            (Term.mapPut (.atom "prepared") (Term.list pids') entries))) = [.atom "nil"] := by
          rw [key_put _ _ _ _ (by decide), key_put _ _ _ _ (by decide)]; exact outcomes
        simp only [Erlang.erlang.«is_map/1», Erlang.maps.update_of_getMapKeys prepared,
          Erlang.maps.update_of_getMapKeys waits', Erlang.maps.update_of_getMapKeys outcomes', Result.ofExcept_ok,
          Result.guard_eq, Result.tryWith_ok, Term.true, Result.ok_bind]
        refine .ok ⟨⟨_, pids', .nil, .atom "commit", rfl, ?_, ?_, ?_, ?_, nodup', received'',
          .inr (.inl ⟨rfl, commitable', noAbort'⟩)⟩, trivial⟩
        · rw [key_put _ _ _ _ (by decide), key_put _ _ _ _ (by decide), key_put _ _ _ _ (by decide)]; exact rms
        · rw [key_put _ _ _ _ (by decide), key_put _ _ _ _ (by decide), key_put_same]
        · rw [key_put _ _ _ _ (by decide), key_put_same]
        · rw [key_put_same]
      · rw [equal]
        simp only [pure, Result.ok_bind, Result.ofExcept_ok, Erlang.erlang.«is_map/1»,
          Erlang.maps.update_of_getMapKeys prepared, Erlang.maps.update_of_getMapKeys waits', Result.guard_eq,
          Result.tryWith_ok, Term.true, Term.false]
        refine .ok ⟨⟨_, pids', .cons (.tuple #[pid, tag]) waiting, .atom "nil", rfl, ?_, ?_, ?_, ?_, nodup', received',
          .inl ⟨rfl, sentOutcome_receive noCommit, sentOutcome_receive noAbort⟩⟩, trivial⟩
        · rw [key_put _ _ _ _ (by decide), key_put _ _ _ _ (by decide)]; exact rms
        · rw [key_put _ _ _ _ (by decide), key_put_same]
        · rw [key_put_same]
        · rw [key_put _ _ _ _ (by decide), key_put _ _ _ _ (by decide)]; exact outcomes
    all_goals
      split
      · rename_i same; simp at same
      · simp only [outcomes]
        exact .ok (reply_return after outcomes)
  · split
    · simp only [outcomes]
      exact .ok (reply_return after outcomes)
    · exact .error fun _ same => by cases same

/-- An event whose messages are neither replies with an outcome nor calls
`prepared` satisfies the guarantee and keeps the invariant. -/
theorem tm_other {history : List Event} {state : Term} {event : Event}
    (other : ∀ message, Sends [1] event message → ¬IsPrepared message ∧ ¬IsOutcome "commit" message ∧
      ¬IsOutcome "abort" message) (holding : TMInvariant instances history state) :
    (tmGuarantee instances rmIterates).holds [1] history event ∧ TMInvariant instances (event :: history) state :=
  ⟨tm_holds fun message sends => ⟨(other message sends).1, fun commit => absurd commit (other message sends).2.1,
    fun abort => absurd abort (other message sends).2.2⟩,
    tm_stable holding (fun message sends => (other message sends).2.1) fun message sends => (other message sends).2.2⟩

/-- `init/1`, traced: it starts its timer, and the state it starts with keeps
the invariant. -/
theorem init_returns {dispatcher : Dispatcher} :
    Result.Returns okAll (tmGuarantee instances rmIterates) [1] [] (TracedInitReturn okAll [1] (TMInvariant instances))
      (Throwing (TracedInitReturn okAll [1] (TMInvariant instances)))
      (Elixir.TransactionManager.«init/1» dispatcher instances) := by
  have initial : ∀ history : List Event, (∀ event ∈ history, ∀ message, Sends [1] event message → message = .atom "timeout") →
      TMInvariant instances history
        (.map [(.atom "rms", instances), (.atom "prepared", .nil), (.atom "waiting", .nil), (.atom "outcome", .atom "nil")]) := by
    intro history quiet
    have none : ∀ outcome, ¬SentOutcome [1] history outcome := by
      rintro outcome ⟨event, mem, message, sends, tag, rfl⟩
      cases quiet event mem _ sends
    exact ⟨_, [], .nil, .atom "nil", rfl, rfl, rfl, rfl, rfl, .nil, fun _ mem => (by cases mem),
      .inl ⟨rfl, none _, none _⟩⟩
  unfold Elixir.TransactionManager.«init/1» Erlang.erlang.«self/0»
  refine .get fun env pid _ => ?_
  dsimp only [Result.bind]
  rw [pid]
  unfold Elixir.Process.«send_after/3» Elixir.Process.«send_after/4» Erlang.erlang.«send_after/4»
  simp only [Term.properList?, Term.timerAbsolute, Option.bind_some]
  unfold Term.sendAfter
  simp only [show ¬((1000 : Int) < 0 || (1000 : Int) ≥ 2 ^ 63) = true by decide, ↓reduceIte,
    show ¬((1000 : Int) > 4294967295) by decide]
  refine .request (fun _ found => by cases found) (fun _ _ _ => trivial) (fun _ _ same => by cases same)
    (fun reply _ => ?_) fun reply history same => ?_
  · simp only [Event.own, beq_self_eq_true, Request.isPersistentAwait, Bool.not_false, Bool.and_self, ite_true, Guarantee.Holds,
      and_true]
    refine tm_holds fun message sends => ?_
    rcases sends with ⟨_, same⟩ | ⟨_, _, _, same, delivers⟩
    · cases same
    · cases same
      obtain ⟨-, rfl⟩ := delivers
      exact ⟨fun ⟨_, _, same⟩ => (by cases same), fun ⟨_, same⟩ => (by cases same), fun ⟨_, same⟩ => (by cases same)⟩
  · refine .ok (initial _ ?_)
    rcases same with rfl | rfl
    · intro _ mem; cases mem
    · intro event mem message sends
      simp only [ownAfter, Event.own, beq_self_eq_true, Request.isPersistentAwait, Bool.not_false, Bool.and_self, ite_true,
        List.reverse_singleton, List.singleton_append, List.mem_singleton] at mem
      subst mem
      rcases sends with ⟨_, same⟩ | ⟨_, _, _, same, delivers⟩
      · cases same
      · cases same
        exact delivers.2

/-- The transaction manager's callbacks, as the law starts it. -/
def tmCallbacks (dispatcher : Dispatcher) : Callbacks where
  «init/1» := some fun argument => Elixir.TransactionManager.«init/1» dispatcher argument
  «handle_call/3» := some fun request caller state =>
    Elixir.TransactionManager.«handle_call/3» dispatcher request caller state
  «handle_info/2» := some fun message state => Elixir.TransactionManager.«handle_info/2» dispatcher message state

theorem quiet_other {event : Event} (quiet : sendsMessage event = false) :
    ∀ message, Sends [1] event message → ¬IsPrepared message ∧ ¬IsOutcome "commit" message ∧
      ¬IsOutcome "abort" message :=
  fun _ sends => absurd (sendsMessage_of_sends sends) (by simp [quiet])

/-- The transaction manager's callbacks keep its invariant. -/
theorem tm_keeps {dispatcher : Dispatcher} (plain : dispatcher.histories = false) (publishes : Bool) :
    TracedKeeps okAll (tmGuarantee instances rmIterates) [1]
      { tmCallbacks dispatcher with publishes, histories := false, collector := none } (TMInvariant instances) where
  allowed _ _ _ := trivial
  replies _ _ _ _ _ := trivial
  neutral history event quiet := tm_holds (tm_neutral history event quiet)
  stable _ _ _ holding quiet := (tm_other (rmIterates := rmIterates) (quiet_other quiet) holding).2
  carries history argument := ⟨fun ⟨tm, _⟩ => tm rfl, fun found => ⟨fun _ => found, fun isRM => absurd isRM tm_not_rm⟩⟩
  system history state caller reason holding _ event replies := tm_other (fun message sends => by
    obtain ⟨tag, rfl⟩ := reply_sends replies message sends
    exact ⟨fun ⟨_, _, same⟩ => by simp at same, fun ⟨_, same⟩ => by simp at same, fun ⟨_, same⟩ => by simp at same⟩)
    holding
  call handleCall found request caller state history sender holding _ := by
    cases found
    exact handleCall_returns plain request caller state sender holding
  info handleInfo found message state history holding _ := by
    cases found
    exact handleInfo_returns plain message state holding

/-- The transaction manager's answers to its starter satisfy its guarantee. -/
theorem tm_acks (starter : PID) : TracedAcks okAll (tmGuarantee instances rmIterates) [1] starter (TMInvariant instances) := by
  have answer : ∀ kind tag value, (kind = "ack" ∨ kind = "nack") →
      ∀ message, Sends [1] (.send [1] starter (.tuple #[.atom kind, tag, value])) message →
      ¬IsPrepared message ∧ ¬IsOutcome "commit" message ∧ ¬IsOutcome "abort" message := by
    intro kind tag value known message sends
    rcases sends with ⟨_, same⟩ | ⟨_, _, _, same, -⟩
    · cases same
      refine ⟨fun ⟨_, _, same⟩ => ?_, fun ⟨_, same⟩ => by simp at same, fun ⟨_, same⟩ => by simp at same⟩
      simp only [Term.tuple.injEq, List.cons.injEq, Array.mk.injEq, Term.atom.injEq] at same
      rcases known with rfl | rfl <;> simp at same
    · cases same
  refine ⟨fun _ _ => ⟨trivial, trivial⟩, fun history tag value => tm_holds fun message sends => ?_,
    fun history state tag value holding => tm_other (answer _ _ _ (.inl rfl)) holding⟩
  obtain ⟨prepared, commit, abort⟩ := answer _ _ _ (.inr rfl) message sends
  exact ⟨prepared, fun found => absurd found commit, fun found => absurd found abort⟩

/-- The transaction manager's process, as the law starts it, traced. -/
theorem tm_traced {dispatcher : Dispatcher} (plain : dispatcher.histories = false) (publishes : Bool)
    (module : Term) (starter : PID) (tag parent ancestors : Term) :
    Result.Traced okAll (tmGuarantee instances rmIterates) [1] none []
      (GenServer.server dispatcher module { tmCallbacks dispatcher with publishes, histories := false, collector := none }
        instances starter tag parent ancestors) :=
  server_traced (tm_keeps plain publishes) dispatcher module instances init_returns starter (tm_acks starter)
    tag parent ancestors

end TPC
