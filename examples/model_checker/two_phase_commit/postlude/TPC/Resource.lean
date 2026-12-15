module

public import TPC.Manager
public import Elixir.ResourceManager

@[expose] public section

/-! A resource manager keeps `RMInvariant` of its own history and state: the
state it carries is explained by what it received, and while it works it
neither prepared nor carried another state. -/

namespace TPC

open Lynx Lynx.Concurrent Lynx.Servers Lynx.Servers.GenServer

/-- A resource manager's state, given its own history. -/
def RMInvariant (self : PID) (history : List Event) (state : Term) : Prop :=
  ∃ entries tm current, state = .map entries ∧
    Term.getMapKeys [.atom "tm"] state = [tm] ∧ Term.getMapKeys [.atom "state"] state = [current] ∧
    CarriedOk self history state ∧ (current = .atom "working" → NoPreparedSend self history ∧ NoNonWorking self history)

/-- What a resource manager carries between the turns of its loop. -/
def rmIterates (self : PID) (history : List Event) (argument : Term) : Prop :=
  ∃ remaining state, argument = .tuple #[.integer remaining, state] ∧ RMInvariant self history state

/-- The guarantee of a run of two-phase commit. -/
abbrev lawGuarantee (instances : Term) : Guarantee := guarantee instances (tmIterates instances) rmIterates

variable {instances : Term} {self : PID}

theorem rm_not_tm (isRM : IsRM instances self) : self ≠ [1] := by
  obtain ⟨index, rfl, -⟩ := isRM
  simp

/-- A resource manager's guarantee is `RMHolds`. -/
theorem rm_holds (isRM : IsRM instances self) {history : List Event} {event : Event}
    (holds : RMHolds self history event) : (lawGuarantee instances).holds self history event :=
  ⟨fun same => absurd same (rm_not_tm isRM), fun _ => holds, fun _ notRM => absurd isRM notRM⟩

/-- A quiet event neither sends nor carries a state. -/
theorem quiet_sends {event : Event} (quiet : quietEvent event = true) :
    (∀ message, ¬Sends self event message) ∧ ∀ state, ¬CarriesState self event state := by
  simp only [quietEvent, Bool.and_eq_true, Bool.not_eq_true'] at quiet
  refine ⟨fun message sends => absurd (sendsMessage_of_sends sends) (by simp [quiet.1]), fun state carries => ?_⟩
  rcases carries with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl, -⟩ <;> simp [carriesState] at quiet

theorem rm_neutral (isRM : IsRM instances self) (history : List Event) (event : Event) (quiet : quietEvent event = true) :
    (lawGuarantee instances).holds self history event :=
  rm_holds isRM ⟨fun message sends => absurd sends ((quiet_sends quiet).1 message),
    fun state carries => absurd carries ((quiet_sends quiet).2 state)⟩

/-- A quiet event keeps the invariant. -/
theorem rm_stable {history : List Event} {state : Term} {event : Event} (holding : RMInvariant self history state)
    (quiet : quietEvent event = true) : RMInvariant self (event :: history) state := by
  obtain ⟨entries, tm, current, rfl, tms, currents, ⟨committed, aborted⟩, working⟩ := holding
  have noPrepared : ∀ {history}, NoPreparedSend self history → NoPreparedSend self (event :: history) :=
    fun none found mem message sends => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact absurd sends ((quiet_sends quiet).1 message)
      · exact none found mem message sends
  refine ⟨entries, tm, current, rfl, tms, currents, ⟨fun found => ?_, fun found => ?_⟩, fun same => ?_⟩
  · obtain ⟨sender, tag, inside⟩ := committed found
    exact ⟨sender, tag, .tail _ inside⟩
  · rcases aborted found with ⟨sender, tag, inside⟩ | none
    · exact .inl ⟨sender, tag, .tail _ inside⟩
    · exact .inr (noPrepared none)
  · obtain ⟨none, onlyWorking⟩ := working same
    refine ⟨noPrepared none, fun found mem state carries => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact absurd carries ((quiet_sends quiet).2 state)
    · exact onlyWorking found mem state carries

/-- Choosing a clause, traced: one quiet request. -/
theorem choices_returns {g : Guarantee} (neutral : ∀ history event, quietEvent event = true → g.holds self history event)
    (clauses : Term) (history : List Event) :
    Result.Returns okAll g self history
      (fun history' _ => history' = history ∨ ∃ event, history' = event :: history ∧ quietEvent event = true)
      (fun _ _ => True) (Client.choices clauses) := by
  unfold Client.choices
  refine Result.Returns.bind (returns := fun history' _ => history' = history)
    (Result.Returns.ofExcept (fun _ _ => rfl) fun _ _ => trivial) fun current available same => ?_
  subst current
  unfold Client.choose
  refine Result.Returns.bind (returns := fun history' _ => history' = history ∨
      ∃ event, history' = event :: history ∧ quietEvent event = true) ?_ fun history' chosen found => ?_
  · split
    · exact .error trivial
    · rename_i domain _ _
      refine .request (fun _ found => by cases found) (fun _ _ found => by cases found) (fun _ _ same => by cases same)
        (fun reply _ => ?_) fun reply history' same => .ok ?_
      · simpa [Event.own, Request.isPersistentAwait, Guarantee.Holds] using neutral history _ rfl
      · rcases same with rfl | rfl
        · exact .inl rfl
        · exact .inr ⟨.request self (.choose domain) (some reply), by simp [ownAfter, Event.own, Request.isPersistentAwait], rfl⟩
    · exact .error trivial
  · split
    · exact .ok found
    · exact .error trivial

/-- The state a resource manager moves to, after receiving or choosing it. -/
theorem decided {history : List Event} {entries : List (Term × Term)} {tm current : Term} (outcome : String)
    (tms : Term.getMapKeys [.atom "tm"] (.map entries) = [tm])
    (currents : Term.getMapKeys [.atom "state"] (.map entries) = [current])
    (decision : outcome ≠ "working") (explained : CarriedOk self history (.map (Term.mapPut (.atom "state") (.atom outcome) entries))) :
    Result.Returns okAll (lawGuarantee instances) self history (Client.TurnReturn (RMInvariant self)) (fun _ _ => True)
      (do
        let updated ← (Result.ofExcept (Erlang.erlang.«is_map/1» (Term.map entries))).guard
          (fun _ => Result.ofExcept (Erlang.maps.«update/3» (.atom "state") (.atom outcome) (.map entries)))
          fun _ => Result.error (Exception.error (Term.tuple #[Term.atom "badmap", Term.map entries]))
        pure (Term.tuple #[Term.atom "ok", updated])) := by
  simp only [Erlang.erlang.«is_map/1», Erlang.maps.update_of_getMapKeys currents, Result.ofExcept_ok, Result.guard_eq,
    Result.tryWith_ok, Term.true, Result.ok_bind, pure]
  refine .ok ⟨fun state same => ?_, fun _ _ same => by simp at same⟩
  simp only [Term.tuple.injEq, List.cons.injEq, Array.mk.injEq, and_true, true_and] at same
  subst same
  refine ⟨_, tm, .atom outcome, rfl, ?_, key_put_same _ _ _, explained, fun same => absurd same (by simpa using decision)⟩
  rw [key_put _ _ _ _ (by decide)]
  exact tms

/-- `turn/1`, traced: it prepares and carries the outcome it received, or
aborts without preparing, or stops once it knows the outcome. -/
theorem turn_returns (isRM : IsRM instances self) (dispatcher : Dispatcher) (state : Term) {history : List Event}
    (holding : RMInvariant self history state) :
    Result.Returns okAll (lawGuarantee instances) self history (Client.TurnReturn (RMInvariant self)) (fun _ _ => True)
      (Elixir.ResourceManager.«turn/1» dispatcher state) := by
  have stops : ∀ history, RMInvariant self history state → Client.TurnReturn (RMInvariant self) history
      (.tuple #[.atom "stop", .atom "normal", state]) := by
    intro history holding
    refine ⟨fun _ same => by simp at same, fun _ _ same => ?_⟩
    simp only [Term.tuple.injEq, List.cons.injEq, Array.mk.injEq, and_true] at same
    obtain ⟨-, -, rfl⟩ := same
    exact holding
  have holding' := holding
  obtain ⟨entries, tm, current, rfl, tms, currents, carried, working⟩ := holding
  unfold Elixir.ResourceManager.«turn/1»
  dsimp only
  rw [getMapKeys_cons currents tms rfl]
  by_cases isWorking : current = .atom "working"
  · subst isWorking
    obtain ⟨noPrepared, onlyWorking⟩ := working rfl
    unfold Elixir.Lynx.Client.«__choices__/1»
    refine Result.Returns.bind (choices_returns (rm_neutral isRM) _ history) fun chosenAt chosen found => ?_
    have chosenHolding : RMInvariant self chosenAt (.map entries) := by
      rcases found with rfl | ⟨event, rfl, quiet⟩
      · exact holding'
      · exact rm_stable holding' quiet
    have chosenWorking : NoPreparedSend self chosenAt ∧ NoNonWorking self chosenAt := by
      obtain ⟨_, _, _, same, _, currents', _, working'⟩ := chosenHolding
      cases same
      rw [currents] at currents'
      simp only [List.cons.injEq, and_true] at currents'
      exact working' currents'.symm
    split
    · cases tm with
      | pid server =>
        refine Result.Returns.bind (call_returns (rm_neutral isRM) dispatcher server (.atom "prepared")
          (fun _ _ => trivial) fun reference monitored before shape => rm_holds isRM ⟨fun message sends => ?_,
            fun state carries => ?_⟩) fun calledAt reply ⟨sender, tag, received⟩ => ?_
        · rcases sends with ⟨_, same⟩ | ⟨_, _, _, same, -⟩
          · cases same
            refine ⟨⟨_, rfl⟩, fun carrier mem state carries => ?_⟩
            rcases shape with rfl | rfl
            · exact chosenWorking.2 carrier mem state carries
            · rcases List.mem_cons.mp mem with rfl | mem
              · rcases carries with ⟨_, _, _, same⟩ | ⟨_, _, same, -⟩ <;> cases same
              · exact chosenWorking.2 carrier mem state carries
          · cases same
        · rcases carries with ⟨_, _, _, same⟩ | ⟨_, _, same, -⟩ <;> cases same
        · split
          · refine decided "committed" tms currents (by decide) ⟨fun _ => ⟨sender, tag, received⟩, fun same => ?_⟩
            simp [RMState, key_put_same] at same
          · refine decided "aborted" tms currents (by decide) ⟨fun same => ?_, fun _ => .inl ⟨sender, tag, received⟩⟩
            simp [RMState, key_put_same] at same
          · exact .error trivial
      | _ =>
        all_goals
          refine Result.Returns.bind (returns := fun _ _ => False) ?_ fun _ _ found => found.elim
          unfold Elixir.GenServer.«call/3» elixirCall
          repeat (first | exact .error trivial | contradiction | split)
    · refine decided "aborted" tms currents (by decide) ⟨fun same => ?_, fun _ => .inr chosenWorking.1⟩
      simp [RMState, key_put_same] at same
    · exact .error trivial
  · split
    · rename_i same
      simp only [List.cons.injEq, and_true] at same
      exact absurd same.1 isWorking
    · exact .ok (stops _ holding')

/-- A resource manager's callbacks, as the law starts it. -/
def rmCallbacks (dispatcher : Dispatcher) : Client.Callbacks where
  «turn/1» := some fun state => Elixir.ResourceManager.«turn/1» dispatcher state
  «init/2» := some fun servers argument => Result.ofExcept (Elixir.ResourceManager.«init/2» servers argument)

/-- What a turn starts with, or the client records as it ends, carries the
state, for an event that carries it. -/
theorem carries_shape {event : Event} {state carried : Term} (carries : CarriesState self event carried)
    (shape : (∃ fuel remaining reply, event = .request self (.iterate fuel (.tuple #[.integer remaining, state])) (some reply)) ∨
      ∃ reply, event = .request self (.record (Client.done state)) (some reply)) : carried = state := by
  rcases carries with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;>
    rcases shape with ⟨_, _, _, same⟩ | ⟨_, same⟩ <;> cases same <;> rfl

/-- A resource manager's callbacks keep its invariant. -/
theorem rm_keeps (isRM : IsRM instances self) (dispatcher : Dispatcher) (servers argument : Term) :
    Client.TracedKeeps okAll (lawGuarantee instances) self (rmCallbacks dispatcher) servers argument (RMInvariant self) where
  records _ := trivial
  carries history argument := ⟨fun ⟨_, rm⟩ => rm isRM, fun found => ⟨fun same => absurd same (rm_not_tm isRM), fun _ => found⟩⟩
  iterated history state fuel remaining holding := by
    obtain ⟨entries, tm, current, rfl, tms, currents, ⟨committed, aborted⟩, working⟩ := holding
    have noSends : ∀ message, ¬Sends self (.request self (.iterate fuel (.tuple #[.integer remaining, .map entries]))
        (some (.tuple #[.integer remaining, .map entries]))) message := by
      intro message sends
      rcases sends with ⟨_, same⟩ | ⟨_, _, _, same, delivers⟩
      · cases same
      · cases same; cases delivers
    refine ⟨rm_holds isRM ⟨fun message sends => absurd sends (noSends message), fun carried carries => ?_⟩, ?_⟩
    · rw [carries_shape carries (.inl ⟨_, _, _, rfl⟩)]
      exact ⟨committed, aborted⟩
    · refine ⟨entries, tm, current, rfl, tms, currents, ⟨fun found => ?_, fun found => ?_⟩, fun same => ?_⟩
      · obtain ⟨sender, tag, inside⟩ := committed found
        exact ⟨sender, tag, .tail _ inside⟩
      · rcases aborted found with ⟨sender, tag, inside⟩ | none
        · exact .inl ⟨sender, tag, .tail _ inside⟩
        · refine .inr fun event mem message sends => ?_
          rcases List.mem_cons.mp mem with rfl | mem
          · exact (noSends message sends).elim
          · exact none event mem message sends
      · obtain ⟨none, onlyWorking⟩ := working same
        refine ⟨fun event mem message sends => ?_, fun event mem carried carries => ?_⟩
        · rcases List.mem_cons.mp mem with rfl | mem
          · exact (noSends message sends).elim
          · exact none event mem message sends
        · rcases List.mem_cons.mp mem with rfl | mem
          · rw [carries_shape carries (.inl ⟨_, _, _, rfl⟩)]
            subst same
            exact currents
          · exact onlyWorking event mem carried carries
  ended history state reply holding := by
    obtain ⟨entries, tm, current, rfl, tms, currents, ⟨committed, aborted⟩, working⟩ := holding
    refine rm_holds isRM ⟨fun message sends => ?_, fun carried carries => ?_⟩
    · rcases sends with ⟨_, same⟩ | ⟨_, _, _, same, delivers⟩
      · cases same
      · cases same; cases delivers
    · rw [carries_shape carries (.inr ⟨_, rfl⟩)]
      exact ⟨committed, aborted⟩
  init := by
    unfold Client.init rmCallbacks
    refine Result.Returns.ofExcept (fun value returned => ?_) fun _ _ => trivial
    unfold Elixir.ResourceManager.«init/2» at returned
    dsimp only at returned
    split at returned
    · cases returned
      refine ⟨_, _, .atom "working", rfl, rfl, rfl, ⟨fun same => ?_, fun same => ?_⟩, fun _ => ⟨fun _ mem => (by cases mem),
        fun _ mem => (by cases mem)⟩⟩
      · unfold RMState at same
        rw [show Term.getMapKeys [Term.atom "state"] (Term.map [(Term.atom "tm", _), (Term.atom "state",
          Term.atom "working")]) = [Term.atom "working"] from rfl] at same
        simp at same
      · unfold RMState at same
        rw [show Term.getMapKeys [Term.atom "state"] (Term.map [(Term.atom "tm", _), (Term.atom "state",
          Term.atom "working")]) = [Term.atom "working"] from rfl] at same
        simp at same
    · cases returned
  takes found found' history state holding := by
    cases found'
    exact turn_returns isRM dispatcher state holding

/-- A resource manager's process, as the law starts it, traced. -/
theorem rm_traced (isRM : IsRM instances self) (dispatcher : Dispatcher) (servers argument : Term) (turns : Nat) :
    Result.Traced okAll (lawGuarantee instances) self none [] (Client.run (rmCallbacks dispatcher) servers argument turns) :=
  Client.run_traced (rm_keeps isRM dispatcher servers argument) turns

end TPC
