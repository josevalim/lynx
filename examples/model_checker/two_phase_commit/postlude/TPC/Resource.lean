module

public import TPC.Manager
public import Elixir.ResourceManager
import Lynx.Runner.Traced

@[expose] public section

/-! A resource manager keeps `RMInvariant` of its own history and state: the
state it carries is explained by what it received, and while it works it
neither prepared nor carried another state. -/

namespace TPC

open Lynx Lynx.Concurrent Lynx.Servers Lynx.Servers.GenServer

/-- A resource manager's state, given its own history. -/
def RMInvariant (self : PID) (history : List Event) (state : Term) : Prop :=
  ∃ entries tm current, state = .map entries ∧ Term.mapLookup entries (.atom "tm") = some tm ∧
    Term.mapLookup entries (.atom "state") = some current ∧ CarriedOk self history state ∧
    (current = .atom "working" → NoPreparedSend self history ∧ NoNonWorking self history)

/-- What a resource manager carries between the turns of its loop. -/
def rmIterates (self : PID) (history : List Event) (argument : Term) : Prop :=
  ∃ remaining state, argument = .tuple #[.integer remaining, state] ∧ RMInvariant self history state

/-- The guarantee of a run of two-phase commit. -/
abbrev lawGuarantee (instances : Term) : Guarantee := guarantee instances (tmIterates instances) rmIterates

variable {instances : Term} {self : PID}

theorem rm_not_tm (isRM : IsRM instances self) : self ≠ [1] := by
  obtain ⟨index, rfl, -⟩ := isRM
  simp

/-- Casting `prepared` while it carried only `working` states satisfies the guarantee. -/
theorem prepare_holds (isRM : IsRM instances self) {history : List Event} {tm : PID}
    (noNonWorking : NoNonWorking self history) :
    (lawGuarantee instances).holds self history (.send self tm (prepared (.pid self))) := by
  exact Guarantee.ofSends_send.mpr ⟨fun same => absurd same (rm_not_tm isRM), fun _ => ⟨rfl, noNonWorking⟩,
    fun _ notRM => absurd isRM notRM⟩

theorem rmState_put {entries : List (Term × Term)} {name other : String} :
    RMState (.map (Term.mapPut (.atom "state") (.atom name) entries)) other ↔ name = other := by
  simp [RMState, Term.getMapKeys_single]

/-- A state it moves to, other than `working`, explained by its history. -/
theorem rm_moved {history : List Event} {entries : List (Term × Term)} {tm : Term} {name : String}
    (tms : Term.mapLookup entries (.atom "tm") = some tm) (different : name ≠ "working")
    (carried : (name = "committed" → ReceivedOutcome self history "commit") ∧
      (name = "aborted" → ReceivedOutcome self history "abort" ∨ NoPreparedSend self history)) :
    RMInvariant self history (.map (Term.mapPut (.atom "state") (.atom name) entries)) :=
  ⟨_, tm, .atom name, rfl, by simp [tms], by simp,
    ⟨fun committed => carried.1 (rmState_put.mp committed), fun aborted => carried.2 (rmState_put.mp aborted)⟩,
    fun same => absurd (by simpa using same) different⟩

/-- An event that sends nothing keeps the resource manager from having prepared. -/
theorem noPrepared_cons {history : List Event} {event : Event} (none : NoPreparedSend self history)
    (silent : sendsMessage event = false) : NoPreparedSend self (event :: history) := by
  intro found mem sends
  rcases List.mem_cons.mp mem with rfl | mem
  · exact absurd (sendsMessage_of_sends sends) (by simp [silent])
  · exact none found mem sends

/-- An event that carries no state keeps the states it carried. -/
theorem noNonWorking_cons {history : List Event} {event : Event} (none : NoNonWorking self history)
    (quiet : carriesState event = false) : NoNonWorking self (event :: history) := by
  intro found mem state carries
  rcases List.mem_cons.mp mem with rfl | mem
  · rcases carries with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl, -⟩ <;> simp [carriesState] at quiet
  · exact none found mem state carries

theorem turn_returns (isRM : IsRM instances self) (dispatcher : Dispatcher) (state : Term) {history : List Event}
    (holding : RMInvariant self history state) :
    Result.Returns okAll (lawGuarantee instances) self history (Client.TurnReturn (RMInvariant self)) (fun _ _ => True)
      (Elixir.ResourceManager.«turn/1» dispatcher state) := by
  have keep := holding
  obtain ⟨entries, tm, current, rfl, tms, currents, carried, working⟩ := holding
  unfold Elixir.ResourceManager.«turn/1»
  lynx_traced [tms, currents, Elixir.Lynx.Client.«__choices__/1», Client.choices, Client.choices.available,
    Client.choose, Client.domainOf, Client.domainOf.elements, Elixir.GenServer.«cast/2», GenServer.cast]
  all_goals first
    | exact Guarantee.ofSends_quiet rfl
    | exact fun _ _ _ => Guarantee.ofSends_quiet rfl
    | exact Client.TurnReturn.stop keep
    | exact Client.TurnReturn.atom
    | exact prepare_holds isRM (noNonWorking_cons (working trivial).2 rfl)
    | exact prepare_holds isRM (working trivial).2
    | exact Client.TurnReturn.continue (rm_moved (name := "aborted") tms (by decide)
        ⟨fun same => absurd same (by decide), fun _ => .inr (working trivial).1⟩)
    | exact Client.TurnReturn.continue (rm_moved (name := "prepared") tms (by decide)
        ⟨fun same => absurd same (by decide), fun same => nomatch same⟩)
    | exact Client.TurnReturn.continue (rm_moved (name := "aborted") tms (by decide)
        ⟨fun same => absurd same (by decide), fun _ => .inr (noPrepared_cons (working trivial).1 rfl)⟩)
    | exact Client.TurnReturn.continue (rm_moved (name := "committed") tms (by decide)
        ⟨fun _ => ⟨_, .head _⟩, fun same => nomatch same⟩)
    | exact Client.TurnReturn.continue (rm_moved (name := "aborted") tms (by decide)
        ⟨fun same => absurd same (by decide), fun _ => .inl ⟨_, .head _⟩⟩)

/-- A resource manager's callbacks, as the law starts it. -/
def rmCallbacks (dispatcher : Dispatcher) : Client.Callbacks where
  «turn/1» := some fun state => Elixir.ResourceManager.«turn/1» dispatcher state
  «init/2» := some fun servers argument => Result.ofExcept (Elixir.ResourceManager.«init/2» servers argument)

/-- An event that sends nothing keeps what a carried state says of the history. -/
theorem carriedOk_cons {history : List Event} {event : Event} {state : Term} (carried : CarriedOk self history state)
    (silent : sendsMessage event = false) : CarriedOk self (event :: history) state :=
  ⟨fun committed => let ⟨sender, mem⟩ := carried.1 committed; ⟨sender, .tail _ mem⟩,
    fun aborted => (carried.2 aborted).elim (fun ⟨sender, mem⟩ => .inl ⟨sender, .tail _ mem⟩)
      fun none => .inr (noPrepared_cons none silent)⟩

/-- A resource manager's callbacks keep its invariant. -/
theorem rm_keeps (isRM : IsRM instances self) (dispatcher : Dispatcher) (servers argument : Term) :
    Client.TracedKeeps okAll (lawGuarantee instances) self (rmCallbacks dispatcher) servers argument (RMInvariant self) where
  records _ := trivial
  carries history argument := ⟨fun found => found.2 isRM, fun found => ⟨fun same => absurd same (rm_not_tm isRM),
    fun _ => found⟩⟩
  iterated history state fuel remaining holding := by
    obtain ⟨entries, tm, current, rfl, tms, currents, carried, working⟩ := holding
    refine ⟨Guarantee.ofSends_iterate.mpr fun _ => carried, entries, tm, current, rfl, tms, currents,
      carriedOk_cons carried rfl, fun same => ⟨noPrepared_cons (working same).1 rfl, ?_⟩⟩
    intro found mem carriedState carries
    rcases List.mem_cons.mp mem with rfl | mem
    · rcases carries with ⟨_, _, _, same'⟩ | ⟨_, _, same', -⟩ <;> cases same'
      subst same
      simp [RMState, Term.getMapKeys_single, currents]
    · exact (working same).2 found mem carriedState carries
  ended history state reply holding := by
    obtain ⟨entries, tm, current, rfl, tms, currents, carried, working⟩ := holding
    exact Guarantee.ofSends_record.mpr fun _ => carried
  init := by
    unfold Client.init rmCallbacks
    refine Result.Returns.ofExcept (fun value returned => ?_) fun _ _ => trivial
    unfold Elixir.ResourceManager.«init/2» at returned
    dsimp only at returned
    split at returned
    · cases returned
      refine ⟨_, _, .atom "working", rfl, rfl, rfl, ⟨fun same => ?_, fun same => ?_⟩,
        fun _ => ⟨fun _ mem => absurd mem List.not_mem_nil, fun _ mem => absurd mem List.not_mem_nil⟩⟩ <;>
        simp [RMState, Term.getMapKeys_single, Term.mapLookup, List.find?] at same
    · cases returned
  takes found found' history state holding := by
    cases found'
    exact turn_returns isRM dispatcher state holding

/-- A resource manager's process, as the law starts it, traced. -/
theorem rm_traced (isRM : IsRM instances self) (dispatcher : Dispatcher) (servers argument : Term) (turns : Nat) :
    Result.Traced okAll (lawGuarantee instances) self none [] (Client.run (rmCallbacks dispatcher) servers argument turns) :=
  Client.run_traced (rm_keeps isRM dispatcher servers argument) turns

end TPC
