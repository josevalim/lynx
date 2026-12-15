module

public import MutexProof.Server
public import Elixir.Worker
import Lynx.Runner.Traced

@[expose] public section

/-! A locker keeps `LockerInvariant` of its own history and state: it sent at
most as many unlocks as it received grants, and fewer while its state holds
the lock. -/

namespace MutexProof

open Lynx Lynx.Concurrent Lynx.Servers Lynx.Servers.GenServer Lynx.Concurrent.Always

/-- A locker's state, given its own history. -/
def LockerInvariant (pid : PID) (history : List Event) (state : Term) : Prop :=
  ∃ entries, state = .map entries ∧ released history pid ≤ granted history pid ∧
    (Holding state → released history pid < granted history pid)

/-- What a locker carries between its turns. -/
def lockerIterates (pid : PID) (history : List Event) (argument : Term) : Prop :=
  ∃ remaining state, argument = .tuple #[.integer remaining, state] ∧ LockerInvariant pid history state

/-- The guarantee of a run of the lock. -/
abbrev lawGuarantee (instances : Term) : Guarantee := serverGuarantee instances lockerIterates

variable {instances : Term} {pid : PID}

theorem locker_not_server (isLocker : IsLocker instances pid) : pid ≠ [1] :=
  fun same => server_not_locker (same ▸ isLocker)

/-- An event that neither sends nor carries a state satisfies the guarantee. -/
theorem locker_holds_quiet {history : List Event} {event : Event} (quiet : quietEvent event = true) :
    (lawGuarantee instances).holds pid history event := by
  simp only [quietEvent, Bool.and_eq_true, Bool.not_eq_true'] at quiet
  refine holds_silent quiet.1 fun _ carries => ?_
  rcases carries with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl, -⟩ <;> simp [carriesState] at quiet

/-- What a locker sends that is no grant and no unlock satisfies the guarantee. -/
theorem locker_holds_other (isLocker : IsLocker instances pid) {history : List Event} {event : Event}
    (other : ∀ target named, event.delivering granting target = false ∧ event.delivering (unlocking named) [1] = false)
    (uncarried : ∀ state, ¬Client.Carries pid event state) :
    (lawGuarantee instances).holds pid history event :=
  ⟨fun _ => ⟨fun same => absurd same (locker_not_server isLocker),
      fun _ => ⟨fun target => (other target pid).1, fun named unlocks => by simp [(other pid named).2] at unlocks⟩,
      fun _ notLocker => absurd isLocker notLocker⟩,
    fun state carries => absurd carries (uncarried state)⟩

/-- A call to the lock that is granted adds no unlock and a grant received. -/
theorem granted_call {history after : List Event}
    (replied : CallReplied pid (.atom "$gen_call") (.atom "lock") history after (.tuple #[.atom "ok", .atom "ok"])) :
    released after pid = released history pid ∧ granted history pid < granted after pid := by
  obtain ⟨extra, sender, reference, rfl, received, delivered⟩ := replied _ rfl
  have none : extra.countP (Event.delivering (unlocking pid) [1]) = 0 := by
    rw [List.countP_eq_zero]
    intro event mem delivering
    obtain ⟨message, unlocks, delivers⟩ := delivers_of_delivering delivering
    obtain ⟨caller, rfl⟩ := delivered event mem _ _ delivers
    simp [unlocking] at unlocks
  have some : 0 < extra.countP (Event.receiving granting pid) :=
    List.countP_pos_iff.mpr ⟨_, received, by simp [Event.receiving, granting]⟩
  simp only [released, granted, deliveredCount, receivedCount, List.countP_append, none]
  omega

/-- Calling the lock is a call the server may receive. -/
theorem lock_received {server : PID} {reference : List Nat} :
    okLock.receives server (.tuple #[.atom "$gen_call", .tuple #[.pid pid, .reference reference], .atom "lock"]) :=
  fun _ => ⟨fun caller request same => by
      simp only [Term.tuple.injEq, List.cons.injEq, Array.mk.injEq, and_true, true_and] at same
      exact ⟨pid, reference, same.1.symm⟩, fun caller reason same => by simp at same⟩

/-- Calling the lock satisfies the guarantee. -/
theorem lock_holds (isLocker : IsLocker instances pid) {history : List Event} {server : PID} {reference : List Nat}
    {monitored : Term} :
    (lawGuarantee instances).holds pid (.request pid (.monitor server false) (some monitored) :: history)
      (.send pid server (.tuple #[.atom "$gen_call", .tuple #[.pid pid, .reference reference], .atom "lock"])) :=
  locker_holds_other isLocker
    (fun target named => ⟨by simp [Event.delivering, granting], by simp [Event.delivering, unlocking]⟩)
    fun state carries => by rcases carries with ⟨_, _, _, same⟩ | ⟨_, _, same, -⟩ <;> cases same

/-- A state matched as holding the lock holds it. -/
theorem holding_of_keys {entries : List (Term × Term)} {lock : Term}
    (keys : ((Term.mapLookup entries (.atom "holding")).bind fun first =>
      ((Term.mapLookup entries (.atom "lock")).bind fun second => some [second]).bind fun rest =>
        some (first :: rest)).getD [] = [.atom "true", lock]) :
    Holding (.map entries) := by
  cases found : Term.mapLookup entries (.atom "holding") <;> simp only [found] at keys
  · simp at keys
  · cases found' : Term.mapLookup entries (.atom "lock") <;>
      simp only [found', Option.bind_some, Option.bind_none, Option.getD_some, Option.getD_none,
        List.cons.injEq] at keys
    · simp at keys
    · simp only [Holding, Term.getMapKeys_single, found, keys.1]
      rfl

theorem released_holding_false (entries : List (Term × Term)) :
    ¬Holding (.map (Term.mapPut (.atom "holding") (.atom "false") entries)) := by
  simp [Holding, Term.getMapKeys_mapPut]

theorem counts_record (history : List Event) (recorded reply : Term) :
    released (.request pid (.record recorded) (some reply) :: history) pid = released history pid ∧
      granted (.request pid (.record recorded) (some reply) :: history) pid = granted history pid := by
  simp [released, granted, deliveredCount, receivedCount, Event.delivering, Event.receiving]

/-- Recording a state that does not hold the lock satisfies the guarantee. -/
theorem record_holds {history : List Event} (entries : List (Term × Term)) (reply : Term) :
    (lawGuarantee instances).holds pid history
      (.request pid (.record (.map (Term.mapPut (.atom "holding") (.atom "false") entries))) (some reply)) :=
  holds_silent rfl fun state carries _ holding => by
    rcases carries with ⟨_, _, _, same⟩ | ⟨recorded, _, same, rfl⟩ <;> cases same
    exact (released_holding_false entries holding).elim

/-- Unlocking once the state it recorded no longer holds the lock, while it
received more grants than it sent unlocks. -/
theorem unlock_holds (isLocker : IsLocker instances pid) {history : List Event} {entries : List (Term × Term)}
    {reply : Term} (fewer : released history pid < granted history pid) (target : PID) :
    (lawGuarantee instances).holds pid
      (.request pid (.record (.map (Term.mapPut (.atom "holding") (.atom "false") entries))) (some reply) :: history)
      (.send pid target (.tuple #[.atom "$gen_cast", .tuple #[.atom "unlock", .pid pid]])) := by
  obtain ⟨released', granted'⟩ := counts_record (pid := pid) history
    (.map (Term.mapPut (.atom "holding") (.atom "false") entries)) reply
  refine ⟨fun _ => ⟨fun same => absurd same (locker_not_server isLocker), fun _ => ⟨fun target => ?_,
    fun named unlocks => ⟨?_, by rw [released', granted']; exact fewer, _, ?_, released_holding_false entries⟩⟩,
    fun _ notLocker => absurd isLocker notLocker⟩, fun state carries => ?_⟩
  · simp [Event.delivering, granting]
  · simp only [Event.delivering, Bool.and_eq_true, decide_eq_true_eq, unlocking] at unlocks
    exact unlocks.2.symm
  · simp [clientCarried, Servers.clientState, (Concurrent.Kernel.pidEq_iff pid pid).2 rfl]
  · rcases carries with ⟨_, _, _, same⟩ | ⟨_, _, same, -⟩ <;> cases same

/-- The state after unlocking, which no longer holds the lock. -/
theorem unlocked_invariant {history : List Event} {entries : List (Term × Term)} {reply : Term} {target : PID}
    (fewer : released history pid < granted history pid) :
    LockerInvariant pid
      (.send pid target (.tuple #[.atom "$gen_cast", .tuple #[.atom "unlock", .pid pid]]) ::
        .request pid (.record (.map (Term.mapPut (.atom "holding") (.atom "false") entries))) (some reply) :: history)
      (.map (Term.mapPut (.atom "holding") (.atom "false") entries)) := by
  refine ⟨_, rfl, ?_, fun holding => absurd holding (released_holding_false entries)⟩
  simp only [released, granted, deliveredCount, receivedCount, List.countP_cons] at fewer ⊢
  simp only [Event.delivering, Event.receiving, unlocking, decide_true, Bool.and_true, Bool.false_eq_true,
    ↓reduceIte, Nat.add_zero]
  by_cases same : target = [1] <;> simp [same] <;> omega

theorem turn_returns (isLocker : IsLocker instances pid) (dispatcher : Dispatcher) (state : Term)
    {history : List Event} (holding : LockerInvariant pid history state) :
    Returns okLock (lawGuarantee instances) pid history (Client.TurnReturn (LockerInvariant pid))
      (fun _ _ => True) (Elixir.Worker.«turn/1» dispatcher state) := by
  obtain ⟨entries, rfl, atMost, fewer⟩ := holding
  unfold Elixir.Worker.«turn/1»
  lynx_traced [Elixir.Lynx.Client.«update/1», Client.update, Elixir.GenServer.«cast/2», GenServer.cast]
  all_goals first
    | exact fun _ _ quiet => locker_holds_quiet quiet
    | exact fun _ _ _ => lock_received
    | exact fun _ _ _ _ => lock_holds isLocker
    | exact fun _ _ _ => trivial
    | exact record_holds _ _
    | exact received_pair _ _ _
    | exact unlock_holds isLocker (fewer (holding_of_keys ‹_›)) _
    | exact Client.TurnReturn.continue ⟨_, rfl, by have := granted_call lynx_returned; omega,
        fun _ => by have := granted_call lynx_returned; omega⟩
    | exact Client.TurnReturn.continue (unlocked_invariant (fewer (holding_of_keys ‹_›)))
    | exact Client.TurnReturn.atom

/-- A locker's callbacks, as the law starts it. -/
def lockerCallbacks (dispatcher : Dispatcher) : Client.Callbacks where
  «turn/1» := some fun state => Elixir.Worker.«turn/1» dispatcher state
  «init/2» := some fun servers argument => Result.ofExcept (Elixir.Worker.«init/2» servers argument)

/-- A state the locker carries satisfies the guarantee when its invariant holds. -/
theorem carried_holds {history : List Event} {state : Term} (holding : LockerInvariant pid history state)
    {event : Event} (silent : sendsMessage event = false)
    (carried : ∀ carried, Client.Carries pid event carried → carried = state) :
    (lawGuarantee instances).holds pid history event := by
  obtain ⟨entries, rfl, -, fewer⟩ := holding
  exact holds_silent silent fun _ carries _ holding => fewer (carried _ carries ▸ holding)

/-- A locker's callbacks keep its invariant. -/
theorem locker_keeps (isLocker : IsLocker instances pid) (dispatcher : Dispatcher) (servers argument : Term) :
    Client.Keeps okLock (lawGuarantee instances) pid (lockerCallbacks dispatcher) servers argument
      (LockerInvariant pid) where
  records _ := trivial
  carries history argument := ⟨fun found => found.2 isLocker,
    fun found => ⟨fun same => absurd same (locker_not_server isLocker), fun _ => found⟩⟩
  iterated history state fuel remaining holding := by
    refine ⟨carried_holds holding rfl fun carried carries => ?_, ?_⟩
    · rcases carries with ⟨_, _, _, same⟩ | ⟨_, _, same, -⟩ <;> cases same
      rfl
    · obtain ⟨entries, rfl, atMost, fewer⟩ := holding
      have counts : ∀ argument reply, released (.request pid (.iterate fuel argument) (some reply) :: history) pid =
          released history pid ∧ granted (.request pid (.iterate fuel argument) (some reply) :: history) pid =
            granted history pid := fun _ _ => by
        simp [released, granted, deliveredCount, receivedCount, Event.delivering, Event.receiving]
      obtain ⟨same, same'⟩ := counts (.tuple #[.integer remaining, .map entries]) (.tuple #[.integer remaining, .map entries])
      exact ⟨entries, rfl, same ▸ same' ▸ atMost, fun holding => same ▸ same' ▸ fewer holding⟩
  ended history state reply holding := carried_holds holding rfl fun carried carries => by
    rcases carries with ⟨_, _, _, same⟩ | ⟨_, _, same, rfl⟩ <;> cases same
    rfl
  init := by
    unfold Client.init lockerCallbacks
    refine Returns.ofExcept (fun value returned => ?_) fun _ _ => trivial
    unfold Elixir.Worker.«init/2» at returned
    dsimp only at returned
    split at returned
    · cases returned
      refine ⟨_, rfl, by simp [released, granted, deliveredCount, receivedCount], fun holding => ?_⟩
      simp [Holding, Term.getMapKeys_single, Term.mapLookup, List.find?] at holding
    · cases returned
  takes found found' history state holding := by
    cases found'
    exact turn_returns isLocker dispatcher state holding

/-- A locker's process, as the law starts it, traced. -/
theorem locker_traced (isLocker : IsLocker instances pid) (dispatcher : Dispatcher) (servers argument : Term)
    (turns : Nat) :
    Traced okLock (lawGuarantee instances) pid none [] (Client.run (lockerCallbacks dispatcher) servers argument turns) :=
  Client.traced (locker_keeps isLocker dispatcher servers argument) turns

end MutexProof
