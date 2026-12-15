module

public import MutexProof.Counting
public import Elixir.Mutex
import Lynx.Runner.Traced

@[expose] public section

/-! The lock server keeps `ServerInvariant` of its own history and state:
every caller it queued names itself by its pid and a reference, and each
locker was granted at most as many times as the server received its unlocks,
one more for the holder. -/

namespace MutexProof

open Lynx Lynx.Concurrent Lynx.Servers Lynx.Servers.GenServer Lynx.Concurrent.Always

/-- A caller `{Pid, Tag}` of a call that waits for its reply (`call_returns`). -/
def Caller (caller : Term) : Prop := ∃ pid reference, caller = .tuple #[.pid pid, .reference reference]

/-- The callers the server queued. -/
def Waiting : Term → Prop
  | .nil => True
  | .cons caller rest => Caller caller ∧ Waiting rest
  | _ => False

/-- What the server receives: calls from such callers, and no system request. -/
def Received (target : PID) (message : Term) : Prop :=
  target = [1] → (∀ caller request, message = .tuple #[.atom "$gen_call", caller, request] → Caller caller) ∧
    ∀ caller reason, message ≠ .tuple #[.atom "system", caller, .tuple #[.atom "terminate", reason]]

/-- What every process may record and receive. -/
def okLock : Allowed where
  records _ _ := True
  receives := Received
  exits _ _ _ := fun _ => ⟨fun _ _ same => by simp at same, fun _ _ same => by simp at same⟩
  downs _ _ _ _ := fun _ => ⟨fun _ _ same => by simp at same, fun _ _ same => by simp at same⟩

/-- A message of two elements is not one the server checks. -/
theorem received_pair (target : PID) (first second : Term) : okLock.receives target (.tuple #[first, second]) :=
  fun _ => ⟨fun _ _ same => by simp at same, fun _ _ same => by simp at same⟩

/-- Whether the server's holder is `pid`. -/
def holds? (holder : Term) (pid : PID) : Bool :=
  match holder with
  | .pid holding => decide (holding = pid)
  | _ => false

/-- The server's state, given its own history. -/
def ServerInvariant (history : List Event) (state : Term) : Prop :=
  ∃ entries holder waiting, state = .map entries ∧ Term.mapLookup entries (.atom "holder") = some holder ∧
    Term.mapLookup entries (.atom "waiting") = some waiting ∧ Waiting waiting ∧
    ∀ pid, grants history pid ≤ unlocks history pid + if holds? holder pid then 1 else 0

/-- What the server carries between the turns of its loop. -/
def serverIterates (history : List Event) (argument : Term) : Prop :=
  ∃ state action, argument = .tuple #[state, action.toTerm] ∧ ServerInvariant history state ∧
    Server.Delivers okLock [1] action

/-- What a locker carries between its turns: any state. Its guarantee says what matters. -/
def iterates (instances : Term) (lockerIterates : PID → List Event → Term → Prop) (pid : PID)
    (history : List Event) (argument : Term) : Prop :=
  (pid = [1] → serverIterates history argument) ∧ (IsLocker instances pid → lockerIterates pid history argument)

variable {instances : Term} {lockerIterates : PID → List Event → Term → Prop}

abbrev serverGuarantee (instances : Term) (lockerIterates : PID → List Event → Term → Prop) : Guarantee :=
  guarantee instances (iterates instances lockerIterates)

/-! ### Counts -/

theorem grants_cons (event : Event) (history : List Event) (pid : PID) :
    grants (event :: history) pid =
      grants history pid + if sendsMessage event && event.delivering granting pid then 1 else 0 := by
  simp [grants, List.countP_cons]

theorem unlocks_cons (event : Event) (history : List Event) (pid : PID) :
    unlocks (event :: history) pid = unlocks history pid + if event.receiving (unlocking pid) [1] then 1 else 0 := by
  simp [unlocks, receivedCount, List.countP_cons]

/-- An event that grants nothing keeps the invariant. -/
theorem invariant_cons {history : List Event} {state : Term} (holding : ServerInvariant history state)
    {event : Event} (none : ∀ pid, (sendsMessage event && event.delivering granting pid) = false) :
    ServerInvariant (event :: history) state := by
  obtain ⟨entries, holder, waiting, rfl, holders, waits, queued, counted⟩ := holding
  refine ⟨entries, holder, waiting, rfl, holders, waits, queued, fun pid => ?_⟩
  have := counted pid
  rw [grants_cons, unlocks_cons, none pid]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  split <;> omega

theorem invariant_silent {history : List Event} {state : Term} (holding : ServerInvariant history state)
    {event : Event} (silent : sendsMessage event = false) : ServerInvariant (event :: history) state :=
  invariant_cons holding fun _ => by simp [silent]

theorem server_holds_silent {history : List Event} {event : Event} (silent : sendsMessage event = false) :
    (serverGuarantee instances lockerIterates).holds [1] history event :=
  holds_silent silent fun _ _ isLocker => absurd isLocker server_not_locker

/-- What the server sends that is no grant and no unlock satisfies the guarantee. -/
theorem server_holds_other {history : List Event} {event : Event}
    (other : ∀ pid, event.delivering granting pid = false ∧ event.delivering (unlocking pid) [1] = false) :
    (serverGuarantee instances lockerIterates).holds [1] history event := by
  refine ⟨fun _ => ⟨fun _ => ⟨fun target granted => by simp [(other target).1] at granted, fun pid => (other pid).2⟩,
    fun isLocker => absurd isLocker server_not_locker, fun different => absurd rfl different⟩,
    fun _ carries isLocker => absurd isLocker server_not_locker⟩

/-- A grant to `pid` while every other locker received as many unlocks as it was granted. -/
theorem server_holds_grant {history : List Event} {pid : PID} {reference : List Nat}
    (others : ∀ other, other ≠ pid → grants history other ≤ unlocks history other) :
    (serverGuarantee instances lockerIterates).holds [1] history (.send [1] pid (.tuple #[.reference reference, .atom "ok"])) := by
  refine ⟨fun _ => ⟨fun _ => ⟨fun target granted other different => ?_, fun named => ?_⟩,
    fun isLocker => absurd isLocker server_not_locker, fun different => absurd rfl different⟩,
    fun _ carries isLocker => absurd isLocker server_not_locker⟩
  · simp only [Event.delivering, Bool.and_eq_true, decide_eq_true_eq] at granted
    exact others other (granted.1 ▸ different)
  · simp [Event.delivering, unlocking]

/-- Queuing a caller keeps a queue of callers. -/
theorem waiting_append {caller : Term} (called : Caller caller) :
    ∀ {waiting : Term}, Waiting waiting →
      ∃ queued, Erlang.erlang.«++/2» waiting (Term.list [caller]) = .ok queued ∧ Waiting queued
  | .nil, _ => ⟨_, rfl, called, trivial⟩
  | .cons head rest, ⟨first, others⟩ => by
    obtain ⟨queued, appended, waits⟩ := waiting_append called others
    exact ⟨.cons head queued, by simp [Erlang.erlang.«++/2», appended], first, waits⟩
  | .atom _, queued | .integer _, queued | .float _, queued | .tuple _, queued | .map _, queued | .pid _, queued
  | .reference _, queued | .bitstring .., queued | .function .., queued => queued.elim

theorem grants_quietly {history history' : List Event} (quietly : Quietly history history') (pid : PID) :
    grants history' pid = grants history pid ∧ unlocks history pid ≤ unlocks history' pid := by
  obtain ⟨extra, rfl, quiet⟩ := quietly
  refine ⟨?_, by simp [unlocks, receivedCount, List.countP_append]⟩
  have none : extra.countP (fun event => sendsMessage event && event.delivering granting pid) = 0 := by
    rw [List.countP_eq_zero]
    intro event mem delivering
    simp only [Bool.and_eq_true] at delivering
    obtain ⟨message, -, delivers⟩ := delivers_of_delivering delivering.2
    exact quiet event mem _ _ delivers
  simp [grants, List.countP_append, none]

/-- A reply to a caller that names itself by its pid and a reference is a send to that pid. -/
theorem reply_send {caller reply : Term} {event : Event} {pid : PID} {reference : List Nat}
    (same : caller = .tuple #[.pid pid, .reference reference]) (replied : ReplyEvent [1] caller reply event) :
    event = .send [1] pid (.tuple #[.reference reference, reply]) := by
  obtain ⟨to, tag, shape, sent⟩ := replied
  subst same
  simp only [Term.tuple.injEq, List.cons.injEq, Array.mk.injEq, and_true] at shape
  obtain ⟨rfl, rfl⟩ := shape
  rcases sent with ⟨alias, aliased, -⟩ | sent
  · rcases aliased with same | ⟨_, same⟩ <;> cases same
  · rcases sent with ⟨_, same, rfl⟩ | ⟨_, _, same, -⟩ <;> cases same
    rfl

/-- The state of a server whose holder is `holder`. -/
theorem invariant_holder {history : List Event} {entries : List (Term × Term)} {waiting holder : Term}
    (waits : Term.mapLookup entries (.atom "waiting") = some waiting) (queued : Waiting waiting)
    (counted : ∀ pid, grants history pid ≤ unlocks history pid + if holds? holder pid then 1 else 0) :
    ServerInvariant history (.map (Term.mapPut (.atom "holder") holder entries)) :=
  ⟨_, holder, waiting, rfl, by simp, by simp [waits], queued, counted⟩

/-- Granting a free lock to a caller. -/
theorem granted_returns {history : List Event} {entries : List (Term × Term)} {pid : PID} {reference : List Nat}
    (holding : ServerInvariant history (.map entries))
    (holders : Term.mapLookup entries (.atom "holder") = some (.atom "nil")) :
    Server.CallReturn okLock (serverGuarantee instances lockerIterates) [1] ServerInvariant
      (.tuple #[.pid pid, .reference reference]) history
      (.tuple #[.atom "reply", .atom "ok", .map (Term.mapPut (.atom "holder") (.pid pid) entries)]) := by
  obtain ⟨entries', holder, waiting, same, holders', waits, queued, counted⟩ := holding
  cases same
  rw [holders] at holders'
  cases holders'
  have free : ∀ other, grants history other ≤ unlocks history other := fun other => by
    simpa [holds?] using counted other
  refine ⟨trivial, invariant_holder waits queued fun other => by have := free other; split <;> omega,
    fun history' quietly holding' event replied => ?_⟩
  rw [reply_send rfl replied]
  obtain ⟨entries'', holder', waiting', same, holders'', -, -, counted'⟩ := holding'
  cases same
  simp only [Term.mapLookup_mapPut] at holders''
  simp at holders''
  cases holders''
  have others : ∀ other, other ≠ pid → grants history' other ≤ unlocks history' other := fun other different => by
    simpa [holds?, Ne.symm different] using counted' other
  refine ⟨server_holds_grant others, invariant_holder waits queued fun other => ?_⟩
  rw [grants_cons, unlocks_cons]
  by_cases same : other = pid
  · subst same
    obtain ⟨equal, more⟩ := grants_quietly quietly other
    have := free other
    simp [sendsMessage, Event.delivering, granting, holds?]
    omega
  · have := others other same
    simp [sendsMessage, Event.delivering, Ne.symm same, holds?]
    omega

/-- Queuing a caller. -/
theorem queued_returns {history : List Event} {entries : List (Term × Term)} {queued : Term}
    (holding : ServerInvariant history (.map entries)) (waits : Waiting queued) :
    ServerInvariant history (.map (Term.mapPut (.atom "waiting") queued entries)) := by
  obtain ⟨entries', holder, waiting, same, holders, -, -, counted⟩ := holding
  cases same
  exact ⟨_, holder, queued, rfl, by simp [holders], by simp, waits, counted⟩

/-! ### Callbacks -/

theorem handleCall_returns (request caller state : Term) {history : List Event}
    (sender : Sender) (holding : ServerInvariant history state)
    (received : okLock.receives [1] (.tuple #[.atom "$gen_call", caller, request])) :
    Returns okLock (serverGuarantee instances lockerIterates) [1]
      (.receive [1] sender (.tuple #[.atom "$gen_call", caller, request]) :: history)
      (Server.CallReturn okLock (serverGuarantee instances lockerIterates) [1] ServerInvariant caller)
      (Throwing (Server.CallReturn okLock (serverGuarantee instances lockerIterates) [1] ServerInvariant caller))
      (Result.ofExcept (Elixir.Mutex.«handle_call/3» request caller state)) := by
  obtain ⟨pid, reference, rfl⟩ := (received rfl).1 _ _ rfl
  have keep := invariant_silent (event := .receive [1] sender (.tuple #[.atom "$gen_call", .tuple #[.pid pid,
    .reference reference], request])) holding rfl
  obtain ⟨entries, holder, waiting, rfl, holders, waits, queued, counted⟩ := holding
  obtain ⟨queued', appended, waits'⟩ := waiting_append ⟨pid, reference, rfl⟩ queued
  unfold Elixir.Mutex.«handle_call/3»
  lynx_traced [holders, waits, appended, Lynx.Except.guard, Except.bind, bind, pure, Except.pure]
  all_goals first
    | exact granted_returns keep holders
    | exact ⟨queued_returns keep waits', trivial⟩

/-- A term exactly equal to a pid is that pid. -/
theorem pid_exact {pid : PID} {term : Term}
    (equal : Term.compareExact (Term.fuel (.pid pid) term) (.pid pid) term = .eq) : term = .pid pid := by
  cases term <;> rw [Term.compareExact_step] at equal <;> simp_all [Term.Compare.compareStep]

/-- An unlock naming the holder, received: every locker was granted at most
as many times as the server received its unlocks. -/
theorem released_counts {history : List Event} {holder pid : Term} (sender : Sender)
    (counted : ∀ other, grants history other ≤ unlocks history other + if holds? holder other then 1 else 0)
    (named : Term.compareExact (Term.fuel holder pid) holder pid = .eq) (other : PID) :
    grants (.receive [1] sender (.tuple #[.atom "$gen_cast", .tuple #[.atom "unlock", pid]]) :: history) other ≤
      unlocks (.receive [1] sender (.tuple #[.atom "$gen_cast", .tuple #[.atom "unlock", pid]]) :: history) other := by
  have := counted other
  rw [grants_cons, unlocks_cons]
  simp only [sendsMessage, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  by_cases holding : holds? holder other = true
  · have : holder = .pid other := by
      unfold holds? at holding
      split at holding
      · simp only [decide_eq_true_eq] at holding; subst holding; rfl
      · cases holding
    subst this
    rw [pid_exact named]
    simp only [holding, ↓reduceIte] at *
    simp [Event.receiving, unlocking]
    omega
  · simp only [holding, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at this
    split <;> omega

/-- The state once the lock is handed to the next caller. -/
theorem handed_invariant {history : List Event} {entries : List (Term × Term)} {next rest : Term}
    (counted : ∀ other, grants history other ≤ unlocks history other + if holds? next other then 1 else 0)
    (waits : Waiting rest) :
    ServerInvariant history (.map (Term.mapPut (.atom "waiting") rest (Term.mapPut (.atom "holder") next entries))) :=
  ⟨_, next, rest, rfl, by simp, by simp, waits, counted⟩

/-- Handing the lock to the next caller: the grant satisfies the guarantee. -/
theorem handed_holds {history : List Event} {entries : List (Term × Term)} {holder pid next tag rest : Term}
    (sender : Sender) (holding : ServerInvariant history (.map entries))
    (holders : Term.mapLookup entries (.atom "holder") = some holder)
    (waits : Term.mapLookup entries (.atom "waiting") = some (.cons (.tuple #[next, tag]) rest))
    (named : Term.compareExact (Term.fuel holder pid) holder pid = .eq) (event : Event)
    (replied : ReplyEvent [1] (.tuple #[next, tag]) (.atom "ok") event) :
    (serverGuarantee instances lockerIterates).holds [1]
      (.receive [1] sender (.tuple #[.atom "$gen_cast", .tuple #[.atom "unlock", pid]]) :: history) event := by
  obtain ⟨entries', holder', waiting, same, holders', waits', queued, counted⟩ := holding
  cases same
  rw [holders] at holders'
  cases holders'
  rw [waits] at waits'
  cases waits'
  obtain ⟨⟨nextPid, reference, called⟩, -⟩ := queued
  simp only [Term.tuple.injEq, List.cons.injEq, Array.mk.injEq, and_true] at called
  obtain ⟨rfl, rfl⟩ := called
  rw [reply_send rfl replied]
  exact server_holds_grant fun other _ => released_counts sender counted named other

/-- Handing the lock to the next caller: the state after the grant, if any. -/
theorem handed_continue {history history' : List Event} {entries : List (Term × Term)}
    {holder pid next tag rest : Term} (sender : Sender) (holding : ServerInvariant history (.map entries))
    (holders : Term.mapLookup entries (.atom "holder") = some holder)
    (waits : Term.mapLookup entries (.atom "waiting") = some (.cons (.tuple #[next, tag]) rest))
    (named : Term.compareExact (Term.fuel holder pid) holder pid = .eq)
    (replied : history' = .receive [1] sender (.tuple #[.atom "$gen_cast", .tuple #[.atom "unlock", pid]]) :: history ∨
      ∃ event, ReplyEvent [1] (.tuple #[next, tag]) (.atom "ok") event ∧
        history' = event :: .receive [1] sender (.tuple #[.atom "$gen_cast", .tuple #[.atom "unlock", pid]]) :: history) :
    Server.InfoReturn okLock [1] ServerInvariant history'
      (.tuple #[.atom "noreply", .map (Term.mapPut (.atom "waiting") rest (Term.mapPut (.atom "holder") next entries))]) := by
  obtain ⟨entries', holder', waiting, same, holders', waits', queued, counted⟩ := holding
  cases same
  rw [holders] at holders'
  cases holders'
  rw [waits] at waits'
  cases waits'
  obtain ⟨⟨nextPid, reference, called⟩, others⟩ := queued
  simp only [Term.tuple.injEq, List.cons.injEq, Array.mk.injEq, and_true] at called
  obtain ⟨rfl, rfl⟩ := called
  have free := released_counts sender counted named
  refine handed_invariant (fun other => ?_) others
  rcases replied with rfl | ⟨event, replied, rfl⟩
  · have := free other; split <;> omega
  · rw [reply_send rfl replied, grants_cons, unlocks_cons]
    have := free other
    by_cases same : other = nextPid
    · subst same; simp [sendsMessage, Event.delivering, granting, holds?]; omega
    · simp [sendsMessage, Event.delivering, Ne.symm same, holds?]; omega

theorem handleCast_returns {dispatcher : Dispatcher} (request state : Term) {history : List Event} (sender : Sender)
    (holding : ServerInvariant history state) :
    Returns okLock (serverGuarantee instances lockerIterates) [1]
      (.receive [1] sender (.tuple #[.atom "$gen_cast", request]) :: history)
      (Server.InfoReturn okLock [1] ServerInvariant) (Throwing (Server.InfoReturn okLock [1] ServerInvariant))
      (Elixir.Mutex.«handle_cast/2» dispatcher request state) := by
  have keep := invariant_silent (event := .receive [1] sender (.tuple #[.atom "$gen_cast", request])) holding rfl
  have whole := holding
  obtain ⟨entries, holder, waiting, rfl, holders, waits, queued, counted⟩ := holding
  unfold Elixir.Mutex.«handle_cast/2»
  lynx_traced [holders, waits, Erlang.erlang.«=:=/2», Result.ofExcept_ok, Result.tryWith_ok]
  all_goals first
    | exact keep
    | exact invariant_holder waits queued fun other => by
        have := released_counts sender counted ‹_› other
        simp only [holds?, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact this
    | exact fun _ _ _ _ => received_pair _ _ _
    | exact handed_holds sender whole holders waits ‹_›
    | exact fun _ _ raised value same => absurd same (raised.2 value)
    | exact handed_continue sender whole holders waits ‹_› lynx_returned

theorem init_returns (argument : Term) :
    Returns okLock (serverGuarantee instances lockerIterates) [1] []
      (Server.InitReturn okLock [1] ServerInvariant) (Throwing (Server.InitReturn okLock [1] ServerInvariant))
      (Result.ofExcept (Elixir.Mutex.«init/1» argument)) := by
  refine Returns.ofExcept (fun value returned => ?_) fun exception raised => ?_
  · simp only [Elixir.Mutex.«init/1», pure, Except.pure, Except.ok.injEq] at returned
    subst returned
    exact ⟨_, .atom "nil", .nil, rfl, rfl, rfl, trivial, fun _ => by simp [grants, unlocks, receivedCount]⟩
  · simp [Elixir.Mutex.«init/1», pure, Except.pure] at raised

/-- The lock server's callbacks, as the law starts it. -/
def serverCallbacks (dispatcher : Dispatcher) : Callbacks where
  «init/1» := some fun argument => Result.ofExcept (Elixir.Mutex.«init/1» argument)
  «handle_call/3» := some fun request caller state =>
    Result.ofExcept (Elixir.Mutex.«handle_call/3» request caller state)
  «handle_cast/2» := some fun request state => Elixir.Mutex.«handle_cast/2» dispatcher request state

/-- The server's acknowledgement to its starter delivers no grant and no
unlock. -/
theorem acknowledgement_other {starter : PID} {kind : String} {tag value : Term} (pid : PID) :
    (Event.send [1] starter (.tuple #[.atom kind, tag, value])).delivering granting pid = false ∧
      (Event.send [1] starter (.tuple #[.atom kind, tag, value])).delivering (unlocking pid) [1] = false :=
  ⟨by simp [Event.delivering, granting], by simp [Event.delivering, unlocking]⟩

/-- The lock server's callbacks keep its invariant. -/
theorem server_keeps {dispatcher : Dispatcher} (publishes : Bool) :
    Server.Keeps okLock (serverGuarantee instances lockerIterates) [1]
      { serverCallbacks dispatcher with publishes, histories := false, collector := none } (.atom "nil")
      ServerInvariant where
  init := init_returns (.atom "nil")
  allowed _ _ _ := trivial
  replies _ _ _ _ _ := received_pair _ _ _
  neutral _ _ runtime := by
    rcases runtime with silent | ⟨_, _, _, _, -, rfl⟩
    · exact server_holds_silent silent
    · exact server_holds_other fun pid => acknowledgement_other pid
  stable _ _ _ holding runtime := by
    rcases runtime with silent | ⟨_, _, _, _, -, rfl⟩
    · exact invariant_silent holding silent
    · exact invariant_cons holding fun pid => by simp [(acknowledgement_other pid).1]
  carries history argument :=
    ⟨fun found => found.1 rfl, fun found => ⟨fun _ => found, fun isLocker => absurd isLocker server_not_locker⟩⟩
  system _ _ caller reason _ received := ((received rfl).2 caller reason rfl).elim
  call handleCall found request caller state history sender holding received := by
    cases found
    exact handleCall_returns request caller state sender holding received
  cast handleCast found request state history sender holding _ := by
    cases found
    exact handleCast_returns request state sender holding

/-- The lock server's process, as the law starts it, traced. -/
theorem server_traced {dispatcher : Dispatcher} (publishes : Bool) (module : Term) (starter : PID)
    (tag parent ancestors : Term) :
    Traced okLock (serverGuarantee instances lockerIterates) [1] none []
      (GenServer.server dispatcher module { serverCallbacks dispatcher with publishes, histories := false, collector := none }
        (.atom "nil") starter tag parent ancestors) :=
  Always.Server.traced (server_keeps publishes) dispatcher module starter tag parent ancestors
    fun _ _ => ⟨fun _ => ⟨fun _ _ same => by simp at same, fun _ _ same => by simp at same⟩,
      fun _ => ⟨fun _ _ same => by simp at same, fun _ _ same => by simp at same⟩⟩

end MutexProof
