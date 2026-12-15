module

public import Lynx.Modules.Erlang.erlang

@[expose] public section

/-! Mutual exclusion through a lock server, from what each process guarantees
of its own events and how many messages each received: a worker that carries
`holding: true` received more grants than it sent unlocks, so the server sent
it more grants than it received its unlocks (`Lynx.Concurrent.Always.Counted`), and
the server grants only while no other worker is in that position. -/

namespace MutexProof

open Lynx Lynx.Concurrent Lynx.Servers Lynx.Concurrent.Always

attribute [local instance high] Concurrent.Kernel.pidBEq

/-- A grant: a reply `{Tag, ok}` to a call tagged with a reference. -/
def granting : Term → Bool
  | .tuple ⟨[.reference _, .atom "ok"]⟩ => true
  | _ => false

theorem granting_plain : ∀ message, granting message = true → ¬RuntimeMade message := by
  intro message grant made
  rcases made with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, -, rfl⟩ <;> simp [granting, Table.transfer] at grant


/-- A cast `{'$gen_cast', {unlock, Pid}}` naming `pid`. -/
def unlock (pid : PID) : Term := .tuple #[.atom "$gen_cast", .tuple #[.atom "unlock", .pid pid]]

def unlocking (pid : PID) : Term → Bool
  | .tuple ⟨[.atom "$gen_cast", .tuple ⟨[.atom "unlock", .pid named]⟩]⟩ => decide (named = pid)
  | _ => false

theorem unlocking_unlock (pid : PID) : unlocking pid (unlock pid) = true := by simp [unlocking, unlock]

theorem unlocking_plain (pid : PID) : ∀ message, unlocking pid message = true → ¬RuntimeMade message := by
  intro message unlocks made
  rcases made with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, -, rfl⟩ <;> simp [unlocking, Table.transfer] at unlocks

/-- The grants a history delivers to `pid` by events that send, as every own
event that delivers does. -/
def grants (history : List Event) (pid : PID) : Nat :=
  history.countP fun event => sendsMessage event && event.delivering granting pid
/-- The unlocks naming `pid` the server receives in a history. -/
def unlocks (history : List Event) (pid : PID) : Nat := receivedCount (unlocking pid) [1] history
/-- The grants `pid` receives in a history. -/
def granted (history : List Event) (pid : PID) : Nat := receivedCount granting pid history
/-- The unlocks naming `pid` a history delivers to the server. -/
def released (history : List Event) (pid : PID) : Nat := deliveredCount (unlocking pid) [1] history

/-- The workers of a law with `instances` of them: the clients after the server. -/
def IsWorker (instances : Nat) (pid : PID) : Prop := ∃ index, pid = [index + 2] ∧ index < instances

/-- A worker's state holds the lock. -/
def Holding (state : Term) : Prop := Term.getMapKeys [.atom "holding"] state = [.atom "true"]

/-- A worker last carried a state that does not hold the lock. -/
def NotHolding (pid : PID) (history : List Event) : Prop :=
  ∃ state, clientCarried pid history = some state ∧ ¬Holding state

/-- What an event that sends may deliver: the server grants to a worker only
while every other worker received as many unlocks as it was granted, and
sends no unlocks. A worker sends no grants, and unlocks only itself, once it
no longer carries a state holding the lock, and while it received more
grants than it sent unlocks. No other process sends. -/
def Delivers (instances : Nat) (pid : PID) (history : List Event) (event : Event) : Prop :=
  (pid = [1] → (∀ target, event.delivering granting target = true →
      ∀ other, other ≠ target → grants history other ≤ unlocks history other) ∧
    ∀ named, event.delivering (unlocking named) [1] = false) ∧
  (IsWorker instances pid → (∀ target, event.delivering granting target = false) ∧
    ∀ named, event.delivering (unlocking named) [1] = true →
      named = pid ∧ released history pid < granted history pid ∧ NotHolding pid history) ∧
  (pid ≠ [1] → ¬IsWorker instances pid → False)

/-- The guarantee of every process of a run of the lock: what its events
that send deliver (`Delivers`), and that a worker carries a state holding the
lock only while it received more grants than it sent unlocks. -/
def guarantee (instances : Nat) (iterates : PID → List Event → Term → Prop) : Guarantee where
  holds pid history event := (sendsMessage event = true → Delivers instances pid history event) ∧
    ∀ state, Client.Carries pid event state → IsWorker instances pid → Holding state →
      released history pid < granted history pid
  iterates := iterates

variable {instances : Nat} {iterates : PID → List Event → Term → Prop}

theorem server_not_worker : ¬IsWorker instances [1] := by
  rintro ⟨index, same, -⟩
  simp at same

theorem root_not_worker : ¬IsWorker instances [] := by
  rintro ⟨index, same, -⟩
  simp at same

/-- An event that sends nothing satisfies the guarantee when the states it
carries do. -/
theorem holds_silent {pid : PID} {history : List Event} {event : Event}
    (silent : sendsMessage event = false)
    (carried : ∀ state, Client.Carries pid event state → IsWorker instances pid → Holding state →
      released history pid < granted history pid) :
    (guarantee instances iterates).holds pid history event :=
  ⟨fun sends => absurd sends (by simp [silent]), carried⟩

/-- Events whose deliveries are sends, as those of a process's own history
are (`sendsMessage_of_delivering`). -/
def Sending (history : List Event) : Prop :=
  ∀ event ∈ history, ∀ (p : Term → Bool) target, event.delivering p target = true → sendsMessage event = true

theorem sending_ownHistory (pid : PID) (past : List Event) : Sending (ownHistory pid past) :=
  fun _ mem _ _ => sendsMessage_of_delivering mem

/-! ### Workers -/

/-- What a worker's own history keeps: it sent at most as many unlocks as it
received grants, and fewer while the state it carried holds the lock. -/
theorem worker_counts {pid : PID} (isWorker : IsWorker instances pid) :
    ∀ {history : List Event}, (guarantee instances iterates).Valid pid history → Sending history →
      released history pid ≤ granted history pid ∧
        ∀ state, clientCarried pid history = some state → Holding state → released history pid < granted history pid
  | [], _, _ => ⟨Nat.le_refl _, fun _ found => by cases found⟩
  | event :: history, ⟨holds, valid⟩, sending => by
    have ⟨atMost, holdingFewer⟩ := worker_counts isWorker valid fun found mem => sending found (.tail _ mem)
    simp only [released, granted, deliveredCount, receivedCount, List.countP_cons] at atMost holdingFewer ⊢
    by_cases delivering : event.delivering (unlocking pid) [1] = true
    · obtain ⟨-, fewer, notHolding⟩ :=
        (holds.1 (sending event (.head _) _ _ delivering)).2.1 isWorker |>.2 pid delivering
      have notCarries : ∀ state, ¬Client.Carries pid event state := by
        rintro state (⟨_, _, _, rfl⟩ | ⟨_, _, rfl, -⟩) <;> simp [Event.delivering] at delivering
      obtain ⟨carried, found, notHeld⟩ := notHolding
      rw [Client.clientCarried_cons_other notCarries, found]
      simp only [released, granted, deliveredCount, receivedCount] at fewer
      refine ⟨by simp only [delivering, ↓reduceIte]; split <;> omega, fun state same holding => ?_⟩
      cases same
      exact (notHeld holding).elim
    · simp only [delivering, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      refine ⟨by split <;> omega, fun state found holding => ?_⟩
      by_cases carries : ∃ carried, Client.Carries pid event carried
      · obtain ⟨carried, carries⟩ := carries
        rw [Client.clientCarried_cons_carries carries] at found
        cases found
        have := holds.2 _ carries isWorker holding
        simp only [released, granted, deliveredCount, receivedCount] at this
        split <;> omega
      · rw [Client.clientCarried_cons_other fun state found => carries ⟨state, found⟩] at found
        have := holdingFewer state found holding
        split <;> omega

/-! ### The server -/

/-- What the server's own history keeps: of two workers, one received as
many unlocks as it was granted. -/
theorem server_counts :
    ∀ {history : List Event}, (guarantee instances iterates).Valid [1] history → Sending history →
      ∀ first second, first ≠ second →
        grants history first ≤ unlocks history first ∨ grants history second ≤ unlocks history second
  | [], _, _, _, _, _ => .inl (Nat.le_refl _)
  | event :: history, ⟨holds, valid⟩, sending, first, second, different => by
    have rest := server_counts valid (fun found mem => sending found (.tail _ mem)) first second different
    simp only [grants, unlocks, receivedCount, List.countP_cons] at rest ⊢
    by_cases sends : sendsMessage event = true
    · simp only [sends, Bool.true_and]
      by_cases toFirst : event.delivering granting first = true
      · by_cases toSecond : event.delivering granting second = true
        · exact (different (Event.delivering_target toFirst toSecond)).elim
        · have := ((holds.1 (sending event (.head _) _ _ toFirst)).1 rfl).1 first toFirst second
            (Ne.symm different)
          simp only [grants, unlocks, receivedCount] at this
          simp only [toSecond, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact .inr (by split <;> omega)
      · by_cases toSecond : event.delivering granting second = true
        · have := ((holds.1 (sending event (.head _) _ _ toSecond)).1 rfl).1 second toSecond first
            different
          simp only [grants, unlocks, receivedCount] at this
          simp only [toFirst, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact .inl (by split <;> omega)
        · simp only [toFirst, toSecond, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          rcases rest with rest | rest
          · exact .inl (by split <;> omega)
          · exact .inr (by split <;> omega)
    · simp only [sends, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rcases rest with rest | rest
      · exact .inl (by split <;> omega)
      · exact .inr (by split <;> omega)

/-! ### Exclusion -/

/-- A worker that carries a state holding the lock was granted more by the
server than the server received its unlocks. -/
theorem holder_counts {past : List Event} (valid : ∀ pid, (guarantee instances iterates).Valid pid (ownHistory pid past))
    (counted : Counted past) {pid : PID} (isWorker : IsWorker instances pid) {state : Term}
    (carried : clientCarried pid past = some state) (holding : Holding state) :
    unlocks (ownHistory [1] past) pid < grants (ownHistory [1] past) pid := by
  have fewer := (worker_counts isWorker (valid pid) (sending_ownHistory _ _)).2 state
    (by rw [Client.clientCarried_ownHistory]; exact carried) holding
  have granted' : granted (ownHistory pid past) pid ≤ grants (ownHistory [1] past) pid := by
    rw [granted, receivedCount_ownHistory]
    refine Nat.le_trans (counted granting granting_plain pid) (Nat.le_trans (deliveredCount_le_ownHistory (sender := [1]) ?_) ?_)
    rotate_left
    · exact List.countP_mono_left fun event mem delivering => by
        simp [sendsMessage_of_delivering mem delivering, delivering]
    intro other event mem delivering
    obtain ⟨before, holds⟩ := (valid other).mem mem
    have delivers := holds.1 (sendsMessage_of_delivering mem delivering)
    by_cases server : other = [1]
    · exact server
    · by_cases worker : IsWorker instances other
      · simp [(delivers.2.1 worker).1 pid] at delivering
      · exact (delivers.2.2 server worker).elim
  have released' : unlocks (ownHistory [1] past) pid ≤ released (ownHistory pid past) pid := by
    rw [unlocks, receivedCount_ownHistory]
    refine Nat.le_trans (counted (unlocking pid) (unlocking_plain pid) [1]) (deliveredCount_le_ownHistory ?_)
    intro other event mem delivering
    obtain ⟨before, holds⟩ := (valid other).mem mem
    have delivers := holds.1 (sendsMessage_of_delivering mem delivering)
    by_cases server : other = [1]
    · subst server
      simp [(delivers.1 rfl).2 pid] at delivering
    · by_cases worker : IsWorker instances other
      · exact ((delivers.2.1 worker).2 pid delivering).1.symm
      · exact (delivers.2.2 server worker).elim
  omega

/-- No two workers carry states holding the lock at once. -/
theorem exclusive {past : List Event} (valid : ∀ pid, (guarantee instances iterates).Valid pid (ownHistory pid past))
    (counted : Counted past) {first second : PID} (workerFirst : IsWorker instances first)
    (workerSecond : IsWorker instances second) (different : first ≠ second) {stateFirst stateSecond : Term}
    (carriedFirst : clientCarried first past = some stateFirst) (holdingFirst : Holding stateFirst)
    (carriedSecond : clientCarried second past = some stateSecond) (holdingSecond : Holding stateSecond) : False := by
  have moreFirst := holder_counts valid counted workerFirst carriedFirst holdingFirst
  have moreSecond := holder_counts valid counted workerSecond carriedSecond holdingSecond
  rcases server_counts (valid [1]) (sending_ownHistory _ _) first second different with fewer | fewer
  · omega
  · omega

end MutexProof
