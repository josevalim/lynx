module

public import Lynx.Modules.Erlang.erlang

@[expose] public section

/-! Mutual exclusion through a lock server, from what each process guarantees
of its own events and how many messages each received: a locker that carries
`holding: true` received more grants than it sent unlocks, so the server sent
it more grants than it received its unlocks (`Lynx.Concurrent.Always.Counted`), and
the server grants only while no other locker is in that position. -/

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

/-- The lockers of a law with `instances` of them: the clients after the server. -/
def IsLocker (instances : Term) (pid : PID) : Prop := ∃ index, pid = [index + 2] ∧ index < count instances

/-- A locker's state holds the lock. -/
def Holding (state : Term) : Prop := Term.getMapKeys [.atom "holding"] state = [.atom "true"]

/-- A locker last carried a state that does not hold the lock. -/
def NotHolding (pid : PID) (history : List Event) : Prop :=
  ∃ state, clientCarried pid history = some state ∧ ¬Holding state

/-- What an event that sends may deliver: the server grants to a locker only
while every other locker received as many unlocks as it was granted, and
sends no unlocks. A locker sends no grants, and unlocks only itself, once it
no longer carries a state holding the lock, and while it received more
grants than it sent unlocks. No other process sends. -/
def Delivers (instances : Term) (pid : PID) (history : List Event) (event : Event) : Prop :=
  (pid = [1] → (∀ target, event.delivering granting target = true →
      ∀ other, other ≠ target → grants history other ≤ unlocks history other) ∧
    ∀ named, event.delivering (unlocking named) [1] = false) ∧
  (IsLocker instances pid → (∀ target, event.delivering granting target = false) ∧
    ∀ named, event.delivering (unlocking named) [1] = true →
      named = pid ∧ released history pid < granted history pid ∧ NotHolding pid history) ∧
  (pid ≠ [1] → ¬IsLocker instances pid → False)

/-- The guarantee of every process of a run of the lock: what its events
that send deliver (`Delivers`), and that a locker carries a state holding the
lock only while it received more grants than it sent unlocks. -/
def guarantee (instances : Term) (iterates : PID → List Event → Term → Prop) : Guarantee where
  holds pid history event := (sendsMessage event = true → Delivers instances pid history event) ∧
    ∀ state, Client.Carries pid event state → IsLocker instances pid → Holding state →
      released history pid < granted history pid
  iterates := iterates

variable {instances : Term} {iterates : PID → List Event → Term → Prop}

theorem server_not_locker : ¬IsLocker instances [1] := by
  rintro ⟨index, same, -⟩
  simp at same

theorem root_not_locker : ¬IsLocker instances [] := by
  rintro ⟨index, same, -⟩
  simp at same

/-- An event that sends nothing satisfies the guarantee when the states it
carries do. -/
theorem holds_silent {pid : PID} {history : List Event} {event : Event}
    (silent : sendsMessage event = false)
    (carried : ∀ state, Client.Carries pid event state → IsLocker instances pid → Holding state →
      released history pid < granted history pid) :
    (guarantee instances iterates).holds pid history event :=
  ⟨fun sends => absurd sends (by simp [silent]), carried⟩

/-! ### Own events -/

/-- An event that is no monitor taken with a send, as no own event is. -/
def Unfused : Event → Prop
  | .monitorSend .. => False
  | _ => True

theorem unfused_own {self : PID} {event found : Event} (mem : found ∈ event.own self) : Unfused found := by
  cases event with
  | monitorSend sender receiver alias reference message =>
    simp only [Event.own] at mem
    split at mem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> trivial
    · cases mem
  | send => simp only [Event.own] at mem; split at mem <;> simp_all [Unfused]
  | receive => simp only [Event.own] at mem; split at mem <;> simp_all [Unfused]
  | timeout => simp only [Event.own] at mem; split at mem <;> simp_all [Unfused]
  | spawn => simp only [Event.own] at mem; split at mem <;> simp_all [Unfused]
  | request processId query reply =>
    cases reply with
    | none => simp [Event.own] at mem
    | some => simp only [Event.own] at mem; split at mem <;> simp_all [Unfused]
  | _ => simp [Event.own] at mem

theorem unfused_ownHistory {self : PID} {event : Event} {past : List Event} (mem : event ∈ ownHistory self past) :
    Unfused event := by
  obtain ⟨_, _, _, _, inside⟩ := ownHistory_mem mem
  exact unfused_own inside

/-- An own event that delivers sends. -/
theorem sends_of_delivering {p : Term → Bool} {target : PID} {event : Event} (unfused : Unfused event)
    (delivering : event.delivering p target = true) : sendsMessage event = true := by
  cases event with
  | monitorSend => exact unfused.elim
  | request processId query reply =>
    cases query <;> cases reply <;> simp_all [Event.delivering, sendsMessage]
  | _ => simp_all [Event.delivering, sendsMessage]

/-- An event delivers to one target at most. -/
theorem delivering_target {p p' : Term → Bool} {target target' : PID} {event : Event}
    (first : event.delivering p target = true) (second : event.delivering p' target' = true) : target = target' := by
  cases event with
  | request processId query reply =>
    cases query <;> cases reply <;> simp_all [Event.delivering]
  | _ => simp_all [Event.delivering]

/-! ### Lockers -/

theorem clientCarried_cons_other {pid : PID} {event : Event} {history : List Event}
    (other : ∀ state, ¬Client.Carries pid event state) :
    clientCarried pid (event :: history) = clientCarried pid history := by
  rw [clientCarried.eq_def]
  split
  · rename_i same
    cases same
  · rename_i processId fuel remaining state reply events same
    cases same
    split
    · rename_i equal
      cases (Concurrent.Kernel.pidEq_iff _ _).1 equal
      exact (other _ (.inl ⟨_, _, _, rfl⟩)).elim
    · rfl
  · rename_i processId recorded reply events same
    cases same
    split
    · rename_i equal
      cases (Concurrent.Kernel.pidEq_iff _ _).1 equal
      exact (other _ (.inr ⟨_, _, rfl, rfl⟩)).elim
    · rfl
  · rename_i same
    cases same
    rfl

theorem clientCarried_cons_carries {pid : PID} {event : Event} {history : List Event} {state : Term}
    (carries : Client.Carries pid event state) : clientCarried pid (event :: history) = some state := by
  rcases carries with ⟨fuel, remaining, reply, rfl⟩ | ⟨recorded, reply, rfl, rfl⟩
  · simp [clientCarried, (Concurrent.Kernel.pidEq_iff pid pid).2 rfl]
  · simp [clientCarried, (Concurrent.Kernel.pidEq_iff pid pid).2 rfl]

/-- What a locker's own history keeps: it sent at most as many unlocks as it
received grants, and fewer while the state it carried holds the lock. -/
theorem locker_counts {pid : PID} (isLocker : IsLocker instances pid) :
    ∀ {history : List Event}, (guarantee instances iterates).Valid pid history → (∀ event ∈ history, Unfused event) →
      released history pid ≤ granted history pid ∧
        ∀ state, clientCarried pid history = some state → Holding state → released history pid < granted history pid
  | [], _, _ => ⟨Nat.le_refl _, fun _ found => by cases found⟩
  | event :: history, ⟨holds, valid⟩, unfused => by
    have ⟨atMost, holdingFewer⟩ := locker_counts isLocker valid fun found mem => unfused found (.tail _ mem)
    have unfusedEvent := unfused event (.head _)
    simp only [released, granted, deliveredCount, receivedCount, List.countP_cons] at atMost holdingFewer ⊢
    by_cases delivering : event.delivering (unlocking pid) [1] = true
    · obtain ⟨-, fewer, notHolding⟩ :=
        (holds.1 (sends_of_delivering unfusedEvent delivering)).2.1 isLocker |>.2 pid delivering
      have notCarries : ∀ state, ¬Client.Carries pid event state := by
        rintro state (⟨_, _, _, rfl⟩ | ⟨_, _, rfl, -⟩) <;> simp [Event.delivering] at delivering
      obtain ⟨carried, found, notHeld⟩ := notHolding
      rw [clientCarried_cons_other notCarries, found]
      simp only [released, granted, deliveredCount, receivedCount] at fewer
      refine ⟨by simp only [delivering, ↓reduceIte]; split <;> omega, fun state same holding => ?_⟩
      cases same
      exact (notHeld holding).elim
    · simp only [delivering, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      refine ⟨by split <;> omega, fun state found holding => ?_⟩
      by_cases carries : ∃ carried, Client.Carries pid event carried
      · obtain ⟨carried, carries⟩ := carries
        rw [clientCarried_cons_carries carries] at found
        cases found
        have := holds.2 _ carries isLocker holding
        simp only [released, granted, deliveredCount, receivedCount] at this
        split <;> omega
      · rw [clientCarried_cons_other fun state found => carries ⟨state, found⟩] at found
        have := holdingFewer state found holding
        split <;> omega

/-! ### The server -/

/-- What the server's own history keeps: of two lockers, one received as
many unlocks as it was granted. -/
theorem server_counts :
    ∀ {history : List Event}, (guarantee instances iterates).Valid [1] history → (∀ event ∈ history, Unfused event) →
      ∀ first second, first ≠ second →
        grants history first ≤ unlocks history first ∨ grants history second ≤ unlocks history second
  | [], _, _, _, _, _ => .inl (Nat.le_refl _)
  | event :: history, ⟨holds, valid⟩, unfused, first, second, different => by
    have rest := server_counts valid (fun found mem => unfused found (.tail _ mem)) first second different
    simp only [grants, unlocks, receivedCount, List.countP_cons] at rest ⊢
    by_cases sends : sendsMessage event = true
    · simp only [sends, Bool.true_and]
      by_cases toFirst : event.delivering granting first = true
      · by_cases toSecond : event.delivering granting second = true
        · exact (different (delivering_target toFirst toSecond)).elim
        · have := ((holds.1 (sends_of_delivering (unfused event (.head _)) toFirst)).1 rfl).1 first toFirst second
            (Ne.symm different)
          simp only [grants, unlocks, receivedCount] at this
          simp only [toSecond, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact .inr (by split <;> omega)
      · by_cases toSecond : event.delivering granting second = true
        · have := ((holds.1 (sends_of_delivering (unfused event (.head _)) toSecond)).1 rfl).1 second toSecond first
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

theorem clientCarried_append_other {pid : PID} :
    ∀ {events : List Event} {history : List Event}, (∀ event ∈ events, ∀ state, ¬Client.Carries pid event state) →
      clientCarried pid (events ++ history) = clientCarried pid history
  | [], _, _ => rfl
  | event :: events, _, other => by
    rw [List.cons_append, clientCarried_cons_other (other event (.head _)),
      clientCarried_append_other fun found mem => other found (.tail _ mem)]

/-- The states a process carries are its own events. -/
theorem carries_own {pid : PID} {event found : Event} {state : Term} (mem : found ∈ event.own pid)
    (carries : Client.Carries pid found state) : Client.Carries pid event state := by
  cases event with
  | request processId query reply =>
    cases reply with
    | none => simp [Event.own] at mem
    | some reply =>
      simp only [Event.own] at mem
      split at mem
      · simp only [List.mem_singleton] at mem
        subst mem
        exact carries
      · cases mem
  | monitorSend =>
    simp only [Event.own] at mem
    split at mem
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> rcases carries with ⟨_, _, _, same⟩ | ⟨_, _, same, -⟩ <;> cases same
    · cases mem
  | _ =>
    simp only [Event.own] at mem
    first
      | (split at mem
         · simp only [List.mem_singleton] at mem
           subst mem
           rcases carries with ⟨_, _, _, same⟩ | ⟨_, _, same, -⟩ <;> cases same
         · cases mem)
      | cases mem

/-- What a process last carried is in its own history. -/
theorem clientCarried_ownHistory (pid : PID) :
    ∀ past : List Event, clientCarried pid (ownHistory pid past) = clientCarried pid past
  | [] => rfl
  | event :: past => by
    rw [ownHistory_cons, ownAfter]
    by_cases carries : ∃ state, Client.Carries pid event state
    · obtain ⟨state, carries⟩ := carries
      rw [clientCarried_cons_carries carries]
      rcases carries with ⟨fuel, remaining, reply, rfl⟩ | ⟨recorded, reply, rfl, rfl⟩
      · simp [Event.own, Request.isPersistentAwait, clientCarried, (Concurrent.Kernel.pidEq_iff pid pid).2 rfl]
      · simp [Event.own, Request.isPersistentAwait, clientCarried, (Concurrent.Kernel.pidEq_iff pid pid).2 rfl]
    · rw [clientCarried_cons_other fun state found => carries ⟨state, found⟩,
        clientCarried_append_other fun found mem state carried =>
          carries ⟨state, carries_own (List.mem_reverse.mp mem) carried⟩, clientCarried_ownHistory pid past]

theorem valid_mem {g : Guarantee} {pid : PID} :
    ∀ {history : List Event}, g.Valid pid history → ∀ {event : Event}, event ∈ history → ∃ before, g.holds pid before event
  | [], _, _, mem => absurd mem List.not_mem_nil
  | _ :: _, ⟨holds, valid⟩, _, mem => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_, holds⟩
    · exact valid_mem valid mem

/-- A locker that carries a state holding the lock was granted more by the
server than the server received its unlocks. -/
theorem holder_counts {past : List Event} (valid : ∀ pid, (guarantee instances iterates).Valid pid (ownHistory pid past))
    (counted : Counted past) {pid : PID} (isLocker : IsLocker instances pid) {state : Term}
    (carried : clientCarried pid past = some state) (holding : Holding state) :
    unlocks (ownHistory [1] past) pid < grants (ownHistory [1] past) pid := by
  have fewer := (locker_counts isLocker (valid pid) fun _ mem => unfused_ownHistory mem).2 state
    (by rw [clientCarried_ownHistory]; exact carried) holding
  have granted' : granted (ownHistory pid past) pid ≤ grants (ownHistory [1] past) pid := by
    rw [granted, receivedCount_ownHistory]
    refine Nat.le_trans (counted granting granting_plain pid) (Nat.le_trans (deliveredCount_le_ownHistory (sender := [1]) ?_) ?_)
    rotate_left
    · exact List.countP_mono_left fun event mem delivering => by
        simp [sends_of_delivering (unfused_ownHistory mem) delivering, delivering]
    intro other event mem delivering
    obtain ⟨before, holds⟩ := valid_mem (valid other) mem
    have delivers := holds.1 (sends_of_delivering (unfused_ownHistory mem) delivering)
    by_cases server : other = [1]
    · exact server
    · by_cases locker : IsLocker instances other
      · simp [(delivers.2.1 locker).1 pid] at delivering
      · exact (delivers.2.2 server locker).elim
  have released' : unlocks (ownHistory [1] past) pid ≤ released (ownHistory pid past) pid := by
    rw [unlocks, receivedCount_ownHistory]
    refine Nat.le_trans (counted (unlocking pid) (unlocking_plain pid) [1]) (deliveredCount_le_ownHistory ?_)
    intro other event mem delivering
    obtain ⟨before, holds⟩ := valid_mem (valid other) mem
    have delivers := holds.1 (sends_of_delivering (unfused_ownHistory mem) delivering)
    by_cases server : other = [1]
    · subst server
      simp [(delivers.1 rfl).2 pid] at delivering
    · by_cases locker : IsLocker instances other
      · exact ((delivers.2.1 locker).2 pid delivering).1.symm
      · exact (delivers.2.2 server locker).elim
  omega

/-- No two lockers carry states holding the lock at once. -/
theorem exclusive {past : List Event} (valid : ∀ pid, (guarantee instances iterates).Valid pid (ownHistory pid past))
    (counted : Counted past) {first second : PID} (lockerFirst : IsLocker instances first)
    (lockerSecond : IsLocker instances second) (different : first ≠ second) {stateFirst stateSecond : Term}
    (carriedFirst : clientCarried first past = some stateFirst) (holdingFirst : Holding stateFirst)
    (carriedSecond : clientCarried second past = some stateSecond) (holdingSecond : Holding stateSecond) : False := by
  have moreFirst := holder_counts valid counted lockerFirst carriedFirst holdingFirst
  have moreSecond := holder_counts valid counted lockerSecond carriedSecond holdingSecond
  rcases server_counts (valid [1]) (fun _ mem => unfused_ownHistory mem) first second different with fewer | fewer
  · omega
  · omega

end MutexProof
