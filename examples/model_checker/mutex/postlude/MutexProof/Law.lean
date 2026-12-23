module

public import Elixir.MutexProofsTest
import Lynx.Runner.Traced

open Lynx Lynx.Concurrent Lynx.Concurrent.Always Lynx.Servers Elixir.MutexProofsTest

namespace MutexProof

abbrev lock : PID := [1]
abbrev workerPid (i : Nat) : PID := [1 + i + 1]

def grant : Term → Bool
  | .tuple ⟨[.reference ..,  .atom "ok"]⟩ => true
  | _ => false

def unlock (p : PID) : Term → Bool
  | .tuple ⟨[.atom "$gen_cast", .tuple ⟨[.atom "unlock", .pid q]⟩]⟩ => decide (q = p)
  | _ => false

-- Own histories split a combined monitor and send into two events.
def sends (kind : Term → Bool) (target : PID) (e : Event) : Bool :=
  sendsMessage e && e.delivering kind target

abbrev Caller := PID × List Nat
def caller (c : Caller) : Term := .tuple #[.pid c.1, .reference c.2]

-- The callbacks can assume these message shapes because each send must prove them.
def allowed : Allowed where
  records _ _ := True
  receives _ := fun
    | .tuple ⟨[.atom "$gen_call", who, request]⟩ => ∃ c, who = caller c ∧ request = .atom "lock"
    | .tuple ⟨[.atom "$gen_cast", request]⟩ => ∃ p, request = .tuple #[.atom "unlock", .pid p]
    | .tuple ⟨[.atom "system", _, _]⟩ => False
    | _ => True
  exits _ _ _ := trivial
  downs _ _ _ _ := trivial

-- Only the holder can have a grant outstanding. The server can set the
-- holder before sending the reply, so the extra grant is an upper bound.
open scoped Classical in
def Balance (h : List Event) (holder : Term) : Prop :=
  ∀ p, h.countP (sends grant p) ≤ receivedCount (unlock p) lock h + if holder = .pid p then 1 else 0

abbrev Free (h : List Event) := Balance h (.atom "nil")

def mutex (holder : Term) (queue : List Caller) : Term :=
  .map [(.atom "holder", holder), (.atom "waiting", .list (queue.map caller))]

def ServerInv (h : List Event) (s : Term) : Prop :=
  ∃ holder queue, s = mutex holder queue ∧ Balance h holder

def worker (server : Term) (held : Bool) : Term :=
  .map [(.atom "lock", server), (.atom "holding", .atom (if held then "true" else "false"))]

-- Each unlock spends one grant. Holding the lock requires one more.
def WorkerInv (p : PID) (h : List Event) (s : Term) : Prop :=
  ∃ server held, s = worker server held ∧
    h.countP (sends (unlock p) lock) + held.toNat ≤ receivedCount grant p h

def Holding (s : Term) : Prop := s.getMapKeys [.atom "holding"] = [.atom "true"]

-- The law also sees the state recorded by update/1 in the middle of a turn.
def Covered (p : PID) (h : List Event) : Prop :=
  ∀ s, clientCarried p h = some s → Holding s →
    h.countP (sends (unlock p) lock) < receivedCount grant p h

-- Identify the sender in each direction and check the bounds each event could break.
def permits (p : PID) (h : List Event) (e : Event) : Prop :=
  (∀ q, sends grant q e → p = lock ∧ Balance (e :: h) (.pid q)) ∧
  (∀ q, sends (unlock q) lock e → p = q) ∧
  (∀ i, p = workerPid i → (carriesState e ∨ sends (unlock p) lock e) → Covered p (e :: h))

def guarantee : Guarantee where
  holds := permits
  iterates p h arg :=
    if p = lock then
      ∃ s action, arg = .tuple #[s, action.toTerm] ∧ ServerInv h s ∧ Server.Delivers allowed lock action
    else ∃ n s, arg = .tuple #[.integer n, s] ∧ WorkerInv p h s

variable {p : PID} {h h' : List Event} {holder : Term} {e : Event}

/-! ### From local guarantees to mutual exclusion -/

theorem Balance.extend {extra : List Event} (bal : Balance h holder)
    (none : ∀ e ∈ extra, ∀ q, ¬sends grant q e) : Balance (extra ++ h) holder := by
  intro p
  rw [List.countP_append, List.countP_eq_zero.mpr (fun e mem => none e mem p), Nat.zero_add]
  exact Nat.le_trans (bal p) (Nat.add_le_add_right (List.suffix_append _ _).countP_le _)

theorem Balance.cons (bal : Balance h holder)
    (none : ∀ q, ¬sends grant q e := by simp [sends, sendsMessage]) : Balance (e :: h) holder :=
  bal.extend (extra := [e]) (by simpa using none)

-- Only the most recent grantee can still hold the lock.
theorem server_balance : ∀ {h}, guarantee.Valid lock h → ∃ holder, Balance h holder
  | [], _ => ⟨.atom "nil", fun _ => Nat.zero_le _⟩
  | e :: _, ⟨ok, valid⟩ => by
    rcases Classical.em (∃ q, sends grant q e) with ⟨q, sent⟩ | none
    · exact ⟨.pid q, (ok.1 q sent).2⟩
    obtain ⟨holder, bal⟩ := server_balance valid
    exact ⟨holder, bal.cons (not_exists.mp none)⟩

theorem worker_covered (i : Nat) :
    ∀ {h}, guarantee.Valid (workerPid i) h → Covered (workerPid i) h
  | [], _ => by simp [Covered, clientCarried]
  | e :: _, ⟨ok, valid⟩ => by
    let p := workerPid i
    by_cases changed : carriesState e ∨ sends (unlock p) lock e
    · exact ok.2.2 i rfl changed
    rw [Covered, Client.clientCarried_cons_other (by grind only [Client.Carries, carriesState])]
    intro s found held
    rw [List.countP_cons_of_neg (fun sent => changed (.inr sent))]
    exact Nat.lt_of_lt_of_le (worker_covered i valid s found held) (List.suffix_cons _ _).countP_le

abbrev Valid (past : List Event) := ∀ p, guarantee.Valid p (ownHistory p past)

variable {past : List Event}

-- Counted bounds receipts by deliveries across the whole run. The guarantee
-- identifies the one process whose history contains all those sends.
theorem received_le_sent (valid : Valid past) (counted : Counted past)
    (kind : Term → Bool) (src dst : PID) (only : ∀ {p h e}, permits p h e → sends kind dst e → p = src)
    (plain : ∀ m, kind m → ¬RuntimeMade m := by grind only [grant, unlock, RuntimeMade, Table.transfer]) :
    receivedCount kind dst (ownHistory dst past) ≤ (ownHistory src past).countP (sends kind dst) := by
  have own : ∀ p, ∀ e ∈ ownHistory p past, e.delivering kind dst → sends kind dst e :=
    fun _ _ mem delivered => by simpa [sends, sendsMessage_of_delivering mem delivered] using delivered
  rw [receivedCount_ownHistory]
  calc
    _ ≤ deliveredCount kind dst past := counted kind plain dst
    _ ≤ deliveredCount kind dst (ownHistory src past) := by
      apply deliveredCount_le_ownHistory
      intro p e mem delivered
      obtain ⟨_, holds⟩ := (valid p).mem mem
      exact only holds (own p e mem delivered)
    _ ≤ _ := List.countP_mono_left (own src)

def Exclusive (past : List Event) (owner : Term) : Prop :=
  ∀ i s, clientCarried (workerPid i) past = some s → Holding s → owner = .pid (workerPid i)

-- For a holding worker, unlocks received ≤ unlocks sent < grants received ≤ grants sent.
theorem exclusive (valid : Valid past) (counted : Counted past) : ∃ owner, Exclusive past owner := by
  obtain ⟨owner, bal⟩ := server_balance (valid lock)
  refine ⟨owner, fun i s found held => ?_⟩
  let p := workerPid i
  rw [← Client.clientCarried_ownHistory] at found
  have releases := received_le_sent valid counted (unlock p) p lock fun ok => ok.2.1 p
  have holding := worker_covered i (valid p) s found held
  have grants := received_le_sent valid counted grant lock p fun ok sent => (ok.1 p sent).1
  have bound := bal p
  grind only

def entries (past : List Event) (indices : List Nat) : Term :=
  carriedEntries clientEntry (clientCarried · past) (indices.map workerPid)

-- A count of one puts the owner's index in the list. If the head holds
-- the lock, that index cannot occur in the tail.
theorem holders (only : Exclusive past holder) {indices : List Nat} (distinct : indices.Nodup) :
    «holders/1» (entries past indices) = .ok (.integer 0) ∨
    «holders/1» (entries past indices) = .ok (.integer 1) ∧ ∃ i ∈ indices, holder = .pid (workerPid i) := by
  induction indices with
  | nil => exact .inl rfl
  | cons i is ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp distinct
    specialize ih nodup
    simp only [entries, List.map_cons, carriedEntries, List.mem_cons, exists_eq_or_imp] at ih ⊢
    split
    · rename_i s found
      simp only [«holders/1», clientEntry_state]
      split
      · have owner := only i s found ‹_›
        have zero := ih.resolve_right (by simp [owner, workerPid, fresh])
        exact .inr ⟨by simp [zero], .inl owner⟩
      · grind only
    · grind only

/-! ### Server -/

attribute [local simp] workerPid lock guarantee permits sends grant unlock
  Event.delivering Event.receiving Kernel.pidEq_iff clientState

theorem Balance.reserve (free : Free h) (owner : Term) : Balance h owner := by
  intro p
  exact Nat.le_trans (by simpa using free p) (Nat.le_add_right _ _)

theorem Balance.quiet (bal : Balance h holder) (quiet : Quietly h h') : Balance h' holder := by
  obtain ⟨extra, rfl, silent⟩ := quiet
  apply bal.extend
  grind only [Undelivering, sends, → delivers_of_delivering]

-- An immediate reply and a handoff grant the lock in the same way.
theorem Balance.reply (free : Free h) (c : Caller) (reply : ReplyEvent lock (caller c) (.atom "ok") e) :
    guarantee.holds lock h e ∧ Balance (e :: h) (.pid c.1) := by
  have : e = .send lock c.1 (.tuple #[.reference c.2, .atom "ok"]) := by
    grind only [ReplyEvent, SendEvent, caller]
  subst e
  simpa [Free, Balance, List.countP_cons, receivedCount, sendsMessage] using free

theorem Balance.release (bal : Balance h holder) (sender : Sender)
    (same : Term.equalExact (holder.fuel (.pid p)) holder (.pid p)) :
    Free (.receive lock sender (.tuple #[.atom "$gen_cast", .tuple #[.atom "unlock", .pid p]]) :: h) := by
  simp at same
  simpa [Free, Balance, same, List.countP_cons, receivedCount, sendsMessage] using bal

theorem server_keeps (d : Dispatcher) :
    Server.Keeps allowed guarantee lock («exclusive_any:server:lock/0» d) (.atom "nil") ServerInv where
  init := .ok ⟨.atom "nil", [], rfl, fun _ => Nat.zero_le _⟩
  allowed _ _ _ := trivial
  replies := by grind only [GenServer.Asked, allowed, caller]
  neutral := by simp +contextual [RuntimeOnly, or_imp]
  recorded _ _ _ _ := by simp [sendsMessage]
  stable := by
    rintro _ _ _ ⟨holder, q, rfl, bal⟩ (silent | ⟨_, _, _, _, _, rfl⟩) <;>
      exact ⟨holder, q, rfl, bal.cons (by simp [*])⟩
  carries _ _ := by simp
  system _ _ _ _ _ stop := stop.elim
  call := by
    rintro _ ⟨⟩ _ _ _ _ sender ⟨holder, q, rfl, bal⟩ ⟨c, rfl, rfl⟩
    have accepted := bal.cons (e := .receive lock sender
      (.tuple #[.atom "$gen_call", caller c, .atom "lock"]))
    lynx_traced [Elixir.Mutex.«handle_call/3», mutex, caller]
    · refine ⟨trivial, ⟨_, q, rfl, accepted.reserve (.pid c.1)⟩, fun _ quiet _ e reply => ?_⟩
      obtain ⟨ok, next⟩ := (accepted.quiet quiet).reply c reply
      exact ⟨ok, _, q, rfl, next⟩
    · exact ⟨⟨holder, q ++ [c], by simp [mutex, caller]; rfl, accepted⟩, trivial⟩
  cast := by
    rintro _ ⟨⟩ _ _ _ sender ⟨holder, q, rfl, bal⟩ ⟨p, rfl⟩
    cases q with
    | nil =>
      lynx_traced [Elixir.Mutex.«handle_cast/2», mutex, List.map_nil]
      · exact ⟨.atom "nil", [], rfl, bal.release sender ‹_›⟩
      · exact ⟨holder, [], rfl, bal.cons⟩
    | cons c q =>
      lynx_traced [Elixir.Mutex.«handle_cast/2», mutex, List.map_cons, caller]
      · grind only [allowed]
      · exact fun _ reply => ((bal.release sender ‹_›).reply c reply).1
      · exact fun _ _ raised v eq => absurd eq (raised.2 v)
      · exact ⟨holder, c :: q, rfl, bal.cons⟩
      · have free := bal.release (p := p) sender ‹_›
        refine ⟨.pid c.1, q, rfl, ?_⟩
        rcases lynx_returned with rfl | ⟨e, reply, rfl⟩
        · exact free.reserve _
        · exact (free.reply c reply).2

/-! ### Worker -/

theorem WorkerInv.carry {s : Term} (inv : WorkerInv p h s) (silent : sendsMessage e = false)
    (carried : Client.Carries p e s) : guarantee.holds p h e := by
  obtain ⟨server, flag, rfl, bound⟩ := inv
  simp [silent, Covered, Client.clientCarried_cons_carries carried]
  intro _ _ _ held
  cases flag <;> simp [Holding, worker, Term.getMapKeys_single, Term.mapLookup] at held
  exact Nat.le_trans bound (List.suffix_cons _ _).countP_le

theorem worker_keeps (d : Dispatcher) (other : p ≠ lock) (servers : Term) :
    Client.Keeps allowed guarantee p («exclusive_any:client:workers/0» d) servers (.atom "nil")
      (WorkerInv p) where
  records _ := trivial
  carries _ _ := by simp [other]
  iterated _ _ _ _ inv := ⟨inv.carry rfl (.inl ⟨_, _, _, rfl⟩), by
    simpa [WorkerInv, receivedCount, sendsMessage] using inv⟩
  ended _ _ _ inv := inv.carry rfl (.inr ⟨_, _, rfl, rfl⟩)
  init := by
    lynx_traced [Client.init, Elixir.Worker.«init/2»]
    exact ⟨_, false, rfl, Nat.zero_le _⟩
  takes := by
    rintro _ ⟨⟩ _ _ ⟨server, held, rfl, bound⟩
    cases held <;> lynx_traced [Elixir.Worker.«turn/1», worker] <;>
      simp +contextual [Client.TurnReturn, allowed, caller, quietEvent, carriesState, sendsMessage,
        Covered, clientCarried, Holding, Term.getMapKeys_mapPut]
    -- A successful call receives a grant. Demonitoring sends no unlocks.
    · refine ⟨server, true, rfl, ?_⟩
      obtain ⟨_, _, _, _, extra, _, rfl, quiet⟩ := lynx_returned _ rfl
      have none : extra.countP (sends (unlock p) lock) = 0 :=
        List.countP_eq_zero.mpr (by grind only [Demonitors, sends, sendsMessage])
      simp [receivedCount, List.countP_append, none, sendsMessage] at bound ⊢
      omega
    -- update/1 clears the carried flag before the cast spends the grant.
    · refine ⟨_, false, rfl, ?_⟩
      simp [List.countP_cons, receivedCount, sendsMessage] at bound ⊢
      split <;> omega

public theorem always_exclusive (d : Dispatcher) (turns : Term) (n : Nat) :
    Servers.always [.atom "lock"] [.atom "workers"] n [«exclusive_any:always/2»]
      («exclusive_any:server/2» d turns (.integer n)) := by
  unfold «exclusive_any:server/2»
  refine of_traced (ok := allowed) (g := guarantee) (fun _ _ silent => by simp [silent])
    d _ _ _ n true (fun i _ found tag parent ancestors => ?_) (fun i _ found _ _ started => ?_)
    fun events _ valid _ counted => ?_
  · cases i <;> simp at found
    exact found ▸ Server.traced (server_keeps d) d _ [] tag parent ancestors
  · cases i <;> simp at found
    exact found ▸ Client.traced (worker_keeps d (by simp) started) _
  · obtain ⟨_, only⟩ := exclusive valid counted
    simp only [holdsAlways_iff, List.mem_singleton, forall_eq, carriedStates_clients, clientPids_single]
    change (do let total ← «holders/1» (entries events.reverse (List.range n))
               Erlang.erlang.«=</2» total (.integer 1)) = .ok (.atom "true")
    rcases holders only (List.nodup_range (n := n)) with eq | ⟨eq, _⟩ <;> simp [eq, Term.true]

end MutexProof
