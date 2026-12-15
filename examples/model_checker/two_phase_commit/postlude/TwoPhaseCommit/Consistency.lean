module

public import TwoPhaseCommit.Client
public import TwoPhaseCommit.Manager
public import Elixir.TwoPhaseCommitProofsTest

open Lynx Lynx.Concurrent Lynx.Concurrent.Always Elixir.TwoPhaseCommitProofsTest

namespace TwoPhaseCommit

private abbrev Valid (n : Nat) (past : List Event) :=
  ∀ p, (guarantee n).Valid p (ownHistory p past)

private def HasPhase (past : List Event) (ps : List PID) (phase : String) : Prop :=
  ∃ p ∈ ps, ∃ t, Servers.clientCarried p past = some (rmState t phase)

variable {n : Nat} {p : PID} {past h : List Event} {e : Event} {s : Term}

private theorem carried (valid : Valid n past) (mem : p ∈ voters n)
    (found : Servers.clientCarried p past = some s) :
    ∃ event before, Occurs (ownHistory p past) event before ∧ Client.Carries p event s ∧
      RMInvariant p before s := by
  obtain ⟨event, before, occurs, carries⟩ := Client.clientCarried_occurs found
  exact ⟨event, before, occurs, carries, ((valid p).holds occurs).2 s carries _ (parts_voter mem)⟩

private theorem occurs_mem {history : List Event} (atEvent : Occurs history e h) : e ∈ history := by
  obtain ⟨_, rfl⟩ := atEvent
  simp

-- Both a vote and an outcome are pairs. None of the runtime-generated
-- messages (EXIT, DOWN, ETS-TRANSFER) has that shape.
private theorem pair_plain (a b : Term) : ¬RuntimeMade (.tuple #[a, b]) := by
  rintro (⟨_, _, eq⟩ | ⟨_, _, _, eq⟩ | ⟨_, _, _, eq⟩) <;> cases eq

-- Each process sends what its part allows: `sends`, at its own pid.
private theorem parts_sends {q : PID} {h : List Event} {msg : Term} :
    (∃ part, parts n q = some part ∧ part.sends h msg) → sends n q h msg := by
  rintro ⟨part, found, ok⟩
  unfold parts at found
  split at found
  · cases found
    subst_vars
    exact ok
  · split at found
    · cases found
      exact ok
    · cases found

private theorem source (valid : Valid n past) (causal : Causal past)
    (occurs : Occurs (ownHistory p past) e h) {msg : Term}
    (received : ReceivedIn p msg h) (plain : ¬RuntimeMade msg) :
    ∃ q event before, Occurs (ownHistory q past) event before ∧
      Sends q event msg ∧ sends n q before msg := by
  obtain ⟨sender, mem⟩ := received
  obtain ⟨_, earlier, _⟩ := occurs.earlier mem
  obtain ⟨q, event, before, sentAt, sent, ok⟩ := Guarantee.ofSends_received valid causal earlier plain
  exact ⟨q, event, before, sentAt, sent, parts_sends ok⟩

private def Announced (n : Nat) (past : List Event) (d : String) : Prop :=
  ∃ event before, Occurs (ownHistory tm past) event before ∧
    Sends tm event (outcome d) ∧ CanAnnounce n before d

private theorem announced (valid : Valid n past) (causal : Causal past)
    (occurs : Occurs (ownHistory p past) e h) {d : String}
    (received : ReceivedIn p (outcome d) h) : Announced n past d := by
  obtain ⟨q, event, before, sentAt, sent, ok⟩ := source valid causal occurs received (pair_plain _ _)
  change q = tm ∧ CanAnnounce n before d at ok
  obtain ⟨rfl, safe⟩ := ok
  exact ⟨event, before, sentAt, sent, safe⟩

-- A later announcement must agree with the earlier one. A single event
-- cannot send two different outcome messages either.
private theorem Announced.agree {d d' : String} (first : Announced n past d)
    (second : Announced n past d') : d = d' := by
  obtain ⟨_, _, atFirst, sent, safe⟩ := first
  obtain ⟨_, _, atSecond, sent', safe'⟩ := second
  rcases atFirst.order atSecond with ⟨rfl, _⟩ | earlier | earlier
  · simpa [outcome] using sent.unique sent' (pair_plain _ _)
  · exact (safe.agrees _ ⟨_, occurs_mem earlier, sent'⟩).symm
  · exact safe'.agrees _ ⟨_, occurs_mem earlier, sent⟩

-- A commit requires a cast naming p. Its sender must be p itself.
private theorem Announced.vote (commit : Announced n past "commit")
    (valid : Valid n past) (causal : Causal past) (mem : p ∈ voters n) :
    ∃ event before, Occurs (ownHistory p past) event before ∧
      Sends p event (preparedCast p) ∧ Client.CarriedOnly p NotAborted before := by
  obtain ⟨_, _, commitAt, _, safe⟩ := commit
  obtain ⟨q, event, before, sentAt, sent, ok⟩ :=
    source valid causal commitAt (safe.unanimous rfl p mem) (pair_plain _ _)
  change q = p ∧ Client.CarriedOnly q NotAborted before at ok
  obtain ⟨rfl, clean⟩ := ok
  exact ⟨event, before, sentAt, sent, clean⟩

private theorem commit_announced (valid : Valid n past) (causal : Causal past)
    (commit : HasPhase past (voters n) "committed") : Announced n past "commit" := by
  obtain ⟨p, mem, server, found⟩ := commit
  obtain ⟨_, _, occurs, _, inv⟩ := carried valid mem found
  apply announced valid causal occurs
  generalize eq : rmState server "committed" = state at inv
  cases inv <;> simp [rmState] at eq
  assumption

private theorem consistent (valid : Valid n past) (causal : Causal past)
    (commit : HasPhase past (voters n) "committed")
    (abort : HasPhase past (voters n) "aborted") : False := by
  have decision := commit_announced valid causal commit
  obtain ⟨p, mem, server, found⟩ := abort
  obtain ⟨_, before, abortedAt, carries, inv⟩ := carried valid mem found
  have reason : ReceivedIn p (outcome "abort") before ∨ ¬SentIn p (preparedCast p) before := by
    generalize eq : rmState server "aborted" = state at inv
    cases inv <;> simp [rmState] at eq
    assumption
  rcases reason with notified | localAbort
  · exact absurd (decision.agree (announced valid causal abortedAt notified)) (by decide)
  · -- The local abort excludes an earlier vote, and the vote excludes
    -- an earlier abort. An event carrying a state cannot send a vote.
    obtain ⟨_, _, voteAt, sent, clean⟩ := decision.vote valid causal mem
    rcases abortedAt.order voteAt with ⟨rfl, _⟩ | earlier | earlier
    · exact carries.not_sends sent
    · exact localAbort ⟨_, occurs_mem earlier, sent⟩
    · exact clean _ (occurs_mem earlier) _ carries server rfl

-- Read the translated Elixir test on exactly the entries exposed by Lynx.
private theorem any_cons (p : PID) (t : Term) (phase target : String) (rest : Term) :
    «any?/2» (.cons (Servers.clientEntry p (rmState t phase)) rest) (.atom target) =
      if target = phase then .ok Term.true else «any?/2» rest (.atom target) := by
  have lookup : Term.getMapKeys [.atom "state"] (rmState t phase) = [.atom phase] := rfl
  by_cases eq : target = phase <;>
    simp [«any?/2», lookup, Erlang.erlang.«=:=/2», eq, Term.true, Term.false]

open scoped Classical in
private theorem any_phase (valid : Valid n past) {ps : List PID}
    (subset : ps ⊆ voters n) (target : String) :
    «any?/2» (Servers.carriedEntries Servers.clientEntry (Servers.clientCarried · past) ps)
      (.atom target) = .ok (if HasPhase past ps target then Term.true else Term.false) := by
  induction ps with
  | nil => simp [HasPhase, Servers.carriedEntries, «any?/2», Term.false]
  | cons p ps ih =>
    obtain ⟨mem, sub⟩ := List.cons_subset.mp subset
    have step : HasPhase past (p :: ps) target ↔
        (∃ t, Servers.clientCarried p past = some (rmState t target)) ∨ HasPhase past ps target := by
      simp only [HasPhase, List.mem_cons, exists_eq_or_imp]
    rw [Servers.carriedEntries]
    cases found : Servers.clientCarried p past with
    | none => simp [step, found, ih sub]
    | some state =>
      obtain ⟨_, _, _, _, inv⟩ := carried valid mem found
      obtain ⟨t, phase, rfl⟩ : ∃ t phase, state = rmState t phase := by
        cases inv <;> exact ⟨_, _, rfl⟩
      simp only [any_cons, ih sub, step]
      by_cases eq : target = phase
      · simp [eq, found, rmState]
      · simp [eq, found, rmState, Ne.symm eq]

private theorem holds (valid : Valid n past) (causal : Causal past) :
    Servers.holdsAlways [.atom "tm"] [.atom "rms"] n [«consistent_any:always/2»] past = true := by
  rw [holdsAlways_iff]
  intro check mem
  obtain rfl := List.mem_singleton.mp mem
  rw [carriedStates_clients, clientPids_single]
  change «consistent?/1» (Servers.carriedEntries Servers.clientEntry (Servers.clientCarried · past)
    (voters n)) = .ok (.atom "true")
  unfold «consistent?/1»
  rw [any_phase valid (List.Subset.refl _)]
  split
  · rename_i commit
    have noAbort : ¬ HasPhase past (voters n) "aborted" := consistent valid causal commit
    simp [any_phase valid (List.Subset.refl _), noAbort, Term.true, Term.false, Erlang.erlang.«not/1»]
  · rfl

/-- The law's check holds at every point of every run, for any dispatcher,
turns and number of resource managers. -/
public theorem always_consistent (d : Dispatcher) (turns : Term) (n : Nat) :
    Servers.always [.atom "tm"] [.atom "rms"] n [fun servers clients => «consistent_any:always/2» servers clients]
      («consistent_any:server/2» d turns (.integer n)) := by
  have count : Servers.count (.integer n) = n := by simp [Servers.count]
  unfold «consistent_any:server/2»
  rw [count]
  refine of_traced (ok := allowed n) (g := guarantee n) (Guarantee.ofParts_root parts_root) d _ _ _ n true ?_ ?_ ?_
  · intro index srv found
    cases index with
    | zero =>
      cases found
      exact server_traced d n
    | succ i => simp at found
  · intro role mem i lo hi started
    obtain rfl := List.mem_singleton.mp mem
    have member : [i] ∈ voters n := voter lo (by simpa using hi)
    exact Client.traced (client_keeps d member started) _
  · exact fun _ valid causal _ => holds valid causal

end TwoPhaseCommit
