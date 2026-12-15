module

public import TwoPhaseCommitProtocol
public import Elixir.TwoPhaseCommitProofsTest
import Lynx.Runner.Traced

open Lynx Lynx.Concurrent Lynx.Concurrent.Always Elixir.TransactionManager Elixir.TwoPhaseCommitProofsTest

namespace TwoPhaseCommit

variable {n : Nat} {h : List Event} {s : Term} {decision : String} {e : Event}

private theorem CanAnnounce.cons (safe : CanAnnounce n h decision)
    (agrees : ∀ old, Sends tm e (outcome old) → old = decision) :
    CanAnnounce n (e :: h) decision where
  agrees old sent := (sentIn_cons.mp sent).elim (agrees old) (safe.agrees old)
  unanimous eq p mem := receivedIn_cons.mpr (.inr (safe.unanimous eq p mem))

private theorem CanAnnounce.send (safe : CanAnnounce n h decision) (p : PID) :
    CanAnnounce n (.send tm p (outcome decision) :: h) decision :=
  safe.cons (by simp [outcome])

private theorem TMInvariant.cons (inv : TMInvariant n h s) (other : ∀ d, ¬Sends tm e (outcome d)) :
    TMInvariant n (e :: h) s := by
  cases inv with
  | collecting ps unique inside heard silent =>
    exact .collecting ps unique inside
      (fun p mem => receivedIn_cons.mpr (.inr (heard p mem)))
      (fun d sent => (sentIn_cons.mp sent).elim (other d) (silent d))
  | decided ps d set safe => exact .decided ps d set (safe.cons fun old sent => absurd sent (other old))

private theorem member_eq (p : PID) (ps : List PID) :
    «member?/2» (.list (ps.map Term.pid)) (.pid p) =
      .ok (if p ∈ ps then Term.true else Term.false) := by
  induction ps with
  | nil => simp [«member?/2», Term.false]
  | cons q qs ih =>
    by_cases same : p = q <;>
      simp [«member?/2», Erlang.erlang.«=:=/2», ih, same, Term.true, Term.false]

-- Every prefix of the broadcast preserves the evidence for the next send.
private theorem sendAll (d : Dispatcher) (ps : List PID) (safe : CanAnnounce n h decision) :
    Returns (allowed n) (guarantee n) tm h (fun h' _ => CanAnnounce n h' decision)
      (fun _ _ => False) («send_all/2» d (.list (ps.map Term.pid)) (.atom decision)) := by
  induction ps generalizing h with
  | nil => exact .ok safe
  | cons p ps ih =>
    exact .send trivial ((Guarantee.ofParts_send parts_tm).mpr ⟨rfl, safe⟩) (ih (safe.send p))

private abbrev Handles (n : Nat) (h : List Event) :=
  Returns (allowed n) (guarantee n) tm h (Server.InfoReturn (allowed n) tm (TMInvariant n))
    (Throwing (Server.InfoReturn (allowed n) tm (TMInvariant n)))

private theorem decide_safe (d : Dispatcher) (ps : List PID) (set : decision ≠ "nil")
    (safe : CanAnnounce n h decision) :
    Handles n h («decide/2» d (tmState n ps "nil") (.atom decision)) := by
  unfold «decide/2»
  lynx_traced [tmState] using [sendAll d ps safe]
  exact TMInvariant.decided ps decision set lynx_returned

private theorem handleCast (d : Dispatcher) (p : PID) (mem : p ∈ voters n)
    (sender : Sender) (inv : TMInvariant n h s) :
    Handles n (.receive tm sender (preparedCast p) :: h) («handle_cast/2» d (vote p) s) := by
  cases inv with
  | collecting ps unique inside heard silent =>
    have unchanged := (TMInvariant.collecting ps unique inside heard silent).cons
      (e := .receive tm sender (preparedCast p)) (by simp)
    have added (fresh : p ∉ ps) :
        TMInvariant n (.receive tm sender (preparedCast p) :: h) (tmState n (p :: ps) "nil") := by
      refine .collecting _ (List.nodup_cons.mpr ⟨fresh, unique⟩)
        (List.cons_subset.mpr ⟨mem, inside⟩) ?_ ?_
      · intro q found
        rcases List.mem_cons.mp found with rfl | earlier
        · exact ⟨sender, .head _⟩
        · exact receivedIn_cons.mpr (.inr (heard q earlier))
      · simpa using silent
    unfold «handle_cast/2»
    lynx_traced [vote, tmState, member_eq]
    all_goals first
      | exact unchanged
      | exact added (by assumption)
      | exact (Guarantee.ofParts_send parts_tm).mpr trivial
      | exact (added (by assumption)).cons (by simp [outcome])
  | decided ps decision set safe =>
    unfold «handle_cast/2»
    have still := safe.cons (e := .receive tm sender (preparedCast p)) (by simp)
    lynx_traced [vote, tmState, set]
    · exact (Guarantee.ofParts_send parts_tm).mpr ⟨rfl, still⟩
    · exact TMInvariant.decided ps decision set (still.send p)

private theorem handleInfo (d : Dispatcher) (msg : Term) (inv : TMInvariant n h s) :
    Handles n h («handle_info/2» d msg s) := by
  cases inv with
  | collecting ps unique inside heard silent =>
    -- An info callback need not have received this message last.
    -- The length guard alone supplies the evidence for commit.
    unfold «handle_info/2»
    lynx_traced [tmState, List.length_map]
    · have full : ps.length = n := by assumption
      refine decide_safe d ps (by decide) ⟨fun old sent => absurd sent (silent old), ?_⟩
      intro _ p mem
      exact heard p (unique.mem_of_subset inside (by simp [voters, full]) mem)
    · exact TMInvariant.collecting ps unique inside heard silent
    · exact decide_safe d ps (by decide) ⟨fun old sent => absurd sent (silent old), by simp⟩
    · exact TMInvariant.collecting ps unique inside heard silent
  | decided ps decision set safe =>
    unfold «handle_info/2»
    lynx_traced [tmState, set]
    all_goals exact TMInvariant.decided ps decision set safe

private theorem server_keeps (d : Dispatcher) (n : Nat) :
    Server.Keeps (allowed n) (guarantee n) tm { «consistent_any:server:tm/0» d with publishes := true }
      (TMInvariant n) where
  allowed _ _ _ := trivial
  replies := by
    rintro _ _ _ _ (⟨_, call⟩ | ⟨_, system⟩)
    · exact False.elim call
    · exact False.elim system
  neutral := Guarantee.ofParts_server_neutral parts_tm
  stable _ _ _ inv quiet :=
    inv.cons fun _ sent => absurd (sendsMessage_of_sends sent) (by simp [quiet])
  carries := Guarantee.ofParts_server_iterates parts_tm
  system _ _ _ _ _ received := False.elim received
  cast := by
    intro callback found request state history sender inv received
    cases found
    obtain ⟨p, mem, rfl⟩ := received
    exact handleCast d p mem sender inv
  info := by
    intro callback found message state history inv _
    cases found
    exact handleInfo d message inv

public theorem server_traced (d : Dispatcher) (n : Nat) (tag parent ancestors : Term) :
    Traced (allowed n) (guarantee n) tm none []
      (Servers.GenServer.server d (.atom "Elixir.TransactionManager")
        { «consistent_any:server:tm/0» d with publishes := true } (.integer n) [] tag parent ancestors) := by
  refine Server.traced (server_keeps d n) d _ _ ?_ [] ?_ tag parent ancestors
  · -- The timer sends the atom :abort. It announces no outcome.
    change Returns _ _ _ _ _ _ («init/1» d (.integer n))
    unfold «init/1»
    lynx_traced [Elixir.Process.«send_after/3», Elixir.Process.«send_after/4»]
    · rintro _ _ ⟨_, rfl⟩
      trivial
    · refine ⟨fun message sent => (Guarantee.ofParts_sends parts_tm).mpr ?_,
        fun _ _ => (Guarantee.ofParts_carries parts_tm).mpr trivial⟩
      obtain ⟨_, _, _, rfl⟩ := sends_request.mp sent
      trivial
    · exact TMInvariant.collecting [] (by simp) (by simp) (by simp)
        (by simp [Request.messages, outcome])
  · refine ⟨fun _ _ => ⟨trivial, trivial⟩, fun _ _ _ => (Guarantee.ofParts_send parts_tm).mpr trivial, ?_⟩
    exact fun _ _ _ _ inv => ⟨(Guarantee.ofParts_send parts_tm).mpr trivial, inv.cons (by simp [outcome])⟩

end TwoPhaseCommit
