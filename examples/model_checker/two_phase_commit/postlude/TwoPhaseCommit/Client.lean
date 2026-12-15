module

public import TwoPhaseCommit.Protocol
public import Elixir.TwoPhaseCommitProofsTest
import Lynx.Runner.Traced

open Lynx Lynx.Concurrent Lynx.Concurrent.Always Elixir.TwoPhaseCommitProofsTest

namespace TwoPhaseCommit

variable {n : Nat} {p : PID} {h : List Event} {s : Term}

private theorem RMInvariant.iterate (inv : RMInvariant p h s) (fuel : Nat) (left : Int) :
    RMInvariant p (.request p (.iterate fuel (.tuple #[.integer left, s]))
      (some (.tuple #[.integer left, s])) :: h) s := by
  cases inv with
  | working t fresh clean =>
    apply RMInvariant.working
    · simpa [Request.messages] using fresh
    · refine Client.carriedOnly_cons.mpr ⟨?_, clean⟩
      rintro state (⟨_, _, _, eq⟩ | ⟨_, _, eq, _⟩) <;> cases eq
      simp [NotAborted, rmState]
  | prepared => exact .prepared _
  | committed t received => exact .committed t (receivedIn_cons.mpr (.inr received))
  | aborted t reason => exact .aborted t (by simpa [Request.messages] using reason)

private theorem takeTurn (d : Dispatcher) (member : p ∈ voters n) (inv : RMInvariant p h s) :
    Returns (allowed n) (guarantee n) p h (Client.TurnReturn (RMInvariant p)) (fun _ _ => True)
      (Elixir.ResourceManager.«turn/1» d s) := by
  cases inv with
  | working _ fresh clean =>
    -- The choice can resume with or without a request event. Neither
    -- history adds a vote or an aborted state.
    unfold Elixir.ResourceManager.«turn/1»
    lynx_traced [rmState]
    all_goals first
      | exact Guarantee.ofSends_quiet rfl
      | exact ⟨p, member, rfl⟩
      | exact (Guarantee.ofParts_send (parts_voter member)).mpr ⟨rfl, clean⟩
      | exact (Guarantee.ofParts_send (parts_voter member)).mpr ⟨rfl, clean.cons rfl⟩
      | exact Client.TurnReturn.continue (.prepared _)
      | exact Client.TurnReturn.continue (.aborted _ (.inr (by simpa [Request.messages] using fresh)))
  | prepared t =>
    unfold Elixir.ResourceManager.«turn/1»
    lynx_traced [rmState]
    · exact fun _ _ _ => Guarantee.ofSends_quiet rfl
    · exact Guarantee.ofSends_quiet rfl
    · exact .continue (.committed t ⟨_, .head _⟩)
    · exact .continue (.aborted t (.inl ⟨_, .head _⟩))
    · exact .atom
  | committed t received => exact .ok (.stop (.committed t received))
  | aborted t reason => exact .ok (.stop (.aborted t reason))

public theorem client_keeps (d : Dispatcher) (member : p ∈ voters n) (servers : Term) :
    Client.Keeps (allowed n) (guarantee n) p («consistent_any:client:rms/0» d) servers (.atom "nil")
      (RMInvariant p) where
  records _ := trivial
  carries := Guarantee.ofParts_client_iterates (parts_voter member)
  iterated _ _ fuel left inv := ⟨(Guarantee.ofParts_iterate (parts_voter member)).mpr inv, inv.iterate fuel left⟩
  ended _ _ _ inv := (Guarantee.ofParts_record (parts_voter member)).mpr inv
  init := by
    unfold Servers.Client.init
    lynx_traced [Elixir.ResourceManager.«init/2»]
    exact .working _ sentIn_nil Client.carriedOnly_nil
  takes := by
    intro turn found
    cases found
    exact fun _ _ => takeTurn d member

end TwoPhaseCommit
