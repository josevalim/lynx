module

public import Lynx.Servers.Traced

@[expose] public section

open Lynx Lynx.Concurrent Lynx.Concurrent.Always

namespace TwoPhaseCommit

-- The root has pid [], the only server [1], then one pid per voter.
abbrev tm : PID := [1]
def voters (n : Nat) : List PID := (List.range n).map fun i => [1 + i + 1]

theorem voter {n i : Nat} (lo : 1 < i) (hi : i ≤ 1 + n) : [i] ∈ voters n := by
  apply List.mem_map.mpr
  exact ⟨i - 2, List.mem_range.mpr (by omega), by simp; omega⟩

@[simp] theorem tm_not_voter (n : Nat) : tm ∉ voters n := by simp [voters, tm]

def vote (p : PID) : Term := .tuple #[.atom "prepared", .pid p]
def preparedCast (p : PID) : Term := .tuple #[.atom "$gen_cast", vote p]
def outcome (d : String) : Term := .tuple #[.atom "outcome", .atom d]

-- Client.Keeps gives init/2 an arbitrary servers term. No argument
-- about safety needs the stored server address to be a particular pid.
def rmState (server : Term) (phase : String) : Term :=
  .map [(.atom "tm", server), (.atom "state", .atom phase)]

def tmState (n : Nat) (ps : List PID) (decision : String) : Term :=
  .map [(.atom "rms", .integer n), (.atom "prepared", .list (ps.map Term.pid)),
        (.atom "outcome", .atom decision)]

-- Each send must establish this restriction on incoming messages.
-- A cast names a participant. There are no calls or system requests.
def incoming (n : Nat) : Term → Prop
  | .tuple ⟨[.atom "$gen_cast", request]⟩ => ∃ p ∈ voters n, request = vote p
  | .tuple ⟨[.atom "$gen_call", _, _]⟩ | .tuple ⟨[.atom "system", _, _]⟩ => False
  | _ => True

def allowed (n : Nat) : Allowed where
  records _ _ := True
  receives _ := incoming n
  exits _ _ _ := trivial
  downs _ _ _ _ := trivial

/-- Evidence needed at each outcome send, including midway through `send_all/2`. -/
structure CanAnnounce (n : Nat) (h : List Event) (d : String) : Prop where
  agrees : ∀ old, SentIn tm (outcome old) h → old = d
  unanimous : d = "commit" → ∀ p ∈ voters n, ReceivedIn tm (preparedCast p) h

/-- Before deciding, the prepared list counts distinct voters actually
heard from. After deciding, all further replies have the same justification. -/
inductive TMInvariant (n : Nat) (h : List Event) : Term → Prop where
  | collecting (ps : List PID) (unique : ps.Nodup) (inside : ps ⊆ voters n)
      (heard : ∀ p ∈ ps, ReceivedIn tm (preparedCast p) h)
      (silent : ∀ d, ¬SentIn tm (outcome d) h) : TMInvariant n h (tmState n ps "nil")
  | decided (ps : List PID) (d : String) (set : d ≠ "nil") (safe : CanAnnounce n h d) :
      TMInvariant n h (tmState n ps d)

def NotAborted (state : Term) : Prop := ∀ server, state ≠ rmState server "aborted"

/-- A local abort has no preceding vote. The history of a working client
also rules out a vote *after* that client carried an aborted state. -/
inductive RMInvariant (p : PID) (h : List Event) : Term → Prop where
  | working (t : Term) (fresh : ¬SentIn p (preparedCast p) h)
      (clean : Client.CarriedOnly p NotAborted h) :
      RMInvariant p h (rmState t "working")
  -- A cast may already be in flight while the client still carries
  -- "working". No converse from voting to carrying "prepared" is needed.
  | prepared (t : Term) : RMInvariant p h (rmState t "prepared")
  | committed (t : Term) (received : ReceivedIn p (outcome "commit") h) :
      RMInvariant p h (rmState t "committed")
  | aborted (t : Term) (reason : ReceivedIn p (outcome "abort") h ∨ ¬SentIn p (preparedCast p) h) :
      RMInvariant p h (rmState t "aborted")

-- Only the manager can announce a decision. A voter can only name
-- itself, and must never have carried an aborted state before voting.
def sends (n : Nat) (p : PID) (h : List Event) : Term → Prop
  | .tuple ⟨[.atom "outcome", .atom d]⟩ => p = tm ∧ CanAnnounce n h d
  | .tuple ⟨[.atom "$gen_cast", .tuple ⟨[.atom "prepared", .pid q]⟩]⟩ =>
      p = q ∧ Client.CarriedOnly p NotAborted h
  | _ => True

/-- What each process guarantees: the transaction manager keeps
`TMInvariant`, each resource manager keeps `RMInvariant` and carries only
states it holds of, and the root sends nothing. -/
def parts (n : Nat) (p : PID) : Option Part :=
  if p = tm then some (.server (allowed n) tm (TMInvariant n) (sends n tm))
  else if p ∈ voters n then some (.client (RMInvariant p) (sends n p) (RMInvariant p))
  else none

abbrev guarantee (n : Nat) : Guarantee := .ofParts (parts n)

variable {n : Nat} {p : PID}

theorem parts_tm : parts n tm = some (.server (allowed n) tm (TMInvariant n) (sends n tm)) := by
  simp [parts]

theorem parts_voter (mem : p ∈ voters n) :
    parts n p = some (.client (RMInvariant p) (sends n p) (RMInvariant p)) := by
  have : p ≠ tm := by rintro rfl; exact tm_not_voter n mem
  simp [parts, this, mem]

theorem parts_root : parts n [] = none := by simp [parts, tm, voters]

end TwoPhaseCommit
