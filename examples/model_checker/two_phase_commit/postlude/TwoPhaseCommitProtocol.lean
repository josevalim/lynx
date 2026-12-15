module

public import Lynx.Servers.Traced

@[expose] public section

open Lynx Lynx.Concurrent Lynx.Concurrent.Always

namespace TwoPhaseCommit

-- The root has pid [], the only server [1], then one pid per voter.
abbrev tm : PID := [1]
abbrev voters (n : Nat) : List PID := rolePids 1 0 n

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

/-- What the transaction manager guarantees: it keeps `TMInvariant`. -/
def tmPart (n : Nat) : ServerPart := { invariant := TMInvariant n, sends := sends n tm }

/-- What each resource manager guarantees: it keeps `RMInvariant`, and
carries only states it holds of. -/
def rmPart (n : Nat) (p : PID) : ClientPart :=
  { invariant := RMInvariant p, sends := sends n p, carries := RMInvariant p }

abbrev guarantee (n : Nat) : Guarantee := .ofRoles (allowed n) [tmPart n] [rmPart n] n

variable {n : Nat} {p : PID}

theorem parts_tm : Guarantee.roleParts (allowed n) [tmPart n] [rmPart n] n tm =
    some (.server (allowed n) tm (TMInvariant n) (sends n tm)) :=
  Guarantee.roleParts_server (part := tmPart n) rfl

theorem parts_voter (mem : p ∈ voters n) : Guarantee.roleParts (allowed n) [tmPart n] [rmPart n] n p =
    some (.client (RMInvariant p) (sends n p) (RMInvariant p)) :=
  Guarantee.roleParts_client (part := rmPart n) rfl mem

end TwoPhaseCommit
