module

public import Lynx.Servers.Unbounded
import Std.Data.HashSet
import all Lynx.Concurrent.Memo
import all Lynx.Concurrent.Trace

/-! Counterexamples to laws over any number of clients and moves, which
`lynx_counterexample` reports when their proofs fail: runs of the law's root,
at small bounds, in which a server records a state its invariant rejects. -/

public section

namespace Lynx.Servers

open Lynx Lynx.Concurrent

/-- Whether an invariant holds of a state, as it returned `true`, or `none`
when the search cannot tell, as it ran out of call depth. -/
def holdsExcept : Except Exception Term → Option Bool
  | .ok (.atom "true") => some true
  | .error .exhausted => none
  | _ => some false

/-- Whether an invariant that may apply function values holds of a state, as
it returned `true` at once, or `none` when the search cannot tell, as it ran
out of call depth or needs a process. -/
def holdsResult : Result → Option Bool
  | .ok (.atom "true") => some true
  | .ok _ => some false
  | .error .exhausted => none
  | .error _ => some false
  | _ => none

/-- The invariant of a law's server, by its index among the servers. -/
private structure Check where
  index : Nat
  name : String
  holds : Term → Option Bool

/-- A state a law's server recorded that its invariant rejects, with the
events of the run that recorded it, and whether it was its first. -/
private structure Broken where
  events : List Event
  check : Check
  state : Term
  first : Bool

/-- How many times a server recorded a state in a run's events. -/
private def records (index : Nat) (events : List Event) : Nat :=
  events.foldl (fun count event => match event with
    | .request pid (.record _) _ => if pid == [index + 1] then count + 1 else count
    | _ => count) 0

/-- The first state a server records that its invariant rejects, if any. -/
private def brokenAt (checks : List Check) (state : State) (events : List Event) : Option Broken :=
  checks.findSome? fun check =>
    match (state.process [check.index + 1]).recorded with
    | some recorded =>
      if check.holds recorded == some false then
        let events := events.reverse
        some ⟨events, check, recorded, records check.index events ≤ 1⟩
      else none
    | none => none

/-- How a search ended: with a broken invariant, or after visiting every
configuration, with whether a run canceled a timer yet to fire, or stopped
early, with the configurations it visited. -/
private inductive Searched where
  | broken (broken : Broken)
  | done (visited : Nat) (canceled : Bool)
  | stopped (visited : Nat) (reason : String)

/-- Milliseconds since `started`, read again at each level of a search. -/
@[noinline] private unsafe def elapsedSince (started : Nat) (_level : Nat) : Nat :=
  unsafeBaseIO do return (← IO.monoMsNow) - started

/-- The configurations a level of a search leads to, besides those visited:
each step of each configuration, or its first forced step alone. Events are
kept latest first. -/
private def expand (frontier : List (Config Term × Hist × List Event)) (visited : Std.HashSet (MemoKey Term)) :
    List (Config Term × Hist × List Event) × Std.HashSet (MemoKey Term) :=
  let visit := fun (acc : List (Config Term × Hist × List Event) × Std.HashSet (MemoKey Term))
      (child : Config Term) (hist : Hist) (events : List Event) =>
    match child with
    | .running state tasks finished exhausted =>
      let key := MemoKey.of state tasks hist finished exhausted
      if acc.2.contains key then acc
      else ((child, hist, events) :: acc.1, acc.2.insert key)
    | .start .. => ((child, hist, events) :: acc.1, acc.2)
  let (next, visited) := frontier.foldl (init := ([], visited)) fun acc (config, hist, events) =>
    match config with
    | .running state tasks _ _ =>
      let tagged := config.taggedSteps
      let taken := match tagged.find? (fun (step : Key × Event × Config Term × Bool) => step.2.2.2) with
        | some step => [step]
        | none => tagged
      taken.foldl (init := acc) fun acc (key, event, child, _) =>
        visit acc child (hist.step state tasks key event) (event :: events)
    | .start .. =>
      config.successors.foldl (init := acc) fun acc (event, child) =>
        visit acc child (match child with
          | .running _ tasks _ _ => Hist.initial tasks
          | .start .. => hist) (event :: events)
  (next.reverse, visited)

/-- Explore the runs of a law's root breadth first, level by level, each of at
most `limit` steps, taking forced steps alone and visiting each configuration
once, for a state a server records that its invariant rejects, reached in as
few steps as these runs allow. It stops once `deadline` milliseconds passed
since `started`, or after visiting `cap` configurations. -/
private unsafe def search (checks : List Check) (limit started deadline cap : Nat)
    (frontier : List (Config Term × Hist × List Event)) (steps : Nat) (visited : Std.HashSet (MemoKey Term))
    (canceled : Bool) : Searched :=
  let canceled := canceled || frontier.any fun (config, _, _) => match config with
    | .running state .. => state.timerCanceled
    | .start .. => false
  if frontier.isEmpty then .done visited.size canceled
  else if elapsedSince started steps > deadline then .stopped visited.size "it ran out of time"
  else if visited.size > cap then .stopped visited.size "it visited too many configurations"
  else
    let found := frontier.findSome? fun (config, _, events) => match config with
      | .running state .. => brokenAt checks state events
      | .start .. => none
    match found with
    | some broken => .broken broken
    | none =>
      if steps ≥ limit then .done visited.size canceled else
      let (next, visited) := expand frontier visited
      search checks limit started deadline cap next (steps + 1) visited canceled

/-- A count of something, with its noun in the singular or plural. -/
private def counted (count : Nat) (singular plural : String) : String :=
  s!"{count} {if count == 1 then singular else plural}"

/-- The bounds of a law's run, in words. -/
private def describeBounds (instances moves : Nat) : String :=
  s!"{counted instances "client" "clients"} of each role, each taking up to {counted moves "move" "moves"}"

/-- How a broken invariant is reported, with the bounds the run took. -/
private def describeBroken (broken : Broken) (instances moves : Nat) : String :=
  let name := broken.check.name
  if broken.first then
    s!"{name}'s init/1 returns a state that breaks its invariant, {showTerm broken.state}."
  else
    let header := s!"Found a schedule where {name} records a state that breaks its invariant, \
      {showTerm broken.state}, with {describeBounds instances moves}:"
    let steps := broken.events.filterMap showEvent
    let numbered := (List.range steps.length).zip steps |>.map fun (index, step) => s!"  {index + 1}. {step}"
    "\n".intercalate (header :: numbered)

/-- The bounds a search tries in turn: instances of each client, and moves. -/
private def bounds : List (Nat × Nat) := [(1, 1), (2, 1), (1, 2), (2, 2), (3, 1), (3, 2)]

/-- The time elapsed a search tries in turn: none, then, when a run canceled
a timer yet to fire, enough for every canceled timer to have none left. -/
private def elapsedTimes : List Nat := [0, 4294967295]

/-- Search the runs of a law's root, `law moves instances`, at growing bounds,
for a state a server records that its invariant rejects, each run taking at
most `limit` steps, and the search stopping after `budget` milliseconds or
`cap` configurations. `invariants` are the servers' invariants, by their
index and name, telling whether they hold of a state, or `none` when they
cannot tell. Describes the first broken state found, the shortest at its
bounds, or else what was explored. -/
unsafe def findBrokenInvariant (invariants : List (Nat × String × (Term → Option Bool)))
    (law : Nat → Nat → Result) (limit budget cap : Nat) : String :=
  let checks := invariants.map fun (index, name, holds) => (⟨index, name, holds⟩ : Check)
  unsafeBaseIO do
    let started ← IO.monoMsNow
    let mut explored := #[]
    let mut stopped := none
    for (instances, moves) in bounds do
      if stopped.isSome then break
      let mut visited := 0
      let mut canceled := true
      for elapsed in elapsedTimes do
        if !canceled then break
        let config : Config Term := .start {} (law moves instances) fun _ _ => elapsed
        match search checks limit started budget cap [(config, [], [])] 0 {} false with
        | .broken broken => return describeBroken broken instances moves
        | .done count canceledHere =>
          visited := visited + count
          canceled := canceledHere
        | .stopped count reason =>
          visited := visited + count
          stopped := some reason
          break
      explored := explored.push s!"  * {describeBounds instances moves}: {counted visited "configuration" "configurations"}"
    let ending := match stopped with
      | some reason => [s!"The search stopped there, as {reason}."]
      | none => []
    return "\n".intercalate ("lynx_counterexample found no run where a server records a state that breaks \
      its invariant, exploring the law with:" :: explored.toList ++ ending)

end Lynx.Servers
