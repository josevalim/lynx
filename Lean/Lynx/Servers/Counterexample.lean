module

public import Lynx.Servers.Unbounded
public import Lynx.Concurrent.Closure.Progress
import Std.Data.HashSet
import Lynx.Servers.Always
import all Lynx.Concurrent.Memo
import all Lynx.Concurrent.Trace
import all Lynx.Concurrent.Closure.Core
import all Lynx.Concurrent.Closure.Progress

/-! Counterexamples to laws over any number of clients and turns, which
`lynx_counterexample` reports when their proofs fail: runs of the law's root,
at small bounds, in which a server records a state its invariant rejects, or
reaches a point where what the law states with `always:` does not hold.

Also counterexamples to the progress of clients in laws over any number of
turns (`reportProgress`): a run in which a client waits forever, though every
process able to step keeps stepping. -/

public section

namespace Lynx.Servers

-- Memoization compares and hashes terms as written.
attribute [local instance] Lynx.Term.decEqWritten Lynx.Term.hashableWritten

open Lynx Lynx.Concurrent Lynx.Concurrent.Kernel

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
  /-- The invariant, as reports name it: `invariant`, or `invariant 2 of 3`
  for a server its law gives several. -/
  invariant : String
  holds : Term → Option Bool

/-- A state a law's server recorded that its invariant rejects, with the
events of the run that recorded it, and whether it was its first. -/
private structure Broken where
  events : List Event
  check : Check
  state : Term
  first : Bool

/-- How many times a server recorded a state in a run's events. Laws whose
servers keep their histories, which write their record with `Result.set`,
never reach the search. -/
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

/-- What a search saw of a server: the states it waited for a message in,
with the messages it received before, oldest first, and a configuration where
it waits, latest first, and the messages it received, each with those it
received before. -/
private structure Seen where
  states : List (Term × List Term × Config Term) := []
  messages : List (Mail × List Term) := []
  stateCount : Nat := 0
  messageCount : Nat := 0

/-- How many states and messages of each server a search keeps. -/
private def seenCap : Nat := 200

/-- The messages a process received, oldest first, from a run's events, latest first. -/
private def received (pid : PID) (events : List Event) : List Term :=
  (events.filterMap fun
    | .receive receiver _ message => if receiver == pid then some message else none
    | _ => none).reverse

/-- Whether a server's latest step in a run's events, but reading its
environment, starts a turn of its loop (`Request.iterate`). -/
private def turning (pid : PID) : List Event → Bool
  | [] => false
  | .request processId query _ :: rest =>
    if processId == pid then query matches .iterate .. else turning pid rest
  | .receive processId _ _ :: rest | .send processId _ _ :: rest | .exit processId _ :: rest
  | .spawn processId _ :: rest | .monitorSend processId .. :: rest =>
      if processId == pid then false else turning pid rest
  | _ :: rest => turning pid rest

/-- Whether a server waits for a message in its loop, with none queued or in
its mailbox, rather than in a receive of a callback. -/
private def waiting (state : State) (tasks : List (PID × Concurrent.Kernel.Task Term)) (events : List Event)
    (pid : PID) : Bool :=
  match tasks.lookup pid with
  | some ⟨.receive .., _, none, _⟩ =>
    (state.process pid).queue.isEmpty && (state.process pid).mailbox.isEmpty && turning pid events
  | _ => false

/-- What a server shows at a configuration a run reached: the state it waits
in, and the message it just received. -/
private def seeAt (config : Config Term) (events : List Event) (check : Check) (seen : Seen) : Seen :=
  match config with
  | .running state tasks _ _ =>
    let pid := [check.index + 1]
    -- Only states the invariant holds of are instances of what a proof must show.
    let seen := match (state.process pid).recorded with
      | some current =>
        if seen.stateCount < seenCap && check.holds current == some true && waiting state tasks events pid &&
            !seen.states.any (fun (known, _, _) => Term.same known current) then
          { seen with states := (current, received pid events, config) :: seen.states,
                      stateCount := seen.stateCount + 1 }
        else seen
      | none => seen
    match events with
    | .receive receiver sender message :: earlier =>
      if receiver == pid && seen.messageCount < seenCap &&
          !seen.messages.any (fun (known, _) => Concurrent.Kernel.Same.sender known.1 sender &&
            Term.same known.2 message) then
        { seen with messages := ((sender, message), received pid earlier) :: seen.messages,
                    messageCount := seen.messageCount + 1 }
      else seen
    | _ => seen
  | .start .. => seen

/-- How a search ended: with a broken invariant, or after visiting every
configuration, with whether a run canceled a timer yet to fire, or stopped
early, with the configurations it visited. -/
private inductive Searched where
  | broken (broken : Broken)
  | done (visited : Nat) (canceled : Bool)
  | stopped (visited : Nat) (reason : String)

/-- Heartbeats of this thread since `started`, read again each time it is given
another `_level`, so that it is not computed once. They count small allocations,
not time, so they do not depend on how busy the machine is, but miss most work
on large binaries and integers. -/
@[noinline] private unsafe def heartbeatsSince (started : Nat) (_level : Nat) : Nat :=
  unsafeBaseIO do return (← IO.getNumHeartbeats) - started

/-- Whether an event records a state or starts a turn of a loop, which is what
a law states of every point of a run reads (`Lynx.Servers.always`). -/
private def carries : Event → Bool
  | .request _ (.record _) _ | .request _ (.iterate ..) _ => true
  | _ => false

/-- The configurations a level of a search leads to, besides those visited:
each step of each configuration, or its first forced step alone, among those
`forcing` accepts. Events are kept latest first. -/
private def expand (frontier : List (Config Term × Hist × List Event)) (visited : Std.HashSet (MemoKey Term))
    (forcing : Event → Bool := fun _ => true) :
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
      let taken := match tagged.find? (fun (step : Key × Event × Config Term × Bool) => step.2.2.2 && forcing step.2.1) with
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
few steps as these runs allow. It stops once `deadline` heartbeats passed
since `started`, or after visiting `cap` configurations. -/
private unsafe def search (checks : List Check) (limit started deadline cap : Nat)
    (frontier : List (Config Term × Hist × List Event)) (steps : Nat) (visited : Std.HashSet (MemoKey Term))
    (canceled : Bool) (seen : List Seen) : Searched × List Seen :=
  let canceled := canceled || frontier.any fun (config, _, _) => match config with
    | .running state .. => state.timerCanceled
    | .start .. => false
  let seen := frontier.foldl (init := seen) fun seen (config, _, events) =>
    (checks.zip seen).map fun (check, seen) => seeAt config events check seen
  let found := frontier.findSome? fun (config, _, events) => match config with
    | .running state .. => brokenAt checks state events
    | .start .. => none
  match found with
  | some broken => (.broken broken, seen)
  | none =>
    if frontier.isEmpty then (.done visited.size canceled, seen)
    else if heartbeatsSince started steps > deadline then (.stopped visited.size "it ran out of heartbeats", seen)
    else if visited.size > cap then (.stopped visited.size "it visited too many configurations", seen)
    else
      if steps ≥ limit then (.done visited.size canceled, seen) else
      let (next, visited) := expand frontier visited
      search checks limit started deadline cap next (steps + 1) visited canceled seen

/-- A count of something, with its noun in the singular or plural. -/
private def counted (count : Nat) (singular plural : String) : String :=
  s!"{count} {if count == 1 then singular else plural}"

/-- The bounds of a law's run, in words. -/
private def describeBounds (instances turns : Nat) : String :=
  s!"{counted instances "client" "clients"} of each role, each taking up to {counted turns "turn" "turns"}"

/-- How a broken invariant is reported, with the bounds the run took. -/
private def describeBroken (broken : Broken) (instances turns : Nat) : String :=
  let name := broken.check.name
  let invariant := broken.check.invariant
  if broken.first then
    s!"{name}'s init/1 returns a state that breaks its {invariant}, {showTerm broken.state}."
  else
    let header := s!"Found a schedule where {name} records a state that breaks its {invariant}, \
      {showTerm broken.state}, with {describeBounds instances turns}:"
    let steps := broken.events.flatMap showEvent
    let numbered := (List.range steps.length).zip steps |>.map fun (index, step) => s!"  {index + 1}. {step}"
    "\n".intercalate (header :: numbered)

/-- The bounds a search tries, one after another: instances of each client, and turns. -/
private def bounds : List (Nat × Nat) := [(1, 1), (2, 1), (1, 2), (2, 2), (3, 1), (3, 2)]

/-- The time elapsed a search tries in turn: none, then, when a run canceled
a timer yet to fire, enough for every canceled timer to have none left. -/
private def elapsedTimes : List Nat := [0, 4294967295]

/-- Explore a law's root at each bound in turn, and at each time elapsed it
needs, until a server records a state its invariant rejects, or the search
stops. Returns how the broken state is reported, if any, the bounds explored,
with their configurations, why the search stopped early, if it did, and what
it saw of each server. -/
private unsafe def explore (checks : List Check) (law : Nat → Nat → Result) (limit started budget cap : Nat) :
    List (Nat × Nat) → Array String → List Seen → Option String × Array String × Option String × List Seen
  | [], explored, seen => (none, explored, none, seen)
  | (instances, turns) :: rest, explored, seen =>
    let rec times : List Nat → Nat → List Seen → Option Broken × Nat × Option String × List Seen
      | [], visited, seen => (none, visited, none, seen)
      | elapsed :: later, visited, seen =>
        let config : Config Term := .start {} (law turns instances) fun _ _ => elapsed
        match search checks limit started budget cap [(config, [], [])] 0 {} false seen with
        | (.broken broken, seen) => (some broken, visited, none, seen)
        | (.done count canceled, seen) =>
          if canceled then times later (visited + count) seen else (none, visited + count, none, seen)
        | (.stopped count reason, seen) => (none, visited + count, some reason, seen)
    match times elapsedTimes 0 seen with
    | (some broken, _, _, seen) => (some (describeBroken broken instances turns), explored, none, seen)
    | (none, visited, stopped, seen) =>
      let explored := explored.push
        s!"  * {describeBounds instances turns}: {counted visited "configuration" "configurations"}"
      match stopped with
      | some reason => (none, explored, some reason, seen)
      | none => explore checks law limit started budget cap rest explored seen

/-- Deliver a message, with its sender, to a server's mailbox at a configuration where it waits. -/
private def deliver (config : Config Term) (pid : PID) (message : Mail) : Config Term :=
  match config with
  | .running state tasks finished exhausted =>
    .running (state.modify pid fun process => { process with mailbox := process.mailbox ++ [message] })
      tasks finished exhausted
  | config => config

/-- What a server does with a message delivered to it, run alone: records a
state, keeps its state, as it ends or starts its next turn without recording
one, or cannot go on alone, as when it calls another process. -/
private inductive Handled where
  | records (state : Term)
  | keeps
  | blocked

/-- Run a server alone until it records a state, ends, or starts its next
turn, taking at most `fuel` steps. -/
private def runAlone (pid : PID) : Nat → Config Term → Handled
  | 0, _ => .blocked
  | fuel + 1, config =>
    match (config.stepOf (.own pid)).orElse fun _ => config.stepOf (.handle pid) with
    | some (.request processId query _, next) =>
      if processId == pid then match query with
        | .record recorded => .records recorded
        | .iterate .. => .keeps
        | _ => runAlone pid fuel next
      else runAlone pid fuel next
    | some (.exit processId _, next) => if processId == pid then .keeps else runAlone pid fuel next
    | some (_, next) => runAlone pid fuel next
    | none => .blocked

/-- A state a server waited in, a message it received in a run, and the state
it records handling it there, which its invariant rejects. -/
private structure Step where
  state : Term
  before : List Term
  message : Term
  earlier : List Term
  result : Term

/-- How many pairs of states and messages step 2 tries for each server. -/
private def pairCap : Nat := 10000

/-- What delivering messages to a server found: the steps that break its
invariant, latest first, how many pairs it tried, how many could not be told,
and whether it stopped early. -/
private structure Delivered where
  steps : List Step := []
  tried : Nat := 0
  unknown : Nat := 0
  stopped : Bool := false

/-- Deliver each message a server received to each state it waited in, at
most `pairCap` pairs, until `deadline` heartbeats passed since `started`. -/
private unsafe def stepFrom (check : Check) (seen : Seen) (started deadline : Nat) : Delivered :=
  let pid := [check.index + 1]
  let pairs := (seen.states.reverse.flatMap fun state => seen.messages.reverse.map (state, ·)).take pairCap
  pairs.foldl (init := {}) fun delivered ((state, before, config), (message, earlier)) =>
    if delivered.stopped then delivered
    else if heartbeatsSince started delivered.tried > deadline then { delivered with stopped := true }
    else
      let delivered := { delivered with tried := delivered.tried + 1 }
      match runAlone pid 1000 (deliver config pid message) with
      | .records result =>
        if check.holds result == some false then
          { delivered with steps := ⟨state, before, message.2, earlier, result⟩ :: delivered.steps }
        else delivered
      | .keeps => delivered
      | .blocked => { delivered with unknown := delivered.unknown + 1 }

/-- The kind of a message a server handles: a call, a cast, or another message. -/
private def kind : Term → String
  | .tuple ⟨[.atom "$gen_call", _, _]⟩ => "call"
  | .tuple ⟨[.atom "$gen_cast", _]⟩ => "cast"
  | _ => "message"

/-- Messages, numbered, oldest first. -/
private def numberedMessages (messages : List Term) : List String :=
  (List.range messages.length).zip messages |>.map fun (index, message) => s!"    {index + 1}. {showTerm message}"

/-- How a step that breaks a server's invariant is reported. -/
private def describeStep (name invariant : String) (step : Step) : List String :=
  let held := if step.before.isEmpty then [s!"  {name} holds {showTerm step.state} before receiving any message."]
    else s!"  {name} holds {showTerm step.state} after receiving:" :: numberedMessages step.before
  let then_ := if step.earlier.isEmpty then
      [s!"  Then it receives {showTerm step.message}, which it received first in a run,"]
    else s!"  Then it receives {showTerm step.message}, which it received in a run after:" ::
      numberedMessages step.earlier
  held ++ then_ ++ [s!"  and holds {showTerm step.result}, which breaks its {invariant}."]

/-- How the steps that break a server's invariant are reported, the first of
each kind of message in full. -/
private def describeSteps (name invariant : String) (steps : List Step) : List String :=
  let kinds := steps.foldl (fun kinds step => if kinds.contains (kind step.message) then kinds
    else kinds ++ [kind step.message]) []
  kinds.flatMap fun kind' =>
    match steps.filter (kind ·.message == kind') with
    | [] => []
    | first :: rest =>
      let more := match rest.length with
        | 0 => []
        | 1 => [s!"  (1 more pair of a state and a {kind'} breaks it.)"]
        | count => [s!"  ({count} more pairs of a state and a {kind'} break it.)"]
      describeStep name invariant first ++ more

/-- Search the runs of a law's root, `law turns instances`, at growing bounds,
for a state a server records that its invariant rejects, each run taking at
most `limit` steps, and the search stopping after `budget` heartbeats or
`cap` configurations. When it finds none, deliver each message a server
received to each state it waited in, satisfying its invariant, for at most
`budget` heartbeats more, for a step that breaks its invariant. `invariants`
are the servers' invariants, by their index, their name and how reports name
the invariant (`Check.invariant`), telling whether they
hold of a state, or `none` when they cannot tell. Describes what it found, or
else what was explored. -/
unsafe def findBrokenInvariant (invariants : List (Nat × String × String × (Term → Option Bool)))
    (law : Nat → Nat → Result) (limit budget cap : Nat) : String :=
  let checks := invariants.map fun (index, name, invariant, holds) => (⟨index, name, invariant, holds⟩ : Check)
  let started := heartbeatsSince 0 limit
  match explore checks law limit started budget cap bounds #[] (checks.map fun _ => {}) with
  | (some found, _, _, _) => found
  | (none, explored, stopped, seen) =>
    let largest := (bounds.take explored.size).getLast?.map (fun (instances, turns) => describeBounds instances turns)
      |>.getD "none"
    let searched := explored.toList ++ match stopped with
      | some reason => [s!"The search of runs stopped there, as {reason}."]
      | none => []
    let delivered := (checks.zip seen).map fun (check, seen) =>
      (check, seen, stepFrom check seen started (2 * budget))
    let broken := delivered.filter fun (_, _, delivered) => !delivered.steps.isEmpty
    if !broken.isEmpty then
      "\n".intercalate (broken.flatMap (fun (check, _, delivered) =>
          s!"{check.name}'s {check.invariant} is not inductive: handling a message from a state that \
            satisfies it breaks it." :: describeSteps check.name check.invariant delivered.steps.reverse) ++
        ["The state was reached and the message was sent in runs of the law, so no invariant proves the \
            law with Lynx.Concurrent.Invariably.root or Lynx.Concurrent.Invariably.of_receives, which consider \
            each server alone. Either:",
          s!"  * the law fails in a run with more clients or turns than the bounds explored, which went \
            up to {largest}, in which the state meets the message,",
          "  * or the law holds only because of the order in which clients send their messages, which a \
            proof must show of the clients and servers together.",
          "No run where a server records a state that breaks its invariant was found, exploring the \
            law with:"] ++ searched)
    else
      let summary := delivered.map fun (check, seen, delivered) =>
        let pairs := seen.stateCount * seen.messageCount
        let tried := if delivered.tried == pairs then counted pairs "pair" "pairs"
          else s!"{delivered.tried} of the {counted pairs "pair" "pairs"}"
        let unknown := if delivered.unknown == 0 then "" else s!", except {counted delivered.unknown "pair" "pairs"} \
          where it waited for another process"
        s!"  * {check.name} keeps its {check.invariant} handling each of the {counted seen.messageCount "message" "messages"} \
          it received in each of the {counted seen.stateCount "state" "states"} it waited in ({tried}){unknown}."
      let unknown := delivered.any fun (_, _, delivered) => delivered.unknown != 0
      let partial_ := stopped.isSome || delivered.any fun (_, seen, delivered) =>
        delivered.tried < seen.stateCount * seen.messageCount
      let remains :=
        ["So the invariants look inductive over the messages the clients send. What may remain:",
          "  * the proof: Lynx.Concurrent.Invariably.root with these invariants, showing that each server's \
            init/1 establishes its invariant and that each of its callbacks keeps it, from any state that \
            satisfies it and for any message (Lynx.Concurrent.Invariably.Server.Keeps),",
          "  * a state no run reached that satisfies an invariant, from which a callback breaks it: then \
            prove a stronger invariant that excludes such states and implies the law's,",
          "  * a message no run sent at these bounds, from which a callback may break an invariant: the proof \
            must handle it too, or restrict what the server receives with Lynx.Concurrent.Invariably.of_receives when the \
            clients never send it,"] ++
        (if unknown then ["  * the pairs where a server waited for another process, which were not checked,"]
          else []) ++
        (if partial_ then ["  * the runs and pairs the search did not reach before it stopped,"] else []) ++
        [s!"  * or the law fails in a run with more clients or turns than the bounds explored, which went up \
            to {largest}."]
      "\n".intercalate ("lynx_counterexample found no run where a server records a state that breaks \
        its invariant, exploring the law with:" :: searched ++
        ["Delivering the messages each server received in runs of the law to the states it waited in:"] ++
        summary ++ remains)

/-! ### Clients that starve -/

section Progress

attribute [local instance high] Kernel.pidBEq

open Lynx.Concurrent.Kernel.Closure (Edge Fixed)

/-- The shortest path of a graph from `source` to `target`, of at least one
edge: the nodes after `source`. -/
private def shortestPath {α : Type} [BEq α] [Hashable α] (successors : α → List α) (source target : α) :
    Option (List α) :=
  let rec back (parents : Std.HashMap α α) (node : α) (path : List α) : Nat → List α
    | 0 => path
    | fuel + 1 =>
      if node == source then path else
      match parents.get? node with
      | some parent => back parents parent (node :: path) fuel
      | none => path
  let rec search (parents : Std.HashMap α α) : Nat → List α → List α → Option (List α)
    | 0, _, _ => none
    | _ + 1, [], [] => none
    | fuel + 1, [], next => search parents fuel next.reverse []
    | fuel + 1, node :: queue, next =>
      let out := successors node
      if out.contains target then some (back parents node [] (parents.size + 1) ++ [target]) else
      let (parents, next) := out.foldl (init := (parents, next)) fun (parents, next) child =>
        if child == source || parents.contains child then (parents, next) else (parents.insert child node, child :: next)
      search parents fuel queue next
  search {} 10000000 [source] []

/-- Follow, from a configuration, one edge for each choice of `picks`: the
first step whose edge (`Lynx.Concurrent.Kernel.Closure.edgeOf`) the choice accepts,
and the forced steps of its chain. Gives the events of the steps and where
they end, unless a choice accepts none. -/
private def replay (fixed : Fixed) (seen : Std.HashMap Canonical.Key Nat) :
    Config Term × Hist → List (Edge → Bool) → List Event → Option (List Event × Config Term × Hist)
  | pair, [], events => some (events.reverse, pair)
  | (config, hist), pick :: picks, events =>
    match config.taggedSteps.find? fun step =>
        (Closure.edgeOf fixed seen config hist step).any fun (edge, _) => pick edge with
    | some step =>
      -- The step, then the forced steps of its chain, as the edge takes them.
      match Closure.chainTrace fixed fixed.chainFuel (Closure.stepped config hist step fixed.fresh) [] with
      | some (latest, last) => replay fixed seen last picks (latest ++ step.2.1 :: events)
      | none => none
    | none => none

/-- Steps, one per line and numbered, but those other processes cannot observe. -/
private def numberedEvents (events : List Event) : List String :=
  let steps := events.flatMap showEvent
  ((List.range steps.length).zip steps).map fun (index, step) => s!"  {index + 1}. {step}"

/-- The nodes a node reaches, itself included. -/
private def reachableFrom {α : Type} [BEq α] [Hashable α] (successors : α → List α) (source : α) : List α :=
  let rec go (seen : Std.HashSet α) (found : List α) : Nat → List α → List α
    | 0, _ => found.reverse
    | _ + 1, [] => found.reverse
    | fuel + 1, node :: queue =>
      let fresh := (successors node).filter fun child => !seen.contains child
      let seen := fresh.foldl (·.insert ·) seen
      go seen (fresh.reverse ++ found) fuel (queue ++ fresh)
  go (({} : Std.HashSet α).insert source) [source] 10000000 [source]

/-- A run in which `client`, as the first key of `loop` names it, starves: the
steps from `start` to that key, and those of a loop back to it through every
node of its strongly connected component of the product of the keys of `loop`
with the client's names, along which the client neither ends nor starts its
next turn. Gives the client's pid in the run with them. The same for a process
that stays in turns it started with a state its law's `infinitely_often`
rejects, whose nodes are the keys where it is in such turns (`isNode`), along
edges that do not start its turn with a state the predicate accepts (`skips`). -/
private def starvingRun (fixed : Fixed) (seen : Std.HashMap Canonical.Key Nat) (start : Config Term × Hist)
    (edges : Array (List Edge)) (client : PID) (loop : List Nat) (skips : Edge → List PID := Edge.iterates)
    (isNode : Nat → PID → Bool := fun _ _ => true) : Option (PID × List Event × List Event) :=
  match loop with
  | [] => none
  | key :: _ =>
  -- The product of the keys of the loop with the client's names.
  let successors := fun ((key, name) : Nat × PID) =>
    (edges.getD key []).filterMap fun (edge : Edge) =>
      if !loop.contains edge.target || (skips edge).contains name then none else
      (edge.rename.lookup name).bind fun name' => if isNode edge.target name' then some (edge.target, name') else none
  let source : Nat × PID := (key, client)
  -- Its component: the nodes it reaches that reach it back.
  let component := (reachableFrom successors source).filter fun node =>
    node == source || (shortestPath successors node source).isSome
  -- A tour of the component, from the source back to it.
  let tour := (component.filter (· != source)).foldl (init := some (source, ([] : List (Nat × PID))))
    fun tour node => tour.bind fun (current, steps) =>
      (shortestPath successors current node).map fun path => (node, steps ++ path)
  let stem := if key == 0 then some [] else
    shortestPath (fun key => (edges.getD key []).map (·.target)) 0 key
  match tour, stem with
  | some (last, steps), some stem =>
    match shortestPath successors last source,
        replay fixed seen start (stem.map fun target (edge : Edge) => edge.target == target) [] with
    | some back, some (stemEvents, reached, reachedHist) =>
      -- The client's pid in the run, which the key names `client`.
      match Closure.namedKey fixed reached reachedHist with
      | some (_, named) =>
        let pid := named.name client
        let picks := (steps ++ back).map fun (target, name) (edge : Edge) =>
          edge.target == target && !(skips edge).contains pid && edge.rename.lookup pid == some name
        (replay fixed seen (reached, reachedHist) picks []).map fun (loopEvents, _) => (pid, stemEvents, loopEvents)
      | none => none
    | _, _ => none
  | _, _ => none

/-- A run that is again and again where a process is in a turn it started with
a state that has not settled: the steps from `start` to the first key of
`loop`, and those of a loop back to it, first along an edge inside the
strongly connected component of the keys of `loop` that leaves a key whose
configuration is not settled or along which a process starts such a turn,
then through every other key of it. Gives where the loop starts with them. -/
private def unsettledRun (fixed : Fixed) (seen : Std.HashMap Canonical.Key Nat) (start : Config Term × Hist)
    (keys : Array (Config Term × List Actor × List Edge)) (loop : List Nat) :
    Option (List Event × List Event × Config Term) :=
  match loop with
  | [] => none
  | key :: _ =>
  let edgesOf := fun key => (keys.getD key (start.1, [], [])).2.2
  let settled := (keys.getD key (start.1, [], [])).1.settled
  let successors := fun key => ((edgesOf key).filter (loop.contains ·.target)).map (·.target)
  match (edgesOf key).find? fun edge => (edge.unsettled || !settled) && loop.contains edge.target with
  | none => none
  | some first =>
  -- A tour of the component from the first edge's target, back to the key.
  let tour := (loop.filter (· != first.target)).foldl (init := some (first.target, ([] : List Nat)))
    fun tour node => tour.bind fun (current, steps) =>
      if current == node then some (current, steps) else
      (shortestPath successors current node).map fun path => (node, steps ++ path)
  let stem := if key == 0 then some [] else
    shortestPath (fun key => (edgesOf key).map (·.target)) 0 key
  match tour, stem with
  | some (last, steps), some stem =>
    let back := if last == key then some [] else shortestPath successors last key
    match back, replay fixed seen start (stem.map fun target (edge : Edge) => edge.target == target) [] with
    | some back, some (stemEvents, reached, reachedHist) =>
      let picks := (fun (edge : Edge) => (edge.unsettled || !settled) && edge.target == first.target) ::
        (steps ++ back).map fun target (edge : Edge) => edge.target == target
      (replay fixed seen (reached, reachedHist) picks []).map fun (loopEvents, _) => (stemEvents, loopEvents, reached)
    | _, _ => none
  | _, _ => none

/-- The state a loop's turn argument holds, `{State, Action, ...}`. -/
private def stateOf : Term → Option Term
  | .tuple ⟨state :: _ :: _⟩ => some state
  | _ => none

/-- A process of a configuration in a turn it started with an argument
`select` picks, and the state it started it with. -/
private def markedServer (select : Term → Bool) (config : Config Term) : Option (PID × Term) :=
  config.tasks.findSome? fun (pid, task) =>
    if task.loop.marks select then (task.loop.argument.bind stateOf).map (pid, ·) else none

/-- A process of a configuration in a turn it started with a state that has
not settled, and that state. -/
private def unsettledServer (config : Config Term) : Option (PID × Term) := markedServer unsettledArgument config

/-- The process and the state of the first step of `events` that starts a
turn with a state that has not settled (`Lynx.Concurrent.Kernel.Event.unsettled`). -/
private def unsettledStep (events : List Event) : Option (PID × Term) :=
  events.findSome? fun event =>
    if event.unsettled then
      match event with
      | .request processId (.iterate _ argument) (some _) => (stateOf argument).map (processId, ·)
      | _ => none
    else none

/-- The `infinitely_often` predicate at a position, from zero, among `count`
a law gives a server, as a report names it: by its position, from one, when
the law gives the server several. -/
private def recurName (count obligation : Nat) : String :=
  if count ≤ 1 then "`infinitely_often`" else s!"`infinitely_often` predicate {obligation + 1} of {count}"

/-- A process of a configuration in a turn it started with a state some of its
law's `infinitely_often` predicates rejects, the state it started it with, and
the first such predicate (`recurName`). -/
private def lapsingServer (config : Config Term) : Option (PID × Term × String) :=
  config.tasks.findSome? fun (pid, task) =>
    match task.loop.argument with
    | some argument@(.tuple ⟨_ :: _ :: _ :: verdicts⟩) =>
      if lapsingArgument argument then
        (stateOf argument).map fun state => (pid, state, recurName verdicts.length (verdicts.findIdx rejects))
      else none
    | _ => none

/-- How many `infinitely_often` predicates the law gives a process of a
configuration, as the argument it started its turn with holds their verdicts. -/
private def obligationsAt (config : Config Term) (processId : PID) : Nat :=
  match config.tasks.find? (·.1 == processId) with
  | some (_, task) => Closure.loopObligations task
  | none => 0

/-- A run of a law that can go no further, as the closure search finds when it
accepts every configuration without steps whose servers' states have not
settled or are not ones their law's `infinitely_often` accepts, in a
configuration without steps that `stuck` rejects: its steps, and a server it
stops with in such a state, with that state and the option that rejects it. -/
private def endingRun (computation : Result Term) (accept stuck : Config Term → Bool) (budget : Nat)
    (time : Nat → Nat) (groups : List (List Nat)) : Option (List Event × Option (PID × Term × String)) :=
  Closure.withStart computation time groups true none (fun checked found => if checked then found else none)
    fun elapsed roots fixed startKey =>
      let relaxed := fun config => stuck config || !config.settled ||
        config.tasks.any fun (_, task) => task.loop.lapsing
      match Closure.explore elapsed roots fixed accept relaxed budget (budget + 1) [startKey]
          (({} : Std.HashMap Canonical.Key Nat).insert startKey 0) with
      | none => none
      | some seen =>
        let ordered := seen.fold (init := Array.replicate seen.size none) fun ordered key index =>
          ordered.set! index (some key)
        match ordered.toList.mapM fun (key : Option Canonical.Key) =>
            key.bind (Closure.edgesOf elapsed roots fixed seen) with
        | none => none
        | some keys =>
          let keys := keys.toArray
          match (List.range keys.size).find? fun index =>
              match keys[index]? with
              | some (config, _, edges) => edges.isEmpty && config.taggedSteps.isEmpty && !stuck config
              | none => false with
          | none => none
          | some index =>
            let path := if index == 0 then some [] else
              shortestPath (fun key => ((keys.getD key (.start {} (.ok .nil), [], [])).2.2).map (·.target)) 0 index
            match path, Closure.started computation elapsed with
            | some path, some config@(.running _ tasks _ _) =>
              (replay fixed seen (config, Hist.initial tasks) (path.map fun target (edge : Edge) => edge.target == target)
                []).map fun (events, reached, _) => (events,
                  match unsettledServer reached with
                  | some (pid, state) => some (pid, state, "`eventually_always`")
                  | none => lapsingServer reached)
            | _, _ => none

/-- Why the progress check of a law (`Lynx.Concurrent.Kernel.Closure.progressCheck`),
given the same arguments, does not find that every client progresses, and,
with `settle`, that every fair path is, from some point on, where every
server's state has settled, and with `recur`, that no server stays in states
its law's `infinitely_often` rejects: a client that starves, with a run to a
loop in which it neither ends nor starts its next turn, a run to a loop in
which a server is again and again in a state its law's `eventually_always`
rejects, or one in which a server is never again in a state its law's
`infinitely_often` accepts, a run that can go no further with a server in a
state either rejects, or that the closure search did not close, or that the
certificate found does not hold, or `none` when the check finds so. -/
def reportProgress (computation : Result Term) (accept : Config Term → Bool) (budget : Nat)
    (clients : List PID) (time : Nat → Nat := fun _ => 0) (stuck : Config Term → Bool := fun _ => true)
    (groups : List (List Nat) := []) (settle recur : Bool := false) : Option String :=
  let unexplored := s!"The progress check's closure search did not close. It fails, as \
    `Lynx.Servers.safely_of_closed` does, when a configuration it reaches is not accepted, or when it finds \
    more than its budget of {budget} keys: give it a larger budget, as `(budget := n)`."
  -- One exploration, for the verdict and the run, as `progressCheck` computes it, or `none` when the
  -- closure search does not close.
  let report := Closure.withStart computation time groups true none
    (fun checked report => if checked then report else none)
    fun elapsed roots fixed startKey =>
      match Closure.explore elapsed roots fixed accept stuck budget (budget + 1) [startKey]
          (({} : Std.HashMap Canonical.Key Nat).insert startKey 0) with
      | none => none
      | some seen =>
        let ordered := seen.fold (init := Array.replicate seen.size none) fun ordered key index =>
          ordered.set! index (some key)
        match ordered.toList.mapM fun (key : Option Canonical.Key) => key.bind (Closure.edgesOf elapsed roots fixed seen) with
        | none => none
        | some keys =>
          match Closure.verdictOf clients settle recur keys.toArray with
          | .progresses _ => some none
          | .unexplored => none
          | .uncertified => some <| some "The progress check found no client that starves, but the certificate it found \
              does not hold, which is a bug of the check."
          | .starves stats client loop =>
            let header := s!"The progress check, over {stats.keys} keys, found that a client may wait forever in \
              a fair run, neither ending nor starting its next turn: the client named {showPid client} in the \
              loop of the keys {loop}."
            let found := match Closure.started computation elapsed with
              | some config@(.running _ tasks _ _) =>
                starvingRun fixed seen (config, Hist.initial tasks) (keys.toArray.map (·.2.2)) client loop
              | _ => none
            some <| match found with
            | some (pid, stem, cycle) =>
              some <| "\n".intercalate ([s!"The progress check, over {stats.keys} keys, found that client \
                  {showPid pid} may wait forever in a fair run, neither ending nor starting its next turn. The run \
                  takes these steps:"] ++ numberedEvents stem ++
                [s!"and then stays forever among {loop.length} configurations, up to renaming pids and \
                  references, in which {showPid pid} never starts its next turn, and where the check found no \
                  actor that stays able throughout without ever being taken. A loop through all of them, which \
                  the run may repeat forever:"] ++ numberedEvents cycle)
            | none => some header
          | .unsettles stats loop =>
            let header := s!"The progress check, over {stats.keys} keys, found that a server may be, again and \
              again in a fair run, in a state its law's `eventually_always` rejects: in the loop of the keys {loop}."
            let found := match Closure.started computation elapsed with
              | some config@(.running _ tasks _ _) =>
                unsettledRun fixed seen (config, Hist.initial tasks) keys.toArray loop
              | _ => none
            some <| match found with
            | some (stem, cycle, reached) =>
              let named := match unsettledServer reached, unsettledStep cycle with
                | some (pid, state), _ | none, some (pid, state) =>
                  s!"server {showPid pid} is again and again in the state {showTerm state}"
                | none, none => "a server is again and again in a state"
              some <| "\n".intercalate ([s!"The progress check, over {stats.keys} keys, found a fair run in which \
                  {named}, which its law's `eventually_always` rejects, with the history it keeps, if any. The \
                  run takes these steps:"] ++ numberedEvents stem ++
                [s!"and then stays forever among {loop.length} configurations, up to renaming pids and \
                  references, where the check found no actor that stays able throughout without ever being taken. \
                  A loop through all of them, which the run may repeat forever:"] ++ numberedEvents cycle)
            | none => some header
          | .lapses stats processId obligation loop =>
            let predicate := recurName (match loop.head?.bind (keys[·]?) with
              | some (config, _, _) => obligationsAt config processId
              | none => 0) obligation
            let header := s!"The progress check, over {stats.keys} keys, found that a server may stay forever, \
              in a fair run, in states its law's {predicate} rejects: the process named \
              {showPid processId} in the loop of the keys {loop}."
            let found := match Closure.started computation elapsed with
              | some config@(.running _ tasks _ _) =>
                starvingRun fixed seen (config, Hist.initial tasks) (keys.toArray.map (·.2.2)) processId loop
                  (Edge.recursAt · obligation) fun key name =>
                    Closure.lapsedNodes obligation (keys.getD key (config, [], [])).1 name
              | _ => none
            some <| match found with
            | some (pid, stem, cycle) =>
              some <| "\n".intercalate ([s!"The progress check, over {stats.keys} keys, found a fair run in which \
                  server {showPid pid} is never again in a state its law's {predicate} accepts, with the \
                  history it keeps, if any. The run takes these steps:"] ++ numberedEvents stem ++
                [s!"and then stays forever among {loop.length} configurations, up to renaming pids and \
                  references, in which {showPid pid} is in a state its law's {predicate} rejects, and \
                  where the check found no actor that stays able throughout without ever being taken. A loop \
                  through all of them, which the run may repeat forever:"] ++ numberedEvents cycle)
            | none => some header
  match report with
  | some report => report
  | none =>
    -- A run that can go no further with a server's state not settled, which the closure search rejects.
    let ending := if !settle && !recur then none else
      (endingRun computation accept stuck budget time groups).map fun (events, server) =>
        let (named, option) := match server with
          | some (pid, state, option) => (s!"server {showPid pid} in the state {showTerm state}", option)
          | none => ("a server in a state", if settle then "`eventually_always`" else "`infinitely_often`")
        "\n".intercalate ([s!"A run of the law can go no further with {named}, which its law's \
          {option} rejects, with the history it keeps, if any. The run takes these steps:"] ++
          numberedEvents events)
    some (ending.getD unexplored)

end Progress

/-! ### What `always:` states -/

/-- How a search for a point where `always:` does not hold ended: at that
point, with the events of the run, latest first, or after visiting every
configuration, or early, with the configurations it visited. -/
private inductive SearchedAlways where
  | broken (events : List Event)
  | done (visited : Nat) (canceled : Bool)
  | stopped (visited : Nat) (reason : String)

/-- Whether the checks of a law's `always:` fail at a point of a run, of the
states carried among its events, latest first (`Lynx.Servers.carriedStates`):
`true` when one returns other than `true`, though not for running out of call
depth, which tells nothing, whether the check raises it or a check that
applies function values returns it (`Lynx.Servers.verdict`). -/
private def alwaysFails (names roles : List Term) (instances : Nat)
    (checks : List (Term → Term → Except Exception Term)) (events : List Event) : Bool :=
  let (servers, clients) := carriedStates names roles instances events
  checks.any fun check => match check servers clients with
    | .ok (.atom "lynx_exhausted") => false
    | returned => holdsExcept returned == some false

/-- Explore the runs of a law's root breadth first, as `search` does, for a
point where its `always:` does not hold. It takes a forced step alone only
when it records no state and starts no turn: a forced step commutes with
every other, so each point another order passes, before it, has one this
order passes, after it, with the same states carried. -/
private unsafe def searchAlways (fails : List Event → Bool) (limit started deadline cap : Nat)
    (frontier : List (Config Term × Hist × List Event)) (steps : Nat) (visited : Std.HashSet (MemoKey Term))
    (canceled : Bool) : SearchedAlways :=
  let canceled := canceled || frontier.any fun (config, _, _) => match config with
    | .running state .. => state.timerCanceled
    | .start .. => false
  match frontier.find? fun (_, _, events) => fails events with
  | some (_, _, events) => .broken events
  | none =>
    if frontier.isEmpty then .done visited.size canceled
    else if heartbeatsSince started steps > deadline then .stopped visited.size "it ran out of heartbeats"
    else if visited.size > cap then .stopped visited.size "it visited too many configurations"
    else if steps ≥ limit then .done visited.size canceled
    else
      let (next, visited) := expand frontier visited (forcing := fun event => !carries event)
      searchAlways fails limit started deadline cap next (steps + 1) visited canceled

/-- Search the runs of a law's root, `law turns instances`, at growing bounds,
for a point where its `always:` does not hold: `checks` of the states its
servers, named `names`, and its clients, of roles named `roles`, last carried.
Each run takes at most `limit` steps, and the search stops after `budget`
heartbeats or `cap` configurations. Describes the run it found, or else
what was explored. -/
unsafe def findBrokenAlways (names roles : List Term) (checks : List (Term → Term → Except Exception Term))
    (law : Nat → Nat → Result) (limit budget cap : Nat) : String :=
  let started := heartbeatsSince 0 limit
  let rec explore : List (Nat × Nat) → Array String → Option String × Array String × Option String
    | [], explored => (none, explored, none)
    | (instances, turns) :: rest, explored =>
      let fails := alwaysFails names roles instances checks
      let rec times : List Nat → Nat → Option (List Event) × Nat × Option String
        | [], visited => (none, visited, none)
        | elapsed :: later, visited =>
          let config : Config Term := .start {} (law turns instances) fun _ _ => elapsed
          match searchAlways fails limit started budget cap [(config, [], [])] 0 {} false with
          | .broken events => (some events, visited, none)
          | .done count canceled => if canceled then times later (visited + count) else (none, visited + count, none)
          | .stopped count reason => (none, visited + count, some reason)
      match times elapsedTimes 0 with
      | (some events, _, _) =>
        let (servers, clients) := carriedStates names roles instances events
        let found := s!"Found a schedule where the law's always: does not hold, with \
          {describeBounds instances turns}:" :: numberedEvents events.reverse ++
          [s!"The servers last carried {showTerm servers}, and the clients {showTerm clients}."]
        (some ("\n".intercalate found), explored, none)
      | (none, visited, stopped) =>
        let explored := explored.push
          s!"  * {describeBounds instances turns}: {counted visited "configuration" "configurations"}"
        match stopped with
        | some reason => (none, explored, some reason)
        | none => explore rest explored
  match explore bounds #[] with
  | (some found, _, _) => found
  | (none, explored, stopped) =>
    let largest := (bounds.take explored.size).getLast?.map (fun (instances, turns) => describeBounds instances turns)
      |>.getD "none"
    "\n".intercalate ("lynx_counterexample found no run where the law's always: does not hold, exploring \
      the law with:" :: explored.toList ++
      (match stopped with
        | some reason => [s!"The search of runs stopped there, as {reason}."]
        | none => []) ++
      ["So what may remain:",
        "  * the proof: Lynx.Concurrent.Always.of_traced, with what each process guarantees of its own \
          events, and what they imply at a point of a run,",
        s!"  * or the law fails in a run with more clients or turns than the bounds explored, which went up \
          to {largest}."])

end Lynx.Servers
