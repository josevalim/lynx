module

public import Lynx.Concurrent.Closure.Core
public import Lynx.Concurrent.Fair
import all Lynx.Concurrent.Closure.Core
import all Lynx.Concurrent.Canonical
import all Lynx.Concurrent.Memo
import Std.Data.HashMap

/-! Progress of clients over the closure graph: whether every client, in every
fair path (`Lynx.Concurrent.Kernel.Path.Fair`), ends or starts its next turn from any
point on.

The closure search (`explore`) finds keys whose configurations every run
reaches up to renaming. Each key has edges, one for each successor `visit`
follows: the step it takes alone, or every step, each followed by the forced
steps of its chain (`chain`). An edge records the actors of those steps
(`Lynx.Concurrent.Kernel.Event.actor`), the processes that started their next turn,
and how the names of the processes alive at its end are renamed in the key it
ends at.

A client starves along a path in which, from some point on, it is alive and
never starts its next turn. Such a path follows, from some point on, a cycle
of the product of the closure graph with the client's name, without edges
where the client starts its next turn: it stays in one strongly connected
component of that product. No fair path stays in a component that has an
actor able to step at each of its nodes (`able`) and taken along none of its
edges (`takes`), named at each node as the edges rename it. The check
computes, at each node, the greatest such set of actors (`starvedSets`), and
reports a component where it is empty. Such a component may still hold no
fair path, so the check may report a client that never starves.

A process's own steps, its handling of signals, the sending of a monitor
signal it parked, the phases of a process that ended, each timer, and the
staged persistent term update count as able, and edges rename timers and
processes that ended as they rename processes alive (`Edge.renamed`). The
verdict comes with a certificate (`Certificate`), which a small check of its
own accepts (`Certificate.verify`).

The check also finds, with `settle`, whether a fair path may be, again and
again, where a process is in a turn it started with a state that has not
settled (`Lynx.Concurrent.Kernel.Config.settled`), as at a key whose configuration is
not settled, or along an edge where a process starts such a turn
(`Lynx.Concurrent.Kernel.Event.unsettled`), which the search may take inside a chain of
forced steps (`settleVerdict`). Such a path stays, from some point on, in one
strongly connected component of the closure graph, with no client product
needed, and the check reports a component with such an edge, or an edge
leaving such a key, that leaves a key that starves no actor, with a certificate
of its own otherwise (`SettleCertificate`). With an empty starved set, a walk
that goes round the whole component is fair, so the check reports exactly the
components a fair walk of the graph may stay in.

With `recur`, it also finds whether a process may stay, from some point of a
fair path on, in turns of its loop it started with a state one of its law's
`infinitely_often` predicates rejects (`Lynx.Concurrent.Kernel.Config.lapsed`), each
predicate apart. Such a path follows, from some point on, a cycle of the
product of the closure graph with the process's name, whose nodes are where it
is in such a turn, without edges where it starts its next turn with a state the
predicate accepts (`Edge.recursAt`), as for clients, and the check reports a
component of that product where no actor starves (`recurVerdict`).

Taking forced steps alone (`Fixed.reduce`), as `progressChecked` does, the
check is sound (`Lynx.Concurrent.Kernel.Closure.progress_sound`,
`Lynx.Concurrent.Kernel.Closure.settle_sound`, `Lynx.Concurrent.Kernel.Closure.recur_sound`). The closure graph
then takes forced steps earlier than a run may. Those steps change only their
own process's record and task, so the actors that only the state enables
(timers, processes that ended, the staged update) are able in a run whenever
they are at the key. So is the sending of a monitor signal a process parked,
which reads only whether it has one, which forced steps keep. A process's own
steps and its handling of signals stay able in a run until it takes the steps
of its own or the handling of signals the graph took early (`takes`). -/

namespace Lynx.Concurrent.Kernel.Closure

-- Keys compare and hash terms as written.
attribute [local instance] Lynx.Term.decEqWritten Lynx.Term.hashableWritten
attribute [local instance high] Kernel.pidBEq

open Lynx

/-! ### Edges of the closure graph -/

/-- A step of the closure graph, from a key to the key at `target`, by
`visit`'s numbering: the actors of its steps, in the source key's names, the
processes alive at its end that started their next turn along it
(`Lynx.Concurrent.Kernel.Event.iterates`), for each process alive
at its end, its name in the source key and in the target key, and likewise
for the actors of each timer and each process that ended at its end,
whether a process starts its next turn along it with a state that has not
settled (`Lynx.Concurrent.Kernel.Event.unsettled`), and, for each position of its
law's `infinitely_often` predicates up to the most verdicts a turn started
along it holds, the processes alive at its end that started their next turn
along it with a state the predicate at that position does not reject
(`Lynx.Concurrent.Kernel.Event.recurs`). Past those positions, they are the processes
that started their next turn along it (`Edge.recursAt`). -/
structure Edge where
  target : Nat
  actors : List Actor
  iterates : List PID
  rename : List (PID × PID)
  renamed : List (Actor × Actor)
  unsettled : Bool
  recurs : List (List PID)

/-- How many verdicts of `infinitely_often` predicates a loop argument holds
(`Lynx.Concurrent.Kernel.lapsedArgument`). -/
def verdictCount : Term → Nat
  | .tuple ⟨_ :: _ :: _ :: verdicts⟩ => verdicts.length
  | _ => 0

/-- How many verdicts of `infinitely_often` predicates the turn an event starts
holds, if it starts one. -/
def eventObligations : Event → Nat
  | .request _ (.iterate _ argument) (some _) => verdictCount argument
  | _ => 0

/-- For each position up to the most verdicts a turn the events start holds,
the processes of `pids` that start their next turn along them with a state the
predicate at that position does not reject. -/
def recursOf (pids : List PID) (events : List Event) : List (List PID) :=
  (List.range (events.foldr (fun event most => max (eventObligations event) most) 0)).map fun obligation =>
    pids.filter fun processId => events.any (·.recurs processId obligation)

/-- The processes alive at an edge's end that started their next turn along it
with a state the `obligation`-th of their law's `infinitely_often` predicates
does not reject: past the positions the edge keeps, every process that started
its next turn along it, as no such turn holds a verdict there. -/
def Edge.recursAt (edge : Edge) (obligation : Nat) : List PID :=
  edge.recurs.getD obligation edge.iterates

/-- An actor renamed. -/
def _root_.Lynx.Concurrent.Kernel.Actor.rename (ρ : Renaming) : Actor → Actor
  | .own processId => .own (ρ.name processId)
  | .handle processId => .handle (ρ.name processId)
  | .ended processId => .ended (ρ.name processId)
  | .unpark processId => .unpark (ρ.name processId)
  | .timer reference => .timer (ρ.ref reference)
  | .commit => .commit

theorem _root_.Lynx.Concurrent.Kernel.Actor.rename_comp (first second : Renaming) (actor : Actor) :
    actor.rename (first.comp second) = (actor.rename first).rename second := by
  cases actor <;> simp [Actor.rename, Renaming.comp_name, Renaming.comp_ref]

/-- The actors of the timers and of the processes that ended of a key's state,
which `Edge.renamed` renames. -/
def namedActors (state : StateKey) : List Actor :=
  state.timers.map (fun timer => .timer timer.reference) ++
    state.processes.filterMap fun (processId, process) => process.exiting.map fun _ => .ended processId

/-- Follows a successor's forced steps as `chain` does, with the events it
takes, latest first, and where it stopped, instead of its key. -/
def chainTrace (fixed : Fixed) : Nat → Config Term × Hist → List Event → Option (List Event × Config Term × Hist)
  | fuel, pair, events =>
    match pair.1 with
    | .running state _ _ false =>
      match fuel with
      | 0 => some (events, pair)
      | fuel + 1 =>
        match if refsSorted state.key then forcedPick pair.1 pair.2 else none with
        | some step => chainTrace fixed fuel (stepped pair.1 pair.2 step fixed.fresh) (step.2.1 :: events)
        | none => some (events, pair)
    | _ => none

/-- The processes of a configuration, in order. -/
def pidsOf : Config Term → List PID
  | .running _ tasks _ _ => tasks.map (·.1)
  | .start .. => []

/-- Whether two lists hold the same PIDs, each once. -/
def samePids (first second : List PID) : Bool :=
  first.length == second.length && first.all (second.contains ·) && second.all (first.contains ·)

/-- The edge of a step of the configuration a key stands for, and the key it
ends at: the step, then its chain. It fails unless the chain stops at a key
found, and the renaming names each process alive where it stops once. -/
def edgeOf (fixed : Fixed) (seen : Std.HashMap Canonical.Key Nat) (config : Config Term) (hist : Hist)
    (step : Key × Event × Config Term × Bool) : Option (Edge × Canonical.Key) :=
  match chainTrace fixed fixed.chainFuel (stepped config hist step fixed.fresh) [] with
  | none => none
  | some (latest, last, lastHist) =>
    match namedKey fixed last lastHist with
    | none => none
    | some (key, back) =>
      let endKey := sortTasks key
      match seen.get? endKey with
      | none => none
      | some target =>
        let rename := key.tasks.map fun (processId, _) => (back.name processId, processId)
        if !samePids (rename.map (·.1)) (pidsOf last) then none else
        let events := step.2.1 :: latest.reverse
        some ({ target, actors := events.map Event.actor, iterates := (pidsOf last).filter fun processId => events.any (·.iterates processId), rename
                renamed := (namedActors key.state).map fun actor => (actor.rename back, actor)
                unsettled := events.any Event.unsettled
                recurs := recursOf (pidsOf last) events }, endKey)

/-- The actors that count as able to step among a configuration's steps: a
process's own steps, choices and timing out included, its handling of
signals, the sending of a monitor signal it parked, the phases of a process
that ended, a timer firing, and the staged persistent term update becoming
visible. -/
def able (tagged : List (Key × Event × Config Term × Bool)) : List Actor :=
  tagged.foldl (fun found (key, _, _, _) =>
    let actor : Option Actor := match key with
      | .own processId | .choose processId _ => some (.own processId)
      | .handle processId => some (.handle processId)
      | .link processId _ | .phase processId | .release processId _ => some (.ended processId)
      | .fire reference => some (.timer reference)
      | .commit => some .commit
      | .unpark processId => some (.unpark processId)
    match actor with
    | some actor => if found.contains actor then found else found ++ [actor]
    | none => found) []

/-- The edges of a key found, as `visit` explores them: the step taken alone,
when `visit` takes it alone, or else every step. Whether `visit` took it alone
depended on the keys found when it visited the key, which are those found in
the end with a lower number. It gives them with the actors able to step at the
key (`able`). -/
def edgesOf (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (fixed : Fixed)
    (seen : Std.HashMap Canonical.Key Nat) (key : Canonical.Key) :
    Option (Config Term × List Actor × List Edge) :=
  match seen.get? key, configOf elapsed roots key with
  | some index, some (config, hist) =>
    let tagged := config.taggedSteps
    let all := fun (_ : Unit) =>
      (tagged.mapM fun step => (edgeOf fixed seen config hist step).map (·.1)).map (config, able tagged, ·)
    match if fixed.reduce then tagged.find? (forcedPick.pickable config hist) else none with
    | some step =>
      match edgeOf fixed seen config hist step with
      | some (edge, endKey) =>
        if index < edge.target || unforced elapsed roots endKey then some (config, able tagged, [edge]) else all ()
      | none => none
    | none => all ()
  | _, _ => none

/-! ### The certificate -/

/-- Whether an edge takes an actor, as the certificate counts it: a step of the
actor is along it, or, for a process's own steps, its handling of a signal.

A process's own steps stay able in a run until it takes one, but for timing out
(`Task.own`): a receive with a timeout and nothing matching only times out with
no signal awaited in its queue (`State.awaitedEntry`). In the closure graph,
the process may have handled a signal that a run still holds, as it takes
forced handling of signals earlier (`Task.forcedHead`). So a run may not let
it time out at a node where the closure graph does, until it handles the
signals the graph handled earlier, each on an edge that takes the handling.
Other processes' steps that the graph takes earlier, forced ones, send no
signal, so they queue nothing it awaits. Along a path that takes neither its
own steps nor its handling, from some node on, a fair run therefore handles
those signals in finite time, as handling them stays able until then, and
from then on it can time out wherever the graph can, as the proof of the check
shows (`Lynx.Concurrent.Kernel.Closure.progress_sound`). Exploring every step of every
key (`Fixed.reduce` off), no signal is handled early, and counting handling as
taking a process's own steps only makes the check report more. -/
def takes (actors : List Actor) (actor : Actor) : Bool :=
  Kernel.contains actors actor || match actor with
    | .own processId => Kernel.contains actors (.handle processId)
    | _ => false

/-- An actor renamed along an edge, if it is still there at the edge's end:
its process alive, its timer yet to fire, or its process ended. -/
def renameActor (edge : Edge) : Actor → Option Actor
  | .own processId => (Kernel.lookup processId edge.rename).map .own
  | .handle processId => (Kernel.lookup processId edge.rename).map .handle
  | .unpark processId => (Kernel.lookup processId edge.rename).map .unpark
  | .commit => some .commit
  | actor => Kernel.lookup actor edge.renamed

/-- A node of the product of the closure graph with a process's name: the
actors able to step at its key, and its edges, those along which the process
does not do what the product follows (`Certificate.verify`), and is a node at
their end, each with its target node and the edge. -/
structure Node where
  able : List Actor
  edges : List (Nat × Edge)

/-- For each key, by number, and each process that is a node there, a rank,
which no edge of the product increases, and the actors the process's node
starves: able there, taken along no edge to a node of the same rank, and
renamed along each such edge into those its target starves. A path that keeps
to nodes of one rank from some node on, as every infinite path does, never
takes those of that node, though they stay able at every node it passes. -/
structure Certificate where
  entries : Array (List (PID × Nat × List Actor))

/-- Whether a certificate holds of the keys of a closure graph, each with its
configuration, the actors able there and its edges, for the product whose nodes
are the processes alive at a key that `nodes` picks there: the clients, alive,
or the processes in a turn of their loop they started with a state their law's
`infinitely_often` predicates rejects (`Lynx.Concurrent.Kernel.Config.lapsed`). Each
node has an entry, whose starved actors are able at its key, and along each
edge whose end the process is a node at, unless the process is among those the
edge `skips` (those that start their next turn along it, or start it with a
state the predicate accepts), the rank does not increase, and when it stays,
the process's node starves some actor, none taken along the edge, each renamed
into those its node at the end starves. -/
def Certificate.verify (nodes : Config Term → PID → Bool) (skips : Edge → List PID)
    (keys : List (Config Term × List Actor × List Edge)) (certificate : Certificate) : Bool :=
  Kernel.all (Kernel.zipIdx keys) fun ((config, able, edges), index) =>
    let entries := certificate.entries.getD index []
    Kernel.all (pidsOf config) (fun client => !nodes config client || (Kernel.lookup client entries).isSome) &&
    Kernel.all entries fun (client, rank, starved) =>
      Kernel.all starved (fun actor => Kernel.contains able actor) &&
      Kernel.all edges fun edge =>
        Kernel.contains (skips edge) client ||
        match Kernel.lookup client edge.rename with
        | none => true
        | some client' =>
          match Kernel.lookup client' (certificate.entries.getD edge.target []) with
          | none => true
          | some (rank', starved') =>
            decide (rank' ≤ rank) && (rank' != rank || (!starved.isEmpty &&
              Kernel.all starved fun actor => !takes edge.actors actor &&
                match renameActor edge actor with
                | some renamed => Kernel.contains starved' renamed
                | none => false))

/-- For each key, by number, a rank, which no edge increases, and the actors
it starves: able there, taken along no edge to a key of the same rank, and
renamed along each such edge into those its target starves. An edge to a key
of the same rank that leaves a key whose configuration is not settled
(`Lynx.Concurrent.Kernel.Config.settled`), or along which a process starts its next
turn with a state that has not settled (`Edge.unsettled`), leaves a key that
starves some actor. A path that takes such edges again and again keeps, from
some key on, to keys of one rank, and never takes the actors one of them
starves, though they stay able at every key it passes: no fair path does. -/
structure SettleCertificate where
  entries : Array (Nat × List Actor)

/-- The rank of a key, by number, and the actors it starves. -/
def SettleCertificate.entry (certificate : SettleCertificate) (index : Nat) : Nat × List Actor :=
  certificate.entries.getD index (0, [])

/-- Whether a settle certificate holds of the keys of a closure graph, each
with its configuration, the actors able there and its edges: the actors each
key starves are able there, and along each edge the rank does not increase,
and when it stays, the key starves some actor if its configuration is not
settled or a process starts its next turn along the edge with a state that has
not, and none of the actors it starves is taken along the edge, each renamed
into those the edge's target starves. -/
def SettleCertificate.verify (keys : List (Config Term × List Actor × List Edge))
    (certificate : SettleCertificate) : Bool :=
  Kernel.all (Kernel.zipIdx keys) fun ((config, able, edges), index) =>
    Kernel.all (certificate.entry index).2 (fun actor => Kernel.contains able actor) &&
    Kernel.all edges fun edge =>
      decide ((certificate.entry edge.target).1 ≤ (certificate.entry index).1) &&
      ((certificate.entry edge.target).1 != (certificate.entry index).1 ||
        ((!edge.unsettled && config.settled || !(certificate.entry index).2.isEmpty) &&
          Kernel.all (certificate.entry index).2 fun actor => !takes edge.actors actor &&
            match renameActor edge actor with
            | some renamed => Kernel.contains (certificate.entry edge.target).2 renamed
            | none => false))

/-! ### Finding a certificate -/

/-- Tarjan's search for strongly connected components, without recursion:
each node's visit number, from one, or zero before it is visited, its lowest
link, whether it is on the stack, the stack, and the component of each node,
numbered as found, so that no edge leads to a component found later. -/
structure Tarjan where
  index : Array Nat
  low : Array Nat
  onStack : Array Bool
  stack : List Nat
  component : Array Nat
  next : Nat := 1
  components : Nat := 0

/-- Visit a node. -/
def Tarjan.start (search : Tarjan) (node : Nat) : Tarjan :=
  { search with index := search.index.set! node search.next, low := search.low.set! node search.next
                onStack := search.onStack.set! node true, stack := node :: search.stack, next := search.next + 1 }

/-- Pop the stack down to a node, the root of a component, into a new component. -/
def Tarjan.pop (search : Tarjan) (root : Nat) : Tarjan :=
  let rec go (search : Tarjan) : List Nat → Tarjan
    | [] => { search with stack := [] }
    | node :: rest =>
      let search := { search with onStack := search.onStack.set! node false
                                  component := search.component.set! node search.components }
      if node == root then { search with stack := rest } else go search rest
  let search := go search search.stack
  { search with components := search.components + 1 }

/-- Run the search from the frames left, each a node and the position of its next edge. -/
def Tarjan.run (successors : Array (Array Nat)) : Nat → Tarjan → List (Nat × Nat) → Tarjan
  | 0, search, _ => search
  | _, search, [] => search
  | fuel + 1, search, (node, position) :: frames =>
    let out := successors.getD node #[]
    if position < out.size then
      let target := out.getD position 0
      let frames := (node, position + 1) :: frames
      if search.index.getD target 0 == 0 then run successors fuel (search.start target) ((target, 0) :: frames)
      else if search.onStack.getD target false then
        run successors fuel { search with low := search.low.set! node (min (search.low.getD node 0)
          (search.index.getD target 0)) } frames
      else run successors fuel search frames
    else
      let search := if search.low.getD node 0 == search.index.getD node 0 then search.pop node else search
      match frames with
      | (parent, _) :: _ =>
        run successors fuel { search with low := search.low.set! parent (min (search.low.getD parent 0)
          (search.low.getD node 0)) } frames
      | [] => run successors fuel search frames

/-- The component of each node of a graph, numbered so that no edge leads to
a component numbered higher. -/
def components (successors : Array (Array Nat)) : Array Nat :=
  let size := successors.size
  let fuel := 2 * (size + successors.foldl (· + ·.size) 0) + 2
  let initial : Tarjan := { index := Array.replicate size 0, low := Array.replicate size 0
                            onStack := Array.replicate size false, stack := [], component := Array.replicate size 0 }
  ((List.range size).foldl (fun search node =>
    if search.index.getD node 0 == 0 then Tarjan.run successors fuel (search.start node) [(node, 0)] else search)
    initial).component

/-- The greatest sets of actors the nodes starve, given the rank of each:
start from those able and taken along no edge to a node of the same rank, and
drop, until none is dropped, those an edge to a node of the same rank does not
rename into those its target starves. -/
def starvedSets (nodes : Array Node) (rank : Array Nat) : Array (List Actor) :=
  let internal := fun (index : Nat) (node : Node) =>
    node.edges.filter fun (target, _) => rank.getD target 0 == rank.getD index 0
  let initial := nodes.mapIdx fun index node =>
    let edges := internal index node
    if edges.isEmpty then [] else
    node.able.filter fun actor => edges.all fun (_, edge) => !takes edge.actors actor
  let rec shrink : Nat → Array (List Actor) → Array (List Actor)
    | 0, starved => starved
    | fuel + 1, starved =>
      let next := nodes.mapIdx fun index node =>
        (starved.getD index []).filter fun actor => (internal index node).all fun (target, edge) =>
          match renameActor edge actor with
          | some renamed => (starved.getD target []).contains renamed
          | none => false
      if next.foldl (· + ·.length) 0 == starved.foldl (· + ·.length) 0 then next else shrink fuel next
  shrink (initial.foldl (· + ·.length) 0 + 1) initial

/-- What the progress check found: how many keys and edges the closure graph
has, and how many nodes, edges and components with an edge inside them its
product with the clients' names has. -/
public structure ProgressStats where
  keys : Nat
  edges : Nat
  nodes : Nat
  productEdges : Nat
  components : Nat
deriving Repr

/-- The verdict of the progress check: every client progresses, a client
starves in a component of the product graph, given by its keys' numbers,
the first the one where the client has the name given, a process may stay in
a component of the product graph with its name where it is in a turn it
started with a state the `obligation`-th of its law's `infinitely_often`
predicates rejects, given likewise, a fair path may be
again and again where a process is in a turn it started with a state that has
not settled, in a component of the closure graph given by its keys' numbers,
the first a key that is not settled or that an edge where a process starts
such a turn leaves, or the closure search did not close, or the certificate
found does not hold. -/
public inductive Verdict where
  | progresses (stats : ProgressStats)
  | starves (stats : ProgressStats) (client : PID) (keys : List Nat)
  | unsettles (stats : ProgressStats) (keys : List Nat)
  | lapses (stats : ProgressStats) (processId : PID) (obligation : Nat) (keys : List Nat)
  | unexplored
  | uncertified
deriving Repr

/-- The product of the closure graph's keys, numbered, and their edges, with
the names of the processes `isNode` picks at them (`Certificate.verify`), each
key's given in order by `candidates`, and its verdict, by `fails` when a
process may stay in one of its components. -/
def productVerdict (candidates : Config Term → List PID) (isNode : Config Term → PID → Bool)
    (skips : Edge → List PID) (fails : ProgressStats → PID → List Nat → Verdict)
    (keys : Array (Config Term × List Actor × List Edge)) : Verdict :=
  -- The nodes: each key with each process that is a node at it.
  let pairs : Array (Nat × PID) := (keys.mapIdx fun index (config, _, _) =>
      (candidates config).map (index, ·)).foldl (· ++ ·.toArray) #[]
  let numbers : Std.HashMap (Nat × PID) Nat := pairs.foldl (init := {}) fun numbers pair =>
    numbers.insert pair numbers.size
  let nodes : Array Node := pairs.map fun (index, client) =>
    let (able, edges) := match keys[index]? with
      | some (_, able, edges) => (able, edges)
      | none => ([], [])
    { able
      edges := edges.filterMap fun edge =>
        if (skips edge).contains client then none else
        (edge.rename.lookup client).bind fun renamed =>
          (numbers.get? (edge.target, renamed)).map (·, edge) }
  let rank := components (nodes.map fun node => (node.edges.map (·.1)).toArray)
  let starved := starvedSets nodes rank
  let inside := fun (index : Nat) (node : Node) => node.edges.any fun (target, _) => rank.getD target 0 == rank.getD index 0
  let stats : ProgressStats :=
    { keys := keys.size, edges := keys.foldl (· + ·.2.2.length) 0, nodes := nodes.size
      productEdges := nodes.foldl (· + ·.edges.length) 0
      components := ((List.range nodes.size).filter fun index =>
        inside index (nodes.getD index ⟨[], []⟩)).foldl (fun found index =>
          if found.contains (rank.getD index 0) then found else rank.getD index 0 :: found) [] |>.length }
  match (List.range nodes.size).find? fun index =>
      inside index (nodes.getD index ⟨[], []⟩) && (starved.getD index []).isEmpty with
  | some index =>
    let component := rank.getD index 0
    let keysOf := ((List.range nodes.size).filter (rank.getD · 0 == component)).map fun node =>
      (pairs.getD node (0, [])).1
    -- The key the process is named at first.
    fails stats (pairs.getD index (0, [])).2 (keysOf.foldl (fun found key =>
      if found.contains key then found else found ++ [key]) [(pairs.getD index (0, [])).1])
  | none =>
    let entries := (List.range nodes.size).foldl (init := Array.replicate keys.size []) fun entries index =>
      let (key, client) := pairs.getD index (0, [])
      entries.modify key (· ++ [(client, rank.getD index 0, starved.getD index [])])
    if Certificate.verify isNode skips keys.toList ⟨entries⟩ then .progresses stats else .uncertified

/-- Whether no fair path is, again and again, where a process is in a turn it
started with a state that has not settled, given what the progress check found:
such a path stays, from some point on, in one strongly connected component of
the graph, taking again and again an edge inside it that leaves a key whose
configuration is not settled (`Lynx.Concurrent.Kernel.Config.settled`), or along which a
process starts such a turn (`Edge.unsettled`). No fair path stays in a
component that has an actor able at each of its keys and taken along none of
its edges, named at each key as the edges rename it, as for the progress of
clients (`starvedSets`), so the check reports a component with such an edge
leaving a key that starves no actor, and otherwise gives a certificate
(`SettleCertificate`). -/
def settleVerdict (stats : ProgressStats) (keys : Array (Config Term × List Actor × List Edge)) : Verdict :=
  let nodes : Array Node := keys.map fun (_, able, edges) =>
    { able, edges := edges.map fun edge => (edge.target, edge) }
  let rank := components (nodes.map fun node => (node.edges.map (·.1)).toArray)
  let starved := starvedSets nodes rank
  let unsettledInside := fun (index : Nat) => match keys[index]? with
    | some (config, _, edges) =>
      edges.any fun edge => (edge.unsettled || !config.settled) && rank.getD edge.target 0 == rank.getD index 0
    | none => false
  match (List.range nodes.size).find? fun index => unsettledInside index && (starved.getD index []).isEmpty with
  | some index =>
    let component := rank.getD index 0
    .unsettles stats (index :: (List.range nodes.size).filter fun key => key != index && rank.getD key 0 == component)
  | none =>
    let certificate : SettleCertificate :=
      ⟨(List.range keys.size).toArray.map fun index => (rank.getD index 0, starved.getD index [])⟩
    if certificate.verify keys.toList then .progresses stats else .uncertified

/-- The nodes of the product with the names of clients: each client of
`clients` where it is alive. -/
def clientNodes (clients : List PID) (_ : Config Term) (client : PID) : Bool := Kernel.contains clients client

/-- The nodes of the product with the names of processes in turns of their
loop they started with a state the `obligation`-th of their law's
`infinitely_often` predicates rejects (`Lynx.Concurrent.Kernel.Config.lapsed`). -/
def lapsedNodes (obligation : Nat) (config : Config Term) (processId : PID) : Bool :=
  config.lapsed processId obligation

/-- The product of the closure graph with the names of its clients
(`productVerdict`), each a node where it is alive, skipping edges along which it
starts its next turn: whether every client of `clients` progresses. -/
def clientVerdict (clients : List PID) (keys : Array (Config Term × List Actor × List Edge)) : Verdict :=
  productVerdict (fun config => clients.filter fun client => (pidsOf config).contains client)
    (clientNodes clients) Edge.iterates .starves keys

/-- How many verdicts of `infinitely_often` predicates the argument a task's
loop started its turn with holds. -/
def loopObligations (task : Task Term) : Nat :=
  match task.loop.argument with
  | some argument => verdictCount argument
  | none => 0

/-- The most verdicts of `infinitely_often` predicates the argument of a
process of a configuration holds (`loopObligations`). -/
def configObligations (config : Config Term) : Nat :=
  config.tasks.foldr (fun entry most => max (loopObligations entry.2) most) 0

/-- The most verdicts of `infinitely_often` predicates the argument of a
process of the keys' configurations holds (`configObligations`): no process is
in a turn it started with a state a predicate at a later position rejects. -/
def obligationsOf (keys : Array (Config Term × List Actor × List Edge)) : Nat :=
  keys.toList.foldr (fun entry most => max (configObligations entry.1) most) 0

/-- Whether no process stays, in a fair path, from some point on, in turns of
its loop it started with a state the `obligation`-th of its law's
`infinitely_often` predicates rejects (`Lynx.Concurrent.Kernel.Config.lapsed`), given
what the progress check found: such a path stays, from some point on, in one
strongly connected component of the product of the closure graph with the
process's name, whose nodes are where it is in such a turn, and whose edges do
not start its next turn with a state the predicate accepts (`Edge.recursAt`), as
for the progress of clients. -/
def recurVerdictAt (obligation : Nat) (stats : ProgressStats) (keys : Array (Config Term × List Actor × List Edge)) :
    Verdict :=
  match productVerdict (fun config => (pidsOf config).filter (lapsedNodes obligation config))
      (lapsedNodes obligation) (Edge.recursAt · obligation)
      (fun stats processId keys => .lapses stats processId obligation keys) keys with
  | .progresses _ => .progresses stats
  | verdict => verdict

/-- `recurVerdictAt` for each position of `obligations`, in order, until one
does not progress. -/
def recurVerdicts (stats : ProgressStats) (keys : Array (Config Term × List Actor × List Edge)) :
    List Nat → Verdict
  | [] => .progresses stats
  | obligation :: rest =>
    match recurVerdictAt obligation stats keys with
    | .progresses _ => recurVerdicts stats keys rest
    | verdict => verdict

/-- Whether no process stays, in a fair path, from some point on, in turns of
its loop it started with a state one of its law's `infinitely_often` predicates
rejects (`recurVerdictAt`), each apart, up to the most a process of the keys
has (`obligationsOf`). -/
def recurVerdict (stats : ProgressStats) (keys : Array (Config Term × List Actor × List Edge)) : Verdict :=
  recurVerdicts stats keys (List.range (obligationsOf keys))

/-- The verdict of the progress check from the keys of the closure graph:
whether every client of `clients` progresses (`clientVerdict`), with `settle`,
whether no fair path is again and again where a process is in a turn it started
with a state that has not settled (`settleVerdict`), and with `recur`, whether
no process stays in turns it started with a state one of its law's
`infinitely_often` predicates rejects (`recurVerdict`). -/
def verdictOf (clients : List PID) (settle recur : Bool) (keys : Array (Config Term × List Actor × List Edge)) :
    Verdict :=
  match clientVerdict clients keys with
  | .progresses stats =>
    match if settle then settleVerdict stats keys else .progresses stats with
    | .progresses stats => if recur then recurVerdict stats keys else .progresses stats
    | verdict => verdict
  | verdict => verdict

/-- Whether every client of `clients` progresses in every fair path of a
program (`Lynx.Concurrent.Kernel.Path.Fair`), over its closure graph, as `closed`
explores it from where `withStart` starts it, finding at most `budget` keys:
its verdict. It takes forced steps alone, unless `reduce` is off, when it
explores every step of every key, as the audit of the reduction compares. Its
verdict taking them alone is proven sound (`progressChecked`). -/
public def progressCheck (computation : Result Term) (accept : Config Term → Bool) (budget : Nat)
    (clients : List PID) (time : Nat → Nat := fun _ => 0) (stuck : Config Term → Bool := fun _ => true)
    (groups : List (List Nat) := []) (settle recur : Bool := false) (reduce : Bool := true) : Verdict :=
  withStart computation time groups reduce .unexplored
    (fun checked verdict => if checked then verdict else .unexplored)
    fun elapsed roots fixed start =>
      match explore elapsed roots fixed accept stuck budget (budget + 1) [start]
          (({} : Std.HashMap Canonical.Key Nat).insert start 0) with
      | some seen =>
        let ordered := seen.fold (init := Array.replicate seen.size none) fun ordered key index =>
          ordered.set! index (some key)
        -- Each key is where its number says, as the proof of the check needs.
        let numbered := seen.fold (init := true) fun numbered key index =>
          numbered && match ordered[index]? with
            | some (some key') => decide (key' = key)
            | _ => false
        match ordered.toList.mapM fun key => key.bind (edgesOf elapsed roots fixed seen) with
        | some keys => if numbered then verdictOf clients settle recur keys.toArray else .unexplored
        | none => .unexplored
      | none => .unexplored

/-- Whether the progress check finds that every client of `clients`
progresses (`progressCheck`), which proves that the closure search closes
over the program's runs, and that every client progresses in every fair path
(`Lynx.Servers.progressing_of_closed`), and, with `settle`, that every fair
path is, from some point on, where every process in a turn of its loop started
it with a state that has settled, and, with `recur`, that no process stays in
turns it started with a state one of its law's `infinitely_often` predicates
rejects (`Lynx.Servers.settling_of_closed`). -/
public def progressChecked (computation : Result Term) (accept : Config Term → Bool) (budget : Nat)
    (clients : List PID) (time : Nat → Nat := fun _ => 0) (stuck : Config Term → Bool := fun _ => true)
    (groups : List (List Nat) := []) (settle recur : Bool := false) : Bool :=
  match progressCheck computation accept budget clients time stuck groups settle recur with
  | .progresses _ => true
  | _ => false

end Lynx.Concurrent.Kernel.Closure
