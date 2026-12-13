module

public import Lynx.Concurrent.Closure.Core
public import Lynx.Concurrent.Fair
import all Lynx.Concurrent.Closure.Core
import all Lynx.Concurrent.Canonical
import all Lynx.Concurrent.Memo
import Std.Data.HashMap

/-! Progress of clients over the closure graph: whether every client, in every
fair path (`Lynx.Concurrent.Path.Fair`), ends or starts its next turn from any
point on.

The closure search (`explore`) finds keys whose configurations every run
reaches up to renaming. Each key has edges, one for each successor `visit`
follows: the step it takes alone, or every step, each followed by the forced
steps of its chain (`chain`). An edge records the actors of those steps
(`Lynx.Concurrent.Event.actor`), the processes that started their next turn,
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

Only a process's own steps and its handling of signals count as able. The
closure graph takes forced steps earlier than a run may, and these two are
the actors that stay able in the run until it takes those steps too
(`takes`). Leaving the others out only makes the check report more. The
verdict comes with a certificate (`Certificate`), which a small check of its
own accepts (`Certificate.verify`). -/

namespace Lynx.Concurrent.Closure

-- Keys compare and hash terms as written.
attribute [local instance] Lynx.Term.decEqWritten Lynx.Term.hashableWritten
attribute [local instance high] Kernel.pidBEq

open Lynx

/-! ### Edges of the closure graph -/

/-- A step of the closure graph, from a key to the key at `target`, by
`visit`'s numbering: the actors of its steps, in the source key's names, the
processes alive at its end that started their next turn along it
(`Lynx.Concurrent.Event.iterates`), and, for each process alive
at its end, its name in the source key and in the target key. -/
structure Edge where
  target : Nat
  actors : List Actor
  iterates : List PID
  rename : List (PID × PID)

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

/-- The key of a configuration, as `keyOfAny` gives it, with the renaming of
its names into the configuration's: the expansion of its canonical key, after
the swaps that made it one with the keys it was renamed to undone. -/
def namedKey (fixed : Fixed) (config : Config Term) (hist : Hist) : Option (Canonical.Key × (PID → PID)) :=
  match config with
  | .running state tasks finished exhausted =>
    let memo := Canonical.Key.ofMemo (MemoKey.of state tasks hist finished exhausted)
    match Canonical.canonicalPoints memo fixed.counts with
    | some (canonicalKey, counts, numbers) =>
      if keyGuards counts numbers fixed.counts canonicalKey then
        let expansion := Canonical.expansion counts numbers
        match symmetric fixed.groups canonicalKey with
        | none => some (canonicalKey, expansion.name)
        | some (swaps, swapped) =>
          if swapGuards fixed swaps expansion swapped then
            some (swapped, ((swapsRenaming fixed.groups swaps.reverse).comp expansion).name)
          else none
      else none
    | none => none
  | .start .. => none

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
  match chainTrace fixed chainSteps (stepped config hist step fixed.fresh) [] with
  | none => none
  | some (latest, last, lastHist) =>
    match namedKey fixed last lastHist with
    | none => none
    | some (key, back) =>
      let endKey := sortTasks key
      match seen.get? endKey with
      | none => none
      | some target =>
        let rename := key.tasks.map fun (processId, _) => (back processId, processId)
        if !samePids (rename.map (·.1)) (pidsOf last) then none else
        let events := step.2.1 :: latest.reverse
        some ({ target, actors := events.map Event.actor, iterates := (pidsOf last).filter fun processId => events.any (·.iterates processId), rename }, endKey)

/-- The actors that count as able to step among a configuration's steps: a
process's own steps, choices and timing out included, and its handling of
signals. -/
def able (tagged : List (Key × Event × Config Term × Bool)) : List Actor :=
  tagged.foldl (fun found (key, _, _, _) =>
    let actor : Option Actor := match key with
      | .own processId | .choose processId _ => some (.own processId)
      | .handle processId => some (.handle processId)
      | _ => none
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
    match tagged.find? (forcedPick.pickable config hist) with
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
from then on it can time out wherever the graph can. This is what the
soundness of the check must prove of timing out. -/
def takes (actors : List Actor) (actor : Actor) : Bool :=
  Kernel.contains actors actor || match actor with
    | .own processId => Kernel.contains actors (.handle processId)
    | _ => false

/-- An actor renamed along an edge, if its process is alive at the edge's end.
Only the actors `able` counts are renamed. -/
def renameActor (rename : List (PID × PID)) : Actor → Option Actor
  | .own processId => (Kernel.lookup processId rename).map .own
  | .handle processId => (Kernel.lookup processId rename).map .handle
  | _ => none

/-- A node of the product of the closure graph with a client's name: the
actors able to step at its key, and its edges, those along which the client
does not start its next turn and is alive at their end, each with its target
node, its actors and its renaming. -/
structure Node where
  able : List Actor
  edges : List (Nat × List Actor × List (PID × PID))

/-- For each node, a rank, which no edge increases, and the actors it starves:
able there, taken along no edge to a node of the same rank, and renamed along
each such edge into those its target starves. A path that keeps to nodes of
one rank from some node on, as every infinite path does, never takes those of
that node, though they stay able at every node it passes. -/
structure Certificate where
  ranks : Array (Nat × List Actor)

/-- Whether a certificate holds of the nodes of a product graph: no edge
increases the rank, every node with an edge to one of the same rank starves
some actor, and the actors each node starves are able there, taken along no
edge to a node of the same rank, and renamed along each such edge into those
its target starves. -/
def Certificate.verify (nodes : List Node) (certificate : Certificate) : Bool :=
  nodes.length == certificate.ranks.size &&
  Kernel.all (Kernel.zipIdx nodes) fun (node, index) =>
    match certificate.ranks[index]? with
    | none => false
    | some (rank, starved) =>
      Kernel.all starved (fun actor => Kernel.contains node.able actor) &&
      Kernel.all node.edges (fun (target, actors, rename) =>
        match certificate.ranks[target]? with
        | none => false
        | some (rank', starved') =>
          decide (rank' ≤ rank) && (rank' != rank ||
            Kernel.all starved fun actor => !takes actors actor &&
              match renameActor rename actor with
              | some renamed => Kernel.contains starved' renamed
              | none => false)) &&
      (!Kernel.any node.edges (fun (target, _, _) => certificate.ranks[target]?.any (·.1 == rank)) ||
        !starved.isEmpty)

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
    node.edges.filter fun (target, _, _) => rank.getD target 0 == rank.getD index 0
  let initial := nodes.mapIdx fun index node =>
    let edges := internal index node
    if edges.isEmpty then [] else
    node.able.filter fun actor => edges.all fun (_, actors, _) => !takes actors actor
  let rec shrink : Nat → Array (List Actor) → Array (List Actor)
    | 0, starved => starved
    | fuel + 1, starved =>
      let next := nodes.mapIdx fun index node =>
        (starved.getD index []).filter fun actor => (internal index node).all fun (target, _, rename) =>
          match renameActor rename actor with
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
starves in a component of the product graph, given by its keys' numbers, or
the closure search did not close, or the certificate found does not hold. -/
public inductive Verdict where
  | progresses (stats : ProgressStats)
  | starves (stats : ProgressStats) (client : PID) (keys : List Nat)
  | unexplored
  | uncertified
deriving Repr

/-- The product of the closure graph's keys, numbered, and their edges, with
the clients' names, and its verdict. -/
def productVerdict (clients : List PID) (keys : Array (Config Term × List Actor × List Edge)) : Verdict :=
  -- The nodes: each key with each client alive in it.
  let pairs : Array (Nat × PID) := (keys.mapIdx fun index (config, _, _) =>
      (clients.filter fun client => (pidsOf config).contains client).map (index, ·)).foldl (· ++ ·.toArray) #[]
  let numbers : Std.HashMap (Nat × PID) Nat := pairs.foldl (init := {}) fun numbers pair =>
    numbers.insert pair numbers.size
  let nodes : Array Node := pairs.map fun (index, client) =>
    let (able, edges) := match keys[index]? with
      | some (_, able, edges) => (able, edges)
      | none => ([], [])
    { able
      edges := edges.filterMap fun edge =>
        if edge.iterates.contains client then none else
        (edge.rename.lookup client).bind fun renamed =>
          (numbers.get? (edge.target, renamed)).map (·, edge.actors, edge.rename) }
  let rank := components (nodes.map fun node => (node.edges.map (·.1)).toArray)
  let starved := starvedSets nodes rank
  let inside := fun (index : Nat) (node : Node) => node.edges.any fun (target, _, _) => rank.getD target 0 == rank.getD index 0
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
    .starves stats (pairs.getD index (0, [])).2 (keysOf.foldl (fun found key =>
      if found.contains key then found else found ++ [key]) [])
  | none =>
    let certificate : Certificate := ⟨(Array.range nodes.size).map fun index => (rank.getD index 0, starved.getD index [])⟩
    if certificate.verify nodes.toList then .progresses stats else .uncertified

/-- Whether every client of `clients` progresses in every fair path of a
program (`Lynx.Concurrent.Path.Fair`), over its closure graph, as `closed`
explores it from where `withStart` starts it, finding at most `budget` keys:
its verdict. -/
public def progressCheck (computation : Result Term) (accept : Config Term → Bool) (budget : Nat)
    (clients : List PID) (time : Nat → Nat := fun _ => 0) (stuck : Config Term → Bool := fun _ => true)
    (groups : List (List Nat) := []) : Verdict :=
  withStart computation time groups .unexplored (fun checked verdict => if checked then verdict else .unexplored)
    fun elapsed roots fixed start =>
      match explore elapsed roots fixed accept stuck budget (budget + 1) [start]
          (({} : Std.HashMap Canonical.Key Nat).insert start 0) with
      | some seen =>
        let ordered := seen.fold (init := Array.replicate seen.size none) fun ordered key index =>
          ordered.set! index (some key)
        match ordered.toList.mapM fun key => key.bind (edgesOf elapsed roots fixed seen) with
        | some keys => productVerdict clients keys.toArray
        | none => .unexplored
      | none => .unexplored

end Lynx.Concurrent.Closure
