module

import LynxTest.Concurrent.Progress.Common
import all Lynx.Concurrent.Closure.Progress
import Lynx.Modules.Erlang.erlang
-- The checks run the runtime in the interpreter, which needs its compiled code.
meta import LynxTest.Concurrent.Progress.Common
meta import all Lynx.Concurrent.Closure.Progress
meta import Lynx.Modules.Erlang.erlang

/-! The progress check over laws whose clients take any number of turns: every
client ends or starts its next turn from any point of every fair path. Three
lockers are checked in `LynxTest.Concurrent.Progress.Fifo` and
`LynxTest.Concurrent.Progress.Lifo`. -/

namespace LynxTest.Concurrent.Progress
open Lynx Lynx.Concurrent Lynx.Servers Lynx.Concurrent.Closure Erlang.erlang

/-! ### The certificate -/

/-- A process that ended. -/
private def ended : Concurrent.Task Term := ⟨(.ok Term.nil : Result Term), fun _ => none, none, .top⟩

/-- A key where the client `[1]` is alive and `[1]`'s own steps and handling
are able, with an edge to the key at `target`, along which `actors` step, and
which renames `[1]` to itself. -/
private def loop (actors : List Actor) (target : Nat := 0) (iterates : List PID := []) :
    Config Term × List Actor × List Edge :=
  (.running {} [([1], ended)] none false, [.own [1], .handle [1]], [⟨target, actors, iterates, [([1], [1])]⟩])

/-- A key where nothing is alive, without edges. -/
private def empty : Config Term × List Actor × List Edge := (.running {} [] none false, [], [])

-- A client's node on a cycle starves an actor able there and taken along none of its edges.
#guard Certificate.verify [[1]] [loop []] ⟨#[[([1], 0, [.own [1]])]]⟩
-- Only actors able there.
#guard !Certificate.verify [[1]] [loop []] ⟨#[[([1], 0, [.own [2]])]]⟩
-- Not one taken along an edge, nor a process's own steps along an edge where it handles a signal.
#guard !Certificate.verify [[1]] [loop [.own [1]]] ⟨#[[([1], 0, [.own [1]])]]⟩
#guard Certificate.verify [[1]] [loop [.own [1]]] ⟨#[[([1], 0, [.handle [1]])]]⟩
#guard !Certificate.verify [[1]] [loop [.handle [1]]] ⟨#[[([1], 0, [.own [1]])]]⟩
-- A node on a cycle starves some actor.
#guard !Certificate.verify [[1]] [loop []] ⟨#[[([1], 0, [])]]⟩
-- Unless the client starts its next turn along the edge.
#guard Certificate.verify [[1]] [loop [] 0 [[1]]] ⟨#[[([1], 0, [])]]⟩
-- Every client alive has an entry, but other processes need none.
#guard !Certificate.verify [[1]] [loop []] ⟨#[[]]⟩
#guard Certificate.verify [[2]] [loop []] ⟨#[[]]⟩
-- Edges keep or lower ranks, and those to a lower rank need not keep actors.
#guard Certificate.verify [[1]] [loop [] 1, loop [] 1] ⟨#[[([1], 1, [])], [([1], 0, [.own [1]])]]⟩
#guard !Certificate.verify [[1]] [loop [] 1, loop [] 1] ⟨#[[([1], 0, [])], [([1], 1, [.own [1]])]]⟩
-- An edge to a key where the client is not alive is not one of the product.
#guard Certificate.verify [[1]] [loop [] 1, empty] ⟨#[[([1], 0, [])], []]⟩
-- An actor whose process an edge does not rename is not kept.
#guard !Certificate.verify [[1]] [(.running {} [([1], ended), ([2], ended)] none false, [.own [2]],
  [⟨0, [], [], [([1], [1])]⟩])] ⟨#[[([1], 0, [.own [2]])]]⟩

/-! ### Locks -/

-- With two lockers, at most one waits, so a lock granted to the latest caller
-- to ask for it is the same.
/-- info: Lynx.Concurrent.Closure.Verdict.progresses
  { keys := 2964, edges := 7203, nodes := 5624, productEdges := 13216, components := 23 } -/
#guard_msgs in #eval progress [fifo] lockers 2

/-! ### A server that never replies -/

/-- A server that defers its reply to every call and retries it forever,
sending itself `{retry, From}`, without ever replying, while it still handles
other messages. -/
private def retrying : GenServer.Callbacks :=
  { «init/1» := some fun _ => pure (ok .nil)
    «handle_call/3» := some fun _ caller state => do
      let me ← «self/0» deep
      let _ ← «send/2» deep me (.tuple #[.atom "retry", caller])
      pure (.tuple #[.atom "noreply", state])
    «handle_info/2» := some fun message state => do
      let me ← «self/0» deep
      let _ ← «send/2» deep me message
      pure (.tuple #[.atom "noreply", state]) }

/-- Callers that call the server on each turn. -/
private def callers : Role :=
  ⟨.atom "callers",
    { «init/2» := some fun servers _ => pure servers
      «turn/1» := some fun servers => do
        match servers with
        | .map [(_, server)] =>
          let _ ← Erlang.gen_server.«call/3» deep server (.atom "request") (.atom "infinity")
          pure (ok servers)
        | _ => pure (ok servers) }, .nil⟩

-- The caller waits forever while the server keeps retrying, in a fair path.
/-- info: Lynx.Concurrent.Closure.Verdict.starves
  { keys := 46, edges := 63, nodes := 32, productEdges := 42, components := 1 }
  [2]
  [39, 41, 42, 43, 44, 45] -/
#guard_msgs in #eval progress [⟨.atom "retrying", .atom "retrying", retrying, .nil⟩] callers 1

/-! ### Servers that reply -/

/-- A flipper, which replies to every call with its bit and flips it. -/
private def flipper : GenServer.Callbacks :=
  { «init/1» := some fun _ => pure (ok (.integer 0))
    «handle_call/3» := some fun _ _ bit => pure (match bit with
      | .integer n => .tuple #[.atom "reply", bit, .integer (1 - n)]
      | _ => .tuple #[.atom "noreply", bit]) }

/-- info: Lynx.Concurrent.Closure.Verdict.progresses
  { keys := 2883, edges := 7171, nodes := 5379, productEdges := 12732, components := 31 } -/
#guard_msgs in #eval progress [⟨.atom "flipper", .atom "flipper", flipper, .nil⟩] callers 2

/-- A server that sends itself a message whenever it handles one, forever, but
handles calls in the order they reach its mailbox, so it replies to each. -/
private def ticking : GenServer.Callbacks :=
  { «init/1» := some fun _ => do
      let me ← «self/0» deep
      let _ ← «send/2» deep me (.atom "tick")
      pure (ok .nil)
    «handle_call/3» := some fun _ _ state => pure (.tuple #[.atom "reply", .atom "ok", state])
    «handle_info/2» := some fun message state => do
      let me ← «self/0» deep
      let _ ← «send/2» deep me message
      pure (.tuple #[.atom "noreply", state]) }

/-- info: Lynx.Concurrent.Closure.Verdict.progresses
  { keys := 5397, edges := 16196, nodes := 9930, productEdges := 28625, components := 441 } -/
#guard_msgs in #eval progress [⟨.atom "ticking", .atom "ticking", ticking, .nil⟩] callers 2

/-- A server that stops, normally, as it replies to the first call. The callers
calling it after that exit, so they make progress, but the law's runs are not
safe (`Lynx.Servers.safe`), as a server stopped, so the search accepting only
safe configurations does not close. -/
private def stopping : GenServer.Callbacks :=
  { «init/1» := some fun _ => pure (ok .nil)
    «handle_call/3» := some fun _ _ state => pure (.tuple #[.atom "stop", .atom "normal", .atom "ok", state]) }

/-- info: Lynx.Concurrent.Closure.Verdict.progresses
  { keys := 898, edges := 2049, nodes := 1559, productEdges := 3419, components := 0 } -/
#guard_msgs in #eval progress [⟨.atom "stopping", .atom "stopping", stopping, .nil⟩] callers 2 (safely := false)

/-- info: Lynx.Concurrent.Closure.Verdict.unexplored -/
#guard_msgs in #eval progress [⟨.atom "stopping", .atom "stopping", stopping, .nil⟩] callers 2

/-! ### Clients waiting with a timeout -/

/-- Clients that wait on each turn for a message that never comes, until their
receive times out: timing out stays able until they take it. -/
private def waiters : Role :=
  ⟨.atom "waiters",
    { «init/2» := some fun _ _ => pure .nil
      «turn/1» := some fun state => .receive .finite (fun _ _ _ => (none : Option Unit)) fun _ => pure (ok state) },
    .nil⟩

/-- info: Lynx.Concurrent.Closure.Verdict.progresses
  { keys := 120, edges := 255, nodes := 208, productEdges := 383, components := 13 } -/
#guard_msgs in #eval progress [] waiters 2

/-- Clients that start a timer to themselves on each turn and wait for its
message. A timer firing is not an actor the check counts as able, so a fair
path where it never fires is not ruled out, and the check reports a client
starving that never does. -/
private def sleepers : Role :=
  ⟨.atom "sleepers",
    { «init/2» := some fun _ _ => pure .nil
      «turn/1» := some fun state => do
        let me ← «self/0» deep
        let _ ← «send_after/3» deep (.integer 10) me (.atom "wake")
        .receive .infinity (fun _ _ message => if message == .atom "wake" then some () else none) fun _ =>
          pure (ok state) },
    .nil⟩

/-- info: Lynx.Concurrent.Closure.Verdict.starves
  { keys := 276, edges := 575, nodes := 504, productEdges := 959, components := 21 }
  [1]
  [129, 136, 159, 171, 184, 199, 206, 223] -/
#guard_msgs in #eval progress [] sleepers 2

/-- Clients whose turns do nothing: one can take turns forever while the other
is never scheduled, but no fair path does. -/
private def idlers : Role :=
  ⟨.atom "idlers", { «init/2» := some fun _ _ => pure .nil, «turn/1» := some fun state => pure (ok state) }, .nil⟩

/-- info: Lynx.Concurrent.Closure.Verdict.progresses
  { keys := 91, edges := 195, nodes := 154, productEdges := 279, components := 11 } -/
#guard_msgs in #eval progress [] idlers 2

end LynxTest.Concurrent.Progress
