module

import LynxTest.Concurrent.Progress.Common
import all Lynx.Concurrent.Closure.Progress
import Lynx.Modules.Erlang.erlang
import Lynx.Modules.Erlang.persistent_term
-- The checks run the runtime in the interpreter, which needs its compiled code.
meta import LynxTest.Concurrent.Progress.Common
meta import all Lynx.Concurrent.Closure.Progress
meta import Lynx.Modules.Erlang.erlang
meta import Lynx.Modules.Erlang.persistent_term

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
  (.running {} [([1], ended)] none false, [.own [1], .handle [1]], [⟨target, actors, iterates, [([1], [1])], []⟩])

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
  [⟨0, [], [], [([1], [1])], []⟩])] ⟨#[[([1], 0, [.own [2]])]]⟩

/-- A key where the client `[1]` is alive and a timer and a process that ended
are able, with an edge to itself that renames them as `renamed` says. -/
private def timed (renamed : List (Actor × Actor)) : Config Term × List Actor × List Edge :=
  (.running {} [([1], ended)] none false, [.timer [1, 1], .ended [2], .commit], [⟨0, [], [], [([1], [1])], renamed⟩])

-- A timer and a process that ended are kept as the edge renames them, and only then.
#guard Certificate.verify [[1]] [timed [(.timer [1, 1], .timer [1, 1])]] ⟨#[[([1], 0, [.timer [1, 1]])]]⟩
#guard !Certificate.verify [[1]] [timed [(.timer [1, 1], .timer [1, 2])]] ⟨#[[([1], 0, [.timer [1, 1]])]]⟩
#guard !Certificate.verify [[1]] [timed []] ⟨#[[([1], 0, [.timer [1, 1]])]]⟩
#guard Certificate.verify [[1]] [timed [(.ended [2], .ended [2])]] ⟨#[[([1], 0, [.ended [2]])]]⟩
#guard !Certificate.verify [[1]] [timed [(.timer [1, 1], .timer [1, 1])]] ⟨#[[([1], 0, [.ended [2]])]]⟩
-- The staged persistent term update needs no renaming.
#guard Certificate.verify [[1]] [timed []] ⟨#[[([1], 0, [.commit])]]⟩

/-- A key where the client `[1]` and the process `[2]` are alive, and the
sending of a monitor signal `[2]` parked is able, with an edge to itself along
which `actors` step, and which renames processes as `rename` says. -/
private def parked (actors : List Actor) (rename : List (PID × PID) := [([1], [1]), ([2], [2])]) :
    Config Term × List Actor × List Edge :=
  (.running {} [([1], ended), ([2], ended)] none false, [.unpark [2]], [⟨0, actors, [], rename, []⟩])

-- The sending of a parked monitor signal is kept along an edge that renames its process, and that takes
-- neither its process's own steps nor its handling of signals, which the closure graph may take early.
#guard Certificate.verify [[1]] [parked []] ⟨#[[([1], 0, [.unpark [2]])]]⟩
#guard Certificate.verify [[1]] [parked [.own [1], .handle [1]]] ⟨#[[([1], 0, [.unpark [2]])]]⟩
#guard !Certificate.verify [[1]] [parked [.unpark [2]]] ⟨#[[([1], 0, [.unpark [2]])]]⟩
#guard !Certificate.verify [[1]] [parked [.own [2]]] ⟨#[[([1], 0, [.unpark [2]])]]⟩
#guard !Certificate.verify [[1]] [parked [.handle [2]]] ⟨#[[([1], 0, [.unpark [2]])]]⟩
#guard !Certificate.verify [[1]] [parked [] [([1], [1])]] ⟨#[[([1], 0, [.unpark [2]])]]⟩

/-! ### Locks -/

-- With two lockers, at most one waits, so a lock granted to the latest caller
-- to ask for it is the same.
/-- info: Lynx.Concurrent.Closure.Verdict.progresses
  { keys := 533, edges := 1014, nodes := 980, productEdges := 1763, components := 11 } -/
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
  { keys := 14, edges := 14, nodes := 8, productEdges := 8, components := 1 }
  [2]
  [11, 12, 13] -/
#guard_msgs in #eval progress [⟨.atom "retrying", .atom "retrying", retrying, .nil⟩] callers 1

/-- A server that defers its reply to every call until a timer fires, but
replaces the timer with a new one, canceling the old one, every time it handles
the `retry` it keeps sending itself, so it may never reply in a fair path:
each timer is canceled before it fires. Edges rename each timer only to
itself, so the timers of one key are not taken for those of the next. -/
private def rotating : GenServer.Callbacks :=
  let quietly : Term := .cons (.tuple #[.atom "info", .atom "false"]) .nil
  { «init/1» := some fun _ => pure (ok (.atom "nil"))
    «handle_call/3» := some fun _ caller _ => do
      let me ← «self/0» deep
      let timer ← «send_after/3» deep (.integer 10) me (.atom "tock")
      let _ ← «send/2» deep me (.atom "retry")
      pure (.tuple #[.atom "noreply", .tuple #[caller, timer]])
    «handle_info/2» := some fun message state => do
      let me ← «self/0» deep
      match message, state with
      | .atom "retry", .tuple ⟨[caller, old]⟩ =>
        let timer ← «send_after/3» deep (.integer 10) me (.atom "tock")
        let _ ← «cancel_timer/2» deep old quietly
        let _ ← «send/2» deep me (.atom "retry")
        pure (.tuple #[.atom "noreply", .tuple #[caller, timer]])
      | .atom "tock", .tuple ⟨[caller, old]⟩ =>
        let _ ← «cancel_timer/2» deep old quietly
        let _ ← GenServer.respond deep caller (.atom "ok")
        pure (.tuple #[.atom "noreply", .atom "nil"])
      | _, _ => pure (.tuple #[.atom "noreply", state]) }

/-- info: Lynx.Concurrent.Closure.Verdict.starves
  { keys := 443, edges := 800, nodes := 415, productEdges := 715, components := 2 }
  [2]
  [93, 108, 124, 143, 169] -/
#guard_msgs in #eval progress [⟨.atom "rotating", .atom "rotating", rotating, .nil⟩] callers 1

/-! ### Servers that reply -/

/-- A flipper, which replies to every call with its bit and flips it. -/
private def flipper : GenServer.Callbacks :=
  { «init/1» := some fun _ => pure (ok (.integer 0))
    «handle_call/3» := some fun _ _ bit => pure (match bit with
      | .integer n => .tuple #[.atom "reply", bit, .integer (1 - n)]
      | _ => .tuple #[.atom "noreply", bit]) }

/-- info: Lynx.Concurrent.Closure.Verdict.progresses
  { keys := 431, edges := 855, nodes := 767, productEdges := 1379, components := 13 } -/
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
  { keys := 706, edges := 1830, nodes := 1250, productEdges := 3036, components := 112 } -/
#guard_msgs in #eval progress [⟨.atom "ticking", .atom "ticking", ticking, .nil⟩] callers 2

/-- A server that stops, normally, as it replies to the first call. The callers
calling it after that exit, so they make progress, but the law's runs are not
safe (`Lynx.Servers.safe`), as a server stopped, so the search accepting only
safe configurations does not close. -/
private def stopping : GenServer.Callbacks :=
  { «init/1» := some fun _ => pure (ok .nil)
    «handle_call/3» := some fun _ _ state => pure (.tuple #[.atom "stop", .atom "normal", .atom "ok", state]) }

/-- info: Lynx.Concurrent.Closure.Verdict.progresses
  { keys := 322, edges := 679, nodes := 520, productEdges := 1020, components := 0 } -/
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
  { keys := 45, edges := 99, nodes := 70, productEdges := 129, components := 7 } -/
#guard_msgs in #eval progress [] waiters 2

/-- Clients that start a timer to themselves on each turn and wait for its
message: the timer firing stays able until it fires. -/
private def sleepers : Role :=
  ⟨.atom "sleepers",
    { «init/2» := some fun _ _ => pure .nil
      «turn/1» := some fun state => do
        let me ← «self/0» deep
        let _ ← «send_after/3» deep (.integer 10) me (.atom "wake")
        .receive .infinity (fun _ _ message => if message == .atom "wake" then some () else none) fun _ =>
          pure (ok state) },
    .nil⟩

/-- info: Lynx.Concurrent.Closure.Verdict.progresses
  { keys := 66, edges := 143, nodes := 108, productEdges := 203, components := 9 } -/
#guard_msgs in #eval progress [] sleepers 2

/-- Clients that spawn a process as they start, monitoring it, and wait on
their first turn for its `DOWN`, which the process sends once it ended, doing
nothing on later turns: the phases of a process that ended stay able until it
sends it. -/
private def watchers : Role :=
  ⟨.atom "watchers",
    { «init/2» := some fun _ _ => .schedule { monitor := true } (pure .nil) fun _ => pure (.atom "false")
      «turn/1» := some fun watched =>
        if watched == .atom "true" then pure (ok watched) else
        .receive .infinity (fun _ _ message => match message with
          | .tuple ⟨[.atom "DOWN", _, _, _, _]⟩ => some ()
          | _ => none) fun _ => pure (ok (.atom "true")) },
    .nil⟩

/-- info: Lynx.Concurrent.Closure.Verdict.progresses
  { keys := 190, edges := 559, nodes := 300, productEdges := 786, components := 15 } -/
#guard_msgs in #eval progress [] watchers 2

/-- Whether a message is a `DOWN`. -/
private def isDown : Term → Bool
  | .tuple ⟨[.atom "DOWN", _, _, _, _]⟩ => true
  | _ => false

/-- Clients that spawn a process that ends at once, and on their first turn
monitor it and wait for its `DOWN`, doing nothing on later turns. The monitor
signal waits until the client waits (`Lynx.Concurrent.Task.unparks`), and
sending it then stays able until it is sent, however many turns the other
client takes. -/
private def monitors : Role :=
  ⟨.atom "monitors",
    { «init/2» := some fun _ _ => .schedule {} (pure .nil) fun pid => pure (.pid pid)
      «turn/1» := some fun watched =>
        if watched == .atom "true" then pure (ok watched) else do
        let _ ← «monitor/2» deep (.atom "process") watched
        .receive .infinity (fun _ _ message => if isDown message then some () else none) fun _ =>
          pure (ok (.atom "true")) },
    .nil⟩

/-- info: Lynx.Concurrent.Closure.Verdict.progresses
  { keys := 253, edges := 643, nodes := 414, productEdges := 967, components := 18 } -/
#guard_msgs in #eval progress [] monitors 2

/-- A server that spawns a process that ends at once, and on each call monitors
it and replies once it handles its `DOWN`, but keeps sending itself a `tick`,
which it handles with a receive that times out at once. Its monitor signal
waits until it waits or sends itself a message with nothing queued, and each
turn of its loop starts with the `tick` handled and matching, so sending the
signal is never able throughout, and a fair path may never send it: the caller
waits forever. -/
private def watching : GenServer.Callbacks :=
  { «init/1» := some fun _ => .schedule {} (pure .nil) fun watched => do
      let me ← «self/0» deep
      let _ ← «send/2» deep me (.atom "tick")
      pure (ok (.tuple #[.pid watched, .atom "nil"]))
    «handle_call/3» := some fun _ caller state => match state with
      | .tuple ⟨[watched, _]⟩ => do
        let _ ← «monitor/2» deep (.atom "process") watched
        pure (.tuple #[.atom "noreply", .tuple #[watched, caller]])
      | _ => pure (.tuple #[.atom "noreply", state])
    «handle_info/2» := some fun message state => match state with
      | .tuple ⟨[watched, caller]⟩ =>
        if isDown message then do
          let _ ← GenServer.respond deep caller (.atom "ok")
          pure (.tuple #[.atom "noreply", .tuple #[watched, .atom "nil"]])
        else do
          let me ← «self/0» deep
          let _ ← «send/2» deep me message
          Result.receive .immediate (fun _ _ _ => (none : Option Unit)) fun _ =>
            pure (.tuple #[.atom "noreply", state])
      | _ => pure (.tuple #[.atom "noreply", state]) }

/-- info: Lynx.Concurrent.Closure.Verdict.starves
  { keys := 269, edges := 505, nodes := 223, productEdges := 394, components := 34 }
  [2]
  [110, 115, 120] -/
#guard_msgs in #eval progress [⟨.atom "watching", .atom "watching", watching, .nil⟩] callers 1

/-- Clients that store their pid as a persistent term on their first turn,
which waits until the update is visible, and do nothing on later ones: the
staged update becoming visible stays able until it does. -/
private def publishers : Role :=
  ⟨.atom "publishers",
    { «init/2» := some fun _ _ => pure (.atom "false")
      «turn/1» := some fun published => do
        if published == .atom "true" then pure (ok published) else
        let me ← «self/0» deep
        let _ ← Erlang.persistent_term.«put/2» deep (.atom "key") me
        pure (ok (.atom "true")) },
    .nil⟩

/-- info: Lynx.Concurrent.Closure.Verdict.progresses
  { keys := 60, edges := 118, nodes := 84, productEdges := 144, components := 10 } -/
#guard_msgs in #eval progress [] publishers 2

/-- Clients whose turns do nothing: one can take turns forever while the other
is never scheduled, but no fair path does. -/
private def idlers : Role :=
  ⟨.atom "idlers", { «init/2» := some fun _ _ => pure .nil, «turn/1» := some fun state => pure (ok state) }, .nil⟩

/-- info: Lynx.Concurrent.Closure.Verdict.progresses { keys := 28, edges := 63, nodes := 40, productEdges := 71, components := 5 } -/
#guard_msgs in #eval progress [] idlers 2

end LynxTest.Concurrent.Progress
