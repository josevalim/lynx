module

import Lynx.Servers.Closed
import all Lynx.Concurrent.Closure.Progress
import Lynx.Modules.Erlang.erlang
import Lynx.Modules.Erlang.gen_server
import Lynx.Modules.Erlang.persistent_term
-- The checks run the runtime in the interpreter, which needs its compiled code.
meta import Lynx.Servers.Closed
meta import all Lynx.Concurrent.Closure.Progress
meta import Lynx.Modules.Erlang.erlang
meta import Lynx.Modules.Erlang.gen_server
meta import Lynx.Modules.Erlang.persistent_term

/-! The progress check over laws whose clients take any number of turns: every
client ends or starts its next turn from any point of every fair path. -/

namespace LynxTest.Concurrent.Progress
open Lynx Lynx.Concurrent Lynx.Servers Lynx.Concurrent.Kernel.Closure Erlang.erlang Lynx.Concurrent.Kernel

private def deep : Dispatcher := Dispatcher.ofTable [] 4

private def ok (value : Term) : Term := .tuple #[.atom "ok", value]

/-- The progress check of a law with these servers and one role of `instances`
clients, which take any number of turns, accepting the configurations
`Lynx.Servers.safely_of_closed` accepts. -/
private def progress (servers : List Server) (role : Role) (instances : Nat) : Verdict :=
  let count := servers.length
  progressCheck (root deep servers [role] 1 instances false true)
    (fun config => safe count instances config && config.uncanceled) 20000
    ((List.range instances).map fun client => [count + client + 1])
    (stuck := done count instances) (groups := roleGroups count [instances])

/-! ### The certificate -/

/-- A process that ended. -/
private def ended : Concurrent.Kernel.Task Term := ⟨(.ok Term.nil : Result Term), fun _ => none, none, .top⟩

/-- A key where the client `[1]` is alive and `[1]`'s own steps and handling
are able, with an edge to the key at `target`, along which `actors` step, and
which renames `[1]` to itself. -/
private def loop (actors : List Actor) (target : Nat := 0) (iterates : List PID := []) :
    Config Term × List Actor × List Edge :=
  (.running {} [([1], ended)] none false, [.own [1], .handle [1]], [⟨target, actors, iterates, [([1], [1])], [], false, []⟩])

/-- A key where nothing is alive, without edges. -/
private def empty : Config Term × List Actor × List Edge := (.running {} [] none false, [], [])

-- A client's node on a cycle starves an actor able there and taken along none of its edges.
#guard Certificate.verify (clientNodes [[1]]) Edge.iterates [loop []] ⟨#[[([1], 0, [.own [1]])]]⟩
-- Only actors able there.
#guard !Certificate.verify (clientNodes [[1]]) Edge.iterates [loop []] ⟨#[[([1], 0, [.own [2]])]]⟩
-- Not one taken along an edge, nor a process's own steps along an edge where it handles a signal.
#guard !Certificate.verify (clientNodes [[1]]) Edge.iterates [loop [.own [1]]] ⟨#[[([1], 0, [.own [1]])]]⟩
#guard Certificate.verify (clientNodes [[1]]) Edge.iterates [loop [.own [1]]] ⟨#[[([1], 0, [.handle [1]])]]⟩
#guard !Certificate.verify (clientNodes [[1]]) Edge.iterates [loop [.handle [1]]] ⟨#[[([1], 0, [.own [1]])]]⟩
-- A node on a cycle starves some actor.
#guard !Certificate.verify (clientNodes [[1]]) Edge.iterates [loop []] ⟨#[[([1], 0, [])]]⟩
-- Unless the client starts its next turn along the edge.
#guard Certificate.verify (clientNodes [[1]]) Edge.iterates [loop [] 0 [[1]]] ⟨#[[([1], 0, [])]]⟩
-- Every client alive has an entry, but other processes need none.
#guard !Certificate.verify (clientNodes [[1]]) Edge.iterates [loop []] ⟨#[[]]⟩
#guard Certificate.verify (clientNodes [[2]]) Edge.iterates [loop []] ⟨#[[]]⟩
-- Edges keep or lower ranks, and those to a lower rank need not keep actors.
#guard Certificate.verify (clientNodes [[1]]) Edge.iterates [loop [] 1, loop [] 1] ⟨#[[([1], 1, [])], [([1], 0, [.own [1]])]]⟩
#guard !Certificate.verify (clientNodes [[1]]) Edge.iterates [loop [] 1, loop [] 1] ⟨#[[([1], 0, [])], [([1], 1, [.own [1]])]]⟩
-- An edge to a key where the client is not alive is not one of the product.
#guard Certificate.verify (clientNodes [[1]]) Edge.iterates [loop [] 1, empty] ⟨#[[([1], 0, [])], []]⟩
-- An actor whose process an edge does not rename is not kept.
#guard !Certificate.verify (clientNodes [[1]]) Edge.iterates [(.running {} [([1], ended), ([2], ended)] none false, [.own [2]],
  [⟨0, [], [], [([1], [1])], [], false, []⟩])] ⟨#[[([1], 0, [.own [2]])]]⟩

/-- A key where the client `[1]` is alive and a timer and a process that ended
are able, with an edge to itself that renames them as `renamed` says. -/
private def timed (renamed : List (Actor × Actor)) : Config Term × List Actor × List Edge :=
  (.running {} [([1], ended)] none false, [.timer [1, 1], .ended [2], .commit], [⟨0, [], [], [([1], [1])], renamed, false, []⟩])

-- A timer and a process that ended are kept as the edge renames them, and only then.
#guard Certificate.verify (clientNodes [[1]]) Edge.iterates [timed [(.timer [1, 1], .timer [1, 1])]] ⟨#[[([1], 0, [.timer [1, 1]])]]⟩
#guard !Certificate.verify (clientNodes [[1]]) Edge.iterates [timed [(.timer [1, 1], .timer [1, 2])]] ⟨#[[([1], 0, [.timer [1, 1]])]]⟩
#guard Certificate.verify (clientNodes [[1]]) Edge.iterates [timed [(.ended [2], .ended [2])]] ⟨#[[([1], 0, [.ended [2]])]]⟩
#guard !Certificate.verify (clientNodes [[1]]) Edge.iterates [timed [(.timer [1, 1], .timer [1, 1])]] ⟨#[[([1], 0, [.ended [2]])]]⟩
-- The staged persistent term update needs no renaming.
#guard Certificate.verify (clientNodes [[1]]) Edge.iterates [timed []] ⟨#[[([1], 0, [.commit])]]⟩

/-- A key where the client `[1]` and the process `[2]` are alive, and the
sending of a monitor signal `[2]` parked is able, with an edge to itself along
which `actors` step, and which renames processes as `rename` says. -/
private def parked (actors : List Actor) (rename : List (PID × PID) := [([1], [1]), ([2], [2])]) :
    Config Term × List Actor × List Edge :=
  (.running {} [([1], ended), ([2], ended)] none false, [.unpark [2]], [⟨0, actors, [], rename, [], false, []⟩])

-- The sending of a parked monitor signal is kept along an edge that renames its process and does not
-- send it, even one that takes its process's own steps or its handling of signals.
#guard Certificate.verify (clientNodes [[1]]) Edge.iterates [parked []] ⟨#[[([1], 0, [.unpark [2]])]]⟩
#guard Certificate.verify (clientNodes [[1]]) Edge.iterates [parked [.own [2], .handle [2]]] ⟨#[[([1], 0, [.unpark [2]])]]⟩
#guard !Certificate.verify (clientNodes [[1]]) Edge.iterates [parked [.unpark [2]]] ⟨#[[([1], 0, [.unpark [2]])]]⟩
#guard !Certificate.verify (clientNodes [[1]]) Edge.iterates [parked [] [([1], [1])]] ⟨#[[([1], 0, [.unpark [2]])]]⟩

/-! ### The settle certificate -/

/-- A server in a turn it started with a state its law rejects. -/
private def unsettledServer : Concurrent.Kernel.Task Term :=
  ⟨(Result.ok Term.nil : Result Term), fun _ => none, none,
    .turns 1 (fun _ => Result.ok Term.nil) (.tuple #[.nil, .nil, .atom "false"])⟩

/-- A key where `[1]` is alive, in a turn it started with a state that has not
settled when `stays` says so, and its own steps and handling are able, with an
edge to the key at `target`, along which `actors` step, and along which a
process starts its next turn with a state that has not settled when `starts`
says so. -/
private def settling (actors : List Actor) (starts stays : Bool) (target : Nat := 0) :
    Config Term × List Actor × List Edge :=
  (.running {} [([1], if stays then unsettledServer else ended)] none false, [.own [1], .handle [1]],
    [⟨target, actors, [], [([1], [1])], [], starts, []⟩])

-- A cycle along which a server starts turns that do not settle, or through a key where one is in such a
-- turn, starves an actor able there and taken along none of its edges.
#guard SettleCertificate.verify [settling [] true false] ⟨#[(0, [.own [1]])]⟩
#guard !SettleCertificate.verify [settling [] true false] ⟨#[(0, [])]⟩
#guard !SettleCertificate.verify [settling [] false true] ⟨#[(0, [])]⟩
#guard !SettleCertificate.verify [settling [.own [1]] false true] ⟨#[(0, [.own [1]])]⟩
-- A cycle that settles starves none, and edges to a lower rank need not keep actors.
#guard SettleCertificate.verify [settling [] false false] ⟨#[(0, [])]⟩
#guard SettleCertificate.verify [settling [] true true 1, settling [] false false 1] ⟨#[(1, []), (0, [])]⟩

/-! ### The certificate of what servers return to -/

-- A server of a law with `infinitely_often` starts its turns with the verdicts of both kinds of predicates.
#guard lapsedArgument 0 (.tuple #[.nil, .nil, .atom "true", .atom "false"])
#guard !unsettledArgument (.tuple #[.nil, .nil, .atom "true", .atom "false"])
#guard unsettledArgument (.tuple #[.nil, .nil, .atom "false", .atom "true"])
#guard !lapsedArgument 0 (.tuple #[.nil, .nil, .atom "false"])
-- With several `infinitely_often` predicates, each verdict apart, in order.
#guard !lapsedArgument 0 (.tuple #[.nil, .nil, .atom "false", .atom "true", .atom "false"])
#guard lapsedArgument 1 (.tuple #[.nil, .nil, .atom "true", .atom "true", .atom "false"])
#guard !lapsedArgument 2 (.tuple #[.nil, .nil, .atom "true", .atom "true", .atom "false"])
#guard unsettledArgument (.tuple #[.nil, .nil, .atom "false", .atom "true", .atom "true"])
#guard lapsingArgument (.tuple #[.nil, .nil, .atom "true", .atom "true", .atom "false"])
#guard !lapsingArgument (.tuple #[.nil, .nil, .atom "false", .atom "true", .atom "true"])

/-- A server in a turn it started with a state its law's `infinitely_often`
rejects. -/
private def lapsedServer : Concurrent.Kernel.Task Term :=
  ⟨(Result.ok Term.nil : Result Term), fun _ => none, none,
    .turns 1 (fun _ => Result.ok Term.nil) (.tuple #[.nil, .nil, .atom "true", .atom "false"])⟩

/-- A key where `[1]` is alive, in a turn it started with a state its law's
`infinitely_often` rejects when `lapses` says so, and its own steps and
handling are able, with an edge to itself, along which `actors` step, and along
which the processes `recurs` start a turn with a state their predicate accepts. -/
private def recurring (actors : List Actor) (recurs : List PID) (lapses : Bool := true) :
    Config Term × List Actor × List Edge :=
  (.running {} [([1], if lapses then lapsedServer else ended)] none false, [.own [1], .handle [1]],
    [⟨0, actors, [], [([1], [1])], [], false, [recurs]⟩])

-- A server that stays in such turns on a cycle starves an actor able there and taken along none of its edges.
#guard Certificate.verify (lapsedNodes 0) (Edge.recursAt · 0) [recurring [] []] ⟨#[[([1], 0, [.own [1]])]]⟩
#guard !Certificate.verify (lapsedNodes 0) (Edge.recursAt · 0) [recurring [] []] ⟨#[[([1], 0, [])]]⟩
#guard !Certificate.verify (lapsedNodes 0) (Edge.recursAt · 0) [recurring [.own [1]] []] ⟨#[[([1], 0, [.own [1]])]]⟩
-- Unless it starts a turn with a state its predicate accepts along the edge.
#guard Certificate.verify (lapsedNodes 0) (Edge.recursAt · 0) [recurring [] [[1]]] ⟨#[[([1], 0, [])]]⟩
-- Only a server in such a turn needs an entry.
#guard !Certificate.verify (lapsedNodes 0) (Edge.recursAt · 0) [recurring [] []] ⟨#[[]]⟩
#guard Certificate.verify (lapsedNodes 0) (Edge.recursAt · 0) [recurring [] [] false] ⟨#[[]]⟩
-- Past the positions an edge keeps, the processes that start their next turn along it start it accepted.
#guard (Edge.recursAt ⟨0, [], [[1]], [], [], false, [[]]⟩ 0).isEmpty &&
  Edge.recursAt ⟨0, [], [[1]], [], [], false, [[]]⟩ 1 == [[1]]
-- The check covers each position up to the most predicates a server at a key has.
#guard obligationsOf #[recurring [] []] == 1 && obligationsOf #[recurring [] [] false] == 0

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
#guard progress [⟨.atom "retrying", .atom "retrying", retrying, .nil⟩] callers 1 matches .starves _ [2] _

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

#guard progress [⟨.atom "rotating", .atom "rotating", rotating, .nil⟩] callers 1 matches .starves _ [2] _

/-! ### Actors that count as able

Each program progresses only because the actor it names counts as able. -/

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

#guard progress [] sleepers 2 matches .progresses _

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

#guard progress [] watchers 2 matches .progresses _

/-- Whether a message is a `DOWN`. -/
private def isDown : Term → Bool
  | .tuple ⟨[.atom "DOWN", _, _, _, _]⟩ => true
  | _ => false

/-- A server that spawns a process that ends at once, and on each call monitors
it and replies once it handles its `DOWN`, but keeps sending itself a `tick`,
which it handles with a receive that times out at once. It never waits, but
sending its monitor signal stays able until it is sent, as OTP sends it when
preemption schedules the server out, so every fair path sends it, and the
caller progresses. -/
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

#guard progress [⟨.atom "watching", .atom "watching", watching, .nil⟩] callers 1 matches .progresses _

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

#guard progress [] publishers 2 matches .progresses _

/-- Clients whose turns do nothing: one can take turns forever while the other
is never scheduled, but no fair path does. -/
private def idlers : Role :=
  ⟨.atom "idlers", { «init/2» := some fun _ _ => pure .nil, «turn/1» := some fun state => pure (ok state) }, .nil⟩

#guard progress [] idlers 2 matches .progresses _

end LynxTest.Concurrent.Progress
