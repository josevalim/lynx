module

import Lynx.Modules.Erlang.erlang
import Lynx.Modules.Erlang.gen_server
import Lynx
import LynxTest.Decide
import Lynx.Servers
import LynxTest.Servers.Common
import all Lynx.Term
import all Lynx.Term.DataTypes
import all Lynx.Term.Compare
import all Lynx.Term.Dispatch
import all Lynx.Term.Runner
import all Std
import all Init.Data.List.Basic
import all Init.Data.List.Control
import all Init.Data.Ord.String

/-! The root of a law over servers: it starts the servers and the clients,
checks the expectation of their pids, and waits while they run. -/

namespace LynxTest.Servers
open Lynx Lynx.Servers Erlang.erlang

/-- Accept the states of a counter and of its callers when `check` holds of them. -/
private def counterStates (instances : Nat) (check : Term → Term → Bool) : (PID → Option Term) → Bool :=
  meets [.atom "counter"] [.atom "callers"] instances true
    [fun servers clients => .ok (.atom (if check servers clients then "true" else "false"))]

private def same (expected actual : Term) : Bool :=
  Term.equalExact (Term.fuel expected actual) expected actual

/-- Accept runs whose root ended with exactly one result. -/
private def rootEnds (expected : Outcome Term) : Concurrent.Kernel.Config Term → Bool
  | .running _ _ (some (.ok value)) false => only expected (.ok value)
  | .running _ _ (some (.error exception)) false => only expected (.error exception)
  | _ => false

/-- At the end of every run, the checks read the states the servers recorded
and the clients published as they ended, with their pids: the counter counted both bumps, and
the callers kept the servers' map. -/
theorem checks_read_final_states :
    Concurrent.Kernel.check (settled 1 2 (counterStates 2 fun servers clients =>
        same (.map [(.atom "counter", entries [([1], .integer 2)])]) servers &&
        same (.map [(.atom "callers",
          entries [([2], .map [(.atom "counter", .pid [1])]), ([3], .map [(.atom "counter", .pid [1])])])]) clients))
      128 (.start {} (Lynx.Servers.root deep [⟨.atom "counter", .atom "counter", counter, .integer 0⟩]
        [⟨.atom "callers", caller, .nil⟩] 1 2 true)) = true := by decide_check

/-- A check that does not hold at the end keeps every run from settling. -/
theorem false_check_fails :
    Concurrent.Kernel.check (fun last => !settled 1 1 (counterStates 1 fun _ _ => false) last) 64
      (.start {} (Lynx.Servers.root deep [⟨.atom "counter", .atom "counter", counter, .integer 0⟩]
        [⟨.atom "callers", caller, .nil⟩] 1 1 true)) = true := by
  decide_check

/-- A client that crashes records no state as it ends, so the run does not
settle, though the root is left waiting with only the server. -/
theorem client_crash_fails :
    Concurrent.Kernel.check (fun last => leaves [[], [1]] last && !settled 1 1 anything last) 64
      (.start {} (root counter
        { «init/2» := some fun _ _ => pure .nil
          «turn/1» := some fun _ => .error (.error (.atom "badarg")) } 1 1)) = true := by
  decide_check

/-- A client blocked in a call nobody answers is left, so the run does not
settle. -/
theorem blocked_client_is_left :
    Concurrent.Kernel.check (leaves [[], [1], [2]]) 64
      (.start {} (root { counter with «init/1» := some fun _ => pure (ok (.atom "held")) }
        caller 1 1)) = true := by
  decide_check

/-- A server whose `init/1` never returns leaves the root starting it, so the
run does not settle. -/
theorem blocked_init_does_not_settle :
    Concurrent.Kernel.check (fun last => !settled 1 1 anything last) 64
      (.start {} (root
        { «init/1» := some fun _ =>
            Result.receive .infinity (fun _ _ _ => (none : Option Unit)) fun _ => pure (ok .nil) }
        caller 1 1)) = true := by
  decide_check

/-- A server that replies, then waits in its callback for a message that never
comes, is stuck outside its loop, so the run does not settle, nor is it done
once it cannot go on (`Lynx.Servers.done`). -/
private def stuckInCallback : GenServer.Callbacks :=
  { counter with «handle_call/3» := some fun _ requester count => do
      let _ ← Erlang.gen_server.«reply/2» deep requester (.integer 0)
      Result.receive .infinity (fun _ _ _ => (none : Option Unit)) fun _ => pure (.tuple #[.atom "noreply", count]) }

theorem stuck_in_callback_does_not_settle :
    Concurrent.Kernel.check (fun last => !settled 1 1 anything last && !Lynx.Servers.done 1 1 last) 64
      (.start {} (root stuckInCallback caller 1 1)) = true := by
  decide_check

/-- A server that starts a process waiting forever leaves it, so the run does
not settle, nor is it done. -/
private def leavesHelper : GenServer.Callbacks :=
  { counter with «init/1» := some fun count =>
      Result.schedule ({} : SpawnOptions) (Result.receive .infinity (fun _ _ _ => (none : Option Unit))
        (fun _ => pure .nil)) (fun _ => pure (ok count)) }

theorem left_helper_does_not_settle :
    Concurrent.Kernel.check (fun last => !settled 1 1 anything last && !Lynx.Servers.done 1 1 last) 64
      (.start {} (root leavesHelper caller 1 1)) = true := by
  decide_check

/-- Runs of a healthy server end with it waiting in its loop, done. -/
theorem healthy_is_done :
    Concurrent.Kernel.check (fun last => settled 1 1 anything last && Lynx.Servers.done 1 1 last) 64
      (.start {} (root counter caller 1 1)) = true := by
  decide_check

/-- A server that crashes kills the root through its link. -/
theorem server_crash_fails :
    Concurrent.Kernel.check (rootEnds (.error (.exit (.tuple #[.atom "badarg", .nil])))) 64
      (.start {} (root
        { counter with «handle_call/3» := some fun _ _ _ => .error (.error (.atom "badarg")) }
        caller 1 1)) = true := by
  decide_check

/-- A server that does not start fails the run. -/
theorem ignored_server_fails :
    Concurrent.Kernel.check (rootEnds (.error (.error (.tuple #[.atom "badmatch", .atom "ignore"])))) 64
      (.start {} (root { «init/1» := some fun _ => pure (.atom "ignore") } caller 1 1)) = true := by
  decide_check

/-- Servers start in order and roles are spawned in order, so pids follow the
configuration. -/
theorem roots_start_in_order :
    Concurrent.Kernel.check (settled 2 2 (meets [.atom "first", .atom "second"] [.atom "a", .atom "b"] 1 true
        [fun servers clients => .ok (.atom (if
          same (.map [(.atom "first", entries [([1], .integer 0)]), (.atom "second", entries [([2], .integer 0)])])
            servers &&
          same (.map [(.atom "a", entries [([3], .nil)]), (.atom "b", entries [([4], .nil)])]) clients
          then "true" else "false"))])) 128
      (.start {} (Lynx.Servers.root deep
        [⟨.atom "first", .atom "counter", counter, .integer 0⟩,
         ⟨.atom "second", .atom "counter", counter, .integer 0⟩]
        [⟨.atom "a", { «init/2» := some fun _ _ => pure .nil }, .nil⟩,
         ⟨.atom "b", { «init/2» := some fun _ _ => pure .nil }, .nil⟩] 0 1 true)) = true := by
  decide_check

/-- A client that stops with `normal` before its turns are used settles as one
that used them. -/
theorem stop_normal_settles :
    Concurrent.Kernel.check (settled 1 1 anything) 64
      (.start {} (root counter
        { «init/2» := some fun _ _ => pure .nil
          «turn/1» := some fun state => pure (.tuple #[.atom "stop", .atom "normal", state]) }
        3 1)) = true := by
  decide_check

/-- A client that stops with another reason settles too: stopping is not a
failure, whatever the reason. -/
theorem stop_reason_settles :
    Concurrent.Kernel.check (settled 1 2 anything) 256
      (.start {} (root counter
        { «init/2» := some fun _ _ => pure .nil
          «turn/1» := some fun state => pure (.tuple #[.atom "stop", .atom "done", state]) }
        3 2)) = true := by
  decide_check

/-- A client that raises fails the law: the run does not settle, though the
root is left waiting with only the server. -/
theorem raising_client_fails :
    Concurrent.Kernel.check (fun last => leaves [[], [1]] last && !settled 1 1 anything last) 64
      (.start {} (root counter
        { «init/2» := some fun _ _ => pure .nil
          «turn/1» := some fun _ => .error (.error (.atom "boom")) }
        3 1)) = true := by
  decide_check

/-- A server that stops normally does not kill the root, but every server
must run until the end, so the run does not settle. -/
theorem server_stopping_normally_fails :
    Concurrent.Kernel.check (fun last => !settled 1 1 anything last) 64
      (.start {} (root
        { counter with
          «handle_call/3» := some fun _ _ count =>
            pure (.tuple #[.atom "stop", .atom "normal", .atom "ok", count]) }
        caller 1 1)) = true := by
  decide_check

/-- A counter whose loop checks the invariant that its count stays below
`limit`. -/
private def bounded (limit : Int) : GenServer.Callbacks :=
  { counter with invariant := some fun count _ => pure (match count with
      | .integer n => if n < limit then .atom "true" else .atom "false"
      | _ => .atom "false") }

/-- Two callers bump the count to 2, which stays below 3, so the run settles. -/
theorem invariant_holds_settles :
    Concurrent.Kernel.check (settled 1 2 anything) 128 (.start {} (root (bounded 3) caller 1 2)) = true := by
  decide_check

/-- The second bump returns a count of 2, so the counter exits with
`{lynx_invariant, false}`, which kills the root through the link. -/
theorem invariant_violation_fails :
    Concurrent.Kernel.check (rootEnds (.error (.exit (.tuple #[.atom "lynx_invariant", .atom "false"])))) 128
      (.start {} (root (bounded 2) caller 1 2)) = true := by
  decide_check

/-- The state `init/1` returns is checked too, before the server is started,
so the run does not settle. -/
theorem invariant_checks_init :
    Concurrent.Kernel.check (fun last => !settled 1 1 anything last) 64
      (.start {} (root (bounded 0) caller 1 1)) = true := by
  decide_check

/-- A client that casts `bump` to the counter on each turn. -/
private def caster : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure servers
    «turn/1» := some fun servers => do
      match servers with
      | .map [(_, server)] =>
        let _ ← Erlang.gen_server.«cast/2» deep server (.atom "bump")
        pure (ok servers)
      | _ => pure (ok servers) }

/-- A cast stops the counter with an incremented count, which the invariant
rejects with `nope`. The server exits with `{lynx_invariant, nope}`, carrying what
the invariant returned, and does not call `terminate/2`, which would exit with
`terminated`. -/
theorem invariant_violation_skips_terminate :
    Concurrent.Kernel.check (rootEnds (.error (.exit (.tuple #[.atom "lynx_invariant", .atom "nope"])))) 128
      (.start {} (root
        { «init/1» := some fun count => pure (ok count)
          «handle_cast/2» := some fun _ count => pure (match count with
            | .integer n => .tuple #[.atom "stop", .atom "normal", .integer (n + 1)]
            | _ => .tuple #[.atom "noreply", count])
          «terminate/2» := some fun _ _ => .error (.exit (.atom "terminated"))
          invariant := some fun count _ => pure (match count with
            | .integer 0 => .atom "true"
            | _ => .atom "nope") }
        caster 1 1)) = true := by
  decide_check

/-- A server that unlinks from the root before it crashes on a cast does not
kill the root, and the casting client ends normally, but the run does not
settle without the server. -/
theorem unlinked_server_crash_fails :
    Concurrent.Kernel.check (fun last => !settled 1 1 anything last) 64
      (.start {} (root
        { counter with «handle_cast/2» := some fun _ _ => do
            let _ ← «unlink/1» deep (.pid [])
            .error (.error (.atom "badarg")) }
        caster 1 1)) = true := by
  decide_check

/-- Clients that count their bumps of the counter in their state, next to the
servers' map. -/
private def counting : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure (.tuple #[servers, .integer 0])
    «turn/1» := some fun state => do
      match state with
      | .tuple ⟨[servers@(.map [(_, server)]), .integer n]⟩ =>
        let _ ← Erlang.gen_server.«call/3» deep server (.atom "bump") (.atom "infinity")
        pure (ok (.tuple #[servers, .integer (n + 1)]))
      | _ => pure (ok state) }

/-- A check comparing the counter's count with the sum of the clients'
counts. -/
private def compareCounts (compare : Int → Int → Bool) : Term → Term → Result
  | .map [(_, .cons (.map [(_, .pid [1]), (_, .integer total)]) .nil)], .map [(_, clients)] =>
    pure (.atom (if compare total (counted clients) then "true" else "false"))
  | _, _ => pure (.atom "malformed")

/-- A process publishes the state it recorded as it returns. -/
theorem returned_publishes_recorded :
    Concurrent.Kernel.check (fun (last : Concurrent.Kernel.Config Term) => match last with
        | .running state _ none false => match publishedOf [1] state.published with
          | some (.integer 5) => true
          | _ => false
        | _ => false) 16
      (.start {} (.schedule {} (.get fun env => .set { env with recorded := some (.integer 5) } (.ok .nil))
        fun _ => idle)) = true := by
  decide_check

/-- A process records its state with `Request.record`, as servers and clients
do, and publishes it as it returns. -/
theorem record_request_publishes :
    Concurrent.Kernel.check (fun (last : Concurrent.Kernel.Config Term) => match last with
        | .running state _ none false => match publishedOf [1] state.published with
          | some (.integer 5) => true
          | _ => false
        | _ => false) 16
      (.start {} (.schedule {} (.request (.record (.integer 5)) fun _ => .ok .nil) fun _ => idle)) = true := by
  decide_check

/-- A process publishes the state it recorded as it raises, as a client
exiting does. -/
theorem raised_publishes_recorded :
    Concurrent.Kernel.check (fun (last : Concurrent.Kernel.Config Term) => match last with
        | .running state _ none false => match publishedOf [1] state.published with
          | some (.integer 5) => true
          | _ => false
        | _ => false) 16
      (.start {} (.schedule {} (.get fun env => .set { env with recorded := some (.integer 5) }
        (.error (.exit (.atom "normal")))) fun _ => idle)) = true := by
  decide_check

/-- A process an exit signal ends publishes nothing, even after recording a
state: otherwise recording, a step every run takes alone, would race with the
signal. -/
theorem killed_publishes_nothing :
    Concurrent.Kernel.check (fun (last : Concurrent.Kernel.Config Term) => match last with
        | .running state _ none false => (publishedOf [1] state.published).isNone
        | _ => false) 32
      (.start {} (.schedule {} (.get fun env => .set { env with recorded := some (.integer 5) } idle)
        fun child => do
          let _ ← «exit/2» deep (.pid child) (.atom "kill")
          idle)) = true := by
  decide_check

/-- The checks read at the end the state each client exits with: after two
turns, the counter counted every bump the caller counted. -/
theorem checks_read_last_states :
    Concurrent.Kernel.check (settled 1 1 (counterStates 1 fun servers clients =>
        match compareCounts (· == ·) servers clients with
        | .ok (.atom "true") => true
        | _ => false))
      1024 (.start {} (Lynx.Servers.root deep [⟨.atom "counter", .atom "counter", counter, .integer 0⟩]
        [⟨.atom "callers", counting, .nil⟩] 2 1 true)) = true := by
  decide_check

/-- A client that exits with reason `normal` in the middle of a turn, as
`exit(normal)` does, records no state, so the run does not settle, though the
root is left waiting with only the server, as in a run that settles. -/
theorem exit_in_turn_does_not_settle :
    Concurrent.Kernel.check (fun last => leaves [[], [1]] last && !settled 1 1 anything last)
      128 (.start {} (root counter
          { «init/2» := some fun _ _ => pure (.integer 0)
            «turn/1» := some fun
              | .integer 0 => pure (ok (.integer 1))
              | _ => .error (.exit (.atom "normal")) } 3 1)) = true := by
  decide_check

/-! ### Histories -/

/-- A dispatcher of a law whose servers keep their histories. -/
private def recording : Dispatcher := Dispatcher.ofTable [] 4 true

/-- A server without `handle_info/2`, whose casts keep its state. -/
private def casting : GenServer.Callbacks :=
  { «init/1» := some fun count => pure (ok count)
    «handle_cast/2» := some fun _ count => pure (.tuple #[.atom "noreply", count]) }

/-- A client that casts `bump` to the server, then sends it `hello`. -/
private def castingClient : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure servers
    «turn/1» := some fun servers => do
      match servers with
      | .map [(_, server)] =>
        let _ ← Erlang.gen_server.«cast/2» recording server (.atom "bump")
        let _ ← Erlang.erlang.«send/2» recording server (.atom "hello")
        pure (ok servers)
      | _ => pure (ok servers) }

/-- The servers of a law whose one counter, `[1]`, ends with count 0 and
these events in its history. -/
private def history (events : List Term) : Term :=
  .map [(.atom "counter", GenServer.list [.map [(.atom "history", GenServer.list events),
    (.atom "pid", .pid [1]), (.atom "state", .integer 0)]])]

/-- A server that casts reach times out at once, without `handle_info/2`. -/
private def timing : GenServer.Callbacks :=
  { «init/1» := some fun count => pure (ok count)
    «handle_cast/2» := some fun _ count => pure (.tuple #[.atom "noreply", count, .integer 0]) }

/-- A history records a timeout as a timer's message, unless the client's
message arrived first, which the receive takes instead. -/
theorem histories_record_timeouts :
    Concurrent.Kernel.check (settled 1 1 (meets [.atom "counter"] [.atom "callers"] 1 true
        [fun servers _ => .ok (.atom (if same (history [.tuple #[.atom "info", .atom "hello", .pid [2]],
            .tuple #[.atom "timer", .atom "timeout"], .tuple #[.atom "cast", .atom "bump", .pid [2]]]) servers ||
          same (history [.tuple #[.atom "info", .atom "hello", .pid [2]],
            .tuple #[.atom "cast", .atom "bump", .pid [2]]]) servers then "true" else "false"))]))
      128 (.start {} (Lynx.Servers.root recording [⟨.atom "counter", .atom "counter", timing, .integer 0⟩]
        [⟨.atom "callers", castingClient, .nil⟩] 1 1 true false true)) = true := by
  decide_check

/-- A server whose casts reach handle a `tick` at once, as a
`{timeout, 0, tick}` action does, without `handle_info/2`. -/
private def ticking : GenServer.Callbacks :=
  { «init/1» := some fun count => pure (ok count)
    «handle_cast/2» := some fun _ count =>
      pure (.tuple #[.atom "noreply", count, .tuple #[.atom "timeout", .integer 0, .atom "tick"]]) }

/-- A client that has timers send the server a cast, `bump`, and `hello`. -/
private def timingClient : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure servers
    «turn/1» := some fun servers => do
      match servers with
      | .map [(_, server)] =>
        let _ ← Erlang.erlang.«send_after/3» recording (.integer 1) server
          (.tuple #[.atom "$gen_cast", .atom "bump"])
        let _ ← Erlang.erlang.«send_after/3» recording (.integer 1) server (.atom "hello")
        pure (ok servers)
      | _ => pure (ok servers) }

/-- A history records what timers deliver, a cast among them, as
`{timer, Message}`, and the message of a `{timeout, 0, Message}` action as
well, right after the cast that returned it, in either order of the timers. -/
theorem histories_record_timers :
    Concurrent.Kernel.check (settled 1 1 (meets [.atom "counter"] [.atom "callers"] 1 true
        [fun servers _ =>
          let timer (message : Term) := Term.tuple #[.atom "timer", message]
          let cast := timer (.tuple #[.atom "$gen_cast", .atom "bump"])
          .ok (.atom (if same (history [timer (.atom "hello"), timer (.atom "tick"), cast]) servers ||
            same (history [timer (.atom "tick"), cast, timer (.atom "hello")]) servers then "true" else "false"))]))
      128 (.start {} (Lynx.Servers.root recording [⟨.atom "counter", .atom "counter", ticking, .integer 0⟩]
        [⟨.atom "callers", timingClient, .nil⟩] 1 1 true false true)) = true := by
  decide_check

/-- A collector keeping the events after the head of its argument. -/
private def tally : GenServer.Collector :=
  { «init/1» := some fun start => pure (.cons start .nil)
    «collect/2» := some fun event history => pure (.cons event history)
    argument := .atom "start" }

/-- A law's collector keeps the history: it starts from the collector's
argument, and collects the cast and then a message the server handles without
`handle_info/2`, each with the client that sent it, which the law's checks
read in the server's entry. -/
theorem histories_collect :
    Concurrent.Kernel.check (settled 1 1 (meets [.atom "counter"] [.atom "callers"] 1 true
        [fun servers _ => .ok (.atom (if same (history [.tuple #[.atom "info", .atom "hello", .pid [2]],
            .tuple #[.atom "cast", .atom "bump", .pid [2]], .atom "start"]) servers then "true" else "false"))]))
      128 (.start {} (Lynx.Servers.root recording [⟨.atom "counter", .atom "counter", casting, .integer 0⟩]
        [⟨.atom "callers", castingClient, .nil⟩] 1 1 true false true (some tally))) = true := by
  decide_check

/-- A server that keeps its history and replies to a call twice with
`GenServer.reply/2`, `one` and then `two`. Its invariant accepts the history
of one callback, three events, and rejects that of two. -/
private def replyingTwice : GenServer.Callbacks :=
  { «init/1» := some fun count => pure (ok count)
    «handle_call/3» := some fun _ requester count => do
      let _ ← Erlang.gen_server.«reply/2» recording requester (.atom "one")
      let _ ← Erlang.gen_server.«reply/2» recording requester (.atom "two")
      pure (.tuple #[.atom "noreply", count])
    invariant := some fun _ history => pure (match history with
      | .cons _ (.cons _ (.cons _ (.cons _ _))) => .atom "false"
      | _ => .atom "true") }

/-- The events of one call to `replyingTwice`, oldest first. -/
private def calledTwice : Term → Bool
  | .cons (.tuple ⟨[.atom "noreply_call", .atom "bump", _]⟩) (.cons (.tuple ⟨[.atom "reply", _, .atom "one"]⟩)
      (.cons (.tuple ⟨[.atom "reply", _, .atom "two"]⟩) .nil)) => true
  | _ => false

/-- The number of elements of a proper list. -/
private def elements : Term → Nat
  | .cons _ rest => elements rest + 1
  | _ => 0

/-- Whether the run ended as the server's invariant rejected its history, with
the server, `[1]`, publishing its state, the history of both calls, and the
events of the last callback, oldest first, as counterexamples show them. -/
private def rejectedCall : Concurrent.Kernel.Config Term → Bool
  | .running state _ (some (.error (.exit (.tuple ⟨[.atom "lynx_invariant", .atom "false"]⟩)))) false =>
    match Concurrent.Kernel.find? (·.1 == [1]) state.published with
    | some (_, .tuple ⟨[.atom "lynx_rejected", .integer 0, history, events]⟩) =>
      elements history == 6 && calledTwice events
    | _ => false
  | _ => false

/-- A server whose invariant rejects the history a callback leaves ends with
`{lynx_invariant, Value}`, publishing what it rejected: its state, the whole
history, and the events it collected in that callback alone, its own and then
its replies, oldest first. -/
theorem histories_record_rejected :
    Concurrent.Kernel.check rejectedCall 256
      (.start {} (Lynx.Servers.root recording [⟨.atom "counter", .atom "counter", replyingTwice, .integer 0⟩]
        [⟨.atom "callers", caller, .nil⟩] 2 1 false false true)) = true := by
  decide_check

/-- Whether the server, `[1]`, published that its invariant rejected the state
`init/1` returned, before any event. -/
private def rejectedInit : Concurrent.Kernel.Config Term → Bool
  | .running state _ _ false =>
    match Concurrent.Kernel.find? (·.1 == [1]) state.published with
    | some (_, .tuple ⟨[.atom "lynx_rejected", .integer 0, .nil, .nil]⟩) => true
    | _ => false
  | _ => false

/-- An invariant that rejects the state `init/1` returns has the server
publish it with an empty history and no events. -/
theorem histories_record_rejected_init :
    Concurrent.Kernel.check rejectedInit 64
      (.start {} (Lynx.Servers.root recording [⟨.atom "counter", .atom "counter",
          { casting with invariant := some fun _ _ => pure (.atom "nope") }, .integer 0⟩]
        [⟨.atom "callers", caller, .nil⟩] 1 1 false false true)) = true := by
  decide_check

/-- A client that records a state shaped as a server's record, replies with
`GenServer.reply/2`, and raises, publishing the state it recorded last. -/
private def replyingClient : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure servers
    «turn/1» := some fun _ => do
      let _ ← Client.update (.tuple #[.atom "a", .atom "b", .atom "c", .nil])
      let _ ← Erlang.gen_server.«reply/2» recording (.tuple #[.pid [2], .atom "tag"]) (.atom "x")
      .error (.error (.atom "boom")) }

/-- Whether the client, `[2]`, published the state it recorded. -/
private def clientKept : Concurrent.Kernel.Config Term → Bool
  | .running state _ _ false =>
    match Concurrent.Kernel.find? (·.1 == [2]) state.published with
    | some (_, .tuple ⟨[.atom "a", .atom "b", .atom "c", .nil]⟩) => true
    | _ => false
  | _ => false

/-- Only a server's record takes in its replies: a client replying with
`GenServer.reply/2` keeps the state it recorded, though shaped as a server's
record but for its tag. -/
theorem histories_skip_client_replies :
    Concurrent.Kernel.check clientKept 128
      (.start {} (Lynx.Servers.root recording [⟨.atom "counter", .atom "counter", casting, .integer 0⟩]
        [⟨.atom "callers", replyingClient, .nil⟩] 1 1 false false true)) = true := by
  decide_check

/-- A server that answers each cast by sending `hi` to the client, `[2]`. -/
private def greeting : GenServer.Callbacks :=
  { casting with «handle_cast/2» := some fun _ count => do
      let _ ← Erlang.erlang.«send/2» recording (.pid [2]) (.atom "hi")
      pure (.tuple #[.atom "noreply", count]) }

/-- A history records what a server sends in a callback, `{send, Destination,
Message}`, after the callback's own event, while the client's own sends are
recorded nowhere. -/
theorem histories_record_sends :
    Concurrent.Kernel.check (settled 1 1 (meets [.atom "counter"] [.atom "callers"] 1 true
        [fun servers _ => .ok (.atom (if same (history [.tuple #[.atom "info", .atom "hello", .pid [2]],
            .tuple #[.atom "send", .pid [2], .atom "hi"], .tuple #[.atom "cast", .atom "bump", .pid [2]]]) servers
          then "true" else "false"))]))
      128 (.start {} (Lynx.Servers.root recording [⟨.atom "counter", .atom "counter", greeting, .integer 0⟩]
        [⟨.atom "callers", castingClient, .nil⟩] 1 1 true false true)) = true := by
  decide_check

/-- A server that answers a cast `bump` by sending `hi` to the client, `[3]`,
with `send/3`, and casting `ping` to the other server, `[2]`. -/
private def relaying : GenServer.Callbacks :=
  { casting with «handle_cast/2» := some fun request count => do
      match request with
      | .atom "bump" =>
        let _ ← Erlang.erlang.«send/3» recording (.pid [3]) (.atom "hi") .nil
        let _ ← Erlang.gen_server.«cast/2» recording (.pid [2]) (.atom "ping")
        pure (.tuple #[.atom "noreply", count])
      | _ => pure (.tuple #[.atom "noreply", count]) }

/-- A client that casts `bump` to the first server, `[1]`. -/
private def bumping : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure servers
    «turn/1» := some fun servers => do
      let _ ← Erlang.gen_server.«cast/2» recording (.pid [1]) (.atom "bump")
      pure (ok servers) }

/-- Whether a live server's record holds this history. -/
private def holding (state : Concurrent.Kernel.State) (pid : PID) (events : List Term) : Bool :=
  match (state.process pid).recorded with
  | some (.tuple ⟨[.atom "lynx_server", _, history, _]⟩) => same (GenServer.list events) history
  | _ => false

/-- A server's history records the messages it sends with `send/3` and the
casts it makes, in order, and the server it casts to records only the cast it
handles. -/
theorem histories_record_casts :
    Concurrent.Kernel.check (fun
        | .running state _ _ false =>
          holding state [1] [.tuple #[.atom "send", .pid [2], .tuple #[.atom "$gen_cast", .atom "ping"]],
              .tuple #[.atom "send", .pid [3], .atom "hi"], .tuple #[.atom "cast", .atom "bump", .pid [3]]] &&
            holding state [2] [.tuple #[.atom "cast", .atom "ping", .pid [1]]]
        | _ => false) 128
      (.start {} (Lynx.Servers.root recording [⟨.atom "relay", .atom "relay", relaying, .integer 0⟩,
          ⟨.atom "counter", .atom "counter", casting, .integer 0⟩]
        [⟨.atom "callers", bumping, .nil⟩] 1 1 false false true)) = true := by
  decide_check

end LynxTest.Servers
