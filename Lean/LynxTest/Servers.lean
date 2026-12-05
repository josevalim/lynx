module

import Lynx.Modules.Erlang.erlang
import Lynx.Modules.Erlang.gen_server
import Lynx
import Lynx.Runner.Elab
import Lynx.Servers
meta import Lynx.Servers
meta import Lynx.Modules.Erlang.gen_server
meta import Lynx.Modules.Erlang.erlang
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

/-- Accept exactly one outcome, for proofs over every schedule. -/
private def only (expected : Outcome Term) (actual : Outcome Term) : Bool :=
  match expected, actual with
  | .ok expected, .ok actual => Term.equalExact (Term.fuel expected actual) expected actual
  | .error (.exit expected), .error (.exit actual) => Term.equalExact (Term.fuel expected actual) expected actual
  | .error (.error expected), .error (.error actual) => Term.equalExact (Term.fuel expected actual) expected actual
  | .error .exhausted, .error .exhausted => true
  | .deadlock, .deadlock => true
  | _, _ => false

private def deep : Dispatcher := Dispatcher.ofTable [] 4

private def ok (value : Term) : Term := .tuple #[.atom "ok", value]

/-- A counter, which replies to `bump` with its count and increments it, and
never replies to `hold`. -/
private def counter : GenServer.Callbacks :=
  { «init/1» := some fun count => pure (ok count)
    «handle_call/3» := some fun request _ count => pure (match request, count with
      | .atom "bump", .integer n => .tuple #[.atom "reply", count, .integer (n + 1)]
      | _, _ => .tuple #[.atom "noreply", count]) }

/-- Clients that keep the servers' map as their state, and send their argument
to the counter on each move. -/
private def caller : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure servers
    «step/1» := some fun servers => do
      match servers with
      | .map [(_, server)] =>
        let _ ← Erlang.gen_server.«call/3» deep server (.atom "bump") (.atom "infinity")
        pure (ok servers)
      | _ => pure (ok servers) }

/-- A root with one counter server and one role, which publishes nothing. -/
private def root (server : GenServer.Callbacks) (client : Client.Callbacks)
    (moves instances : Nat) : Result :=
  Lynx.Servers.root deep [⟨.atom "counter", .atom "counter", server, .integer 0⟩]
    [⟨.atom "callers", client, .nil⟩] moves instances false

/-- Accept any published states. -/
private def anything : Concurrent.State → Bool := fun _ => true

/-- Accept the states of a counter and its callers when `check` holds of them. -/
private def counterStates (instances : Nat) (check : Term → Bool) : Concurrent.State → Bool :=
  meets [.atom "counter"] [.atom "callers"] instances true
    [fun states => .ok (.atom (if check states then "true" else "false"))]

private def same (expected actual : Term) : Bool :=
  Term.equalExact (Term.fuel expected actual) expected actual

/-- A list of `{Pid, State}`. -/
private def pairs (entries : List (PID × Term)) : Term :=
  GenServer.list (entries.map fun (pid, state) => .tuple #[.pid pid, state])

/-- Accept runs whose root ended with exactly one result. -/
private def rootEnds (expected : Outcome Term) : Concurrent.Config Term → Bool
  | .running _ _ (some (.ok value)) false => only expected (.ok value)
  | .running _ _ (some (.error exception)) false => only expected (.error exception)
  | _ => false

/-- Accept runs whose root is still waiting with exactly these processes left. -/
private def leaves (expected : List PID) : Concurrent.Config Term → Bool
  | .running _ tasks none false =>
      tasks.length == expected.length && expected.all fun pid => tasks.any (·.1 == pid)
  | _ => false

/-- At the end of every run, the checks read the states the servers and
clients published last, with their pids: the counter counted both bumps, and
the callers kept the servers' map. -/
theorem checks_read_final_states :
    Concurrent.check (settled 1 2 (counterStates 2 (same (.map [
        (.atom "servers", .map [(.atom "counter", pairs [([1], .integer 2)])]),
        (.atom "clients", .map [(.atom "callers",
          pairs [([2], .map [(.atom "counter", .pid [1])]), ([3], .map [(.atom "counter", .pid [1])])])])]))))
      128 (.start {} (Lynx.Servers.root deep [⟨.atom "counter", .atom "counter", counter, .integer 0⟩]
        [⟨.atom "callers", caller, .nil⟩] 1 2 true)) = true := by decide +kernel

/-- A check that does not hold at the end keeps every run from settling. -/
theorem false_check_fails :
    Concurrent.check (fun last => !settled 1 1 (counterStates 1 fun _ => false) last) 64
      (.start {} (Lynx.Servers.root deep [⟨.atom "counter", .atom "counter", counter, .integer 0⟩]
        [⟨.atom "callers", caller, .nil⟩] 1 1 true)) = true := by
  decide +kernel

/-- A client that crashes records no state as it ends, so the run does not
settle, though the root is left waiting with only the server. -/
theorem client_crash_fails :
    Concurrent.check (fun last => leaves [[], [1]] last && !settled 1 1 anything last) 64
      (.start {} (root counter
        { «init/2» := some fun _ _ => pure .nil
          «step/1» := some fun _ => .error (.error (.atom "badarg")) } 1 1)) = true := by
  decide +kernel

/-- A client blocked in a call nobody answers is left, so the run does not
settle. -/
theorem blocked_client_is_left :
    Concurrent.check (leaves [[], [1], [2]]) 64
      (.start {} (root { counter with «init/1» := some fun _ => pure (ok (.atom "held")) }
        caller 1 1)) = true := by
  decide +kernel

/-- A server whose `init/1` never returns leaves the root starting it, so the
run does not settle. -/
theorem blocked_init_does_not_settle :
    Concurrent.check (fun last => !settled 1 1 anything last) 64
      (.start {} (root
        { «init/1» := some fun _ =>
            Result.receive .infinity (fun _ _ => (none : Option Unit)) fun _ => pure (ok .nil) }
        caller 1 1)) = true := by
  decide +kernel

/-- A server that replies, then waits in its callback for a message that never
comes, is stuck outside its loop, so the run does not settle, nor is it done
once it cannot go on (`Lynx.Servers.done`). -/
private def stuckInCallback : GenServer.Callbacks :=
  { counter with «handle_call/3» := some fun _ requester count => do
      let _ ← Erlang.gen_server.«reply/2» deep requester (.integer 0)
      Result.receive .infinity (fun _ _ => (none : Option Unit)) fun _ => pure (.tuple #[.atom "noreply", count]) }

theorem stuck_in_callback_does_not_settle :
    Concurrent.check (fun last => !settled 1 1 anything last && !Lynx.Servers.done 1 1 last) 64
      (.start {} (root stuckInCallback caller 1 1)) = true := by
  decide +kernel

/-- A server that starts a process waiting forever leaves it, so the run does
not settle, nor is it done. -/
private def leavesHelper : GenServer.Callbacks :=
  { counter with «init/1» := some fun count =>
      Result.schedule ({} : SpawnOptions) (Result.receive .infinity (fun _ _ => (none : Option Unit))
        (fun _ => pure .nil)) (fun _ => pure (ok count)) }

theorem left_helper_does_not_settle :
    Concurrent.check (fun last => !settled 1 1 anything last && !Lynx.Servers.done 1 1 last) 64
      (.start {} (root leavesHelper caller 1 1)) = true := by
  decide +kernel

/-- Runs of a healthy server end with it waiting in its loop, done. -/
theorem healthy_is_done :
    Concurrent.check (fun last => settled 1 1 anything last && Lynx.Servers.done 1 1 last) 64
      (.start {} (root counter caller 1 1)) = true := by
  decide +kernel

/-- A server that crashes kills the root through its link. -/
theorem server_crash_fails :
    Concurrent.check (rootEnds (.error (.exit (.tuple #[.atom "badarg", .nil])))) 64
      (.start {} (root
        { counter with «handle_call/3» := some fun _ _ _ => .error (.error (.atom "badarg")) }
        caller 1 1)) = true := by
  decide +kernel

/-- A server that does not start fails the run. -/
theorem ignored_server_fails :
    Concurrent.check (rootEnds (.error (.error (.tuple #[.atom "badmatch", .atom "ignore"])))) 64
      (.start {} (root { «init/1» := some fun _ => pure (.atom "ignore") } caller 1 1)) = true := by
  decide +kernel

/-- Servers start in order and roles are spawned in order, so pids follow the
configuration. -/
theorem roots_start_in_order :
    Concurrent.check (settled 2 2 (meets [.atom "first", .atom "second"] [.atom "a", .atom "b"] 1 true
        [fun states => .ok (.atom (if same states (.map [
          (.atom "servers", .map [(.atom "first", pairs [([1], .integer 0)]),
            (.atom "second", pairs [([2], .integer 0)])]),
          (.atom "clients", .map [(.atom "a", pairs [([3], .nil)]), (.atom "b", pairs [([4], .nil)])])])
          then "true" else "false"))])) 128
      (.start {} (Lynx.Servers.root deep
        [⟨.atom "first", .atom "counter", counter, .integer 0⟩,
         ⟨.atom "second", .atom "counter", counter, .integer 0⟩]
        [⟨.atom "a", { «init/2» := some fun _ _ => pure .nil }, .nil⟩,
         ⟨.atom "b", { «init/2» := some fun _ _ => pure .nil }, .nil⟩] 0 1 true)) = true := by
  decide +kernel

/-- A client that stops with `normal` before its moves are used settles as one
that used them. -/
theorem stop_normal_settles :
    Concurrent.check (settled 1 1 anything) 64
      (.start {} (root counter
        { «init/2» := some fun _ _ => pure .nil
          «step/1» := some fun state => pure (.tuple #[.atom "stop", .atom "normal", state]) }
        3 1)) = true := by
  decide +kernel

/-- A client that stops with another reason settles too: stopping is not a
failure, whatever the reason. -/
theorem stop_reason_settles :
    Concurrent.check (settled 1 2 anything) 256
      (.start {} (root counter
        { «init/2» := some fun _ _ => pure .nil
          «step/1» := some fun state => pure (.tuple #[.atom "stop", .atom "done", state]) }
        3 2)) = true := by
  decide +kernel

/-- A client that raises fails the law: the run does not settle, though the
root is left waiting with only the server. -/
theorem raising_client_fails :
    Concurrent.check (fun last => leaves [[], [1]] last && !settled 1 1 anything last) 64
      (.start {} (root counter
        { «init/2» := some fun _ _ => pure .nil
          «step/1» := some fun _ => .error (.error (.atom "boom")) }
        3 1)) = true := by
  decide +kernel

/-- A server that stops normally does not kill the root, but every server
must run until the end, so the run does not settle. -/
theorem server_stopping_normally_fails :
    Concurrent.check (fun last => !settled 1 1 anything last) 64
      (.start {} (root
        { counter with
          «handle_call/3» := some fun _ _ count =>
            pure (.tuple #[.atom "stop", .atom "normal", .atom "ok", count]) }
        caller 1 1)) = true := by
  decide +kernel

/-- A counter whose loop checks the invariant that its count stays below
`limit`. -/
private def bounded (limit : Int) : GenServer.Callbacks :=
  { counter with invariant := some fun count => pure (match count with
      | .integer n => if n < limit then .atom "true" else .atom "false"
      | _ => .atom "false") }

/-- Two callers bump the count to 2, which stays below 3, so the run settles. -/
theorem invariant_holds_settles :
    Concurrent.check (settled 1 2 anything) 128 (.start {} (root (bounded 3) caller 1 2)) = true := by
  decide +kernel

/-- The second bump returns a count of 2, so the counter exits with
`{lynx_invariant, false}`, which kills the root through the link. -/
theorem invariant_violation_fails :
    Concurrent.check (rootEnds (.error (.exit (.tuple #[.atom "lynx_invariant", .atom "false"])))) 128
      (.start {} (root (bounded 2) caller 1 2)) = true := by
  decide +kernel

/-- The state `init/1` returns is checked too, before the server is started,
so the run does not settle. -/
theorem invariant_checks_init :
    Concurrent.check (fun last => !settled 1 1 anything last) 64
      (.start {} (root (bounded 0) caller 1 1)) = true := by
  decide +kernel

/-- A client that casts `bump` to the counter on each move. -/
private def caster : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure servers
    «step/1» := some fun servers => do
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
    Concurrent.check (rootEnds (.error (.exit (.tuple #[.atom "lynx_invariant", .atom "nope"])))) 128
      (.start {} (root
        { «init/1» := some fun count => pure (ok count)
          «handle_cast/2» := some fun _ count => pure (match count with
            | .integer n => .tuple #[.atom "stop", .atom "normal", .integer (n + 1)]
            | _ => .tuple #[.atom "noreply", count])
          «terminate/2» := some fun _ _ => .error (.exit (.atom "terminated"))
          invariant := some fun count => pure (match count with
            | .integer 0 => .atom "true"
            | _ => .atom "nope") }
        caster 1 1)) = true := by
  decide +kernel

/-- A server that unlinks from the root before it crashes on a cast does not
kill the root, and the casting client ends normally, but the run does not
settle without the server. -/
theorem unlinked_server_crash_fails :
    Concurrent.check (fun last => !settled 1 1 anything last) 64
      (.start {} (root
        { counter with «handle_cast/2» := some fun _ _ => do
            let _ ← «unlink/1» deep (.pid [])
            .error (.error (.atom "badarg")) }
        caster 1 1)) = true := by
  decide +kernel

/-- Clients that count their bumps of the counter in their state, next to the
servers' map. -/
private def counting : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure (.tuple #[servers, .integer 0])
    «step/1» := some fun state => do
      match state with
      | .tuple ⟨[servers@(.map [(_, server)]), .integer n]⟩ =>
        let _ ← Erlang.gen_server.«call/3» deep server (.atom "bump") (.atom "infinity")
        pure (ok (.tuple #[servers, .integer (n + 1)]))
      | _ => pure (ok state) }

/-- The sum of the clients' counts, from their `{Pid, State}` pairs. -/
private def counted : Term → Int
  | .cons (.tuple ⟨[_, .tuple ⟨[_, .integer n]⟩]⟩) rest => n + counted rest
  | _ => 0

/-- An `always` property comparing the counter's count with the sum of the
clients' counts. -/
private def compareCounts (compare : Int → Int → Bool) : Term → Result
  | .map [(.atom "servers", .map [(_, .cons (.tuple ⟨[.pid [1], .integer total]⟩) .nil)]),
      (.atom "clients", .map [(_, clients)])] =>
    pure (.atom (if compare total (counted clients) then "true" else "false"))
  | _ => pure (.atom "malformed")

private def publishing (compare : Int → Int → Bool) (moves instances : Nat) : Result :=
  Lynx.Servers.root deep [⟨.atom "counter", .atom "counter", counter, .integer 0⟩]
    [⟨.atom "callers", counting, .nil⟩] moves instances false
    (some (compareCounts compare))

/-- The counter replies after it publishes its count, so it never counts fewer
bumps than the clients published, and every run settles. -/
theorem always_holds_settles :
    Concurrent.check (settled 1 2 anything) 1024 (.start {} (publishing (· ≥ ·) 1 2)) = true := by
  decide +kernel

/-- The counter publishes its count before the client that bumped it does, so
they differ in between, and the counter exits with `{lynx_always, false}` in
the runs where both clients published first. -/
theorem always_violation_fails :
    Concurrent.check (settled 1 2 anything) 1024 (.start {} (publishing (· == ·) 1 2)) = false := by
  decide +kernel

/-- A process publishes the state it recorded as it returns. -/
theorem returned_publishes_recorded :
    Concurrent.check (fun (last : Concurrent.Config Term) => match last with
        | .running state _ none false => match publishedOf [1] state.published with
          | some (.integer 5) => true
          | _ => false
        | _ => false) 16
      (.start {} (.schedule {} (.get fun env => .set { env with recorded := some (.integer 5) } (.ok .nil))
        fun _ => idle)) = true := by
  decide +kernel

/-- A process records its state with `Request.record`, as servers and clients
do, and publishes it as it returns. -/
theorem record_request_publishes :
    Concurrent.check (fun (last : Concurrent.Config Term) => match last with
        | .running state _ none false => match publishedOf [1] state.published with
          | some (.integer 5) => true
          | _ => false
        | _ => false) 16
      (.start {} (.schedule {} (.request (.record (.integer 5)) fun _ => .ok .nil) fun _ => idle)) = true := by
  decide +kernel

/-- A process publishes the state it recorded as it raises, as a client
exiting does. -/
theorem raised_publishes_recorded :
    Concurrent.check (fun (last : Concurrent.Config Term) => match last with
        | .running state _ none false => match publishedOf [1] state.published with
          | some (.integer 5) => true
          | _ => false
        | _ => false) 16
      (.start {} (.schedule {} (.get fun env => .set { env with recorded := some (.integer 5) }
        (.error (.exit (.atom "normal")))) fun _ => idle)) = true := by
  decide +kernel

/-- A process an exit signal ends publishes nothing, even after recording a
state: otherwise recording, a step every run takes alone, would race with the
signal. -/
theorem killed_publishes_nothing :
    Concurrent.check (fun (last : Concurrent.Config Term) => match last with
        | .running state _ none false => (publishedOf [1] state.published).isNone
        | _ => false) 32
      (.start {} (.schedule {} (.get fun env => .set { env with recorded := some (.integer 5) } idle)
        fun child => do
          let _ ← «exit/2» deep (.pid child) (.atom "kill")
          idle)) = true := by
  decide +kernel

/-- In a law without an `always` property, the checks read at the end the
state each client exits with: after two moves, the counter counted every bump
the caller counted. -/
theorem checks_read_last_states :
    Concurrent.check (settled 1 1 (counterStates 1 fun states =>
        match compareCounts (· == ·) states with
        | .ok (.atom "true") => true
        | _ => false))
      1024 (.start {} (Lynx.Servers.root deep [⟨.atom "counter", .atom "counter", counter, .integer 0⟩]
        [⟨.atom "callers", counting, .nil⟩] 2 1 true)) = true := by
  decide +kernel

/-- A client that exits with reason `normal` in the middle of a step, as
`exit(normal)` does, records no state, even after publishing one with
`Client.update`, so the run does not settle, though the root is left waiting
with only the server, as in a run that settles. -/
theorem exit_in_step_does_not_settle :
    Concurrent.check (fun last => leaves [[], [1]] last && !settled 1 1 anything last)
      128 (.start {} (root counter
          { «init/2» := some fun _ _ => pure (.integer 0)
            «step/1» := some fun
              | .integer 0 => pure (ok (.integer 1))
              | state => do
                let _ ← Client.update state
                .error (.exit (.atom "normal")) } 3 1)) = true := by
  decide +kernel

/-- A client cannot pass for one that ended without failing by publishing the
mark of one (`Client.done`) before it raises. -/
theorem published_mark_does_not_settle :
    Concurrent.check (fun last => leaves [[], [1]] last && !settled 1 1 anything last)
      128 (.start {} (root counter
          { «init/2» := some fun _ _ => pure .nil
            «step/1» := some fun _ => do
              let _ ← Client.update (Client.done .nil)
              .error (.error (.atom "boom")) } 1 1)) = true := by
  decide +kernel

/-- In a law with an `always` property, a client that raises after publishing
its states does not settle either. -/
theorem always_raising_client_does_not_settle :
    Concurrent.check (fun last => leaves [[], [1]] last && !settled 1 1 anything last)
      256 (.start {} (Lynx.Servers.root deep [⟨.atom "counter", .atom "counter", counter, .integer 0⟩]
        [⟨.atom "callers",
          { «init/2» := some fun _ _ => pure (.integer 0)
            «step/1» := some fun
              | .integer 0 => pure (ok (.integer 1))
              | _ => .error (.error (.atom "boom")) }, .nil⟩] 3 1 false
        (some fun _ => pure (.atom "true")))) = true := by
  decide +kernel

/-- A counter and its counting clients, under a property that never holds. -/
private def never (moves : Nat) : Result :=
  Lynx.Servers.root deep [⟨.atom "counter", .atom "counter", counter, .integer 0⟩]
    [⟨.atom "callers", counting, .nil⟩] moves 1 false (some fun _ => pure (.atom "false"))

/-- The servers only evaluate the property when they publish once every client
published: without moves, the counter publishes only when it starts, so it
never evaluates even a property that never holds. The law's checks at the end
evaluate it too, so no run settles. -/
theorem always_waits_for_every_state :
    Concurrent.check (settled 1 1 anything) 256 (.start {} (never 0)) = true ∧
    Concurrent.check (fun last => !settled 1 1 (counterStates 1 fun _ => false) last) 256
      (.start {} (never 0)) = true := by
  constructor <;> decide +kernel

/-- Clients that publish their new count with `Client.update` before they
bump the counter. -/
private def announcing : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure (.tuple #[servers, .integer 0])
    «step/1» := some fun state => do
      match state with
      | .tuple ⟨[servers@(.map [(_, server)]), .integer n]⟩ =>
        let state ← Client.update (.tuple #[servers, .integer (n + 1)])
        let _ ← Erlang.gen_server.«call/3» deep server (.atom "bump") (.atom "infinity")
        pure (ok state)
      | _ => pure (ok state) }

private def announced (compare : Int → Int → Bool) : Result :=
  Lynx.Servers.root deep [⟨.atom "counter", .atom "counter", counter, .integer 0⟩]
    [⟨.atom "callers", announcing, .nil⟩] 1 2 false (some (compareCounts compare))

/-- Clients that update their state before they bump the counter never count
fewer bumps than the counter did, but they do count more in between. -/
theorem update_publishes_first :
    Concurrent.check (settled 1 2 anything) 1024 (.start {} (announced (· ≤ ·))) = true ∧
    Concurrent.check (settled 1 2 anything) 1024 (.start {} (announced (· ≥ ·))) = false := by
  constructor <;> decide +kernel

/-- A property that raises ends the server with `{lynx_always, {lynx_raised,
Reason}}`, with the reason the error would exit with, in some run, and the
root then exits with it. -/
theorem always_raising_fails :
    Concurrent.check (fun last => !rootEnds (.error (.exit (.tuple #[.atom "lynx_always",
        .tuple #[.atom "lynx_raised", .tuple #[.atom "badarg", .nil]]]))) last) 1024
      (.start {} (Lynx.Servers.root deep [⟨.atom "counter", .atom "counter", counter, .integer 0⟩]
        [⟨.atom "callers", counting, .nil⟩] 1 1 false
        (some fun _ => .error (.error (.atom "badarg"))))) = false := by
  decide +kernel

/-- A server checks its invariant before the `always` property. -/
theorem invariant_before_always :
    Concurrent.check (rootEnds (.error (.exit (.tuple #[.atom "lynx_invariant", .atom "false"])))) 1024
      (.start {} (Lynx.Servers.root deep [⟨.atom "counter", .atom "counter", bounded 1, .integer 0⟩]
        [⟨.atom "callers", counting, .nil⟩] 1 1 false
        (some fun _ => pure (.atom "false")))) = true := by
  decide +kernel

/-! ### Choices -/

/-- Choose a value of a domain, as a client does. -/
private def chooseFrom (domain : List Term) : Result := .request (.choose domain) .ok

private def receiveAny : Result :=
  .receive .infinity (fun _ message => some message) fun
    | some message => .ok message
    | none => .ok .nil

/-- Receive a queued message, or `timeout` when there is none. -/
private def poll : Result :=
  .receive .immediate (fun _ message => some message) fun
    | some message => .ok message
    | none => .ok (.atom "timeout")

/-- Accept the runs whose root returns one of these values. -/
private def oneOf (values : List Term) (last : Concurrent.Config Term) : Bool :=
  match last.outcome with
  | .ok value => values.any fun expected => Term.equalExact (Term.fuel expected value) expected value
  | _ => false

private def pairOf (first second : Int) : Term := .tuple #[.integer first, .integer second]

/-- Exploration follows every value a process chooses. -/
theorem choose_follows_every_value :
    Concurrent.check (oneOf [.integer 1, .integer 2, .integer 3]) 8
      (.start {} (chooseFrom [.integer 1, .integer 2, .integer 3])) = true := by
  decide +kernel

theorem choose_reaches_every_value :
    Concurrent.check (oneOf [.integer 1, .integer 2]) 8
      (.start {} (chooseFrom [.integer 1, .integer 2, .integer 3])) = false := by
  decide +kernel

/-- A child chooses a value and sends it, while its parent chooses one too:
taking each process's choices alone still reaches every pair. -/
private def choosingPair : Result :=
  .get fun env => .schedule {} (do
      let value ← chooseFrom [.integer 1, .integer 2]
      .send env.currentPid value (.ok .nil))
    fun _ => do
      let chosen ← chooseFrom [.integer 1, .integer 2]
      let received ← receiveAny
      .ok (.tuple #[received, chosen])

theorem choices_combine :
    Concurrent.check (oneOf [pairOf 1 1, pairOf 1 2, pairOf 2 1, pairOf 2 2]) 32 (.start {} choosingPair) = true := by
  decide +kernel

theorem choices_reach_every_pair :
    Concurrent.check (oneOf [pairOf 1 1, pairOf 1 2, pairOf 2 1]) 32 (.start {} choosingPair) = false := by
  decide +kernel

/-- A process killed while it chooses sends nothing, and otherwise sends
what it chose. -/
private def killedChooser : Result :=
  .get fun env => .schedule {} (do
      let value ← chooseFrom [.atom "a", .atom "b"]
      .send env.currentPid value (.ok .nil))
    fun child => do
      let _ ← «exit/2» deep (.pid child) (.atom "kill")
      poll

theorem killed_chooser :
    Concurrent.check (oneOf [.atom "a", .atom "b", .atom "timeout"]) 32 (.start {} killedChooser) = true := by
  decide +kernel

theorem killed_chooser_may_send_each :
    (Concurrent.check (oneOf [.atom "a", .atom "timeout"]) 32 (.start {} killedChooser) ||
      Concurrent.check (oneOf [.atom "b", .atom "timeout"]) 32 (.start {} killedChooser) ||
      Concurrent.check (oneOf [.atom "a", .atom "b"]) 32 (.start {} killedChooser)) = false := by
  decide +kernel

/-- A chooser trapping exits keeps choosing when an exit signal reaches it, and
receives it as a message. -/
private def trappingChooser : Result :=
  .get fun env => .schedule {} (do
      let _ ← «process_flag/2» deep (.atom "trap_exit") (.atom "true")
      .send env.currentPid (.atom "ready") (do
        let value ← chooseFrom [.atom "a", .atom "b"]
        let signal ← receiveAny
        .send env.currentPid (.tuple #[value, signal]) (.ok .nil)))
    fun child => do
      let _ ← receiveAny
      let _ ← «exit/2» deep (.pid child) (.atom "boom")
      receiveAny

private def exitFrom (value : String) : Term :=
  .tuple #[.atom value, .tuple #[.atom "EXIT", .pid [], .atom "boom"]]

theorem trapping_chooser_keeps_choosing :
    Concurrent.check (oneOf [exitFrom "a", exitFrom "b"]) 64 (.start {} trappingChooser) = true := by
  decide +kernel

theorem trapping_chooser_reaches_every_value :
    Concurrent.check (oneOf [exitFrom "a"]) 64 (.start {} trappingChooser) = false := by
  decide +kernel

/-- A message reaching a chooser is handled before or after it chooses. -/
private def messagedChooser : Result :=
  .get fun env => .schedule {} (do
      let value ← chooseFrom [.atom "a", .atom "b"]
      let message ← receiveAny
      .send env.currentPid (.tuple #[value, message]) (.ok .nil))
    fun child => .send child (.atom "hi") receiveAny

theorem messaged_chooser :
    Concurrent.check (oneOf [.tuple #[.atom "a", .atom "hi"], .tuple #[.atom "b", .atom "hi"]]) 32
      (.start {} messagedChooser) = true := by
  decide +kernel

/-- Choosing from no value never continues: the run deadlocks. `Lynx.Client.choose/1`
raises instead before choosing. -/
theorem choose_nothing_deadlocks :
    Concurrent.check (·.outcome matches .deadlock) 8 (.start {} (chooseFrom [])) = true := by
  decide +kernel

/-! ### Clients that stop -/

/-- A client that waits for a message before it starts, then stops with `reason`. -/
private def waitingStopper (reason : Term) : Client.Callbacks :=
  { «init/2» := some fun _ _ => do let _ ← receiveAny; pure .nil
    «step/1» := some fun state => pure (.tuple #[.atom "stop", reason, state]) }

/-- A client its parent monitors stops with `crashed`: the monitor sees the
reason. -/
private def monitoredStopper : Result :=
  .schedule { monitor := true }
    (Client.run (waitingStopper (.atom "crashed")) .nil .nil 1)
    fun client => .send client (.atom "go") receiveAny

private def downWith (reason : Term) (last : Concurrent.Config Term) : Bool :=
  match last.outcome with
  | .ok (.tuple ⟨[.atom "DOWN", _, .atom "process", _, seen]⟩) =>
      Term.equalExact (Term.fuel reason seen) reason seen
  | _ => false

theorem stop_reason_is_seen :
    Concurrent.check (downWith (.atom "crashed")) 64 (.start {} monitoredStopper) = true := by
  decide +kernel

/-- A process linked to a client, which does not trap exits, ends with the
reason the client stops with, and survives it stopping with `normal`. -/
private def linkedStopper (reason : Term) : Result :=
  .schedule { link := true, monitor := true }
    (Client.run (waitingStopper reason) .nil .nil 1)
    fun client => .send client (.atom "go") receiveAny

theorem linked_sees_stop_reason :
    Concurrent.check (·.outcome matches .error (.exit (.atom "crashed"))) 64
      (.start {} (linkedStopper (.atom "crashed"))) = true ∧
    Concurrent.check (downWith (.atom "normal")) 64 (.start {} (linkedStopper (.atom "normal"))) = true := by
  constructor <;> decide +kernel

/-- A client that stops with `kill` sends its link a `kill` exit signal it can
trap, as any reason a process ends with, and unlike `exit/2` with `kill`. -/
private def killingStopper : Result :=
  .get fun env => .schedule {} (Client.run (waitingStopper (.atom "kill")) .nil .nil 1) fun client =>
    .schedule {} (do
        let _ ← «process_flag/2» deep (.atom "trap_exit") (.atom "true")
        let _ ← «link/1» deep (.pid client)
        .send client (.atom "go") (do
          let exit ← receiveAny
          .send env.currentPid exit (.ok .nil)))
      fun _ => receiveAny

theorem stop_kill_is_trapped :
    Concurrent.check (oneOf [.tuple #[.atom "EXIT", .pid [1], .atom "kill"]]) 64 (.start {} killingStopper) = true := by
  decide +kernel

/-- A client that returns something else from a step fails the law: the run
does not settle, though the root is left waiting with only the server. -/
theorem bad_return_fails :
    Concurrent.check (fun last => leaves [[], [1]] last && !settled 1 1 anything last) 64
      (.start {} (root counter
        { «init/2» := some fun _ _ => pure .nil
          «step/1» := some fun _ => pure (.atom "weird") } 1 1)) = true := by
  decide +kernel

/-- Settled runs prove the law over every run. -/
example : Lynx.Servers.concurrent 1 2 anything (root counter caller 1 2) :=
  Lynx.Servers.concurrent_of_check _ 1 2 128 (by lynx_counterexample; lynx_check_kernel)

/-- And some run settles: here, always taking the first step. -/
example : Lynx.Servers.reachable 1 1 anything (root counter caller 1 1) :=
  Lynx.Servers.reachable_of_schedule _ 1 1 (fun _ _ => 0) (schedule := List.replicate 28 0) (by decide +kernel)

/-- Checking runs for one elapsed time in compiled code proves the law too. -/
example : Lynx.Servers.concurrent 1 2 anything (root counter caller 1 2) :=
  Lynx.Servers.concurrent_of_check _ 1 2 128 (by lynx_check_native)

end LynxTest.Servers
