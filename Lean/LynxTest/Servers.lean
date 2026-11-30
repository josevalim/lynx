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

/-- A root with one counter server and one role, whose expectation holds of
any pids. -/
private def root (server : GenServer.Callbacks) (client : Client.Callbacks)
    (moves instances : Nat) : Result :=
  Lynx.Servers.root deep [⟨.atom "counter", .atom "counter", server, .integer 0⟩]
    [⟨.atom "callers", client, .nil⟩] moves instances fun _ => pure (.atom "true")

private def pids (ids : List PID) : Term := GenServer.list (ids.map Term.pid)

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

/-- The expectation receives the pids of the servers and of each role's
clients, and every run then settles once the clients used their moves. -/
theorem root_passes_pids :
    Concurrent.check (settled 1 2) 128
      (.start {} (Lynx.Servers.root deep [⟨.atom "counter", .atom "counter", counter, .integer 0⟩]
        [⟨.atom "callers", caller, .nil⟩] 1 2 fun config =>
          pure (if Term.equalExact (Term.fuel config config) config
              (.map [(.atom "servers", .map [(.atom "counter", .pid [1])]),
                (.atom "clients", .map [(.atom "callers", pids [[2], [3]])])])
            then .atom "true" else .atom "false"))) = true := by decide +kernel

/-- An expectation that does not hold ends the root with its result. -/
theorem false_expectation_fails :
    Concurrent.check (rootEnds (.ok (.atom "false"))) 64
      (.start {} (Lynx.Servers.root deep [⟨.atom "counter", .atom "counter", counter, .integer 0⟩]
        [⟨.atom "callers", caller, .nil⟩] 1 1 fun _ => pure (.atom "false"))) = true := by
  decide +kernel

/-- A client that crashes kills the root through its link. -/
theorem client_crash_fails :
    Concurrent.check (rootEnds (.error (.exit (.tuple #[.atom "badarg", .nil])))) 64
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
    Concurrent.check (fun last => !settled 1 1 last) 64
      (.start {} (root
        { «init/1» := some fun _ =>
            Result.receive .infinity (fun _ _ => (none : Option Unit)) fun _ => pure (ok .nil) }
        caller 1 1)) = true := by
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
    Concurrent.check (settled 2 2) 128
      (.start {} (Lynx.Servers.root deep
        [⟨.atom "first", .atom "counter", counter, .integer 0⟩,
         ⟨.atom "second", .atom "counter", counter, .integer 0⟩]
        [⟨.atom "a", { «init/2» := some fun _ _ => pure .nil }, .nil⟩,
         ⟨.atom "b", { «init/2» := some fun _ _ => pure .nil }, .nil⟩] 0 1 fun config =>
          pure (if Term.equalExact (Term.fuel config config) config
              (.map [(.atom "servers", .map [(.atom "first", .pid [1]), (.atom "second", .pid [2])]),
                (.atom "clients", .map [(.atom "a", pids [[3]]), (.atom "b", pids [[4]])])])
            then .atom "true" else .atom "false"))) = true := by
  decide +kernel

/-- A client that stops with `normal` before its moves are used settles as one
that used them; any other reason kills the root. -/
theorem stop_normal_settles :
    Concurrent.check (settled 1 1) 64
      (.start {} (root counter
        { «init/2» := some fun _ _ => pure .nil
          «step/1» := some fun state => pure (.tuple #[.atom "stop", .atom "normal", state]) }
        3 1)) = true := by
  decide +kernel

theorem stop_reason_fails :
    Concurrent.check (rootEnds (.error (.exit (.atom "done")))) 64
      (.start {} (root counter
        { «init/2» := some fun _ _ => pure .nil
          «step/1» := some fun state => pure (.tuple #[.atom "stop", .atom "done", state]) }
        3 1)) = true := by
  decide +kernel

/-- A server that stops normally does not kill the root, and the run settles
without it. -/
theorem server_stopping_normally_settles :
    Concurrent.check (settled 1 1) 64
      (.start {} (root
        { counter with
          «handle_call/3» := some fun _ _ count =>
            pure (.tuple #[.atom "stop", .atom "normal", .atom "ok", count]) }
        caller 1 1)) = true := by
  decide +kernel

/-- Settled runs prove the law over every run. -/
example : Lynx.Servers.concurrent 1 2 (root counter caller 1 2) :=
  Lynx.Servers.concurrent_of_check _ 1 2 128 (by lynx_counterexample; lynx_kernel)

/-- And some run settles: here, always taking the first step. -/
example : Lynx.Servers.reachable 1 1 (root counter caller 1 1) :=
  Lynx.Servers.reachable_of_schedule _ 1 1 (fun _ _ => 0) (schedule := List.replicate 23 0) (by decide +kernel)

/-- Checking runs for one elapsed time in compiled code proves the law too. -/
example : Lynx.Servers.concurrent 1 2 (root counter caller 1 2) :=
  Lynx.Servers.concurrent_of_check _ 1 2 128 (by lynx_native)

end LynxTest.Servers
