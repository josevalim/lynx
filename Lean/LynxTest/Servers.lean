module

import Lynx.Modules.Erlang.erlang
import Lynx.Modules.Erlang.gen_server
import Lynx
import all Lynx.Term
import all Lynx.Term.DataTypes
import all Lynx.Term.Compare
import all Lynx.Term.Dispatch
import all Lynx.Term.Runner
import all Std
import all Init.Data.List.Basic
import all Init.Data.List.Control
import all Init.Data.Ord.String

/-! The root of a law over servers: it starts the servers, runs the clients,
waits for them, and returns the pids of both. -/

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

private def root (server : GenServer.Callbacks) (client : Client.Callbacks)
    (moves instances : Nat) : Result :=
  Lynx.Servers.root deep [⟨.atom "counter", .atom "counter", server, .integer 0⟩]
    [⟨.atom "callers", client, .nil⟩] moves instances

private def pids (ids : List PID) : Term := GenServer.list (ids.map Term.pid)

/-- Every run ends once the clients used their moves, and returns the pids of
the servers and of each role's clients. -/
theorem root_returns_pids :
    Concurrent.check (only (.ok (.map [(.atom "servers", .map [(.atom "counter", .pid [1])]),
        (.atom "clients", .map [(.atom "callers", pids [[2], [3]])])]))) 128
      (.start {} (root counter caller 1 2)) = true := by decide +kernel

/-- A client that crashes fails the run with its reason. -/
theorem client_crash_fails :
    Concurrent.check (only (.error (.exit (.tuple #[.atom "badarg", .nil])))) 64
      (.start {} (root counter
        { «init/2» := some fun _ _ => pure .nil
          «step/1» := some fun _ => .error (.error (.atom "badarg")) } 1 1)) = true := by
  decide +kernel

/-- A client blocked in a call nobody answers is a deadlock. -/
theorem blocked_client_deadlocks :
    Concurrent.check (only .deadlock) 64
      (.start {} (root { counter with «init/1» := some fun _ => pure (ok (.atom "held")) }
        caller 1 1)) = true := by
  decide +kernel

/-- A server that crashes kills the root through its link. -/
theorem server_crash_fails :
    Concurrent.check (only (.error (.exit (.tuple #[.atom "badarg", .nil])))) 64
      (.start {} (root
        { counter with «handle_call/3» := some fun _ _ _ => .error (.error (.atom "badarg")) }
        caller 1 1)) = true := by
  decide +kernel

/-- A server that does not start fails the run. -/
theorem ignored_server_fails :
    Concurrent.check (only (.error (.error (.tuple #[.atom "badmatch", .atom "ignore"])))) 64
      (.start {} (root { «init/1» := some fun _ => pure (.atom "ignore") } caller 1 1)) = true := by
  decide +kernel

/-- Servers start in order and roles are spawned in order, so pids follow the
configuration. -/
theorem roots_start_in_order :
    Concurrent.check (only (.ok (.map [(.atom "servers", .map [(.atom "first", .pid [1]),
          (.atom "second", .pid [2])]),
        (.atom "clients", .map [(.atom "a", pids [[3]]), (.atom "b", pids [[4]])])]))) 128
      (.start {} (Lynx.Servers.root deep
        [⟨.atom "first", .atom "counter", counter, .integer 0⟩,
         ⟨.atom "second", .atom "counter", counter, .integer 0⟩]
        [⟨.atom "a", { «init/2» := some fun _ _ => pure .nil }, .nil⟩,
         ⟨.atom "b", { «init/2» := some fun _ _ => pure .nil }, .nil⟩] 0 1)) = true := by
  decide +kernel

/-- A client that stops with `normal` before its moves are used ends the run
as one that used them; any other reason fails it. -/
theorem stop_normal_succeeds :
    Concurrent.check (fun outcome => match outcome with | .ok _ => true | _ => false) 64
      (.start {} (root counter
        { «init/2» := some fun _ _ => pure .nil
          «step/1» := some fun state => pure (.tuple #[.atom "stop", .atom "normal", state]) }
        3 1)) = true := by
  decide +kernel

theorem stop_reason_fails :
    Concurrent.check (only (.error (.exit (.atom "done")))) 64
      (.start {} (root counter
        { «init/2» := some fun _ _ => pure .nil
          «step/1» := some fun state => pure (.tuple #[.atom "stop", .atom "done", state]) }
        3 1)) = true := by
  decide +kernel

/-- A server that stops normally does not fail the run, and killing it at the
end does nothing. -/
theorem server_stopping_normally_succeeds :
    Concurrent.check (fun outcome => match outcome with | .ok _ => true | _ => false) 64
      (.start {} (root
        { counter with
          «handle_call/3» := some fun _ _ count =>
            pure (.tuple #[.atom "stop", .atom "normal", .atom "ok", count]) }
        caller 1 1)) = true := by
  decide +kernel

end LynxTest.Servers
