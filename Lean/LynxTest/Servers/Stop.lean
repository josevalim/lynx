module

import Lynx.Modules.Erlang.erlang
import Lynx.Modules.Erlang.gen_server
import Lynx
import LynxTest.Decide
import Lynx.Runner.Elab
import Lynx.Servers
import LynxTest.Servers.Common
meta import LynxTest.Servers.Common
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

/-! Laws over servers whose clients stop. -/

namespace LynxTest.Servers
open Lynx Lynx.Servers Erlang.erlang

/-- A client that waits for a message before it starts, then stops with `reason`. -/
private def waitingStopper (reason : Term) : Client.Callbacks :=
  { «init/2» := some fun _ _ => do let _ ← receiveAny; pure .nil
    «turn/1» := some fun state => pure (.tuple #[.atom "stop", reason, state]) }

/-- A client its parent monitors stops with `crashed`: the monitor sees the
reason. -/
private def monitoredStopper : Result :=
  .schedule { monitor := true }
    (Client.run (waitingStopper (.atom "crashed")) .nil .nil 1)
    fun client => .send client (.atom "go") receiveAny

private def downWith (reason : Term) (last : Concurrent.Kernel.Config Term) : Bool :=
  match last.outcome with
  | .ok (.tuple ⟨[.atom "DOWN", _, .atom "process", _, seen]⟩) =>
      Term.equalExact (Term.fuel reason seen) reason seen
  | _ => false

theorem stop_reason_is_seen :
    Concurrent.Kernel.check (downWith (.atom "crashed")) 64 (.start {} monitoredStopper) = true := by
  decide_check

/-- A process linked to a client, which does not trap exits, ends with the
reason the client stops with, and survives it stopping with `normal`. -/
private def linkedStopper (reason : Term) : Result :=
  .schedule { link := true, monitor := true }
    (Client.run (waitingStopper reason) .nil .nil 1)
    fun client => .send client (.atom "go") receiveAny

theorem linked_sees_stop_reason :
    Concurrent.Kernel.check (·.outcome matches .error (.exit (.atom "crashed"))) 64
      (.start {} (linkedStopper (.atom "crashed"))) = true ∧
    Concurrent.Kernel.check (downWith (.atom "normal")) 64 (.start {} (linkedStopper (.atom "normal"))) = true := by
  constructor <;> decide_check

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
    Concurrent.Kernel.check (oneOf [.tuple #[.atom "EXIT", .pid [1], .atom "kill"]]) 64 (.start {} killingStopper) = true := by
  decide_check

/-- A client that returns something else from a turn fails the law: the run
does not settle, though the root is left waiting with only the server. -/
theorem bad_return_fails :
    Concurrent.Kernel.check (fun last => leaves [[], [1]] last && !settled 1 1 anything last) 64
      (.start {} (root counter
        { «init/2» := some fun _ _ => pure .nil
          «turn/1» := some fun _ => pure (.atom "weird") } 1 1)) = true := by
  decide_check

/-- Settled runs prove the law over every run. -/
example : Lynx.Servers.concurrent 1 2 anything (root counter caller 1 2) :=
  Lynx.Servers.concurrent_of_check _ 1 2 128 (by lynx_counterexample; lynx_check)

/-- And some run settles. -/
example : Lynx.Servers.reachable 1 1 anything (root counter caller 1 1) :=
  Lynx.Servers.reachable_of_schedule _ 1 1 (fun _ _ => 0) (by lynx_concurrent_reaches (budget := 100000))

/-- Checking runs for one elapsed time in compiled code proves the law too. -/
example : Lynx.Servers.concurrent 1 2 anything (root counter caller 1 2) :=
  Lynx.Servers.concurrent_of_check _ 1 2 128
    (.uncanceled (Lynx.Concurrent.Kernel.check_of_checkMemoTerm (by lynx_concurrent_native)))

end LynxTest.Servers
