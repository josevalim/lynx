module

import Lynx
import Lynx.Runner.Elab
import Lynx.Modules.Erlang.erlang
import Lynx.Servers.Unbounded
import Lynx.Modules.Erlang.gen_server
-- The search runs the runtime in the interpreter, which needs its compiled code.
meta import Lynx.Modules.Erlang.erlang
meta import Lynx.Servers.Unbounded
meta import Lynx.Modules.Erlang.gen_server
meta import Lynx.Servers.Counterexample

/-! Counterexample search for an invariant that holds in every run but is not
inductive, in a module of its own as its search explores 53,145 configurations. -/

namespace LynxTest.Counterexample
open Lynx

/-- The dispatcher clients call servers through, with no functions of its own. -/
private def dispatcher : Dispatcher := Dispatcher.ofTable [] 1

open Lynx.Servers

/-- A gate, which counts the callers that opened it and did not close it yet. -/
private def gate : GenServer.Callbacks :=
  { «init/1» := some fun _ => pure (.tuple #[.atom "ok", .integer 0])
    «handle_call/3» := some fun request _ count => pure (match request, count with
      | .atom "open", .integer n => .tuple #[.atom "reply", .atom "ok", .integer (n + 1)]
      | .atom "close", .integer n => .tuple #[.atom "reply", .atom "ok", .integer (n - 1)]
      | _, _ => .tuple #[.atom "reply", .atom "ok", count]) }

/-- Visitors, which open the gate and close it on each turn. -/
private def visitor : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure servers
    «turn/1» := some fun servers => do
      match servers with
      | .map [(_, server)] =>
        let _ ← Erlang.gen_server.«call/3» dispatcher server (.atom "open") (.atom "infinity")
        let _ ← Erlang.gen_server.«call/3» dispatcher server (.atom "close") (.atom "infinity")
        pure (.tuple #[.atom "ok", servers])
      | _ => pure (.tuple #[.atom "ok", servers]) }

private def «gate:server/2» (dispatcher : Dispatcher) (turns instances : Term) : Result :=
  root dispatcher [⟨.atom "gate", .atom "gate", gate, .nil⟩] [⟨.atom "visitors", visitor, .nil⟩]
    (count turns) (count instances) true

private def «gate:invariants:gate/1» (state : Term) : Except Exception Term :=
  match state with
  | .integer n => .ok (if 0 ≤ n then Term.true else .atom "false")
  | _ => .ok (.atom "false")

-- The gate's count stays nonnegative in every run, as each visitor closes it
-- only after opening it, but not for every message from every state.
/--
error: gate's invariant is not inductive: handling a message from a state that satisfies it breaks it.
  gate holds 0 before receiving any message.
  Then it receives {'$gen_call', {<0.2>, #Ref<0.2.2>}, close}, which it received in a run after:
    1. {'$gen_call', {<0.2>, #Ref<0.2.1>}, open}
  and holds -1, which breaks its invariant.
  (5 more pairs of a state and a call break it.)
The state was reached and the message was sent in runs of the law, so no invariant proves the law with Lynx.Concurrent.Invariably.root or Lynx.Concurrent.Invariably.of_receives, which consider each server alone. Either:
  * the law fails in a run with more clients or turns than the bounds explored, which went up to 3 clients of each role, each taking up to 2 turns, in which the state meets the message,
  * or the law holds only because of the order in which clients send their messages, which a proof must show of the clients and servers together.
No run where a server records a state that breaks its invariant was found, exploring the law with:
  * 1 client of each role, each taking up to 1 turn: 37 configurations
  * 2 clients of each role, each taking up to 1 turn: 405 configurations
  * 1 client of each role, each taking up to 2 turns: 60 configurations
  * 2 clients of each role, each taking up to 2 turns: 1300 configurations
  * 3 clients of each role, each taking up to 1 turn: 5765 configurations
  * 3 clients of each role, each taking up to 2 turns: 35564 configurations
-/
#guard_msgs in
example : ∀ depth : Nat, ∀ turns : Term, ∀ instances : Nat,
    invariably [fun state => «gate:invariants:gate/1» state = Except.ok Term.true]
      (Lynx.apply «gate:server/2» [] depth turns (.integer instances)) := by
  lynx_counterexample

end LynxTest.Counterexample

