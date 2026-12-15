module

import Lynx.Modules.Erlang.erlang
import Lynx.Modules.Erlang.gen_server
import Lynx.Modules.Erlang.gen_statem
import Lynx
import LynxTest.Decide
import Lynx.Runner.Elab
import Lynx.Servers
import Lynx.Servers.Closed
import Lynx.Servers.Progress
import Lynx.Servers.Unbounded
import Lynx.Equivariant.Servers
import LynxTest.Servers.Common
meta import LynxTest.ProofAudit
meta import LynxTest.Servers.Common
meta import Lynx.Servers
meta import Lynx.Servers.GenStatem
meta import Lynx.Servers.Closed
meta import Lynx.Servers.Progress
meta import Lynx.Servers.Unbounded
meta import Lynx.Servers.Counterexample
meta import Lynx.Modules.Erlang.erlang
meta import Lynx.Modules.Erlang.gen_server
meta import Lynx.Modules.Erlang.gen_statem
import all Lynx.Term
import all Lynx.Term.DataTypes
import all Lynx.Term.Compare
import all Lynx.Term.Dispatch
import all Lynx.Term.Runner
import all Std
import all Init.Data.List.Basic
import all Init.Data.List.Control
import all Init.Data.Ord.String

/-! Generalized `Lynx.Servers.Member` and `Lynx.Servers.rootOf` for bounded
and unbounded-turn proofs over `gen_statem` and mixed `GenServer` + `gen_statem`
systems, including liveness (`progressing`, `settling`), `lynx_injected_root_equivariant`,
counterexample diagnostics (`reportProgress`, `findBrokenInvariant`), and axiom
audits. -/

namespace LynxTest.Servers.GenStatemTests
open Lynx Lynx.Servers Erlang.erlang

private def same (expected actual : Term) : Bool :=
  Term.equalExact (Term.fuel expected actual) expected actual

private def statemDispatcher : Dispatcher := Dispatcher.ofTable [] 8
private def statemRecording : Dispatcher := Dispatcher.ofTable [] 8 true

private def rootEnds (expected : Outcome Term) : Concurrent.Kernel.Config Term → Bool
  | .running _ _ (some (.ok value)) false => only expected (.ok value)
  | .running _ _ (some (.error exception)) false => only expected (.error exception)
  | _ => false

/-! ### Bounded `gen_statem` and mixed `GenServer` + `gen_statem` systems -/

/-- A `gen_statem` toggle counter: each `bump` call flips between `closed` and
`open`, increments its count data, and replies `ok`. -/
private abbrev toggleCallbacks : GenStatem.Callbacks :=
  { «callback_mode/0» := some (pure (.atom "handle_event_function"))
    «init/1» := some fun count => pure (.tuple #[.atom "ok", .atom "closed", count])
    «handle_event/4» := some fun eventType content state data =>
      match eventType, content, state, data with
      | .tuple ⟨[.atom "call", from']⟩, .atom "bump", .atom "closed", .integer n =>
        pure (.tuple #[.atom "next_state", .atom "open", .integer (n + 1),
          .cons (.tuple #[.atom "reply", from', .atom "ok"]) .nil])
      | .tuple ⟨[.atom "call", from']⟩, .atom "bump", .atom "open", .integer n =>
        pure (.tuple #[.atom "next_state", .atom "closed", .integer (n + 1),
          .cons (.tuple #[.atom "reply", from', .atom "ok"]) .nil])
      | _, _, _, _ => pure (.atom "keep_state_and_data")
    hasFormatStatus := some false }

/-- A client calling `bump` on the single `gen_statem` server via `gen_statem:call/3`. -/
private abbrev bumpStatemCaller (dispatcher : Dispatcher) : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure servers
    «turn/1» := some fun servers => do
      match servers with
      | .map [(_, server)] =>
        let _ ← Erlang.gen_statem.«call/3» dispatcher server (.atom "bump") (.atom "infinity")
        pure (.tuple #[.atom "ok", servers])
      | _ => pure (.tuple #[.atom "ok", servers]) }

private def toggleRoot : Result :=
  Lynx.Servers.rootOf statemDispatcher
    [.genStatem ⟨.atom "toggle", .atom "toggle", toggleCallbacks, .integer 0⟩]
    [⟨.atom "callers", bumpStatemCaller statemDispatcher, .nil⟩] 1 2 true

/-- Two callers each bump the `gen_statem` once: every run settles with
observable state `{closed, 2}` and the expected caller map. -/
theorem bounded_concurrent_gen_statem :
    Lynx.Servers.concurrent 1 2
      (meets [.atom "toggle"] [.atom "callers"] 2 true
        [fun servers clients => .ok (.atom (if
          same (.map [(.atom "toggle", entries [([1], .tuple #[.atom "closed", .integer 2])])]) servers &&
          same (.map [(.atom "callers",
            entries [([2], .map [(.atom "toggle", .pid [1])]), ([3], .map [(.atom "toggle", .pid [1])])])]) clients
          then "true" else "false"))])
      toggleRoot :=
  Lynx.Servers.concurrent_of_check _ 1 2 160 (by lynx_check)

/-- Some run reaches the settled state `{open, 1}` with one caller. -/
private def singleToggleRoot : Result :=
  Lynx.Servers.rootOf statemDispatcher
    [.genStatem ⟨.atom "toggle", .atom "toggle", toggleCallbacks, .integer 0⟩]
    [⟨.atom "callers", bumpStatemCaller statemDispatcher, .nil⟩] 1 1 true

theorem bounded_reachable_gen_statem :
    Lynx.Servers.reachable 1 1
      (meets [.atom "toggle"] [.atom "callers"] 1 true
        [fun servers _ => .ok (.atom (if
          same (.map [(.atom "toggle", entries [([1], .tuple #[.atom "open", .integer 1])])]) servers
          then "true" else "false"))])
      singleToggleRoot :=
  Lynx.Servers.reachable_of_schedule _ 1 1 (fun _ _ => 0)
    (by lynx_concurrent_reaches (budget := 100000))

/-- A `gen_statem` returning `ignore` from `init/1` fails `rootOf` with
`{badmatch, ignore}`. -/
theorem startMembers_ignore_fails :
    Concurrent.Kernel.check (rootEnds (.error (.error (.tuple #[.atom "badmatch", .atom "ignore"])))) 64
      (.start {} (Lynx.Servers.rootOf statemDispatcher
        [.genStatem ⟨.atom "ignored", .atom "ignored",
          { «callback_mode/0» := some (pure (.atom "handle_event_function"))
            «init/1» := some fun _ => pure (.atom "ignore")
            hasFormatStatus := some false }, .nil⟩]
        [⟨.atom "callers", bumpStatemCaller statemDispatcher, .nil⟩] 1 1 false)) = true := by
  decide_check

/-- A collector that counts how many `gen_statem` events it has seen, starting
from its integer argument. -/
private abbrev countCollector : GenServer.Collector :=
  { «init/1» := some fun start => pure start
    «collect/2» := some fun _ acc =>
      match acc with
      | .integer n => pure (.integer (n + 1))
      | other => pure other
    argument := .integer 0 }

/-- Bounded `rootOf` with `histories := true` and a collector records both
the `noreply_call` and the `reply` events on a `gen_statem` call, exposing
`history` alongside `{State, Data}` in `meets`. -/
theorem bounded_gen_statem_history_collector :
    Concurrent.Kernel.check (settled 1 1 (meets [.atom "toggle"] [.atom "callers"] 1 true
        [fun servers _ => .ok (.atom (if
          same (.map [(.atom "toggle", GenServer.list [
            .map [(.atom "history", .integer 2), (.atom "pid", .pid [1]),
              (.atom "state", .tuple #[.atom "open", .integer 1])]])]) servers
          then "true" else "false"))]))
      160
      (.start {} (Lynx.Servers.rootOf statemRecording
        [.genStatem ⟨.atom "toggle", .atom "toggle", toggleCallbacks, .integer 0⟩]
        [⟨.atom "callers", bumpStatemCaller statemRecording, .nil⟩] 1 1 true false true (some countCollector))) = true := by
  decide_check

/-- A client that calls both a `GenServer` (`counter`) and a `gen_statem`
(`toggle`) on each turn. -/
private abbrev mixedCaller (dispatcher : Dispatcher) : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure servers
    «turn/1» := some fun servers => do
      match servers with
      | .map [(_, gs), (_, gsm)] =>
        let _ ← Erlang.gen_server.«call/3» dispatcher gs (.atom "bump") (.atom "infinity")
        let _ ← Erlang.gen_statem.«call/3» dispatcher gsm (.atom "bump") (.atom "infinity")
        pure (.tuple #[.atom "ok", servers])
      | _ => pure (.tuple #[.atom "ok", servers]) }

private def boundedMixedRoot : Result :=
  Lynx.Servers.rootOf statemDispatcher
    [.genServer ⟨.atom "counter", .atom "counter", counter, .integer 0⟩,
     .genStatem ⟨.atom "toggle", .atom "toggle", toggleCallbacks, .integer 0⟩]
    [⟨.atom "callers", mixedCaller statemDispatcher, .nil⟩] 1 1 true

/-- Bounded mixed `GenServer` + `gen_statem` system via `rootOf`: both servers
start in order (`[1]` and `[2]`) and expose their final states to `meets`. -/
theorem bounded_mixed_gen_server_and_gen_statem :
    Lynx.Servers.concurrent 2 1
      (meets [.atom "counter", .atom "toggle"] [.atom "callers"] 1 true
        [fun servers _ => .ok (.atom (if
          same (.map [
            (.atom "counter", entries [([1], .integer 1)]),
            (.atom "toggle", entries [([2], .tuple #[.atom "open", .integer 1])])]) servers
          then "true" else "false"))])
      boundedMixedRoot :=
  Lynx.Servers.concurrent_of_check _ 2 1 160 (by lynx_check)

/-! ### Unbounded-turn `gen_statem` exercising `state_enter`, `postpone`,
`next_event`, `state_timeout`, generic `{timeout, Name}`, and `history` -/

/-- Bounded collector for unbounded-turn `gen_statem` proofs: starts at `init`
and flips to `entered` once `state_enter` (or any event) is observed, keeping
canonical state space finite. -/
private abbrev phaseCollector : GenServer.Collector :=
  { «init/1» := some fun start => pure start
    «collect/2» := some fun event history =>
      match event with
      | .tuple ⟨[.atom "enter", _]⟩ => pure (.atom "entered")
      | _ => pure history
    argument := .atom "init" }

/-- Full-featured `gen_statem` (`gate`) exercising:
- `state_enter`: entering `working` arms a generic `{timeout, audit}` timer;
  entering `draining` arms a `state_timeout`.
- `next_event`: accepting `work` in `ready` transitions to `working` and queues
  `{next_event, internal, ack}`.
- Generic `{timeout, audit}` timer: firing transitions `working` to `draining`.
- `state_timeout`: firing replies to the caller and returns to `ready`.
- `postpone`: concurrent `work` calls arriving while `working` or `draining`
  are postponed and replayed once the machine returns to `ready`.
- `invariant`: `{State, Data}` stays well-typed and collector history stays in
  `{init, entered}`.
- `settles` (`eventually_always`): history settles into `entered`.
- `recurs` (`infinitely_often`): state returns to `ready` infinitely often. -/
private abbrev gateCallbacks : GenStatem.Callbacks :=
  { «callback_mode/0» := some (pure (.cons (.atom "handle_event_function") (.cons (.atom "state_enter") .nil)))
    «init/1» := some fun _ => pure (.tuple #[.atom "ok", .atom "ready", .atom "idle"])
    «handle_event/4» := some fun eventType content state data =>
      match eventType, content, state, data with
      | .atom "enter", _, .atom "working", _ =>
        pure (.tuple #[.atom "keep_state", data,
          .cons (.tuple #[.tuple #[.atom "timeout", .atom "audit"], .integer 10, .atom "audited"]) .nil])
      | .atom "enter", _, .atom "draining", _ =>
        pure (.tuple #[.atom "keep_state", data,
          .cons (.tuple #[.atom "state_timeout", .integer 10, .atom "done"]) .nil])
      | .tuple ⟨[.atom "call", from']⟩, .atom "work", .atom "ready", _ =>
        pure (.tuple #[.atom "next_state", .atom "working", from',
          .cons (.tuple #[.atom "next_event", .atom "internal", .atom "ack"]) .nil])
      | .atom "internal", .atom "ack", .atom "working", _ =>
        pure (.atom "keep_state_and_data")
      | .tuple ⟨[.atom "call", _]⟩, .atom "work", .atom "working", _ =>
        pure (.tuple #[.atom "keep_state_and_data", .cons (.atom "postpone") .nil])
      | .tuple ⟨[.atom "call", _]⟩, .atom "work", .atom "draining", _ =>
        pure (.tuple #[.atom "keep_state_and_data", .cons (.atom "postpone") .nil])
      | .tuple ⟨[.atom "timeout", .atom "audit"]⟩, .atom "audited", .atom "working", _ =>
        pure (.tuple #[.atom "next_state", .atom "draining", data])
      | .atom "state_timeout", .atom "done", .atom "draining", from' =>
        pure (.tuple #[.atom "next_state", .atom "ready", .atom "idle",
          .cons (.tuple #[.atom "reply", from', .atom "ok"]) .nil])
      | _, _, _, _ => pure (.atom "keep_state_and_data")
    invariant := some fun state history =>
      match state, history with
      | .tuple ⟨[.atom "ready", .atom "idle"]⟩, .atom "init"
      | .tuple ⟨[.atom "ready", .atom "idle"]⟩, .atom "entered"
      | .tuple ⟨[.atom "working", .tuple ⟨[.pid _, _]⟩]⟩, .atom "init"
      | .tuple ⟨[.atom "working", .tuple ⟨[.pid _, _]⟩]⟩, .atom "entered"
      | .tuple ⟨[.atom "draining", .tuple ⟨[.pid _, _]⟩]⟩, .atom "init"
      | .tuple ⟨[.atom "draining", .tuple ⟨[.pid _, _]⟩]⟩, .atom "entered" =>
        pure (.atom "true")
      | _, _ => pure (.atom "false")
    settles := some fun _ history =>
      match history with
      | .atom "entered" => pure (.atom "true")
      | _ => pure (.atom "false")
    recurs := [fun state _ =>
      match state with
      | .tuple ⟨[.atom "ready", _]⟩ => pure (.atom "true")
      | _ => pure (.atom "false")]
    hasFormatStatus := some false }

private abbrev workCaller (dispatcher : Dispatcher) : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure servers
    «turn/1» := some fun servers => do
      match servers with
      | .map [(_, server)] =>
        let _ ← Erlang.gen_statem.«call/3» dispatcher server (.atom "work") (.atom "infinity")
        pure (.tuple #[.atom "ok", servers])
      | _ => pure (.tuple #[.atom "ok", servers]) }

private def gateRoot (dispatcher : Dispatcher) : Result :=
  Lynx.Servers.rootOf dispatcher
    [.genStatem ⟨.atom "gate", .atom "gate", gateCallbacks, .nil⟩]
    [⟨.atom "workers", workCaller dispatcher, .nil⟩]
    (GenServer.depth dispatcher) 2 false true true (some phaseCollector)

/-- `lynx_injected_root_equivariant` automatically proves `gateRoot` equivariant
(covering `Member.genStatem`, `GenStatem.Callbacks.Equivariant`, `recurs`, and
collector). -/
theorem gateRoot_equivariant :
    ∀ ρ : Concurrent.Kernel.Renaming,
      (∀ n, (∀ group ∈ roleGroups 1 [2], n ∉ group) → ρ.number [] n = n) →
      Concurrent.Equivariant.Rel ρ [] (Lynx.applyRecording gateRoot [] 8)
        (Lynx.applyRecording gateRoot [] 8) := by
  lynx_injected_root_equivariant

/-- `lynx_injected_ghosts_alike` automatically proves `GhostsAlike` for `gateRoot`. -/
theorem gateRoot_ghosts_alike :
    Concurrent.Kernel.Closure.GhostsAlike (Lynx.applyRecording gateRoot [] 8) (fun _ => 0) (roleGroups 1 [2]) := by
  lynx_injected_ghosts_alike

/-! ### Unbounded-turn mixed `GenServer` + `gen_statem` system -/

/-- A bounded `GenServer` (`ledger`) that toggles between `even` and `odd` on
each `tick` call. -/
private abbrev ledgerCallbacks : GenServer.Callbacks :=
  { «init/1» := some fun _ => pure (.tuple #[.atom "ok", .atom "even"])
    «handle_call/3» := some fun request _ state =>
      match request, state with
      | .atom "tick", .atom "even" => pure (.tuple #[.atom "reply", .atom "ok", .atom "odd"])
      | .atom "tick", .atom "odd" => pure (.tuple #[.atom "reply", .atom "ok", .atom "even"])
      | _, _ => pure (.tuple #[.atom "reply", .atom "ok", state])
    invariant := some fun state _ =>
      match state with
      | .atom "even" | .atom "odd" => pure (.atom "true")
      | _ => pure (.atom "false") }

/-- A bounded `gen_statem` (`door`) that toggles between `{closed, ok}` and
`{open, ok}` on each `flip` call. -/
private abbrev doorCallbacks : GenStatem.Callbacks :=
  { «callback_mode/0» := some (pure (.atom "handle_event_function"))
    «init/1» := some fun _ => pure (.tuple #[.atom "ok", .atom "closed", .atom "ok"])
    «handle_event/4» := some fun eventType content state _ =>
      match eventType, content, state with
      | .tuple ⟨[.atom "call", from']⟩, .atom "flip", .atom "closed" =>
        pure (.tuple #[.atom "next_state", .atom "open", .atom "ok",
          .cons (.tuple #[.atom "reply", from', .atom "ok"]) .nil])
      | .tuple ⟨[.atom "call", from']⟩, .atom "flip", .atom "open" =>
        pure (.tuple #[.atom "next_state", .atom "closed", .atom "ok",
          .cons (.tuple #[.atom "reply", from', .atom "ok"]) .nil])
      | _, _, _ => pure (.atom "keep_state_and_data")
    invariant := some fun state _ =>
      match state with
      | .tuple ⟨[.atom "closed", .atom "ok"]⟩ | .tuple ⟨[.atom "open", .atom "ok"]⟩ =>
        pure (.atom "true")
      | _ => pure (.atom "false")
    hasFormatStatus := some false }

private abbrev mixedUnboundedCaller (dispatcher : Dispatcher) : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure servers
    «turn/1» := some fun servers => do
      match servers with
      | .map [(_, ledger), (_, door)] =>
        let _ ← Erlang.gen_server.«call/3» dispatcher ledger (.atom "tick") (.atom "infinity")
        let _ ← Erlang.gen_statem.«call/3» dispatcher door (.atom "flip") (.atom "infinity")
        pure (.tuple #[.atom "ok", servers])
      | _ => pure (.tuple #[.atom "ok", servers]) }

private def mixedUnboundedRoot (dispatcher : Dispatcher) : Result :=
  Lynx.Servers.rootOf dispatcher
    [.genServer ⟨.atom "ledger", .atom "ledger", ledgerCallbacks, .nil⟩,
     .genStatem ⟨.atom "door", .atom "door", doorCallbacks, .nil⟩]
    [⟨.atom "clients", mixedUnboundedCaller dispatcher, .nil⟩]
    (GenServer.depth dispatcher) 2 false true

/-- `lynx_injected_root_equivariant` handles mixed `Member.genServer` +
`Member.genStatem` lists cleanly. -/
theorem mixedUnboundedRoot_equivariant :
    ∀ ρ : Concurrent.Kernel.Renaming,
      (∀ n, (∀ group ∈ roleGroups 2 [2], n ∉ group) → ρ.number [] n = n) →
      Concurrent.Equivariant.Rel ρ [] (Lynx.apply mixedUnboundedRoot [] 8)
        (Lynx.apply mixedUnboundedRoot [] 8) := by
  lynx_injected_root_equivariant

-- Audit all kernel-checked bounded theorems, equivariance theorems, and the
-- new library declarations in `Lynx.Servers` and `Lynx.Equivariant.Servers`
-- under strictly standard axioms before the native-evaluated closure proofs.
run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Servers
  LynxTest.ProofAudit.checkModule `Lynx.Equivariant.Servers
  LynxTest.ProofAudit.checkModule `LynxTest.Servers.GenStatem

/-! ### Unbounded-turn closure proofs (`safely_of_closed`,
`progressing_of_closed`, `settling_of_closed`) -/

/-- Safety over any number of turns for the full-featured `gen_statem` with 2
contending clients (`postpone`, `state_enter`, `next_event`, `state_timeout`,
generic `{timeout, audit}`, and collector `history`). -/
example : safely 1 [2] (Lynx.applyRecording gateRoot [] 8) :=
  safely_of_closed (budget := 20000) (by lynx_concurrent_native)

/-- Client progress over any number of turns for `gateRoot` (neither contending
client starves despite postponement). -/
example : progressing 1 [2] (Lynx.applyRecording gateRoot [] 8) :=
  progressing_of_closed (budget := 20000) (by lynx_concurrent_native)

/-- Combined safety, client progress, `eventually_always` (`settles`), and
`infinitely_often` (`recurs`) over any number of turns for `gateRoot`. -/
example : settling 1 [2] true true (Lynx.applyRecording gateRoot [] 8) :=
  settling_of_closed (budget := 20000) (by lynx_concurrent_native)

/-- Safety and client progress over any number of turns for the mixed
`GenServer` + `gen_statem` system (`mixedUnboundedRoot`). -/
example : safely 2 [2] (Lynx.apply mixedUnboundedRoot [] 8) :=
  safely_of_closed (budget := 20000) (by lynx_concurrent_native)

example : progressing 2 [2] (Lynx.apply mixedUnboundedRoot [] 8) :=
  progressing_of_closed (budget := 20000) (by lynx_concurrent_native)

/-! ### Counterexample diagnostics for `gen_statem` failures -/

/-- A `gen_statem` that decrements its numeric data on each `dec` call,
exposing `{active, N}`. -/
private abbrev countdownStatem (start : Term) : GenStatem.Callbacks :=
  { «callback_mode/0» := some (pure (.atom "handle_event_function"))
    «init/1» := some fun _ => pure (.tuple #[.atom "ok", .atom "active", start])
    «handle_event/4» := some fun eventType content state data =>
      match eventType, content, data with
      | .tuple ⟨[.atom "call", from']⟩, .atom "dec", .integer n =>
        pure (.tuple #[.atom "next_state", state, .integer (n - 1),
          .cons (.tuple #[.atom "reply", from', .integer n]) .nil])
      | _, _, _ => pure (.atom "keep_state_and_data")
    hasFormatStatus := some false }

private abbrev decCaller (dispatcher : Dispatcher) : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure servers
    «turn/1» := some fun servers => do
      match servers with
      | .map [(_, server)] =>
        let _ ← Erlang.gen_statem.«call/3» dispatcher server (.atom "dec") (.atom "infinity")
        pure (.tuple #[.atom "ok", servers])
      | _ => pure (.tuple #[.atom "ok", servers]) }

private def «countdownStatem:server/3» (dispatcher : Dispatcher) (start turns instances : Term) : Result :=
  rootOf dispatcher
    [.genStatem ⟨.atom "fsm", .atom "fsm", countdownStatem start, .nil⟩]
    [⟨.atom "callers", decCaller dispatcher, .nil⟩] (count turns) (count instances) true

private def «countdownStatem:invariants:fsm/2» (_start state : Term) : Except Exception Term :=
  match state with
  | .tuple ⟨[.atom "active", .integer n]⟩ => .ok (if 0 ≤ n then Term.true else .atom "false")
  | _ => .ok (.atom "false")

-- Counterexample on `init/1` breaking a `gen_statem` invariant names `{State, Data}`.
/-- error: fsm's init/1 returns a state that breaks its invariant, {active, -1}. -/
#guard_msgs in
example : ∀ depth : Nat, ∀ turns instances : Term,
    invariably [fun state => «countdownStatem:invariants:fsm/2» (.integer (-1)) state = Except.ok Term.true]
      (Lynx.apply «countdownStatem:server/3» [] depth (.integer (-1)) turns instances) := by
  lynx_counterexample

-- Counterexample on a reachable `gen_statem` invariant violation reports `{active, -1}`
-- and a schedule via `findBrokenInvariant`.
/-- info: true -/
#guard_msgs in
#eval
  let report := findBrokenInvariant
    [(0, "fsm", "invariant", fun state => holdsExcept («countdownStatem:invariants:fsm/2» (.integer 1) state))]
    (fun turns instances =>
      Lynx.apply «countdownStatem:server/3» [] 8 (.integer 1) (.integer turns) (.integer instances))
    500 5000 100000
  report.startsWith "Found a schedule where fsm records a state that breaks its invariant, {active, -1},"

/-- A `gen_statem` that oscillates between `{idle, 0}` and `{busy, 0}`, violating
`eventually_always` (`settles`) requiring state `idle`. -/
private abbrev oscillatingStatem : GenStatem.Callbacks :=
  { «callback_mode/0» := some (pure (.atom "handle_event_function"))
    «init/1» := some fun _ => pure (.tuple #[.atom "ok", .atom "idle", .integer 0])
    «handle_event/4» := some fun eventType content state data =>
      match eventType, content, state with
      | .tuple ⟨[.atom "call", from']⟩, .atom "step", .atom "idle" =>
        pure (.tuple #[.atom "next_state", .atom "busy", data,
          .cons (.tuple #[.atom "reply", from', .atom "ok"]) .nil])
      | .tuple ⟨[.atom "call", from']⟩, .atom "step", .atom "busy" =>
        pure (.tuple #[.atom "next_state", .atom "idle", data,
          .cons (.tuple #[.atom "reply", from', .atom "ok"]) .nil])
      | _, _, _ => pure (.atom "keep_state_and_data")
    settles := some fun state _ =>
      match state with
      | .tuple ⟨[.atom "idle", _]⟩ => pure (.atom "true")
      | _ => pure (.atom "false")
    hasFormatStatus := some false }

private abbrev stepCaller (dispatcher : Dispatcher) : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure servers
    «turn/1» := some fun servers => do
      match servers with
      | .map [(_, server)] =>
        let _ ← Erlang.gen_statem.«call/3» dispatcher server (.atom "step") (.atom "infinity")
        pure (.tuple #[.atom "ok", servers])
      | _ => pure (.tuple #[.atom "ok", servers]) }

-- `reportProgress` reports an `eventually_always` failure naming `{busy, 0}`.
#guard
  let computation := Lynx.apply (fun dispatcher =>
    rootOf dispatcher [.genStatem ⟨.atom "osc", .atom "osc", oscillatingStatem, .nil⟩]
      [⟨.atom "callers", stepCaller dispatcher, .nil⟩] (GenServer.depth dispatcher) 1 false true) [] 8
  match reportProgress computation (fun config => safe 1 1 config && config.uncanceled) 5000
      (clientsOf 1 1) (stuck := done 1 1) (groups := roleGroups 1 [1]) (settle := true) with
  | some message =>
    (message.splitOn "{busy, 0}").length ≥ 2 && (message.splitOn "`eventually_always`").length ≥ 2
  | none => false

/-- A `gen_statem` that moves into `{stuck, 0}` on the first call and stays
there, violating `infinitely_often` (`recurs`) requiring state `ready`. -/
private abbrev stuckStatem : GenStatem.Callbacks :=
  { «callback_mode/0» := some (pure (.atom "handle_event_function"))
    «init/1» := some fun _ => pure (.tuple #[.atom "ok", .atom "ready", .integer 0])
    «handle_event/4» := some fun eventType content _ data =>
      match eventType, content with
      | .tuple ⟨[.atom "call", from']⟩, .atom "step" =>
        pure (.tuple #[.atom "next_state", .atom "stuck", data,
          .cons (.tuple #[.atom "reply", from', .atom "ok"]) .nil])
      | _, _ => pure (.atom "keep_state_and_data")
    recurs := [fun state _ =>
      match state with
      | .tuple ⟨[.atom "ready", _]⟩ => pure (.atom "true")
      | _ => pure (.atom "false")]
    hasFormatStatus := some false }

-- `reportProgress` reports an `infinitely_often` failure naming `{stuck, 0}` or server `<0.1>`.
#guard
  let computation := Lynx.apply (fun dispatcher =>
    rootOf dispatcher [.genStatem ⟨.atom "stuck", .atom "stuck", stuckStatem, .nil⟩]
      [⟨.atom "callers", stepCaller dispatcher, .nil⟩] (GenServer.depth dispatcher) 1 false true) [] 8
  match reportProgress computation (fun config => safe 1 1 config && config.uncanceled) 5000
      (clientsOf 1 1) (stuck := done 1 1) (groups := roleGroups 1 [1]) (recur := true) with
  | some message =>
    (message.splitOn "<0.1>").length ≥ 2 && (message.splitOn "`infinitely_often`").length ≥ 2
  | none => false

/-- A `gen_statem` that postpones a client's call forever while re-queueing an
internal event, starving the caller in a fair run. -/
private abbrev starvingStatem : GenStatem.Callbacks :=
  { «callback_mode/0» := some (pure (.atom "handle_event_function"))
    «init/1» := some fun _ => pure (.tuple #[.atom "ok", .atom "locked", .integer 0])
    «handle_event/4» := some fun eventType content _ _ =>
      match eventType, content with
      | .tuple ⟨[.atom "call", _]⟩, .atom "step" =>
        pure (.tuple #[.atom "keep_state_and_data",
          .cons (.atom "postpone") (.cons (.tuple #[.atom "next_event", .atom "internal", .atom "spin"]) .nil)])
      | .atom "internal", .atom "spin" =>
        pure (.tuple #[.atom "keep_state_and_data",
          .cons (.tuple #[.atom "next_event", .atom "internal", .atom "spin"]) .nil])
      | _, _ => pure (.atom "keep_state_and_data")
    hasFormatStatus := some false }

-- `reportProgress` reports starvation of client `<0.2>` when the `gen_statem`
-- postpones its call forever while spinning on internal events.
#guard
  let computation := Lynx.apply (fun dispatcher =>
    rootOf dispatcher [.genStatem ⟨.atom "starve", .atom "starve", starvingStatem, .nil⟩]
      [⟨.atom "callers", stepCaller dispatcher, .nil⟩] (GenServer.depth dispatcher) 1 false true) [] 8
  match reportProgress computation (fun config => safe 1 1 config && config.uncanceled) 5000
      (clientsOf 1 1) (stuck := done 1 1) (groups := roleGroups 1 [1]) with
  | some message =>
    (message.splitOn "<0.2>").length ≥ 2 && (message.splitOn "wait forever in a fair run").length ≥ 2
  | none => false

end LynxTest.Servers.GenStatemTests
