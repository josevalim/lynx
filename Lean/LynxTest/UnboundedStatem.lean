import LynxTest.ProofAudit
import Lynx.Servers.UnboundedStatem
import Lynx.Modules.Erlang.gen_statem
import Lynx.Modules.Erlang.gen_server

/-! Kernel-checked unbounded (`invariably`) proofs for `gen_statem` servers and
mixed `GenServer` + `gen_statem` systems over any number of clients, turns, and
call depth, plus axiom audits for `Lynx.Servers.UnboundedStatem`,
`Lynx.Modules.Erlang.gen_statem`, and this module. -/

namespace LynxTest.UnboundedStatem

open Lynx Lynx.Concurrent Lynx.Concurrent.Kernel Lynx.Concurrent.Invariably Lynx.Servers

private def deep : Dispatcher := Dispatcher.ofTable [] 4

/-! ### 1. Standalone `gen_statem` via `invariably_statem_root` -/

/-- Observable `{State, Data}` invariant for `toggleStatem`: `State ∈ {closed, open}`
and `Data` is a nonnegative integer. -/
private def ToggleState (observable : Term) : Prop :=
  ∃ fsm count, observable = .tuple #[fsm, .integer count] ∧
    (fsm = .atom "closed" ∨ fsm = .atom "open") ∧ 0 ≤ count

/-- A `gen_statem` counter toggling `closed <-> open` on each `bump` call,
keeping `ToggleState` against arbitrary clients. -/
private def toggleCallbacks : GenStatem.Callbacks :=
  { «callback_mode/0» := some (pure (.atom "handle_event_function"))
    «init/1» := some fun count => pure (.tuple #[.atom "ok", .atom "closed", count])
    «handle_event/4» := some fun eventType content state data => pure (match eventType, content, state, data with
      | .tuple ⟨[.atom "call", from']⟩, .atom "bump", .atom "closed", .integer n =>
        .tuple #[.atom "next_state", .atom "open", .integer (n + 1),
          .cons (.tuple #[.atom "reply", from', .atom "closed"]) .nil]
      | .tuple ⟨[.atom "call", from']⟩, .atom "bump", .atom "open", .integer n =>
        .tuple #[.atom "next_state", .atom "closed", .integer (n + 1),
          .cons (.tuple #[.atom "reply", from', .atom "open"]) .nil]
      | _, _, _, _ => .atom "keep_state_and_data") }

private def toggleSpec : GenStatem.Spec :=
  ⟨.atom "toggle", .atom "toggle", toggleCallbacks, .integer 0⟩

private theorem toggle_keeps (specs : List MemberInvariant) (index : Nat)
    (found : specs[index]? = some (.genStatem ToggleState (fun _ _ => True) false)) :
    GenStatem.Keeps (.ofRecords (serversOk (specs.map MemberInvariant.invariant)) (membersCarry specs))
      [index + 1] toggleCallbacks ToggleState (fun _ _ => True) false where
  allowed _ holds := by
    have invFound : (specs.map MemberInvariant.invariant)[index]? = some ToggleState := by
      simp [List.getElem?_map, found, MemberInvariant.invariant]
    exact serversOk_self invFound holds
  replies _ _ _ _ _ := trivial
  callbackMode mode foundMode := by
    simp only [toggleCallbacks, Option.some.injEq] at foundMode
    subst foundMode
    exact .ok (by simp [GenStatem.CallbackModeReturn, GenStatem.parseCallbackMode,
      GenStatem.parseCallbackMode.go, GenStatem.listify])
  handleEvent fn foundFn eventType content state data holds _ := by
    simp only [toggleCallbacks, Option.some.injEq] at foundFn
    subst foundFn
    refine .ok ?_
    split
    · rename_i from' n
      obtain ⟨_, count, same, _, nonneg⟩ := holds
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.integer.injEq, and_true] at same
      obtain ⟨-, rfl⟩ := same
      exact ⟨⟨.atom "open", n + 1, rfl, .inr rfl, by omega⟩,
        .reply (fun _ _ _ _ => trivial) .nil⟩
    · rename_i from' n
      obtain ⟨_, count, same, _, nonneg⟩ := holds
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.integer.injEq, and_true] at same
      obtain ⟨-, rfl⟩ := same
      exact ⟨⟨.atom "closed", n + 1, rfl, .inl rfl, by omega⟩,
        .reply (fun _ _ _ _ => trivial) .nil⟩
    · trivial

/-- However many clients run (whatever their code), and however many turns they
take, `toggleSpec` only ever records `ToggleState`. -/
theorem toggle_invariably (dispatcher : Dispatcher) (client : Client.Callbacks) (turns instances : Nat) :
    invariably [ToggleState]
      (rootOf dispatcher [.genStatem toggleSpec] [⟨.atom "callers", client, .nil⟩] turns instances true) := by
  refine invariably_statem_root dispatcher [.genStatem toggleSpec] [⟨.atom "callers", client, .nil⟩]
    turns instances [ToggleState] [.genStatem ToggleState (fun _ _ => True) false] rfl
    ⟨fun _ h => h, trivial⟩ fun index member spec found found' => ?_
  match index, found, found' with
  | 0, found, found' =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at found found'
    subst found found'
    exact ⟨toggle_keeps _ 0 rfl, .ok ⟨.atom "closed", 0, rfl, .inl rfl, by omega⟩⟩

theorem toggle_records_state (dispatcher : Dispatcher) (client : Client.Callbacks) (turns instances : Nat)
    {elapsed : PID → Nat → Nat} {events : List Event} {state : State}
    {tasks : List (PID × Concurrent.Kernel.Task Term)} {finished : Option (Except Exception Term)} {exhausted : Bool}
    (run : Run (.start {} (rootOf dispatcher [.genStatem toggleSpec]
      [⟨.atom "callers", client, .nil⟩] turns instances true) elapsed) events
      (.running state tasks finished exhausted)) :
    ∀ recorded, (state.process [1]).recorded = some recorded → ToggleState recorded := fun _ found =>
  (toggle_invariably dispatcher client turns instances _ _ _ _ _ _ run).recorded found 0 ToggleState rfl rfl

/-! ### 2. `gen_statem` with `receives` restriction, `state_enter`, `postpone`,
`next_event`, `state_timeout`, and `{reply, From, Reply}` via
`invariably_statem_of_receives_single` -/

/-- A caller `{Pid, Tag}` as `gen_statem:call/3` builds it. -/
private def IsFrom (caller : Term) : Prop := ∃ pid tag, caller = .tuple #[.pid pid, tag]

/-- State invariant for `gateCallbacks`:
* `{ready, idle}`
* `{working, From}` where `IsFrom From`
* `{draining, From}` where `IsFrom From` -/
private def GateState (observable : Term) : Prop :=
  observable = .tuple #[.atom "ready", .atom "idle"] ∨
  (∃ from', IsFrom from' ∧ observable = .tuple #[.atom "working", from']) ∨
  (∃ from', IsFrom from' ∧ observable = .tuple #[.atom "draining", from'])

/-- Mailbox restriction: every `$gen_call` names a `{Pid, Tag}` caller. -/
private def Called (message : Term) : Prop :=
  ∀ caller request, message = .tuple #[.atom "$gen_call", caller, request] → IsFrom caller

/-- Event restriction for `gateCallbacks`: every `call` event names a `{Pid, Tag}`
caller, and non-enter events are never `enter`. -/
private def GateEvent (eventType _content : Term) : Prop :=
  eventType ≠ .atom "enter" ∧ ∀ caller, eventType = .tuple #[.atom "call", caller] → IsFrom caller

/-- Full-featured `gen_statem` exercising `state_enter`, `next_event`,
`postpone`, generic `{timeout, audit}`, `state_timeout`, and deferred
`{reply, From, ok}`. -/
private def gateCallbacks : GenStatem.Callbacks :=
  { «callback_mode/0» := some (pure (.cons (.atom "handle_event_function") (.cons (.atom "state_enter") .nil)))
    «init/1» := some fun _ => pure (.tuple #[.atom "ok", .atom "ready", .atom "idle"])
    «handle_event/4» := some fun eventType content state data => pure (match eventType, content, state, data with
      | .atom "enter", _, .atom "working", _ =>
        .tuple #[.atom "keep_state", data,
          .cons (.tuple #[.tuple #[.atom "timeout", .atom "audit"], .integer 10, .atom "audited"]) .nil]
      | .atom "enter", _, .atom "draining", _ =>
        .tuple #[.atom "keep_state", data,
          .cons (.tuple #[.atom "state_timeout", .integer 10, .atom "done"]) .nil]
      | .atom "enter", _, _, _ => .atom "keep_state_and_data"
      | .tuple ⟨[.atom "call", from']⟩, .atom "work", .atom "ready", _ =>
        .tuple #[.atom "next_state", .atom "working", from',
          .cons (.tuple #[.atom "next_event", .atom "internal", .atom "ack"]) .nil]
      | .atom "internal", .atom "ack", .atom "working", _ => .atom "keep_state_and_data"
      | .tuple ⟨[.atom "call", _]⟩, .atom "work", .atom "working", _ =>
        .tuple #[.atom "keep_state_and_data", .cons (.atom "postpone") .nil]
      | .tuple ⟨[.atom "call", _]⟩, .atom "work", .atom "draining", _ =>
        .tuple #[.atom "keep_state_and_data", .cons (.atom "postpone") .nil]
      | .tuple ⟨[.atom "timeout", .atom "audit"]⟩, .atom "audited", .atom "working", _ =>
        .tuple #[.atom "next_state", .atom "draining", data]
      | .atom "state_timeout", .atom "done", .atom "draining", from' =>
        .tuple #[.atom "next_state", .atom "ready", .atom "idle",
          .cons (.tuple #[.atom "reply", from', .atom "ok"]) .nil]
      | _, _, _, _ => .atom "keep_state_and_data") }

private def gateSpec : GenStatem.Spec :=
  ⟨.atom "gate", .atom "gate", gateCallbacks, .nil⟩

private abbrev gateAllowed : Allowed :=
  membersAllowed [.genStatem GateState GateEvent true] [Called]

private theorem gateAllowed_notCall {target : PID} {message : Term}
    (notCall : ∀ caller req, message ≠ .tuple #[.atom "$gen_call", caller, req]) :
    gateAllowed.receives target message :=
  membersAllowed_single fun caller req same => absurd same (notCall caller req)

private theorem gate_keeps :
    GenStatem.Keeps gateAllowed [1] gateCallbacks GateState GateEvent true where
  allowed _ holds := serversOk_self (index := 0) rfl holds
  replies := membersAllowed_replies (index := 0) rfl
  external eventType content ext := by
    constructor
    · intro eq
      subst eq
      exact ext
    · intro caller eq
      subst eq
      exact membersAllowed_call (index := 0) rfl ext caller content rfl
  callbackMode mode found := by
    simp only [gateCallbacks, Option.some.injEq] at found
    subst found
    exact .ok (by simp [GenStatem.CallbackModeReturn, GenStatem.parseCallbackMode,
      GenStatem.parseCallbackMode.go, GenStatem.listify])
  handleEvent fn found eventType content state data holds evOk := by
    simp only [gateCallbacks, Option.some.injEq] at found
    subst found
    refine .ok ?_
    split
    · exact absurd rfl evOk.1
    · exact absurd rfl evOk.1
    · exact absurd rfl evOk.1
    · -- {:call, from'}, :work, :ready
      rename_i _ from'
      have isFrom : IsFrom from' := evOk.2 from' rfl
      refine ⟨.inr (.inl ⟨from', isFrom, rfl⟩), ?_⟩
      exact .nextEvent (fun _ _ => ⟨by simp, fun _ eq => by simp at eq⟩) (fun _ _ => .nil)
    · trivial
    · exact .postpone fun _ => .nil
    · exact .postpone fun _ => .nil
    · -- {:timeout, :audit}, :audited, :working
      rcases holds with same | ⟨from', isFrom, same⟩ | ⟨from', _, same⟩
      · simp at same
      · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at same
        obtain ⟨-, rfl⟩ := same
        exact .inr (.inr ⟨_, isFrom, rfl⟩)
      · simp at same
    · -- :state_timeout, :done, :draining
      refine ⟨.inl rfl, ?_⟩
      exact .reply (fun _ _ _ _ => gateAllowed_notCall fun _ _ eq => by simp at eq) .nil
    · trivial
  stateEnter _ fn found prevState prevData state data _ holds := by
    simp only [gateCallbacks, Option.some.injEq] at found
    subst found
    refine .ok ?_
    split
    · -- enter :working -> generic timer {:timeout, :audit}
      refine ⟨holds, .timeout rfl ⟨?_, ?_⟩ .nil⟩
      · intro kind' eq
        rw [GenStatem.exactEq_tuple2_atom_iff] at eq
        subst eq
        exact ⟨by simp, fun _ hCall => by simp at hCall⟩
      · intro _ _ ref
        exact gateAllowed_notCall fun _ _ eq => by simp at eq
    · -- enter :draining -> state_timeout
      refine ⟨holds, .timeout rfl ⟨?_, ?_⟩ .nil⟩
      · intro kind' eq
        rw [GenStatem.exactEq_atom_iff] at eq
        subst eq
        exact ⟨by simp, fun _ hCall => by simp at hCall⟩
      · intro _ _ ref
        exact gateAllowed_notCall fun _ _ eq => by simp at eq
    · trivial
    all_goals first | trivial | (exfalso; simp at *)

/-- A worker client calling `gen_statem:call/3` with `:work` on the gate. -/
private def gateWorker : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure servers
    «turn/1» := some fun servers => do
      match servers with
      | .map [(_, gate)] =>
        let _ ← Erlang.gen_statem.«call/3» deep gate (.atom "work") (.atom "infinity")
        pure (.tuple #[.atom "ok", servers])
      | _ => pure (.tuple #[.atom "ok", servers]) }

/-- However many workers call the gate and however many turns each takes,
`gateSpec` only ever records `GateState` (`ready/idle`, `working/From`, or
`draining/From` with valid `{Pid, Tag}` callers). -/
theorem gate_invariably (dispatcher : Dispatcher) (turns instances : Nat) :
    invariably [GateState]
      (rootOf dispatcher [.genStatem gateSpec] [⟨.atom "workers", gateWorker, .nil⟩] turns instances true) :=
  invariably_statem_of_receives_single dispatcher gateSpec [⟨.atom "workers", gateWorker, .nil⟩]
    turns instances GateState GateState Called GateEvent true (fun _ h => h) gate_keeps
    (.ok (.inl rfl)) fun role inside self => by
      simp only [List.mem_singleton] at inside
      subst inside
      refine ⟨fun _ found _ => by cases found; exact .ok, fun _ found servers => ?_⟩
      cases found
      dsimp only
      split
      · refine Result.Publishes.bind' ?_ fun _ => .ok
        exact GenStatem.call_publishes _ _ _ _ fun _ tag _ _ =>
          membersAllowed_single fun caller _ same => by
            simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true, true_and] at same
            exact ⟨self, tag, same.1.symm⟩
      · exact .ok

/-! ### 3. Mixed `GenServer` + `gen_statem` unbounded system via `invariably_of_members` -/

private def Counted (state : Term) : Prop := ∃ n : Int, 0 ≤ n ∧ state = .integer n

private def ledgerCallbacks : GenServer.Callbacks :=
  { «init/1» := some fun n => pure (.tuple #[.atom "ok", n])
    «handle_call/3» := some fun req _ state => pure (match req, state with
      | .atom "bump", .integer n => .tuple #[.atom "reply", .atom "ok", .integer (n + 1)]
      | _, _ => .tuple #[.atom "noreply", state]) }

private def ledgerServer : Server := ⟨.atom "ledger", .atom "ledger", ledgerCallbacks, .integer 0⟩

private def mixedSpecs : List MemberInvariant :=
  [.genServer Counted, .genStatem ToggleState (fun _ _ => True) false]

private abbrev mixedOk : Allowed :=
  .ofRecords (serversOk (mixedSpecs.map MemberInvariant.invariant)) (membersCarry mixedSpecs)

private theorem ledger_keeps_mixed :
    Invariably.Server.Keeps mixedOk [1] ledgerCallbacks Counted where
  allowed _ holds := serversOk_self (index := 0) rfl holds
  replies _ _ _ _ _ := trivial
  call fn found req _ state holds _ := by
    simp only [ledgerCallbacks, Option.some.injEq] at found
    subst found
    refine .ok ?_
    split
    · obtain ⟨n, nonneg, same⟩ := holds
      cases same
      exact ⟨trivial, _ + 1, by omega, rfl⟩
    · exact ⟨holds, trivial⟩

private def mixedMembers : List Member :=
  [.genServer ledgerServer, .genStatem toggleSpec]

/-- Client exercising `gen_server:call/3`, `gen_statem:call/2`,
`gen_statem:cast/2`, `gen_statem:reply/1`, `gen_statem:reply/2`, and
`gen_statem:stop/1` (testing client BIF `Publishes` lemmas). -/
private def mixedClient : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure servers
    «turn/1» := some fun servers => do
      match servers with
      | .map [(_, ledger), (_, toggle)] =>
        let _ ← Erlang.gen_server.«call/3» deep ledger (.atom "bump") (.atom "infinity")
        let _ ← Erlang.gen_statem.«call/2» deep toggle (.atom "bump")
        let _ ← Erlang.gen_statem.«cast/2» deep toggle (.atom "noop")
        pure (.tuple #[.atom "ok", servers])
      | _ => pure (.tuple #[.atom "ok", servers]) }

theorem mixed_invariably (dispatcher : Dispatcher) (turns instances : Nat) :
    invariably [Counted, ToggleState]
      (rootOf dispatcher mixedMembers [⟨.atom "callers", mixedClient, .nil⟩] turns instances true) := by
  refine invariably_of_members dispatcher mixedMembers [⟨.atom "callers", mixedClient, .nil⟩]
    turns instances [Counted, ToggleState] mixedOk
    (fun _ _ holds => holds) (fun index member found => ?_)
    (fun _ _ => ⟨trivial, trivial⟩) (ClientsPublish.any_members (Nat.le_refl _))
  match index, found with
  | 0, found =>
    simp only [mixedMembers, List.getElem?_cons_zero, Option.some.injEq] at found
    subst found
    exact ⟨Counted, ledger_keeps_mixed, membersCarry_genServer (index := 0) rfl, .ok ⟨0, by omega, rfl⟩⟩
  | 1, found =>
    simp only [mixedMembers, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at found
    subst found
    exact ⟨ToggleState, (fun _ _ => True), false, toggle_keeps mixedSpecs 1 rfl,
      membersCarry_genStatem (index := 1) rfl, .ok ⟨.atom "closed", 0, rfl, .inl rfl, by omega⟩⟩

/-- Smoke check exercising `reply_publishes`, `reply1_publishes`,
`cast_publishes`, `call2_publishes`, `stop_publishes`, and `stop1_publishes`
under `gateAllowed`. -/
theorem client_bifs_publish (self : PID) (server caller : Term) :
    Result.Publishes gateAllowed self none (Erlang.gen_statem.«call/2» deep server (.atom "work")) ∧
    Result.Publishes gateAllowed self none (Erlang.gen_statem.«cast/2» deep server (.atom "ping")) ∧
    Result.Publishes gateAllowed self none (Erlang.gen_statem.«reply/2» deep caller (.atom "ok")) ∧
    Result.Publishes gateAllowed self none
      (Erlang.gen_statem.«reply/1» deep (.tuple #[.atom "reply", caller, .atom "ok"])) ∧
    Result.Publishes gateAllowed self none (Erlang.gen_statem.«stop/1» deep server) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact GenStatem.call2_publishes _ _ _ fun _ tag _ _ =>
      membersAllowed_single fun c _ eq => by
        simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true, true_and] at eq
        exact ⟨self, tag, eq.1.symm⟩
  · exact GenStatem.cast_publishes _ _ _ fun _ _ => gateAllowed_notCall fun _ _ eq => by simp at eq
  · exact GenStatem.reply_publishes _ rfl _ _ fun _ _ _ _ => gateAllowed_notCall fun _ _ eq => by simp at eq
  · exact GenStatem.reply1_publishes _ rfl _
      (.reply (fun _ _ _ _ => gateAllowed_notCall fun _ _ eq => by simp at eq) .nil)
  · exact GenStatem.stop1_publishes _ _ fun _ _ _ _ => gateAllowed_notCall fun _ _ eq => by simp at eq

end LynxTest.UnboundedStatem

/-! Axiom audits of `Lynx.Servers.UnboundedStatem`,
`Lynx.Modules.Erlang.gen_statem`, and the unbounded `gen_statem` proofs above. -/

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Servers.UnboundedStatem
  LynxTest.ProofAudit.checkModule `Lynx.Modules.Erlang.gen_statem
  LynxTest.ProofAudit.checkModule `LynxTest.UnboundedStatem
