module

import Lynx
import Lynx.Runner.Elab
import Lynx.Modules.Erlang.erlang
import Lynx.Servers.Unbounded
import Lynx.Modules.Erlang.gen_server
meta import LynxTest.ProofAudit
-- The search runs the runtime in the interpreter, which needs its compiled code.
meta import Lynx.Modules.Erlang.erlang
meta import Lynx.Servers.Unbounded
meta import Lynx.Modules.Erlang.gen_server
meta import Lynx.Servers.Counterexample

/-! Counterexample search for concurrent checks. -/

namespace LynxTest.Counterexample
open Lynx Erlang.erlang

/-- Receive a queued message, or `timeout` when there is none. -/
private def poll : Result :=
  .receive .immediate (fun _ message => some message) fun
    | some message => .ok message
    | none => .ok (.atom "timeout")

/-- A child that sends `hello` to the PID it captured. -/
private def functions : Term.FunTable := [
  { module := "test", name := "greet", arity := 0, entry := .effectful fun dispatcher captures _ =>
      match captures.toList with
      | [parent] => «send/2» dispatcher parent (.atom "hello")
      | _ => .error .exhausted }]

private def dispatcher : Dispatcher := Dispatcher.ofTable functions 1

/-- The parent polls for the child's message, which may not have arrived yet. -/
private def race : Result := do
  let self ← «self/0» dispatcher
  let _ ← «spawn/1» dispatcher (.function false "test" "greet" 0 #[self])
  poll

private def hello : Outcome Term → Bool
  | .ok (.atom "hello") => true
  | _ => false

private def answered : Outcome Term → Bool
  | .ok (.atom "hello") | .ok (.atom "timeout") => true
  | _ => false

/--
error: Found a schedule where the program returns timeout:
  1. <0> spawns <0.1>
  2. <0> times out waiting for a message
  3. <0> exits with normal
  4. <0.1> sends hello to <0>
  5. <0.1> exits with normal
-/
#guard_msgs in
example : Concurrent.check (hello ·.outcome) 32 (.start {} race) = true := by
  lynx_counterexample
  cbv

/--
error: Found a schedule where the program returns timeout:
  1. <0> spawns <0.1>
  2. <0> times out waiting for a message
  3. <0> exits with normal
  4. <0.1> sends hello to <0>
  5. <0.1> exits with normal
where elapsed = fun _ _ => 0
-/
#guard_msgs in
example : Concurrent.Checked (hello ·.outcome) 32 race := by
  lynx_counterexample
  lynx_check_kernel

/-- Locals a tactic introduced are in the search's context. -/
example : ∀ elapsed, Concurrent.check (answered ·.outcome) 32 (.start {} race elapsed) = true := by
  intro elapsed
  lynx_counterexample
  lynx_check_kernel

/-- Without a counterexample, a `Checked` goal is left as it is. -/
example : Concurrent.Checked (answered ·.outcome) 32 race := by
  lynx_counterexample
  lynx_check_kernel

/-- Without a counterexample, the goal is left for the kernel to prove. -/
example : Concurrent.check (answered ·.outcome) 32 (.start {} race) = true := by
  lynx_counterexample
  cbv

/--
error: Found a schedule that takes more than 4 steps; increase the depth:
  1. <0> spawns <0.1>
  2. <0> times out waiting for a message
-/
#guard_msgs in
example : Concurrent.check (answered ·.outcome) 4 (.start {} race) = true := by
  lynx_counterexample
  cbv

/-- Laws state checks from some call depth on, which the search takes to be zero. -/
private def deep (depth : Nat) : Result := do
  let self ← «self/0» (Dispatcher.ofTable functions depth)
  let _ ← «spawn/1» (Dispatcher.ofTable functions depth) (.function false "test" "greet" 0 #[self])
  poll

/--
error: Found a schedule where the program returns timeout:
  1. <0> spawns <0.1>
  2. <0> times out waiting for a message
  3. <0> exits with normal
  4. <0.1> sends hello to <0>
  5. <0.1> exits with normal
where depth = 0
-/
#guard_msgs in
example (depth : Nat) : Concurrent.check (hello ·.outcome) 32 (.start {} (deep (depth + 1))) = true := by
  lynx_counterexample
  sorry

/-- Kernel evaluation proves a check, with the call depth and the time elapsed
when timers are canceled free. -/
example (depth : Nat) (elapsed : PID → Nat → Nat) :
    Concurrent.check (answered ·.outcome) 32 (.start {} (deep (depth + 1)) elapsed) = true := by
  lynx_check_kernel

/-- Let-bound locals are unfolded in the auxiliary theorem rather than passed to it. -/
example (depth : Nat) (elapsed : PID → Nat → Nat) :
    let calls := depth + 1
    Concurrent.check (answered ·.outcome) 32 (.start {} (deep calls) elapsed) = true := by
  intro calls
  lynx_check_kernel

/-- Kernel evaluation decides Erlang's term comparisons through the public
interface: atoms, numbers, tuples, lists, and maps. -/
example : (match Erlang.erlang.«</2» (.tuple #[.atom "a", .integer 1, .map [(.atom "k", .nil)]])
    (.tuple #[.atom "a", .float ⟨false, 1023, 0⟩, .map [(.atom "k", .cons (.integer 2) .nil)]]) with
    | .ok (.atom "true") => true
    | _ => false) = true := by
  lynx_check_kernel

example : (match Erlang.erlang.«=:=/2» (.map [(.atom "b", .integer 2), (.atom "a", .integer 1)])
    (.map [(.atom "a", .integer 1), (.atom "b", .integer 2)]) with
    | .ok (.atom "true") => true
    | _ => false) = true := by
  lynx_check_kernel

/-- error: lynx_counterexample runs closed programs, but this one depends on [message] -/
#guard_msgs in
example (message : Term) :
    Concurrent.check (hello ·.outcome) 32 (.start {} (pure message : Result)) = true := by
  lynx_counterexample
  sorry

/-- Calling a function value at depth 0 does not return; reports say why. -/
private def shallow : Result := do
  let self ← «self/0» dispatcher
  (Dispatcher.ofTable functions 0).call (.function false "test" "greet" 0 #[self]) #[]

/--
error: Found a schedule where the program does not return:
Runs explored did not return because:
  - the depth ran out, as each receive and each call of a function value takes one level; prove the law at a larger depth
-/
#guard_msgs in
example : Concurrent.check (hello ·.outcome) 32 (.start {} shallow) = true := by
  lynx_counterexample
  cbv

-- Each search records its reasons again.
/--
error: Found a schedule where the program does not return:
Runs explored did not return because:
  - the depth ran out, as each receive and each call of a function value takes one level; prove the law at a larger depth
-/
#guard_msgs in
example : Concurrent.check (hello ·.outcome) 32 (.start {} shallow) = true := by
  lynx_counterexample
  cbv

-- Reports name the cut off functions runs reach.
/--
error: Found a schedule where the program does not return:
Runs explored did not return because:
  - cut off Kernel.inspect/1
-/
#guard_msgs in
example : Concurrent.check (hello ·.outcome) 32
    (.start {} (.get fun _ => Result.ofExcept (Except.cutoff "Kernel.inspect/1"))) = true := by
  lynx_counterexample
  cbv

/-! ### Laws over any number of clients and moves -/

open Lynx.Servers

/-- A counter, which replies to every call with its count and decrements it. -/
private def countdown (start : Term) : GenServer.Callbacks :=
  { «init/1» := some fun _ => pure (.tuple #[.atom "ok", start])
    «handle_call/3» := some fun _ _ count => pure (match count with
      | .integer n => .tuple #[.atom "reply", count, .integer (n - 1)]
      | _ => .tuple #[.atom "reply", count, count]) }

/-- Callers, which call the counter on each move. -/
private def caller : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure servers
    «step/1» := some fun servers => do
      match servers with
      | .map [(_, server)] =>
        let _ ← Erlang.gen_server.«call/3» dispatcher server (.atom "count") (.atom "infinity")
        pure (.tuple #[.atom "ok", servers])
      | _ => pure (.tuple #[.atom "ok", servers]) }

/-- A law's root as the runner states it, starting the counter at `start`. -/
private def «countdown:server/3» (dispatcher : Dispatcher) (start moves instances : Term) : Result :=
  root dispatcher [⟨.atom "counter", .atom "counter", countdown start, .nil⟩]
    [⟨.atom "callers", caller, .nil⟩] (count moves) (count instances) true

/-- The counter's invariant as the runner states it: a nonnegative count. -/
private def «countdown:invariant:counter/2» (_start state : Term) : Except Exception Term :=
  match state with
  | .integer n => .ok (if 0 ≤ n then Term.true else .atom "false")
  | _ => .ok (.atom "false")

/--
error: Found a schedule where counter records a state that breaks its invariant, -1, with 2 clients of each role, each taking up to 1 move:
  1. <0> reads whether <0> is alive: true
  2. <0> spawns <0.1>
  3. <0.1> sends {ack, #Ref<0.1>, {ok, <0.1>}} to <0>
  4. <0> takes {ack, #Ref<0.1>, {ok, <0.1>}} from <0.1> into its mailbox
  5. <0> receives {ack, #Ref<0.1>, {ok, <0.1>}}
  6. <0> demonitors and flushes #Ref<0.2>, which was active
  7. <0> spawns <0.2>
  8. <0> spawns <0.3>
  9. <0.3> monitors <0.1>, getting #Ref<0.3.1>
  10. <0.3> sends {'$gen_call', {<0.3>, #Ref<0.3.1>}, count} to <0.1>
  11. <0.1> is monitored by <0.3> with #Ref<0.3.1>
  12. <0.1> takes {'$gen_call', {<0.3>, #Ref<0.3.1>}, count} from <0.3> into its mailbox
  13. <0.1> receives {'$gen_call', {<0.3>, #Ref<0.3.1>}, count}
  14. <0.2> monitors <0.1>, getting #Ref<0.2.1>
  15. <0.2> sends {'$gen_call', {<0.2>, #Ref<0.2.1>}, count} to <0.1>
  16. <0.1> sends {#Ref<0.3.1>, 1} to <0.3>
  17. <0.3> takes {#Ref<0.3.1>, 1} from <0.1> into its mailbox
  18. <0.3> receives {#Ref<0.3.1>, 1}
  19. <0.1> is monitored by <0.2> with #Ref<0.2.1>
  20. <0.1> takes {'$gen_call', {<0.2>, #Ref<0.2.1>}, count} from <0.2> into its mailbox
  21. <0.1> receives {'$gen_call', {<0.2>, #Ref<0.2.1>}, count}
-/
#guard_msgs in
example : ∀ depth : Nat, ∀ moves instances : Term,
    invariably [fun state => «countdown:invariant:counter/2» (.integer 1) state = Except.ok Term.true]
      (Lynx.apply «countdown:server/3» [] depth (.integer 1) moves instances) := by
  lynx_counterexample

/-- error: counter's init/1 returns a state that breaks its invariant, -1. -/
#guard_msgs in
example : ∀ depth : Nat, ∀ moves instances : Term,
    invariably [fun state => «countdown:invariant:counter/2» (.integer (-1)) state = Except.ok Term.true]
      (Lynx.apply «countdown:server/3» [] depth (.integer (-1)) moves instances) := by
  intro depth moves instances
  lynx_counterexample

/-- error: lynx_counterexample runs closed programs, but this law depends on [start] -/
#guard_msgs in
example (start : Term) : ∀ depth : Nat, ∀ moves instances : Term,
    invariably [fun state => «countdown:invariant:counter/2» start state = Except.ok Term.true]
      (Lynx.apply «countdown:server/3» [] depth start moves instances) := by
  lynx_counterexample

/-- A server that keeps any state, besides the counter. -/
private def «pair:server/3» (dispatcher : Dispatcher) (start moves instances : Term) : Result :=
  root dispatcher [⟨.atom "idle", .atom "idle", { «init/1» := some fun _ => pure (.tuple #[.atom "ok", .nil]) }, .nil⟩,
    ⟨.atom "counter", .atom "counter", countdown start, .nil⟩]
    [⟨.atom "callers", pairCaller, .nil⟩] (count moves) (count instances) true
where
  /-- Callers, which call the counter, the second server, on each move. -/
  pairCaller : Client.Callbacks :=
    { «init/2» := some fun servers _ => pure servers
      «step/1» := some fun servers => do
        match servers with
        | .map [_, (_, server)] =>
          let _ ← Erlang.gen_server.«call/3» dispatcher server (.atom "count") (.atom "infinity")
          pure (.tuple #[.atom "ok", servers])
        | _ => pure (.tuple #[.atom "ok", servers]) }

/-- The counter's invariant, applying function values: a nonnegative count. -/
private def «pair:invariant:counter/2» (_dispatcher : Dispatcher) (_start state : Term) : Result :=
  match state with
  | .integer n => .ok (if 0 ≤ n then Term.true else .atom "false")
  | _ => .ok (.atom "false")

-- A server without an invariant is not checked, and the counter is the second.
/--
error: counter's init/1 returns a state that breaks its invariant, -1.
-/
#guard_msgs in
example : ∀ depth : Nat, ∀ moves instances : Term,
    invariably [fun _ => True,
      fun state => ∃ invariantDepth : Nat,
        Lynx.apply «pair:invariant:counter/2» [] invariantDepth (.integer (-1)) state = Result.ok Term.true]
      (Lynx.apply «pair:server/3» [] depth (.integer (-1)) moves instances) := by
  lynx_counterexample

-- A counter that starts high enough for every run keeps its invariant.
/--
error: lynx_counterexample found no run where a server records a state that breaks its invariant, exploring the law with:
  * 1 client of each role, each taking up to 1 move: 28 configurations
  * 2 clients of each role, each taking up to 1 move: 200 configurations
  * 1 client of each role, each taking up to 2 moves: 41 configurations
  * 2 clients of each role, each taking up to 2 moves: 653 configurations
  * 3 clients of each role, each taking up to 1 move: 2056 configurations
  * 3 clients of each role, each taking up to 2 moves: 15841 configurations
Delivering the messages each server received in runs of the law to the states it waited in:
  * counter keeps its invariant handling each of the 6 messages it received in each of the 7 states it waited in (42 pairs).
So the invariants look inductive over the messages the clients send. What may remain:
  * the proof: Lynx.Servers.invariably_root with these invariants, showing that each server's init/1 establishes its invariant and that each of its callbacks keeps it, from any state that satisfies it and for any message (Lynx.Servers.GenServer.Keeps),
  * a state no run reached that satisfies an invariant, from which a callback breaks it: then prove a stronger invariant that excludes such states and implies the law's,
  * a message no run sent at these bounds, from which a callback may break an invariant: the proof must handle it too, or restrict what the server receives with Lynx.Servers.invariably_of_receives when the clients never send it,
  * or the law fails in a run with more clients or moves than the bounds explored, which went up to 3 clients of each role, each taking up to 2 moves.
-/
#guard_msgs in
example : ∀ depth : Nat, ∀ moves instances : Term,
    invariably [fun state => «countdown:invariant:counter/2» (.integer 10) state = Except.ok Term.true]
      (Lynx.apply «countdown:server/3» [] depth (.integer 10) moves instances) := by
  lynx_counterexample

/-- A gate, which counts the callers that opened it and did not close it yet. -/
private def gate : GenServer.Callbacks :=
  { «init/1» := some fun _ => pure (.tuple #[.atom "ok", .integer 0])
    «handle_call/3» := some fun request _ count => pure (match request, count with
      | .atom "open", .integer n => .tuple #[.atom "reply", .atom "ok", .integer (n + 1)]
      | .atom "close", .integer n => .tuple #[.atom "reply", .atom "ok", .integer (n - 1)]
      | _, _ => .tuple #[.atom "reply", .atom "ok", count]) }

/-- Visitors, which open the gate and close it on each move. -/
private def visitor : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure servers
    «step/1» := some fun servers => do
      match servers with
      | .map [(_, server)] =>
        let _ ← Erlang.gen_server.«call/3» dispatcher server (.atom "open") (.atom "infinity")
        let _ ← Erlang.gen_server.«call/3» dispatcher server (.atom "close") (.atom "infinity")
        pure (.tuple #[.atom "ok", servers])
      | _ => pure (.tuple #[.atom "ok", servers]) }

private def «gate:server/2» (dispatcher : Dispatcher) (moves instances : Term) : Result :=
  root dispatcher [⟨.atom "gate", .atom "gate", gate, .nil⟩] [⟨.atom "visitors", visitor, .nil⟩]
    (count moves) (count instances) true

private def «gate:invariant:gate/1» (state : Term) : Except Exception Term :=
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
The state was reached and the message was sent in runs of the law, so no invariant proves the law with Lynx.Servers.invariably_root or Lynx.Servers.invariably_of_receives, which consider each server alone. Either:
  * the law fails in a run with more clients or moves than the bounds explored, which went up to 3 clients of each role, each taking up to 2 moves, in which the state meets the message,
  * or the law holds only because of the order in which clients send their messages, which a proof must show of the clients and servers together.
No run where a server records a state that breaks its invariant was found, exploring the law with:
  * 1 client of each role, each taking up to 1 move: 40 configurations
  * 2 clients of each role, each taking up to 1 move: 516 configurations
  * 1 client of each role, each taking up to 2 moves: 65 configurations
  * 2 clients of each role, each taking up to 2 moves: 1713 configurations
  * 3 clients of each role, each taking up to 1 move: 8368 configurations
  * 3 clients of each role, each taking up to 2 moves: 53145 configurations
-/
#guard_msgs in
example : ∀ depth : Nat, ∀ moves instances : Term,
    invariably [fun state => «gate:invariant:gate/1» state = Except.ok Term.true]
      (Lynx.apply «gate:server/2» [] depth moves instances) := by
  lynx_counterexample

end LynxTest.Counterexample

-- The theorems lynx_check_kernel adds use only the standard axioms.
run_cmd LynxTest.ProofAudit.checkModule `LynxTest.Counterexample
