module

import Lynx
import Lynx.Runner.Elab
import Lynx.Modules.Erlang.erlang
import Lynx.Servers.Unbounded
import Lynx.Modules.Erlang.gen_server
import Lynx.Modules.Elixir.Lynx.Client
-- The search runs the runtime in the interpreter, which needs its compiled code.
meta import Lynx.Modules.Erlang.erlang
meta import Lynx.Servers.Unbounded
meta import Lynx.Modules.Erlang.gen_server
meta import Lynx.Modules.Elixir.Lynx.Client
meta import Lynx.Servers.Counterexample

/-! Counterexample search for laws over any number of clients and turns. -/

namespace LynxTest.Counterexample
open Lynx

/-- The dispatcher clients call servers through, with no functions of its own. -/
private def dispatcher : Dispatcher := Dispatcher.ofTable [] 1

open Lynx.Servers

/-- A counter, which replies to every call with its count and decrements it. -/
private def countdown (start : Term) : GenServer.Callbacks :=
  { «init/1» := some fun _ => pure (.tuple #[.atom "ok", start])
    «handle_call/3» := some fun _ _ count => pure (match count with
      | .integer n => .tuple #[.atom "reply", count, .integer (n - 1)]
      | _ => .tuple #[.atom "reply", count, count]) }

/-- Callers, which call the counter on each turn. -/
private def caller : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure servers
    «turn/1» := some fun servers => do
      match servers with
      | .map [(_, server)] =>
        let _ ← Erlang.gen_server.«call/3» dispatcher server (.atom "count") (.atom "infinity")
        pure (.tuple #[.atom "ok", servers])
      | _ => pure (.tuple #[.atom "ok", servers]) }

/-- A law's root as the runner states it, starting the counter at `start`. -/
private def «countdown:server/3» (dispatcher : Dispatcher) (start turns instances : Term) : Result :=
  root dispatcher [⟨.atom "counter", .atom "counter", countdown start, .nil⟩]
    [⟨.atom "callers", caller, .nil⟩] (count turns) (count instances) true

/-- The counter's invariant as the runner states it: a nonnegative count. -/
private def «countdown:invariants:counter/2» (_start state : Term) : Except Exception Term :=
  match state with
  | .integer n => .ok (if 0 ≤ n then Term.true else .atom "false")
  | _ => .ok (.atom "false")

/--
error: Found a schedule where counter records a state that breaks its invariant, -1, with 2 clients of each role, each taking up to 1 turn:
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
example : ∀ depth : Nat, ∀ turns : Term, ∀ instances : Nat,
    invariably [fun state => «countdown:invariants:counter/2» (.integer 1) state = Except.ok Term.true]
      (Lynx.apply «countdown:server/3» [] depth (.integer 1) turns (.integer instances)) := by
  lynx_counterexample

/-- error: counter's init/1 returns a state that breaks its invariant, -1. -/
#guard_msgs in
example : ∀ depth : Nat, ∀ turns : Term, ∀ instances : Nat,
    invariably [fun state => «countdown:invariants:counter/2» (.integer (-1)) state = Except.ok Term.true]
      (Lynx.apply «countdown:server/3» [] depth (.integer (-1)) turns (.integer instances)) := by
  intro depth turns instances
  lynx_counterexample

/-- error: lynx_counterexample runs closed programs, but this law depends on [start] -/
#guard_msgs in
example (start : Term) : ∀ depth : Nat, ∀ turns : Term, ∀ instances : Nat,
    invariably [fun state => «countdown:invariants:counter/2» start state = Except.ok Term.true]
      (Lynx.apply «countdown:server/3» [] depth start turns (.integer instances)) := by
  lynx_counterexample

/-- A server that keeps any state, besides the counter. -/
private def «pair:server/3» (dispatcher : Dispatcher) (start turns instances : Term) : Result :=
  root dispatcher [⟨.atom "idle", .atom "idle", { «init/1» := some fun _ => pure (.tuple #[.atom "ok", .nil]) }, .nil⟩,
    ⟨.atom "counter", .atom "counter", countdown start, .nil⟩]
    [⟨.atom "callers", pairCaller, .nil⟩] (count turns) (count instances) true
where
  /-- Callers, which call the counter, the second server, on each turn. -/
  pairCaller : Client.Callbacks :=
    { «init/2» := some fun servers _ => pure servers
      «turn/1» := some fun servers => do
        match servers with
        | .map [_, (_, server)] =>
          let _ ← Erlang.gen_server.«call/3» dispatcher server (.atom "count") (.atom "infinity")
          pure (.tuple #[.atom "ok", servers])
        | _ => pure (.tuple #[.atom "ok", servers]) }

/-- The counter's invariant, applying function values: a nonnegative count. -/
private def «pair:invariants:counter/2» (_dispatcher : Dispatcher) (_start state : Term) : Result :=
  match state with
  | .integer n => .ok (if 0 ≤ n then Term.true else .atom "false")
  | _ => .ok (.atom "false")

-- A server without an invariant is not checked, and the counter is the second.
/--
error: counter's init/1 returns a state that breaks its invariant, -1.
-/
#guard_msgs in
example : ∀ depth : Nat, ∀ turns : Term, ∀ instances : Nat,
    invariably [fun _ => True,
      fun state => ∃ invariantDepth : Nat,
        Lynx.apply «pair:invariants:counter/2» [] invariantDepth (.integer (-1)) state = Result.ok Term.true]
      (Lynx.apply «pair:server/3» [] depth (.integer (-1)) turns (.integer instances)) := by
  lynx_counterexample

-- A counter that starts high enough for every run keeps its invariant.
/--
error: lynx_counterexample found no run where a server records a state that breaks its invariant, exploring the law with:
  * 1 client of each role, each taking up to 1 turn: 26 configurations
  * 2 clients of each role, each taking up to 1 turn: 167 configurations
  * 1 client of each role, each taking up to 2 turns: 38 configurations
  * 2 clients of each role, each taking up to 2 turns: 530 configurations
  * 3 clients of each role, each taking up to 1 turn: 1565 configurations
  * 3 clients of each role, each taking up to 2 turns: 11898 configurations
Delivering the messages each server received in runs of the law to the states it waited in:
  * counter keeps its invariant handling each of the 6 messages it received in each of the 7 states it waited in (42 pairs).
So the invariants look inductive over the messages the clients send. What may remain:
  * the proof: Lynx.Concurrent.Invariably.root with these invariants, showing that each server's init/1 establishes its invariant and that each of its callbacks keeps it, from any state that satisfies it and for any message (Lynx.Concurrent.Invariably.Server.Keeps),
  * a state no run reached that satisfies an invariant, from which a callback breaks it: then prove a stronger invariant that excludes such states and implies the law's,
  * a message no run sent at these bounds, from which a callback may break an invariant: the proof must handle it too, or restrict what the server receives with Lynx.Concurrent.Invariably.of_receives when the clients never send it,
  * or the law fails in a run with more clients or turns than the bounds explored, which went up to 3 clients of each role, each taking up to 2 turns.
-/
#guard_msgs in
example : ∀ depth : Nat, ∀ turns : Term, ∀ instances : Nat,
    invariably [fun state => «countdown:invariants:counter/2» (.integer 10) state = Except.ok Term.true]
      (Lynx.apply «countdown:server/3» [] depth (.integer 10) turns (.integer instances)) := by
  lynx_counterexample

/-- What a law states with `always:`: the counter stays at least 9. -/
private def atLeastNine (servers _clients : Term) : Except Exception Term :=
  match servers with
  | .map [(_, .cons entry .nil)] => match Term.getMapKeys [.atom "state"] entry with
    | [.integer n] => .ok (if 9 ≤ n then Term.true else .atom "false")
    | _ => .ok Term.true
  | _ => .ok Term.true

-- A law that states `always:` is searched for a point where its checks fail.
/--
error: Found a schedule where the law's always: does not hold, with 2 clients of each role, each taking up to 1 turn:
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
  11. <0.2> monitors <0.1>, getting #Ref<0.2.1>
  12. <0.2> sends {'$gen_call', {<0.2>, #Ref<0.2.1>}, count} to <0.1>
  13. <0.1> is monitored by <0.3> with #Ref<0.3.1>
  14. <0.1> takes {'$gen_call', {<0.3>, #Ref<0.3.1>}, count} from <0.3> into its mailbox
  15. <0.1> receives {'$gen_call', {<0.3>, #Ref<0.3.1>}, count}
  16. <0.1> sends {#Ref<0.3.1>, 10} to <0.3>
  17. <0.3> takes {#Ref<0.3.1>, 10} from <0.1> into its mailbox
  18. <0.3> receives {#Ref<0.3.1>, 10}
  19. <0.1> is monitored by <0.2> with #Ref<0.2.1>
  20. <0.1> takes {'$gen_call', {<0.2>, #Ref<0.2.1>}, count} from <0.2> into its mailbox
  21. <0.1> receives {'$gen_call', {<0.2>, #Ref<0.2.1>}, count}
The servers last carried #{counter => [#{pid => <0.1>, state => 8}]}, and the clients #{callers => [#{pid => <0.2>, state => #{counter => <0.1>}}, #{pid => <0.3>, state => #{counter => <0.1>}}]}.
-/
#guard_msgs in
example : ∀ depth : Nat, ∀ turns : Term, ∀ instances : Nat,
    Lynx.Servers.always [.atom "counter"] [.atom "callers"] instances [atLeastNine]
      (Lynx.apply «countdown:server/3» [] depth (.integer 10) turns (.integer instances)) := by
  lynx_counterexample

/-- Callers that never call. -/
private def idle : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure servers
    «turn/1» := some fun servers => pure (.tuple #[.atom "ok", servers]) }

private def «idle:server/2» (dispatcher : Dispatcher) (turns instances : Term) : Result :=
  root dispatcher [⟨.atom "counter", .atom "counter", countdown (.integer 10), .nil⟩]
    [⟨.atom "callers", idle, .nil⟩] (count turns) (count instances) true

-- Callers that never call leave the counter at 10, which the search reports
-- with what it explored.
/--
error: lynx_counterexample found no run where the law's always: does not hold, exploring the law with:
  * 1 client of each role, each taking up to 1 turn: 21 configurations
  * 2 clients of each role, each taking up to 1 turn: 71 configurations
  * 1 client of each role, each taking up to 2 turns: 23 configurations
  * 2 clients of each role, each taking up to 2 turns: 95 configurations
  * 3 clients of each role, each taking up to 1 turn: 321 configurations
  * 3 clients of each role, each taking up to 2 turns: 527 configurations
So what may remain:
  * the proof: Lynx.Concurrent.Always.of_traced, with what each process guarantees of its own events, and what they imply at a point of a run,
  * or the law fails in a run with more clients or turns than the bounds explored, which went up to 3 clients of each role, each taking up to 2 turns.
-/
#guard_msgs in
example : ∀ depth : Nat, ∀ turns : Term, ∀ instances : Nat,
    Lynx.Servers.always [.atom "counter"] [.atom "callers"] instances [atLeastNine]
      (Lynx.apply «idle:server/2» [] depth turns (.integer instances)) := by
  lynx_counterexample

/-- Callers that record `busy` in the middle of each turn, and end it as they started. -/
private def busy : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure servers
    «turn/1» := some fun servers => do
      let _ ← Elixir.Lynx.Client.«update/1» dispatcher (.atom "busy")
      pure (.tuple #[.atom "ok", servers]) }

private def «busy:server/2» (dispatcher : Dispatcher) (turns instances : Term) : Result :=
  root dispatcher [⟨.atom "counter", .atom "counter", countdown (.integer 10), .nil⟩]
    [⟨.atom "callers", busy, .nil⟩] (count turns) (count instances) true

/-- No caller is `busy`. -/
private def idleCallers (_servers clients : Term) : Except Exception Term :=
  match clients with
  | .map [(_, entries)] =>
    .ok (if (Term.properList? entries).getD [] |>.any (fun entry =>
      Term.getMapKeys [.atom "state"] entry == [.atom "busy"]) then .atom "false" else Term.true)
  | _ => .ok Term.true

-- A state a client records in the middle of a turn is what `always:` reads.
/--
error: Found a schedule where the law's always: does not hold, with 1 client of each role, each taking up to 1 turn:
  1. <0> reads whether <0> is alive: true
  2. <0> spawns <0.1>
  3. <0.1> sends {ack, #Ref<0.1>, {ok, <0.1>}} to <0>
  4. <0> takes {ack, #Ref<0.1>, {ok, <0.1>}} from <0.1> into its mailbox
  5. <0> receives {ack, #Ref<0.1>, {ok, <0.1>}}
  6. <0> demonitors and flushes #Ref<0.2>, which was active
  7. <0> spawns <0.2>
The servers last carried #{counter => [#{pid => <0.1>, state => 10}]}, and the clients #{callers => [#{pid => <0.2>, state => busy}]}.
-/
#guard_msgs in
example : ∀ depth : Nat, ∀ turns : Term, ∀ instances : Nat,
    Lynx.Servers.always [.atom "counter"] [.atom "callers"] instances [idleCallers]
      (Lynx.apply «busy:server/2» [] depth turns (.integer instances)) := by
  lynx_counterexample

/-- The counter of `countdown`, keeping its history, whose invariant rejects
any history with an event. -/
private def eventless : GenServer.Callbacks :=
  { countdown (.integer 0) with
    invariant := some fun _ history => pure (match history with
      | .nil => Term.true
      | _ => .atom "false") }

-- A counterexample shows what the invariant of a server that keeps its
-- history rejected: the state, the history, and the events of the callback.
/--
error: Found a schedule where the program exits with {lynx_invariant, false}:
  1. <0> reads whether <0> is alive: true
  2. <0> spawns <0.1>
  3. <0.1> sends {ack, #Ref<0.1>, {ok, <0.1>}} to <0>
  4. <0> takes {ack, #Ref<0.1>, {ok, <0.1>}} from <0.1> into its mailbox
  5. <0> receives {ack, #Ref<0.1>, {ok, <0.1>}}
  6. <0> demonitors and flushes #Ref<0.2>, which was active
  7. <0> spawns <0.2>
  8. <0.2> monitors <0.1>, getting #Ref<0.2.1>
  9. <0.2> sends {'$gen_call', {<0.2>, #Ref<0.2.1>}, count} to <0.1>
  10. <0.1> is monitored by <0.2> with #Ref<0.2.1>
  11. <0.1> takes {'$gen_call', {<0.2>, #Ref<0.2.1>}, count} from <0.2> into its mailbox
  12. <0.1> receives {'$gen_call', {<0.2>, #Ref<0.2.1>}, count}
  13. <0.1> exits with {lynx_invariant, false}
  14. <0.1>, which ended, signals its links, watchers or requesters, or gives a table to its heir or deletes it
  15. <0> handles exit signal {lynx_invariant, false} from linked <0.1>
  16. <0.1>, which ended, signals its links, watchers or requesters, or gives a table to its heir or deletes it
  17. <0.2> handles DOWN for #Ref<0.2.1> from <0.1> with {lynx_invariant, false}
  18. <0.2> receives {'DOWN', #Ref<0.2.1>, process, <0.1>, {lynx_invariant, false}}
  19. <0.2> exits with {{lynx_invariant, false}, {gen_server, call, [<0.1>, count, infinity]}}
The invariant of <0.1> returned false after the events [{call, count, 0, {<0.2>, #Ref<0.2.1>}}], with state -1 and history [{call, count, 0, {<0.2>, #Ref<0.2.1>}}]
-/
#guard_msgs in
example : Concurrent.Kernel.check (fun _ => false) 64
    (.start {} (root dispatcher [⟨.atom "counter", .atom "counter", eventless, .nil⟩]
      [⟨.atom "callers", caller, .nil⟩] 1 1 false false true)) = true := by
  lynx_counterexample
  cbv

end LynxTest.Counterexample

