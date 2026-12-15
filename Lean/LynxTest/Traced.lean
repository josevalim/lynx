module

import Lynx
import Lynx.Runner.Traced

/-! `lynx_traced` steps through code judged by `Lynx.Concurrent.Always.Returns`, and
leaves only the obligations of its steps. -/

namespace LynxTest.Traced

open Lynx Lynx.Concurrent Lynx.Concurrent.Always Lynx.Concurrent.Kernel

private def anything : Allowed := .ofRecords fun _ _ => True

/-- Every process sends only `ping`. -/
private def pings : Guarantee :=
  .ofSends (fun _ _ message => message = .atom "ping") (fun _ _ _ => True) (fun _ _ _ => True)

/-- Sends `ping` or `pong` to itself, as `count` is positive or not, then
receives `ping` or times out. -/
private def echo (dispatcher : Dispatcher) (count : Int) : Result := do
  let me ← Erlang.erlang.«self/0» dispatcher
  let _ ← Erlang.erlang.«send/2» dispatcher me (.atom (if 0 < count then "ping" else "pong"))
  Result.receiveWith (.atom "infinity") (fun _ message => match message with | .atom "ping" => some () | _ => none)
    fun | some () => pure (.atom "pong") | none => pure (.atom "timeout")

-- It reads the pid, splits on the condition, sends, and selects the clause the
-- message matched, leaving what the guarantee says of each send and receive,
-- and what each clause returns.
example (dispatcher : Dispatcher) (self : PID) (count : Int) (positive : 0 < count) :
    Returns anything pings self []
      (fun history value => (value = .atom "pong" ∧
        ∃ sender, history = [.receive self sender (.atom "ping"), .send self self (.atom "ping")]) ∨
        value = .atom "timeout") (fun _ _ => True) (echo dispatcher count) := by
  unfold echo
  lynx_traced [positive]
  all_goals first
    | exact (Guarantee.ofSends_send).mpr rfl
    | exact fun _ _ _ => Guarantee.ofSends_silent rfl fun _ _ => trivial
    | exact Guarantee.ofSends_silent rfl fun _ _ => trivial
    | exact .inl ⟨rfl, _, rfl⟩
    | exact .inr rfl

/-- Sends `ping` to each pid of a list. -/
private def pingAll (dispatcher : Dispatcher) : Term → Result
  | .cons (.pid pid) rest => do
    let _ ← Erlang.erlang.«send/2» dispatcher (.pid pid) (.atom "ping")
    pingAll dispatcher rest
  | _ => pure (.atom "ok")

private theorem pingAll_returns (dispatcher : Dispatcher) (self : PID) (pids : Term) :
    ∀ history, Returns anything pings self history (fun _ value => value = .atom "ok") (fun _ _ => True)
      (pingAll dispatcher pids) := by
  induction pids with
  | cons head rest _ ih =>
    intro history
    cases head <;> unfold pingAll <;> lynx_traced using [ih _]
    all_goals first | exact (Guarantee.ofSends_send).mpr rfl | trivial
  | _ => intro history; unfold pingAll; lynx_traced

-- A recursive call is judged by a lemma about it, and what follows goes on
-- from what the lemma says it returns.
example (dispatcher : Dispatcher) (self : PID) (pids : Term) :
    Returns anything pings self [] (fun _ value => value = Term.atom "done") (fun _ _ => True)
      (do
        let _ ← pingAll dispatcher pids
        pure (Term.atom "done") : Result) := by
  lynx_traced using [pingAll_returns dispatcher self pids _]

-- A guard comparing integers splits on a Lean equality, whichever way the
-- integers are computed.
example (self : PID) (items : List Term) (count : Int) :
    Returns anything pings self [] (fun _ value => (value = .atom "all" ∧ (items.length : Int) = count) ∨
        (value = .atom "some" ∧ (items.length : Int) ≠ count)) (fun _ _ => True)
      (do
        let length ← Result.ofExcept (Erlang.erlang.«length/1» (Term.list items))
        let same ← Result.ofExcept (Erlang.erlang.«==/2» length (.integer count))
        match same with
        | .atom "true" => pure (Term.atom "all")
        | _ => pure (Term.atom "some") : Result) := by
  lynx_traced
  · exact .inl ⟨rfl, trivial⟩
  · exact .inr ⟨rfl, ‹_›⟩

-- A choice continues only with a value of its domain, from either history.
example (dispatcher : Dispatcher) (self : PID) :
    Returns anything pings self [] (fun _ value => value = .atom "x" ∨ value = .atom "y") (fun _ _ => True)
      (Elixir.Lynx.Client.«choose/1» dispatcher (Term.list [.atom "x", .atom "y"])) := by
  lynx_traced
  all_goals first | exact Guarantee.ofSends_quiet rfl | simp

-- A choice from a domain with a variable keeps the variable's name, and a
-- choice from a range goes on with each of its integers.
example (dispatcher : Dispatcher) (self : PID) (other : Term) :
    Returns anything pings self [] (fun _ value => value = .atom "x" ∨ value = other) (fun _ _ => True)
      (Elixir.Lynx.Client.«choose/1» dispatcher (Term.list [.atom "x", other])) := by
  lynx_traced
  all_goals first | exact Guarantee.ofSends_quiet rfl | exact .inl rfl | exact .inr rfl

example (dispatcher : Dispatcher) (self : PID) :
    Returns anything pings self [] (fun _ value => value = .integer 1 ∨ value = .integer 2) (fun _ _ => True)
      (Elixir.Lynx.Client.«choose/1» dispatcher (.map [(.atom "__struct__", .atom "Elixir.Range"),
        (.atom "first", .integer 1), (.atom "last", .integer 2), (.atom "step", .integer 1)])) := by
  lynx_traced
  all_goals first | exact Guarantee.ofSends_quiet rfl | simp

-- Without system messages, a server may be cast to but never stopped.
example (pid : PID) (caller request : Term) :
    (Allowed.withoutSystem fun _ _ => True).receives pid (.tuple #[.atom "$gen_cast", request]) ∧
      ¬(Allowed.withoutSystem fun _ _ => True).receives pid
        (.tuple #[.atom "system", caller, .tuple #[.atom "terminate", .atom "normal"]]) :=
  ⟨by simp [Allowed.withoutSystem], Allowed.withoutSystem_system⟩

-- With one server and two roles of two clients each, `[5]` is the second
-- client of the second role, and no process after the last client, nor the
-- root, has a part.
example (server : ServerPart) (first second : PID → ClientPart) :
    Guarantee.roleParts anything [server] [first, second] 2 [5] =
        some (.client (second [5]).invariant (second [5]).sends (second [5]).carries) ∧
      Guarantee.roleParts anything [server] [first, second] 2 [6] = none ∧
      Guarantee.roleParts anything [server] [first, second] 2 [] = none := by
  simp [Guarantee.roleParts]

/-! ### Points of a run -/

-- An event sends one message unless the runtime makes it: an ETS table
-- created with a heir sends either transfer, so the messages differ.
example (self heir : PID) (data reply : Term) :
    Sends self (.request self (.etsNew "t" .set .protected (some (heir, some data))) (some reply))
        (Table.transfer [1] self data) ∧
      Sends self (.request self (.etsNew "t" .set .protected (some (heir, some data))) (some reply))
        (Table.transfer [2] self data) :=
  ⟨.inr ⟨_, _, heir, rfl, rfl, _, _, rfl⟩, .inr ⟨_, _, heir, rfl, rfl, _, _, rfl⟩⟩

example (self target : PID) (message message' : Term) (plain : ¬RuntimeMade message)
    (second : Sends self (.send self target message) message') : message = message' :=
  Sends.unique (.inl ⟨_, rfl⟩) second plain

-- Distinct members at least as many as all of them are all of them, and
-- fewer may miss some.
example : (3 : Nat) ∈ [3, 1, 2] :=
  List.Nodup.mem_of_subset (l₂ := [1, 2, 3]) (by decide) (by decide) (by decide) (by decide)

example : ¬((2 : Nat) ∈ [1]) ∧ [1] ⊆ [1, 2] := by decide

-- A lookup in a map written out compares keys until one matches.
example (pid : PID) (state : Term) :
    Term.mapLookup [(.atom "pid", .pid pid), (.atom "state", state)] (.atom "state") = some state := by
  simp [Term.mapLookup_cons]

end LynxTest.Traced
