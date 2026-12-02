import LynxTest.ProofAudit
import Lynx.Servers.Unbounded
import Lynx.Modules.Erlang.gen_server

/-! Laws over any number of clients, each taking any number of steps, and any
call depth: every server of a law's root records only states its own
invariant holds of, when its callbacks keep it (`Lynx.Servers.root_records`). -/

namespace LynxTest.Unbounded

open Lynx Lynx.Concurrent Lynx.Servers

private def ok (value : Term) : Term := .tuple #[.atom "ok", value]

/-- A nonnegative integer. -/
private def Counted (state : Term) : Prop := ∃ count : Int, 0 ≤ count ∧ state = .integer count

/-- A proper list of integers. -/
private def Integers : Term → Prop
  | .nil => True
  | .cons (.integer _) rest => Integers rest
  | _ => False

/-- A server whose invariant is the one at its index holds of what it records. -/
private theorem serversOk_self {invariants : List (Term → Prop)} {index : Nat} {invariant : Term → Prop}
    (found : invariants[index]? = some invariant) {state : Term} (holds : invariant state) :
    serversOk invariants [index + 1] state := by
  intro index' invariant' found' same
  simp only [List.cons.injEq, and_true, Nat.add_right_cancel_iff] at same
  subst same
  rw [found] at found'
  cases found'
  exact holds

/-! ### One server -/

/-- A counter, which replies to `bump` with its count and increments it. -/
private def counter : GenServer.Callbacks :=
  { «init/1» := some fun count => pure (ok count)
    «handle_call/3» := some fun request _ count => pure (match request, count with
      | .atom "bump", .integer n => .tuple #[.atom "reply", count, .integer (n + 1)]
      | _, _ => .tuple #[.atom "noreply", count]) }

private def counterServer : Server := ⟨.atom "counter", .atom "counter", counter, .integer 0⟩

private theorem counter_keeps (invariants : List (Term → Prop)) (index : Nat)
    (found : invariants[index]? = some Counted) :
    GenServer.Keeps (serversOk invariants) [index + 1] counter Counted where
  allowed _ holds := serversOk_self found holds
  checks _ found := by cases found
  call handleCall found request caller state holds := by
    simp only [counter, Option.some.injEq] at found
    subst found
    obtain ⟨count, nonnegative, rfl⟩ := holds
    refine .ok ?_
    split
    · rename_i n same
      cases same
      exact ⟨trivial, count + 1, by omega, rfl⟩
    · exact ⟨⟨count, nonnegative, rfl⟩, trivial⟩
  cast _ found := by cases found
  info _ found := by cases found
  continued _ found := by cases found
  terminate _ found := by cases found

/-- However many clients run, whatever they do, and however many steps they
take, the counter only records nonnegative counts. -/
theorem counter_records_counts (dispatcher : Dispatcher) (client : Client.Callbacks) (moves instances : Nat)
    {elapsed : PID → Nat → Nat} {events : List Event} {state : State}
    {tasks : List (PID × Concurrent.Task Term)} {finished : Option (Except Exception Term)} {exhausted : Bool}
    (run : Run (.start {} (root dispatcher [counterServer] [⟨.atom "callers", client, .nil⟩] moves instances true)
      elapsed) events (.running state tasks finished exhausted)) :
    ∀ recorded, (state.process [1]).recorded = some recorded → Counted recorded := by
  have good := root_records dispatcher _ _ moves instances none [Counted] rfl
    (fun index server invariant found found' => by
      cases index with
      | succ => simp at found
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at found found'
        subst found found'
        exact ⟨counter_keeps _ 0 rfl, .ok ⟨0, by omega, rfl⟩⟩) run
  intro recorded found
  exact good.recorded found 0 Counted rfl rfl

/-! ### Two servers -/

/-- A sink, which stores every integer a client gives it with `{store, N}`. -/
private def sink : GenServer.Callbacks :=
  { «init/1» := some fun _ => pure (ok .nil)
    «handle_call/3» := some fun request _ stored => pure (match request with
      | .tuple ⟨[.atom "store", .integer n]⟩ => .tuple #[.atom "reply", .atom "ok", .cons (.integer n) stored]
      | _ => .tuple #[.atom "noreply", stored]) }

private def sinkServer : Server := ⟨.atom "sink", .atom "sink", sink, .nil⟩

private theorem sink_keeps (invariants : List (Term → Prop)) (index : Nat)
    (found : invariants[index]? = some Integers) :
    GenServer.Keeps (serversOk invariants) [index + 1] sink Integers where
  allowed _ holds := serversOk_self found holds
  checks _ found := by cases found
  call handleCall found request caller state holds := by
    simp only [sink, Option.some.injEq] at found
    subst found
    refine .ok ?_
    split
    · exact ⟨trivial, holds⟩
    · exact ⟨holds, trivial⟩
  cast _ found := by cases found
  info _ found := by cases found
  continued _ found := by cases found
  terminate _ found := by cases found

private def deep : Dispatcher := Dispatcher.ofTable [] 4

/-- A client that takes a count from the counter, then stores it in the sink. -/
private def relay : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure servers
    «step/1» := some fun servers => do
      match servers with
      | .map [(_, counter), (_, sink)] =>
        let count ← Erlang.gen_server.«call/3» deep counter (.atom "bump") (.atom "infinity")
        let _ ← Erlang.gen_server.«call/3» deep sink (.tuple #[.atom "store", count]) (.atom "infinity")
        pure (ok servers)
      | _ => pure (ok servers) }

/-- However many relays run, and however many steps they take, the counter
only records nonnegative counts and the sink only lists of integers, each
server keeping its own invariant. -/
theorem relays_keep_both (dispatcher : Dispatcher) (moves instances : Nat)
    {elapsed : PID → Nat → Nat} {events : List Event} {state : State}
    {tasks : List (PID × Concurrent.Task Term)} {finished : Option (Except Exception Term)} {exhausted : Bool}
    (run : Run (.start {} (root dispatcher [counterServer, sinkServer] [⟨.atom "relays", relay, .nil⟩]
      moves instances true) elapsed) events (.running state tasks finished exhausted)) :
    (∀ recorded, (state.process [1]).recorded = some recorded → Counted recorded) ∧
    ∀ recorded, (state.process [2]).recorded = some recorded → Integers recorded := by
  have good := root_records dispatcher _ _ moves instances none [Counted, Integers] rfl
    (fun index server invariant found found' => by
      match index with
      | 0 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at found found'
        subst found found'
        exact ⟨counter_keeps _ 0 rfl, .ok ⟨0, by omega, rfl⟩⟩
      | 1 =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at found found'
        subst found found'
        exact ⟨sink_keeps _ 1 rfl, .ok trivial⟩
      | _ + 2 => simp at found) run
  exact ⟨fun recorded found => good.recorded found 0 Counted rfl rfl,
    fun recorded found => good.recorded found 1 Integers rfl rfl⟩

/-! ### Law checks -/

/-- The counter with a law's invariant of its state, which holds of any count. -/
private def checkedCounter : GenServer.Callbacks :=
  { counter with invariant := some fun _ => pure (.atom "true") }

private theorem checkedCounter_keeps (invariants : List (Term → Prop)) (index : Nat)
    (found : invariants[index]? = some Counted) :
    GenServer.Keeps (serversOk invariants) [index + 1] checkedCounter Counted :=
  match counter_keeps invariants index found with
  | ⟨allowed, _, call, cast, info, continued, terminate⟩ =>
    ⟨allowed, fun check found state => by
      simp only [checkedCounter, Option.some.injEq] at found
      subst found
      exact .ok, call, cast, info, continued, terminate⟩

/-- With a law's invariant of the counter and an `always` property, which the
servers check as they publish, the servers still only publish states their
invariants hold of. -/
theorem checked_relays_keep_both (dispatcher : Dispatcher) (moves instances : Nat)
    {elapsed : PID → Nat → Nat} {events : List Event} {state : State}
    {tasks : List (PID × Concurrent.Task Term)} {finished : Option (Except Exception Term)} {exhausted : Bool}
    (run : Run (.start {} (root dispatcher [⟨.atom "counter", .atom "counter", checkedCounter, .integer 0⟩,
      sinkServer] [⟨.atom "relays", relay, .nil⟩] moves instances true (some fun _ => pure (.atom "true"))) elapsed)
      events (.running state tasks finished exhausted)) :
    (∀ published, ([1], published) ∈ state.published → Counted published) ∧
    ∀ published, ([2], published) ∈ state.published → Integers published := by
  have good := root_records dispatcher _ _ moves instances _ [Counted, Integers] rfl
    (fun index server invariant found found' => by
      match index with
      | 0 =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at found found'
        subst found found'
        exact ⟨checkedCounter_keeps _ 0 rfl, .ok ⟨0, by omega, rfl⟩⟩
      | 1 =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at found found'
        subst found found'
        exact ⟨sink_keeps _ 1 rfl, .ok trivial⟩
      | _ + 2 => simp at found) run
  exact ⟨fun published mem => good.1 _ _ mem 0 Counted rfl rfl,
    fun published mem => good.1 _ _ mem 1 Integers rfl rfl⟩

end LynxTest.Unbounded

/-! Axiom audits of the runs that publish only what their code allows, of
laws' roots over any number of clients, and of the laws above. -/

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Publishes
  LynxTest.ProofAudit.checkModule `Lynx.Servers.Unbounded
  LynxTest.ProofAudit.checkModule `LynxTest.Unbounded
