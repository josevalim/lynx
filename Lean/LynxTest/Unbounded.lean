import LynxTest.ProofAudit
import Lynx.Servers.Unbounded
import Lynx.Modules.Erlang.gen_server

/-! Laws over any number of clients, each taking any number of turns, and any
call depth: every server of a law's root records only states its own
invariant holds of, when its callbacks keep it (`Lynx.Concurrent.Invariably.root_records`). -/

namespace LynxTest.Unbounded

open Lynx Lynx.Concurrent Lynx.Servers Lynx.Concurrent.Invariably Lynx.Concurrent.Kernel

private def ok (value : Term) : Term := .tuple #[.atom "ok", value]

/-- A nonnegative integer. -/
private def Counted (state : Term) : Prop := ∃ count : Int, 0 ≤ count ∧ state = .integer count

/-- A proper list of integers. -/
private def Integers : Term → Prop
  | .nil => True
  | .cons (.integer _) rest => Integers rest
  | _ => False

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
    Server.Keeps (.ofRecords (serversOk invariants) (serversCarry invariants)) [index + 1] counter Counted where
  allowed _ holds := serversOk_self found holds
  replies _ _ _ _ _ := trivial
  call handleCall found request caller state holds received := by
    simp only [counter, Option.some.injEq] at found
    subst found
    obtain ⟨count, nonnegative, rfl⟩ := holds
    refine .ok ?_
    split
    · rename_i n same
      cases same
      exact ⟨trivial, count + 1, by omega, rfl⟩
    · exact ⟨⟨count, nonnegative, rfl⟩, trivial⟩

/-- However many clients run, whatever they do, and however many turns they
take, the counter only records nonnegative counts. -/
theorem counter_records_counts (dispatcher : Dispatcher) (client : Client.Callbacks) (turns instances : Nat)
    {elapsed : PID → Nat → Nat} {events : List Event} {state : State}
    {tasks : List (PID × Concurrent.Kernel.Task Term)} {finished : Option (Except Exception Term)} {exhausted : Bool}
    (run : Run (.start {} (root dispatcher [counterServer] [⟨.atom "callers", client, .nil⟩] turns instances true)
      elapsed) events (.running state tasks finished exhausted)) :
    ∀ recorded, (state.process [1]).recorded = some recorded → Counted recorded := by
  have good := Invariably.root dispatcher _ _ turns instances [Counted] [Counted] rfl
    (fun _ invariant found => ⟨invariant, found, fun _ holds => holds⟩)
    (fun index server invariant found found' => by
      cases index with
      | succ => simp at found
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at found found'
        subst found found'
        exact ⟨counter_keeps _ 0 rfl, .ok ⟨0, by omega, rfl⟩⟩) _ _ _ _ _ _ run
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
    Server.Keeps (.ofRecords (serversOk invariants) (serversCarry invariants)) [index + 1] sink Integers where
  allowed _ holds := serversOk_self found holds
  replies _ _ _ _ _ := trivial
  call handleCall found request caller state holds received := by
    simp only [sink, Option.some.injEq] at found
    subst found
    refine .ok ?_
    split
    · exact ⟨trivial, holds⟩
    · exact ⟨holds, trivial⟩

private def deep : Dispatcher := Dispatcher.ofTable [] 4

/-- A client that takes a count from the counter, then stores it in the sink. -/
private def relay : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure servers
    «turn/1» := some fun servers => do
      match servers with
      | .map [(_, counter), (_, sink)] =>
        let count ← Erlang.gen_server.«call/3» deep counter (.atom "bump") (.atom "infinity")
        let _ ← Erlang.gen_server.«call/3» deep sink (.tuple #[.atom "store", count]) (.atom "infinity")
        pure (ok servers)
      | _ => pure (ok servers) }

/-- However many relays run, and however many turns they take, the counter
only records nonnegative counts and the sink only lists of integers, each
server keeping its own invariant. -/
theorem relays_keep_both (dispatcher : Dispatcher) (turns instances : Nat)
    {elapsed : PID → Nat → Nat} {events : List Event} {state : State}
    {tasks : List (PID × Concurrent.Kernel.Task Term)} {finished : Option (Except Exception Term)} {exhausted : Bool}
    (run : Run (.start {} (root dispatcher [counterServer, sinkServer] [⟨.atom "relays", relay, .nil⟩]
      turns instances true) elapsed) events (.running state tasks finished exhausted)) :
    (∀ recorded, (state.process [1]).recorded = some recorded → Counted recorded) ∧
    ∀ recorded, (state.process [2]).recorded = some recorded → Integers recorded := by
  have good := Invariably.root dispatcher _ _ turns instances [Counted, Integers] [Counted, Integers] rfl
    (fun _ invariant found => ⟨invariant, found, fun _ holds => holds⟩)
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
      | _ + 2 => simp at found) _ _ _ _ _ _ run
  exact ⟨fun recorded found => good.recorded found 0 Counted rfl rfl,
    fun recorded found => good.recorded found 1 Integers rfl rfl⟩

/-! ### Law checks -/

/-- The counter with a law's invariant of its state, which holds of any count. -/
private def checkedCounter : GenServer.Callbacks :=
  { counter with invariant := some fun _ _ => pure (.atom "true") }

private theorem checkedCounter_keeps (invariants : List (Term → Prop)) (index : Nat)
    (found : invariants[index]? = some Counted) :
    Server.Keeps (.ofRecords (serversOk invariants) (serversCarry invariants)) [index + 1] checkedCounter Counted :=
  match counter_keeps invariants index found with
  | ⟨allowed, replies, _, call, cast, info, continued, terminate, noHistory, unsettled, unrecurring⟩ =>
    ⟨allowed, replies, fun check found state => by
      simp only [checkedCounter, Option.some.injEq] at found
      subst found
      exact .ok, call, cast, info, continued, terminate, noHistory, unsettled, unrecurring⟩

/-- With a law's invariant of the counter, which the counter checks as it
runs, the servers still only record states their invariants hold of. -/
theorem checked_relays_keep_both (dispatcher : Dispatcher) (turns instances : Nat)
    {elapsed : PID → Nat → Nat} {events : List Event} {state : State}
    {tasks : List (PID × Concurrent.Kernel.Task Term)} {finished : Option (Except Exception Term)} {exhausted : Bool}
    (run : Run (.start {} (root dispatcher [⟨.atom "counter", .atom "counter", checkedCounter, .integer 0⟩,
      sinkServer] [⟨.atom "relays", relay, .nil⟩] turns instances true) elapsed)
      events (.running state tasks finished exhausted)) :
    (∀ recorded, (state.process [1]).recorded = some recorded → Counted recorded) ∧
    ∀ recorded, (state.process [2]).recorded = some recorded → Integers recorded := by
  have good := Invariably.root dispatcher _ _ turns instances [Counted, Integers] [Counted, Integers] rfl
    (fun _ invariant found => ⟨invariant, found, fun _ holds => holds⟩)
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
      | _ + 2 => simp at found) _ _ _ _ _ _ run
  exact ⟨fun recorded found => good.recorded found 0 Counted rfl rfl,
    fun recorded found => good.recorded found 1 Integers rfl rfl⟩


/-! ### A lock, whose invariant needs what clients send -/

/-- A caller as `gen_server` names it, `{Pid, Tag}`. -/
private def IsFrom (caller : Term) : Prop := ∃ pid tag, caller = .tuple #[.pid pid, tag]

/-- A list of callers. -/
private def Froms : Term → Prop
  | .nil => True
  | .cons caller rest => IsFrom caller ∧ Froms rest
  | _ => False

/-- Append a caller to a list. -/
private def snoc (caller : Term) : Term → Term
  | .cons head rest => .cons head (snoc caller rest)
  | _ => .cons caller .nil

private theorem Froms.snoc {caller : Term} (from' : IsFrom caller) : ∀ {waiting : Term}, Froms waiting →
    Froms (snoc caller waiting)
  | .nil, _ => ⟨from', trivial⟩
  | .cons _ rest, ⟨head, tail⟩ => ⟨head, Froms.snoc from' (waiting := rest) tail⟩

/-- A lock, `{Holder, Waiting}`, granted to one caller at a time, in the order they ask for it. -/
private def lock : GenServer.Callbacks :=
  { «init/1» := some fun _ => pure (ok (.tuple #[.atom "nil", .nil]))
    «handle_call/3» := some fun request caller state => match request, state with
      | .atom "lock", .tuple ⟨[.atom "nil", waiting]⟩ =>
        pure (.tuple #[.atom "reply", .atom "ok", .tuple #[caller, waiting]])
      | .atom "lock", .tuple ⟨[holder, waiting]⟩ =>
        pure (.tuple #[.atom "noreply", .tuple #[holder, snoc caller waiting]])
      | .atom "unlock", .tuple ⟨[_, .cons next rest]⟩ => do
        let _ ← GenServer.respond deep next (.atom "ok")
        pure (.tuple #[.atom "reply", .atom "ok", .tuple #[next, rest]])
      | .atom "unlock", .tuple ⟨[_, _]⟩ =>
        pure (.tuple #[.atom "reply", .atom "ok", .tuple #[.atom "nil", .nil]])
      | _, _ => pure (.tuple #[.atom "noreply", state]) }

/-- The lock's state: nobody waits unless someone holds it, and the holder and
those waiting are callers. -/
private def Locked (state : Term) : Prop :=
  ∃ holder waiting, state = .tuple #[holder, waiting] ∧ (holder = .atom "nil" → waiting = .nil) ∧
    (holder = .atom "nil" ∨ IsFrom holder) ∧ Froms waiting

/-- A call, as only `gen_server` makes them, names its caller. -/
private def Called (message : Term) : Prop :=
  ∀ caller request, message = .tuple #[.atom "$gen_call", caller, request] → IsFrom caller

/-- What a law over the lock allows: the lock records only `Locked` states,
and is called only by callers `{Pid, Tag}` (`serversAllowed`). -/
private abbrev lockAllowed : Allowed := serversAllowed [Locked] [Called]

private theorem lock_keeps : Server.Keeps lockAllowed [0 + 1] lock Locked where
  allowed _ holds := serversOk_self (index := 0) rfl holds
  replies := serversAllowed_replies (index := 0) rfl
  call handleCall found request caller state holds received := by
    simp only [lock, Option.some.injEq] at found
    subst found
    have from' : IsFrom caller := serversAllowed_call (index := 0) rfl received caller request rfl
    obtain ⟨holder, waiting, rfl, empty, held, froms⟩ := holds
    have notNil : ∀ {caller}, IsFrom caller → caller ≠ .atom "nil" := by
      rintro _ ⟨_, _, rfl⟩ same; cases same
    dsimp only
    split
    · rename_i same
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at same
      obtain ⟨rfl, rfl⟩ := same
      exact .ok ⟨trivial, caller, _, rfl, fun same => absurd same (notNil from'), .inr from', froms⟩
    · rename_i holder' waiting' unlocked same
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at same
      obtain ⟨rfl, rfl⟩ := same
      exact .ok ⟨⟨holder, _, rfl, fun same => absurd same unlocked, held, froms.snoc from'⟩, trivial⟩
    · rename_i next rest same
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at same
      obtain ⟨rfl, rfl⟩ := same
      obtain ⟨first, others⟩ := froms
      refine (respond_yields (ok := lockAllowed) _ _ _
        fun _ _ _ _ => serversAllowed_single fun _ _ same => by simp at same).bind fun _ _ => ?_
      exact .ok ⟨trivial, next, rest, rfl, fun same => absurd same (notNil first), .inr first, others⟩
    · exact .ok ⟨trivial, .atom "nil", .nil, rfl, fun _ => rfl, .inl rfl, trivial⟩
    · exact .ok ⟨⟨holder, waiting, rfl, empty, held, froms⟩, trivial⟩


private def lockServer : Server := ⟨.atom "lock", .atom "lock", lock, .nil⟩

/-- Lockers, which take and release the lock on each turn. -/
private def locker : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure servers
    «turn/1» := some fun servers => do
      match servers with
      | .map [(_, server)] =>
        let _ ← Erlang.gen_server.«call/3» deep server (.atom "lock") (.atom "infinity")
        let _ ← Erlang.gen_server.«call/3» deep server (.atom "unlock") (.atom "infinity")
        pure (ok servers)
      | _ => pure (ok servers) }

/-- A call a process makes names the process as its caller. -/
private theorem call_called {self target : PID} {tag request : Term} :
    lockAllowed.receives target (.tuple #[.atom "$gen_call", .tuple #[.pid self, tag], request]) := by
  refine serversAllowed_single fun caller request' same => ?_
  simp only [Term.tuple.injEq, List.cons.injEq, Array.mk.injEq, and_true, true_and] at same
  exact ⟨self, tag, same.1.symm⟩

/-- However many lockers run, and however many times each takes the lock,
nobody waits for the lock unless someone holds it: the lock only records
`Locked` states. This holds because every call names its caller, which the
lockers' code shows: an invariant of the server that depends on its clients. -/
theorem lock_invariably (dispatcher : Dispatcher) (turns instances : Nat) :
    invariably [Locked] (root dispatcher [lockServer] [⟨.atom "lockers", locker, .nil⟩] turns instances true) :=
  Invariably.of_receives_single dispatcher _ _ turns instances Locked Locked Called (fun _ holds => holds)
    lock_keeps (.ok ⟨.atom "nil", .nil, rfl, fun _ => rfl, .inl rfl, trivial⟩) fun role inside _ => by
      simp only [List.mem_singleton] at inside
      subst inside
      refine ⟨fun _ found _ => by cases found; exact .ok, fun _ found servers => ?_⟩
      cases found
      dsimp only
      split
      · refine Result.Publishes.bind' ?_ fun _ => Result.Publishes.bind' ?_ fun _ => .ok
        · exact call_publishes _ _ _ _ _ fun _ _ _ _ => call_called
        · exact call_publishes _ _ _ _ _ fun _ _ _ _ => call_called
      · exact .ok

/-- In every run, the lock only records `Locked` states. -/
theorem lock_waits_on_holders (dispatcher : Dispatcher) (turns instances : Nat)
    {elapsed : PID → Nat → Nat} {events : List Event} {state : State}
    {tasks : List (PID × Concurrent.Kernel.Task Term)} {finished : Option (Except Exception Term)} {exhausted : Bool}
    (run : Run (.start {} (root dispatcher [lockServer] [⟨.atom "lockers", locker, .nil⟩] turns instances true)
      elapsed) events (.running state tasks finished exhausted)) :
    ∀ recorded, (state.process [1]).recorded = some recorded → Locked recorded := fun _ found =>
  (lock_invariably dispatcher turns instances _ _ _ _ _ _ run).recorded found 0 Locked rfl rfl

/-! ### Casts, whose server's invariant needs what clients cast -/

/-- An adder, which adds every integer it is cast to its count. -/
private def adder : GenServer.Callbacks :=
  { «init/1» := some fun count => pure (ok count)
    «handle_cast/2» := some fun request count => pure (match request, count with
      | .integer added, .integer n => .tuple #[.atom "noreply", .integer (n + added)]
      | _, _ => .tuple #[.atom "noreply", count]) }

/-- The messages the adder receives: casts of nonnegative integers, and the
exit and monitor signals every process may receive. Calls are not among
them: a call tagged `'$gen_cast'` would be answered with what looks like a
cast of any reply. -/
private def Adds (message : Term) : Prop :=
  (∃ added : Int, 0 ≤ added ∧ message = .tuple #[.atom "$gen_cast", .integer added]) ∨
  (∃ source reason, message = .tuple #[.atom "EXIT", .pid source, reason]) ∨
  (∃ reference source reason,
    message = .tuple #[.atom "DOWN", .reference reference, .atom "process", .pid source, reason])

/-- What a law over the adder allows: it records only nonnegative counts, and
receives only what `Adds` holds of. -/
private def adderAllowed : Allowed where
  records := serversOk [Counted]
  receives target message := target = [1] → Adds message
  exits _ source reason _ := .inr (.inl ⟨source, reason, rfl⟩)
  downs _ reference source reason _ := .inr (.inr ⟨reference, source, reason, rfl⟩)
  iterates := serversCarry [Counted] fun target message => target = [1] → Adds message

/-- Nobody asks the adder anything, as it receives no calls. -/
private theorem adder_unasked {caller : Term} (asked : GenServer.Asked adderAllowed [0 + 1] caller) : False := by
  rcases asked with ⟨_, adds⟩ | ⟨_, adds⟩ <;>
    rcases adds rfl with ⟨_, _, same⟩ | ⟨_, _, same⟩ | ⟨_, _, _, same⟩ <;> simp at same

private theorem adder_keeps : Server.Keeps adderAllowed [0 + 1] adder Counted where
  allowed _ holds := serversOk_self (index := 0) rfl holds
  replies _ _ _ _ asked := absurd asked adder_unasked
  cast handleCast found request state holds received := by
    simp only [adder, Option.some.injEq] at found
    subst found
    obtain ⟨count, counted, rfl⟩ := holds
    rcases received rfl with ⟨added, nonnegative, same⟩ | ⟨_, _, same⟩ | ⟨_, _, _, same⟩ <;>
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, Term.atom.injEq, and_true, true_and] at same
    · subst same
      exact .ok ⟨count + added, by omega, rfl⟩
    all_goals simp at same

private def adderServer : Server := ⟨.atom "adder", .atom "adder", adder, .integer 0⟩

/-- Incrementers, which cast `1` to the adder on each turn. -/
private def incrementer : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure servers
    «turn/1» := some fun servers => do
      match servers with
      | .map [(_, server)] =>
        let _ ← Erlang.gen_server.«cast/2» deep server (.integer 1)
        pure (ok servers)
      | _ => pure (ok servers) }

/-- However many clients run, and however many times each casts, the adder
only records nonnegative counts. This holds because every cast adds a
nonnegative integer, which the clients' code shows. -/
theorem adder_records_counts (dispatcher : Dispatcher) (turns instances : Nat)
    {elapsed : PID → Nat → Nat} {events : List Event} {state : State}
    {tasks : List (PID × Concurrent.Kernel.Task Term)} {finished : Option (Except Exception Term)} {exhausted : Bool}
    (run : Run (.start {} (root dispatcher [adderServer] [⟨.atom "incrementers", incrementer, .nil⟩] turns
      instances true) elapsed) events (.running state tasks finished exhausted)) :
    ∀ recorded, (state.process [1]).recorded = some recorded → Counted recorded := by
  have good := root_records dispatcher _ _ turns instances true adderAllowed
    (.single adder_keeps (serversCarry_carries (index := 0) rfl) (.ok ⟨0, by omega, rfl⟩))
    (fun _ _ => ⟨fun same => by simp at same, fun same => by simp at same⟩)
    (ClientsPublish.of_code fun role inside _ => by
      simp only [List.mem_singleton] at inside
      subst inside
      refine ⟨fun _ found _ => by cases found; exact .ok, fun _ found servers => ?_⟩
      cases found
      dsimp only
      split
      · exact Result.Publishes.bind' (cast_publishes _ _ _ fun _ _ _ => .inl ⟨1, by omega, rfl⟩)
          fun _ => .ok
      · exact .ok) run
  intro recorded found
  exact good.recorded found 0 Counted rfl rfl

/-! ### Casts, by what the law allows its server to receive -/

/-- The casts the adder receives: nonnegative integers. -/
private def Casts (message : Term) : Prop :=
  ∃ added : Int, 0 ≤ added ∧ message = .tuple #[.atom "$gen_cast", .integer added]

/-- A cast the adder is allowed to receive adds a nonnegative integer: its
predicate allows no call, so no reply to a caller can look like a cast. -/
private theorem casts_received {request : Term}
    (received : (serversAllowed [Counted] [Casts]).receives [0 + 1] (.tuple #[.atom "$gen_cast", request])) :
    Casts (.tuple #[.atom "$gen_cast", request]) := by
  rcases received with (⟨_, _, same⟩ | ⟨_, _, _, same⟩) | ⟨index, receive, _, _, _, found, _, calls⟩ | each
  · simp at same
  · simp at same
  · match index, found with
    | 0, found =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      rcases calls with ⟨_, _, _, same⟩ | ⟨_, _, _, same⟩ <;> simp at same
  · exact each 0 Casts rfl rfl

private theorem adder_keeps_casts : Server.Keeps (serversAllowed [Counted] [Casts]) [0 + 1] adder Counted where
  allowed _ holds := serversOk_self (index := 0) rfl holds
  replies := serversAllowed_replies (index := 0) rfl
  cast handleCast found request state holds received := by
    simp only [adder, Option.some.injEq] at found
    subst found
    obtain ⟨count, counted, rfl⟩ := holds
    obtain ⟨added, nonnegative, same⟩ := casts_received received
    simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true, true_and] at same
    subst same
    exact .ok ⟨count + added, by omega, rfl⟩

/-- However many clients run, and however many times each casts, the adder
only records nonnegative counts, stated as a law over any number of clients
and turns, and proven from the casts it receives. -/
theorem adder_invariably (dispatcher : Dispatcher) (turns instances : Nat) :
    invariably [Counted]
      (root dispatcher [adderServer] [⟨.atom "incrementers", incrementer, .nil⟩] turns instances true) :=
  Invariably.of_receives_single dispatcher _ _ turns instances Counted Counted Casts (fun _ holds => holds)
    adder_keeps_casts (.ok ⟨0, by omega, rfl⟩) fun role inside _ => by
      simp only [List.mem_singleton] at inside
      subst inside
      refine ⟨fun _ found _ => by cases found; exact .ok, fun _ found servers => ?_⟩
      cases found
      dsimp only
      split
      · exact Result.Publishes.bind' (cast_publishes _ _ _ fun _ _ =>
          serversAllowed_single ⟨1, by omega, rfl⟩) fun _ => .ok
      · exact .ok

/-! ### Calls and casts, by what the law allows its server to receive -/

/-- A tally, which replies to calls with its count and adds every integer it
is cast to it. -/
private def tally : GenServer.Callbacks :=
  { «init/1» := some fun count => pure (ok count)
    «handle_call/3» := some fun _ _ count => pure (.tuple #[.atom "reply", count, count])
    «handle_cast/2» := some fun request count => pure (match request, count with
      | .integer added, .integer n => .tuple #[.atom "noreply", .integer (n + added)]
      | _, _ => .tuple #[.atom "noreply", count]) }

/-- What the tally receives: casts of nonnegative integers, and calls from
callers that `gen_server` names, whose tags are references, so that no reply
to them looks like a cast. -/
private def Tallied (message : Term) : Prop :=
  (∃ added : Int, 0 ≤ added ∧ message = .tuple #[.atom "$gen_cast", .integer added]) ∨
  ∃ pid tag request, GenServer.CallTag tag ∧
    message = .tuple #[.atom "$gen_call", .tuple #[.pid pid, tag], request]

/-- A cast the tally is allowed to receive adds a nonnegative integer, though
it is called: replies are tagged by references, never `'$gen_cast'`. -/
private theorem tallied_cast {request : Term}
    (received : (serversAllowed [Counted] [Tallied]).receives [0 + 1] (.tuple #[.atom "$gen_cast", request])) :
    ∃ added : Int, 0 ≤ added ∧ request = .integer added := by
  rcases received with (⟨_, _, same⟩ | ⟨_, _, _, same⟩) | ⟨index, receive, _, tag, _, found, same, calls⟩ | each
  · simp at same
  · simp at same
  · match index, found with
    | 0, found =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true] at same
      obtain ⟨rfl, -⟩ := same
      rcases calls with ⟨_, (⟨_, _, same⟩ | ⟨_, _, _, called, same⟩)⟩ | ⟨_, (⟨_, _, same⟩ | ⟨_, _, _, called, same⟩)⟩
      · simp at same
      · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true, true_and] at same
        obtain ⟨⟨-, rfl⟩, -⟩ := same
        exact absurd called id
      · simp at same
      · simp at same
  · rcases each 0 Tallied rfl rfl with ⟨added, nonnegative, same⟩ | ⟨_, _, _, _, same⟩
    · simp only [Term.tuple.injEq, Array.mk.injEq, List.cons.injEq, and_true, true_and] at same
      exact ⟨added, nonnegative, same⟩
    · simp at same

private theorem tally_keeps : Server.Keeps (serversAllowed [Counted] [Tallied]) [0 + 1] tally Counted where
  allowed _ holds := serversOk_self (index := 0) rfl holds
  replies := serversAllowed_replies (index := 0) rfl
  call handleCall found request caller state holds received := by
    simp only [tally, Option.some.injEq] at found
    subst found
    exact .ok ⟨trivial, holds⟩
  cast handleCast found request state holds received := by
    simp only [tally, Option.some.injEq] at found
    subst found
    obtain ⟨count, counted, rfl⟩ := holds
    obtain ⟨added, nonnegative, rfl⟩ := tallied_cast received
    exact .ok ⟨count + added, by omega, rfl⟩

private def tallyServer : Server := ⟨.atom "tally", .atom "tally", tally, .integer 0⟩

/-- Tallies, which ask the tally for its count, then cast it `1`, on each turn. -/
private def tallier : Client.Callbacks :=
  { «init/2» := some fun servers _ => pure servers
    «turn/1» := some fun servers => do
      match servers with
      | .map [(_, server)] =>
        let _ ← Erlang.gen_server.«call/3» deep server (.atom "get") (.atom "infinity")
        let _ ← Erlang.gen_server.«cast/2» deep server (.integer 1)
        pure (ok servers)
      | _ => pure (ok servers) }

/-- However many clients run, and however many times each calls and casts the
tally, it only records nonnegative counts: its invariant depends on what it
is cast, though it is also called. -/
theorem tally_invariably (dispatcher : Dispatcher) (turns instances : Nat) :
    invariably [Counted]
      (root dispatcher [tallyServer] [⟨.atom "talliers", tallier, .nil⟩] turns instances true) :=
  Invariably.of_receives_single dispatcher _ _ turns instances Counted Counted Tallied (fun _ holds => holds)
    tally_keeps (.ok ⟨0, by omega, rfl⟩) fun role inside self => by
      simp only [List.mem_singleton] at inside
      subst inside
      refine ⟨fun _ found _ => by cases found; exact .ok, fun _ found servers => ?_⟩
      cases found
      dsimp only
      split
      · refine Result.Publishes.bind' ?_ fun _ => Result.Publishes.bind' ?_ fun _ => .ok
        · exact call_publishes _ _ _ _ _ fun _ tag _ called =>
            serversAllowed_single (.inr ⟨self, tag, _, called, rfl⟩)
        · exact cast_publishes _ _ _ fun _ _ => serversAllowed_single (.inl ⟨1, by omega, rfl⟩)
      · exact .ok

end LynxTest.Unbounded

/-! Axiom audits of the runs that publish only what their code allows, of
laws' roots over any number of clients, and of the laws above. -/

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Concurrent.Publishes
  LynxTest.ProofAudit.checkModule `Lynx.Servers.Unbounded
  LynxTest.ProofAudit.checkModule `LynxTest.Unbounded
