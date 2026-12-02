module

public import Elixir.LockProofsTest
public import Elixir.Lock
public import Elixir.Locker

@[expose] public section

/-! The lock keeps its state `Locked` for any number of lockers, each taking
any number of moves: the lemmas `queues_only_while_held` needs. -/

open Lynx Lynx.Concurrent Lynx.Servers

namespace Elixir.LockProofsTest

/-- A caller as `gen_server` names it, `{Pid, Tag}`. -/
def IsFrom (caller : Term) : Prop := ∃ pid tag, caller = .tuple #[.pid pid, tag]

/-- A list of callers. -/
def Froms : Term → Prop
  | .nil => True
  | .cons caller rest => IsFrom caller ∧ Froms rest
  | _ => False

/-- The lock's state: a map whose holder is `nil` or a caller, and whose
waiting callers wait only while someone holds it. -/
def Locked (state : Term) : Prop :=
  ∃ entries holder waiting, state = .map entries ∧
    Term.getMapKeys [.atom "holder"] state = [holder] ∧ Term.getMapKeys [.atom "waiting"] state = [waiting] ∧
    (holder = .atom "nil" → waiting = .nil) ∧ (holder = .atom "nil" ∨ IsFrom holder) ∧ Froms waiting

/-- A call, as `gen:call` makes them, names its caller. -/
def Called (message : Term) : Prop :=
  ∀ caller request, message = .tuple #[.atom "$gen_call", caller, request] → IsFrom caller

/-- What a law over the lock allows: the lock records only `Locked` states,
and receives only calls that name their callers. -/
def lockAllowed : Allowed where
  records := serversOk [Locked]
  receives target message := target = [1] → Called message
  exits _ _ _ _ _ _ same := by simp at same
  downs _ _ _ _ _ _ _ same := by simp at same

/-- `maps:update/3` of a key the map holds adds its new binding. -/
private theorem update_found {key value : Term} {entries : List (Term × Term)} {found : Term}
    (lookup : Term.getMapKeys [key] (.map entries) = [found]) :
    Erlang.maps.«update/3» key value (.map entries) = .ok (.map ((key, value) :: entries)) := by
  simp only [Term.getMapKeys, Erlang.maps.«update/3»] at lookup ⊢
  split
  · rfl
  · rename_i none
    simp only [Option.isSome_iff_ne_none, ne_eq, Decidable.not_not] at none
    simp only [List.mapM_cons, none] at lookup
    simp at lookup

/-! The lock's keys, looked up after `maps:update/3` added bindings. -/

private theorem holder_holder (value : Term) (entries : List (Term × Term)) :
    Term.getMapKeys [.atom "holder"] (.map ((.atom "holder", value) :: entries)) = [value] := rfl
private theorem waiting_waiting (value : Term) (entries : List (Term × Term)) :
    Term.getMapKeys [.atom "waiting"] (.map ((.atom "waiting", value) :: entries)) = [value] := rfl
private theorem waiting_holder (value : Term) (entries : List (Term × Term)) :
    Term.getMapKeys [.atom "waiting"] (.map ((.atom "holder", value) :: entries)) =
      Term.getMapKeys [.atom "waiting"] (.map entries) := rfl
private theorem holder_waiting (value : Term) (entries : List (Term × Term)) :
    Term.getMapKeys [.atom "holder"] (.map ((.atom "waiting", value) :: entries)) =
      Term.getMapKeys [.atom "holder"] (.map entries) := rfl

/-- Appending a caller to callers gives callers. -/
private theorem Froms.append {caller : Term} (from' : IsFrom caller) : ∀ {waiting : Term}, Froms waiting →
    ∃ appended, Erlang.erlang.«++/2» waiting (Term.list [caller]) = .ok appended ∧ Froms appended
  | .nil, _ => ⟨_, rfl, from', trivial⟩
  | .cons _ rest, ⟨head, tail⟩ => by
    obtain ⟨appended, same, froms⟩ := Froms.append from' (waiting := rest) tail
    exact ⟨.cons _ appended, by simp only [Erlang.erlang.«++/2», same]; rfl, head, froms⟩

/-- `GenServer.reply/2` sends `{Tag, Reply}` and throws nothing. -/
private theorem reply_yields {ok : Allowed} {self : PID} {throwing : Term → Prop} (d : Dispatcher)
    (caller reply : Term)
    (replies : ∀ target tag, ok.receives target (.tuple #[tag, reply])) :
    Result.Yields ok self (fun _ => True) throwing (Elixir.GenServer.«reply/2» d caller reply) := by
  unfold Elixir.GenServer.«reply/2» Erlang.gen.«reply/2»
  split
  · exact (GenServer.send_yields _ _ _ fun _ => replies _ _).bind fun _ _ => .ok trivial
  · exact (GenServer.send_yields _ _ _ fun _ => replies _ _).bind fun _ _ => .ok trivial
  · exact (Result.Yields.tryWith (returns := fun _ => True) (throwing := fun _ => True)
      ((GenServer.send_yields _ _ _ fun _ => replies _ _).bind fun _ _ => .ok trivial)
      (fun _ _ => .ok trivial) fun _ _ => .ok trivial)
  · exact .error fun _ found => by cases found

/-- The lock's `handle_call/3` keeps it `Locked`, given that the call names
a `{Pid, Tag}` caller, and sends only replies. -/
theorem handleCall_locked (d : Dispatcher) (request caller state : Term) (holds : Locked state)
    (received : lockAllowed.receives [1] (.tuple #[.atom "$gen_call", caller, request])) :
    Result.Yields lockAllowed [1] (GenServer.CallReturn Locked (lockAllowed.receives [1]))
      (GenServer.CallReturn Locked (lockAllowed.receives [1]))
      (Elixir.Lock.«handle_call/3» d request caller state) := by
  have from' : IsFrom caller := received rfl caller request rfl
  obtain ⟨entries, holder, waiting, rfl, holderOf, waitingOf, empty, held, froms⟩ := holds
  unfold Elixir.Lock.«handle_call/3»
  dsimp only
  have notNil : ∀ {caller}, IsFrom caller → caller ≠ .atom "nil" := by
    rintro _ ⟨_, _, rfl⟩ same; cases same
  split
  · simp only [holderOf]
    split
    · rename_i same
      simp only [List.cons.injEq, and_true] at same
      subst same
      simp only [Erlang.erlang.«is_map/1», update_found holderOf, Result.ofExcept_ok, Result.guard_eq,
        Result.tryWith_ok, Term.true, Result.ok_bind, pure]
      exact .ok ⟨trivial, _, caller, waiting, rfl, holder_holder .., (waiting_holder ..).trans waitingOf,
        fun same => absurd same (notNil from'), .inr from', froms⟩
    · rename_i unlocked
      have held : IsFrom holder := held.resolve_left fun same => unlocked (by rw [same])
      obtain ⟨appended, append, appendedFroms⟩ := froms.append from'
      simp only [waitingOf, append, Erlang.erlang.«is_map/1», update_found waitingOf, Result.ofExcept_ok, Result.guard_eq,
        Result.tryWith_ok, Term.true, Result.ok_bind, pure]
      exact .ok ⟨⟨_, holder, appended, rfl, (holder_waiting ..).trans holderOf, waiting_waiting ..,
        fun same => absurd same (notNil held), .inr held, appendedFroms⟩, trivial⟩
  · rename_i notLock
    split
    · exact absurd rfl notLock
    · split
      · simp only [waitingOf]
        split
        · rename_i same
          simp only [List.cons.injEq, and_true] at same
          subst same
          simp only [Erlang.erlang.«is_map/1», update_found holderOf, Result.ofExcept_ok, Result.guard_eq,
            Result.tryWith_ok, Term.true, Result.ok_bind, pure]
          exact .ok ⟨trivial, _, .atom "nil", .nil, rfl, holder_holder .., (waiting_holder ..).trans waitingOf,
            fun _ => rfl, .inl rfl, trivial⟩
        · split
          · rename_i same
            simp only [List.cons.injEq, and_true] at same
            subst same
            rename_i next rest _
            obtain ⟨first, others⟩ := froms
            refine (reply_yields _ _ _ fun _ _ _ _ _ same => by simp at same).bind fun _ _ => ?_
            simp only [Erlang.erlang.«is_map/1», update_found holderOf, update_found ((waiting_holder ..).trans waitingOf),
              Result.ofExcept_ok, Result.guard_eq, Result.tryWith_ok, Term.true, Result.ok_bind, pure]
            exact .ok ⟨trivial, _, next, rest, rfl, (holder_waiting ..).trans (holder_holder ..),
              waiting_waiting .., fun same => absurd same (notNil first), .inr first, others⟩
          · exact .error fun _ found => by cases found
      · split
        · rename_i notUnlock _
          exact absurd rfl notUnlock
        · exact .error fun _ found => by cases found

/-- The law's invariant holds of `Locked` states. -/
theorem locked_holds {state : Term} (most : Term) (holds : Locked state) :
    Elixir.LockProofsTest.«queues_only_while_held:invariant:lock/2» most state = .ok Term.true := by
  obtain ⟨entries, holder, waiting, rfl, holderOf, waitingOf, empty, held, froms⟩ := holds
  unfold Elixir.LockProofsTest.«queues_only_while_held:invariant:lock/2»
  dsimp only
  simp only [holderOf, waitingOf]
  rcases held with rfl | ⟨pid, tag, rfl⟩
  · rw [empty rfl]
    rfl
  · rfl

/-- A call a process makes names the process as its caller. -/
private theorem call_called {self target : PID} {tag request : Term} :
    lockAllowed.receives target (.tuple #[.atom "$gen_call", .tuple #[.pid self, tag], request]) := by
  intro _ caller request' same
  simp only [Term.tuple.injEq, List.cons.injEq, Array.mk.injEq, and_true, true_and] at same
  exact ⟨self, tag, same.1.symm⟩

/-- Taking and releasing the lock sends only calls. -/
private theorem lockOnce_publishes {self : PID} (d : Dispatcher) (lock : Term) :
    Result.Publishes lockAllowed self none (Elixir.Locker.«lock_once/1» d lock) := by
  unfold Elixir.Locker.«lock_once/1»
  refine (GenServer.elixirCall_publishes _ _ _ _ fun _ _ => call_called).bind' fun _ => ?_
  split
  · refine (GenServer.elixirCall_publishes _ _ _ _ fun _ _ => call_called).bind' fun _ => ?_
    split
    · exact .ok
    · exact .error
  · exact .error

/-- A locker's move sends only calls. -/
theorem locker_publishes {self : PID} (d : Dispatcher) (state : Term) :
    Result.Publishes lockAllowed self none (Elixir.Locker.«step/1» d state) := by
  unfold Elixir.Locker.«step/1»
  split
  · refine Result.Publishes.bind' ?_ fun _ =>
      (lockOnce_publishes _ _).bind' fun _ => Result.Publishes.bind' ?_ fun _ => .ok
    · refine Result.Publishes.bind' ?_ fun _ => ?_
      · cases Erlang.erlang.«==/2» _ _ <;> first | exact .ok | exact .error
      · split
        · exact .ok
        · unfold Elixir.Lynx.Client.«choose/1» Client.choose
          split
          · exact .error
          · exact .request (fun _ states => by cases states) (fun _ _ sent => by cases sent) fun _ => .ok
          · exact .error
        · exact .error
    · refine Result.Publishes.bind' ?_ fun _ => ?_
      · cases Erlang.erlang.«==/2» _ _ <;> first | exact .ok | exact .error
      · split
        · exact .ok
        · exact lockOnce_publishes _ _
        · exact .error
  · exact .error

/-- The lock's callbacks, as a law starts them, keep it `Locked`. -/
theorem lock_keeps (d : Dispatcher) :
    GenServer.Keeps lockAllowed [0 + 1]
      { «init/1» := some fun argument => Result.ofExcept (Elixir.Lock.«init/1» argument),
        «handle_call/3» := some fun request caller state => Elixir.Lock.«handle_call/3» d request caller state }
      Locked where
  allowed _ holds := serversOk_self (index := 0) rfl holds
  timeouts _ _ _ same := by cases same
  replies _ _ _ _ _ _ same := by simp at same
  acks _ _ _ := ⟨fun _ _ _ same => by simp at same, fun _ _ _ same => by simp at same⟩
  checks _ found := by cases found
  call _ found request caller state holds received := by
    simp only [Option.some.injEq] at found
    subst found
    exact handleCall_locked _ _ _ _ holds received
  cast _ found := by cases found
  info _ found := by cases found
  continued _ found := by cases found
  terminate _ found := by cases found

/-- The lock's `init/1` starts it `Locked`. -/
theorem lock_init : GenServer.InitReturn Locked (lockAllowed.receives [1])
    (.tuple #[.atom "ok", .map [(.atom "holder", .atom "nil"), (.atom "waiting", .nil)]]) :=
  ⟨_, .atom "nil", .nil, rfl, rfl, rfl, fun _ => rfl, .inl rfl, trivial⟩

end Elixir.LockProofsTest
