module

public import MutexProof.Locker
public import Elixir.MutexProofsTest

@[expose] public section

/-! Mutual exclusion through the lock server for any number of lockers, each
taking any number of turns: at every point of every run, at most one locker
carries a state holding the lock. -/

namespace MutexProof

open Lynx Lynx.Concurrent Lynx.Servers Lynx.Concurrent.Always

/-- Whether some pid of a list carries a state holding the lock. -/
def AnyHolding (stateOf : PID → Option Term) (pids : List PID) : Prop :=
  ∃ pid ∈ pids, ∃ state, stateOf pid = some state ∧ Holding state

/-- `holders/1` of the entries of the states carried, where no two distinct
pids carry states holding the lock, counts at most one, and none when none
holds it. -/
theorem holders_carried (stateOf : PID → Option Term) :
    ∀ pids : List PID, pids.Nodup →
      (∀ first ∈ pids, ∀ second ∈ pids, first ≠ second → ∀ stateFirst stateSecond,
        stateOf first = some stateFirst → Holding stateFirst →
        stateOf second = some stateSecond → Holding stateSecond → False) →
      ∃ count : Nat, Elixir.MutexProofsTest.«holders/1» (carriedEntries clientEntry stateOf pids) = .ok (.integer count) ∧
        count ≤ 1 ∧ (¬AnyHolding stateOf pids → count = 0)
  | [], _, _ => ⟨0, by simp [carriedEntries, Elixir.MutexProofsTest.«holders/1»], by omega, fun _ => rfl⟩
  | pid :: pids, nodup, exclusive => by
    obtain ⟨count, holders, atMost, none⟩ := holders_carried stateOf pids (List.nodup_cons.mp nodup).2
      fun first mem second mem' => exclusive first (.tail _ mem) second (.tail _ mem')
    have rest : ¬AnyHolding stateOf (pid :: pids) → ¬AnyHolding stateOf pids :=
      fun notAny ⟨other, mem, found⟩ => notAny ⟨other, .tail _ mem, found⟩
    unfold carriedEntries
    split
    · rename_i state found
      have keys : Term.getMapKeys [.atom "state"] (clientEntry pid state) = [state] := rfl
      by_cases holding : Holding state
      · have noOther : ¬AnyHolding stateOf pids := by
          rintro ⟨other, mem, state', found', holding'⟩
          exact exclusive pid (.head _) other (.tail _ mem)
            (fun same => (List.nodup_cons.mp nodup).1 (same ▸ mem)) state state' found holding found' holding'
        cases none noOther
        refine ⟨1, ?_, by omega, fun notAny => absurd ⟨pid, .head _, state, found, holding⟩ notAny⟩
        rw [Elixir.MutexProofsTest.«holders/1».eq_def]
        simp only [keys]
        unfold Holding at holding
        simp [holding, holders]
      · refine ⟨count, ?_, atMost, fun notAny => none (rest notAny)⟩
        rw [Elixir.MutexProofsTest.«holders/1».eq_def]
        simp only [keys]
        unfold Holding at holding
        split
        · rename_i same; exact absurd same holding
        · exact holders
    · rename_i found
      refine ⟨count, holders, atMost, fun notAny => none (rest notAny)⟩

/-- The law's `always:` holds of a point of a run where no two distinct
lockers carried states holding the lock. -/
theorem holds_of_exclusive (instances : Term) (past : List Event)
    (exclusive : ∀ first second, IsLocker instances first → IsLocker instances second → first ≠ second →
      ∀ stateFirst stateSecond, clientCarried first past = some stateFirst → Holding stateFirst →
        clientCarried second past = some stateSecond → Holding stateSecond → False) :
    holdsAlways [.atom "lock"] [.atom "workers"] (count instances)
      [fun servers clients => Elixir.MutexProofsTest.«exclusive_any:always/2» servers clients] past = true := by
  simp only [holdsAlways, carriedStates, clientPids, serverPids, Concurrent.Kernel.map_eq, Concurrent.Kernel.all_eq,
    List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true,
    List.length_cons, List.length_nil]
  unfold Elixir.MutexProofsTest.«exclusive_any:always/2»
  simp only [show ∀ entries, Term.getMapKeys [Term.atom "workers"] (Term.map [(Term.atom "workers", entries)]) =
    [entries] from fun _ => rfl]
  have lockers : ∀ pid ∈ (List.range (count instances)).map (fun copy => [1 + 0 * count instances + copy + 1]),
      IsLocker instances pid := by
    intro pid mem
    obtain ⟨index, below, rfl⟩ := List.mem_map.mp mem
    exact ⟨index, by simp only [List.cons.injEq, and_true]; omega, List.mem_range.mp below⟩
  have nodup : ((List.range (count instances)).map (fun copy => [1 + 0 * count instances + copy + 1])).Nodup :=
    List.Pairwise.map _ (fun first second different same => different (by
      simp only [List.cons.injEq, and_true] at same; omega)) List.nodup_range
  obtain ⟨holding, holders, atMost, -⟩ := holders_carried (fun pid => clientCarried pid past) _ nodup
    fun first mem second mem' different => exclusive first second (lockers first mem) (lockers second mem') different
  simp only [Nat.zero_add, pure, Except.pure, bind, Except.bind, holders]
  rcases (by omega : holding = 0 ∨ holding = 1) with rfl | rfl <;> rfl

/-- At every point of every run of the law's root, at most one locker
carries a state holding the lock. -/
theorem always_root {dispatcher : Dispatcher} (turns : Nat) (instances : Term) :
    Lynx.Servers.always [.atom "lock"] [.atom "workers"] (count instances)
      [fun servers clients => Elixir.MutexProofsTest.«exclusive_any:always/2» servers clients]
      (Lynx.Servers.root dispatcher
        [Lynx.Servers.Server.mk (.atom "lock") (.atom "Elixir.Mutex") (serverCallbacks dispatcher) (.atom "nil")]
        [Role.mk (.atom "workers") (lockerCallbacks dispatcher) (.atom "nil")] turns (count instances) true) := by
  refine Always.of_traced (ok := okLock) (g := lawGuarantee instances)
    (fun _ _ silent => holds_silent silent fun _ _ isLocker => absurd isLocker root_not_locker) dispatcher _ _ turns _
    true (fun index server found tag parent ancestors => ?_) (fun position role found copy below started => ?_)
    fun events _ valid _ counted => holds_of_exclusive instances events.reverse fun first second lockerFirst lockerSecond different
      stateFirst stateSecond carriedFirst holdingFirst carriedSecond holdingSecond =>
        exclusive valid counted lockerFirst lockerSecond different carriedFirst holdingFirst carriedSecond holdingSecond
  · cases index with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      exact server_traced true _ [] tag parent ancestors
    | succ index => simp at found
  · cases position with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      exact locker_traced ⟨copy, by simp; omega, below⟩ dispatcher started _ turns
    | succ position => simp at found

end MutexProof
