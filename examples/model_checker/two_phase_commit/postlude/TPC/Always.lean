module

public import TPC.Consistency
public import Elixir.TwoPhaseCommitProofsTest

@[expose] public section

namespace TPC

open Lynx Lynx.Concurrent Lynx.Servers

theorem atom_exact {name : String} {term : Term} (equal : Erlang.erlang.«=:=/2» (.atom name) term = .ok Term.true) :
    term = .atom name := by
  rw [Erlang.erlang.«=:=/2_comm»] at equal
  simp [Erlang.erlang.«=:=/2», Term.true, Term.false] at equal
  exact equal

/-- `any?/2` of the entries of the states clients carried: `false`, or `true`
with a client that carried a state `name`. -/
theorem any_carried (stateOf : PID → Option Term) (name : String) :
    ∀ pids : List PID,
      Elixir.TwoPhaseCommitProofsTest.«any?/2» (carriedEntries clientEntry stateOf pids) (.atom name) = .ok Term.false ∨
      (Elixir.TwoPhaseCommitProofsTest.«any?/2» (carriedEntries clientEntry stateOf pids) (.atom name) = .ok Term.true ∧
        ∃ pid ∈ pids, ∃ state, stateOf pid = some state ∧ RMState state name)
  | [] => .inl (by simp [carriedEntries, Elixir.TwoPhaseCommitProofsTest.«any?/2», Term.false])
  | pid :: pids => by
    unfold carriedEntries
    split
    · rename_i state found
      have rest := any_carried stateOf name pids
      have lift : Elixir.TwoPhaseCommitProofsTest.«any?/2» (carriedEntries clientEntry stateOf pids) (.atom name) =
            .ok Term.false ∨
          (Elixir.TwoPhaseCommitProofsTest.«any?/2» (carriedEntries clientEntry stateOf pids) (.atom name) =
            .ok Term.true ∧ ((∃ state, stateOf pid = some state ∧ RMState state name) ∨
              ∃ pid' ∈ pids, ∃ state, stateOf pid' = some state ∧ RMState state name)) := by
        rcases rest with same | ⟨same, found⟩
        · exact .inl same
        · exact .inr ⟨same, .inr found⟩
      unfold Elixir.TwoPhaseCommitProofsTest.«any?/2»
      simp only [clientEntry, show Term.getMapKeys [.atom "state"]
        (.map [(.atom "pid", .pid pid), (.atom "state", state)]) = [state] from rfl]
      simp only [List.mem_cons, exists_eq_or_imp]
      split
      · rename_i current shape
        have exact : Erlang.erlang.«=:=/2» (.atom name) current = .ok Term.true ∨
            Erlang.erlang.«=:=/2» (.atom name) current = .ok Term.false := by
          unfold Erlang.erlang.«=:=/2»; split <;> simp
        rcases exact with equal | equal
        · rw [equal]
          refine .inr ⟨rfl, .inl ⟨state, found, ?_⟩⟩
          unfold RMState
          rw [shape, atom_exact equal]
        · rw [equal]
          exact lift
      · exact lift
    · rcases any_carried stateOf name pids with same | ⟨same, found⟩
      · exact .inl same
      · obtain ⟨pid', mem, rest⟩ := found
        exact .inr ⟨same, pid', .tail _ mem, rest⟩

/-- The state a client last carried was carried by an event of the run. -/
theorem clientCarried_split {pid : PID} {state : Term} {past : List Event} (found : clientCarried pid past = some state) :
    ∃ later event earlier, past = later ++ event :: earlier ∧ CarriesState pid event state := by
  fun_induction clientCarried pid past
  all_goals first
    | (cases found; done)
    | (rename_i ih
       obtain ⟨later, event, earlier, rfl, carries⟩ := ih found
       exact ⟨_ :: later, event, earlier, rfl, carries⟩)
    | (simp only [Option.some.injEq] at found
       subst found
       rename_i same
       rw [Concurrent.Kernel.pidEq_iff] at same
       subst same
       first
         | exact ⟨[], _, _, rfl, .inl ⟨_, _, _, rfl⟩⟩
         | exact ⟨[], _, _, rfl, .inr ⟨_, _, rfl, rfl⟩⟩)

/-- The law's `always:` holds of a point of a run where no resource manager
carried `committed` while another carried `aborted`. -/
theorem holds_of_consistent (instances : Term) (past : List Event)
    (consistent : ∀ a b stateA stateB, IsRM instances a → IsRM instances b →
      clientCarried a past = some stateA → RMState stateA "committed" →
      clientCarried b past = some stateB → RMState stateB "aborted" → False) :
    holdsAlways [.atom "tm"] [.atom "rms"] (count instances)
      [fun servers clients => Elixir.TwoPhaseCommitProofsTest.«consistent_any:always/2» servers clients] past = true := by
  have pids : ∀ pid ∈ (List.range (count instances)).map (fun copy => [1 + 0 * count instances + copy + 1]),
      IsRM instances pid := by
    intro pid mem
    obtain ⟨index, below, rfl⟩ := List.mem_map.mp mem
    exact ⟨index, by simp only [List.cons.injEq, and_true]; omega, List.mem_range.mp below⟩
  simp only [holdsAlways, carriedStates, clientPids, serverPids, Concurrent.Kernel.map_eq, Concurrent.Kernel.all_eq,
    List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true,
    List.length_cons, List.length_nil]
  unfold Elixir.TwoPhaseCommitProofsTest.«consistent_any:always/2»
  simp only [show ∀ entries, Term.getMapKeys [Term.atom "rms"] (Term.map [(Term.atom "rms", entries)]) = [entries]
    from fun _ => rfl]
  have pids' : ∀ pid ∈ (List.range (count instances)).map (fun copy => [0 + 1 + 0 * count instances + copy + 1]),
      IsRM instances pid := fun pid mem => pids pid (by simpa using mem)
  generalize (List.range (count instances)).map (fun copy => [0 + 1 + 0 * count instances + copy + 1]) = rms at pids'
  unfold Elixir.TwoPhaseCommitProofsTest.«consistent?/1»
  rcases any_carried (fun pid => clientCarried pid past) "committed" rms with none | ⟨some, a, memA, stateA, carriedA,
    committedA⟩
  · simp only [bind, Except.bind, pure, Except.pure, none, Term.false]
  · rcases any_carried (fun pid => clientCarried pid past) "aborted" rms with none' | ⟨-, b, memB, stateB, carriedB,
      abortedB⟩
    · simp only [bind, Except.bind, pure, Except.pure, some, Term.true, none', Term.false, Erlang.erlang.«not/1»]
    · exact (consistent a b stateA stateB (pids' a memA) (pids' b memB) carriedA committedA carriedB abortedB).elim

end TPC
