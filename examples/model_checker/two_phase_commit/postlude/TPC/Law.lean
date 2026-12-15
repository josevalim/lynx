module

public import TPC.Resource
public import TPC.Always

@[expose] public section

/-! Two-phase commit is consistent for any number of resource managers, each
taking any number of turns: at every point of every run, no resource manager
carries `committed` while another carries `aborted`. -/

namespace TPC

open Lynx Lynx.Concurrent Lynx.Servers Lynx.Servers.GenServer Lynx.Concurrent.Always

/-- At every point of every run of the law's root, the law's `always:` holds. -/
theorem always_root {dispatcher : Dispatcher} (turns : Nat) (instances : Term) :
    Lynx.Servers.always [.atom "tm"] [.atom "rms"] (count instances)
      [fun servers clients => Elixir.TwoPhaseCommitProofsTest.«consistent_any:always/2» servers clients]
      (Lynx.Servers.root dispatcher
        [Lynx.Servers.Server.mk (.atom "tm") (.atom "Elixir.TransactionManager") (tmCallbacks dispatcher) instances]
        [Role.mk (.atom "rms") (rmCallbacks dispatcher) (.atom "nil")] turns (count instances) true) := by
  refine Always.of_traced (ok := okAll) (g := lawGuarantee instances) (fun _ _ silent => Guarantee.ofSends_silent silent
    fun _ _ isRM => absurd isRM (by rintro ⟨_, same, -⟩; simp at same)) dispatcher _ _ turns _ true
    (fun index server found tag parent ancestors => ?_) (fun role mem index above below started => ?_)
    fun past valid causal _ => holds_of_consistent instances past fun a b stateA stateB ra rb carriedA committed
      carriedB aborted => ?_
  · cases index with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      exact tm_traced true _ [] tag parent ancestors
    | succ index => simp at found
  · simp only [List.mem_singleton] at mem
    simp only [List.length_cons, List.length_nil] at above below
    subst mem
    exact rm_traced ⟨index - 2, by simp; omega, by omega⟩ dispatcher started _ turns
  · obtain ⟨eventA, beforeA, occursA, carriesA⟩ := Client.clientCarried_occurs carriedA
    obtain ⟨eventB, beforeB, occursB, carriesB⟩ := Client.clientCarried_occurs carriedB
    exact never_both valid causal ra rb occursA carriesA committed occursB carriesB aborted

end TPC
