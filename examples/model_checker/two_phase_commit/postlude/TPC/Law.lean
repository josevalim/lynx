module

public import TPC.Resource
public import TPC.Always

@[expose] public section

/-! Two-phase commit is consistent for any number of resource managers, each
taking any number of turns: at every point of every run, no resource manager
carries `committed` while another carries `aborted`. -/

namespace TPC

open Lynx Lynx.Concurrent Lynx.Servers Lynx.Servers.GenServer

/-- At every point of every run of the law's root, the law's `always:` holds. -/
theorem always_root {dispatcher : Dispatcher} (plain : dispatcher.histories = false) (turns : Nat) (instances : Term) :
    Lynx.Servers.always [.atom "tm"] [.atom "rms"] (count instances)
      [fun servers clients => Elixir.TwoPhaseCommitProofsTest.«consistent_any:always/2» servers clients]
      (Lynx.Servers.root dispatcher
        [Lynx.Servers.Server.mk (.atom "tm") (.atom "Elixir.TransactionManager") (tmCallbacks dispatcher) instances]
        [Role.mk (.atom "rms") (rmCallbacks dispatcher) (.atom "nil")] turns (count instances) true) := by
  intro elapsed events last run
  have serving : ∀ (index : Nat) (server : Lynx.Servers.Server),
      [Lynx.Servers.Server.mk (.atom "tm") (.atom "Elixir.TransactionManager") (tmCallbacks dispatcher) instances][index]? =
        some server → ∀ tag parent ancestors,
      Result.Traced okAll (lawGuarantee instances) [index + 1] none []
        (GenServer.server dispatcher server.module
          { server.callbacks with publishes := true, histories := false, collector := none }
          server.argument [] tag parent ancestors) := by
    intro index server found tag parent ancestors
    cases index with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      exact tm_traced plain true _ [] tag parent ancestors
    | succ index => simp at found
  have clients : ∀ role ∈ [Role.mk (.atom "rms") (rmCallbacks dispatcher) (.atom "nil")], ∀ index, 1 < index →
      index ≤ 1 + 1 * count instances → ∀ started,
      Result.Traced okAll (lawGuarantee instances) [index] none [] (Client.run role.callbacks started role.argument turns false) := by
    intro role mem index above below started
    simp only [List.mem_singleton] at mem
    subst mem
    exact rm_traced ⟨index - 2, by simp; omega, by omega⟩ dispatcher started _ turns
  have neutral : ∀ history event, sendsMessage event = false → (lawGuarantee instances).holds [] history event :=
    fun history event quiet => ⟨fun same => (by cases same), fun ⟨_, same, _⟩ => (by cases same),
      fun _ _ message sends => absurd (sendsMessage_of_sends sends) (by simp [quiet])⟩
  obtain ⟨valid, causal⟩ := root_run_traced neutral dispatcher _ _ turns (count instances) true serving clients run
  apply holds_of_consistent instances events.reverse
  intro a b stateA stateB ra rb carriedA committed carriedB aborted
  obtain ⟨laterA, eventA, earlierA, splitA, carriesA⟩ := clientCarried_split carriedA
  obtain ⟨laterB, eventB, earlierB, splitB, carriesB⟩ := clientCarried_split carriedB
  exact never_both valid causal ra rb splitA carriesA committed splitB carriesB aborted

end TPC
