module

public import Lynx.Servers.Closed
public import Lynx.Concurrent.Closure.Progress
import all Lynx.Servers.Closed
import all Lynx.Concurrent.Closure
import all Lynx.Concurrent.Closure.Fairness
import all Lynx.Concurrent.Closure.Reduced

public section

/-! Laws over a fixed number of clients, each taking any number of turns, whose
clients progress: every client, in every fair path, ends or starts its next
turn from any point on (`Lynx.Servers.progressing`), as the progress check
proves when it finds so (`Lynx.Servers.progressing_of_closed`). -/

namespace Lynx.Servers

open Lynx Lynx.Concurrent Lynx.Concurrent.Kernel

/-- The pids of a law's clients, which the root spawns after its `servers`
servers. -/
@[expose] def clientsOf (servers clients : Nat) : List PID :=
  (List.range clients).map fun client => [servers + client + 1]

/-- `progressing_of_closed`, whether or not the check also finds that the
servers' states settle, or return to states their predicates accept. -/
private theorem progressing_of_checked {computation : Result} {servers : Nat} {roles : List Nat} {budget : Nat}
    {settle recur : Bool}
    (checks : Closure.progressChecked computation
      (fun config => safe servers roles.sum config && config.uncanceled) budget (clientsOf servers roles.sum)
      (stuck := done servers roles.sum) (groups := roleGroups servers roles) (settle := settle) (recur := recur) = true)
    (equivariant : ∀ ρ : Renaming, (∀ n, (∀ group ∈ roleGroups servers roles, n ∉ group) → ρ.number [] n = n) →
      Equivariant.Rel ρ [] computation computation := by lynx_injected_root_equivariant)
    (alike : Closure.GhostsAlike computation (fun _ => 0) (roleGroups servers roles) := by lynx_injected_ghosts_alike) :
    progressing servers roles computation := by
  have closes := Closure.closed_of_progressChecked checks
  refine ⟨safely_of_closed_groups _ closes (roleGroups_clients servers roles) equivariant alike, ?_⟩
  intro turns elapsed path fair unspent client lt index
  refine Closure.progress_sound checks (fun ρ swaps => equivariant ρ swaps.2) alike
    (fun turns elapsed events config run => ?_) (fun ρ swaps processId named => ?_) turns elapsed path fair unspent
    _ (List.mem_map.mpr ⟨client, List.mem_range.mpr lt, rfl⟩) index
  · exact (accepted_of_closed_groups _ closes (roleGroups_clients servers roles) equivariant alike turns elapsed
      events config run).2.1
  · -- A renaming that permutes each role's instances names a client only from a client.
    simp only [clientsOf, List.mem_map, List.mem_range] at named ⊢
    obtain ⟨client', lt', same⟩ := named
    obtain ⟨n, rfl⟩ : ∃ n, processId = [n] := by
      have := congrArg List.length same
      simp only [List.length_cons, List.length_nil, Renaming.length_name] at this
      match processId, this with
      | [n], _ => exact ⟨n, rfl⟩
    have number : ρ.number [] n = servers + client' + 1 := by
      have : ρ.name [n] = [ρ.number [] n] := rfl
      rw [this] at same
      simp only [List.cons.injEq, and_true] at same
      exact same.symm
    by_cases inGroup : ∃ group ∈ roleGroups servers roles, n ∈ group
    · obtain ⟨group, inside, member⟩ := inGroup
      have := roleGroups_clients servers roles group inside n member
      exact ⟨n - servers - 1, by omega, by simp only [List.cons.injEq, and_true]; omega⟩
    · have fixed := swaps.2 n fun group inside member => inGroup ⟨group, inside, member⟩
      exact ⟨client', lt', by rw [← fixed, number]⟩

/-- A law's runs are safe, and its clients progress in every fair path
(`progressing`), when the progress check (`Lynx.Concurrent.Kernel.Closure.progressCheck`)
finds that they do, accepting only configurations that are safe and never read
the time a timer yet to fire had left, and finding those without steps done,
with the root's equivariance and ghosts as `safely_of_closed` needs them. -/
theorem progressing_of_closed {computation : Result} {servers : Nat} {roles : List Nat} {budget : Nat}
    (checks : Closure.progressChecked computation
      (fun config => safe servers roles.sum config && config.uncanceled) budget (clientsOf servers roles.sum)
      (stuck := done servers roles.sum) (groups := roleGroups servers roles) = true)
    (equivariant : ∀ ρ : Renaming, (∀ n, (∀ group ∈ roleGroups servers roles, n ∉ group) → ρ.number [] n = n) →
      Equivariant.Rel ρ [] computation computation := by lynx_injected_root_equivariant)
    (alike : Closure.GhostsAlike computation (fun _ => 0) (roleGroups servers roles) := by lynx_injected_ghosts_alike) :
    progressing servers roles computation :=
  progressing_of_checked checks equivariant alike

/-- A law's runs are safe, its clients progress in every fair path
(`progressing_of_closed`), with `settle`, its servers' states settle
(`settles`), and with `recur`, they return again and again to states their
`infinitely_often` predicates accept (`recurs`), when the progress check, with
`settle` and `recur`, finds so. -/
theorem settling_of_closed {computation : Result} {servers : Nat} {roles : List Nat} {budget : Nat}
    {settle recur : Bool}
    (checks : Closure.progressChecked computation
      (fun config => safe servers roles.sum config && config.uncanceled) budget (clientsOf servers roles.sum)
      (stuck := done servers roles.sum) (groups := roleGroups servers roles) (settle := settle) (recur := recur) = true)
    (equivariant : ∀ ρ : Renaming, (∀ n, (∀ group ∈ roleGroups servers roles, n ∉ group) → ρ.number [] n = n) →
      Equivariant.Rel ρ [] computation computation := by lynx_injected_root_equivariant)
    (alike : Closure.GhostsAlike computation (fun _ => 0) (roleGroups servers roles) := by lynx_injected_ghosts_alike) :
    settling servers roles settle recur computation := by
  have closes := Closure.closed_of_progressChecked checks
  have uncanceled := fun turns elapsed events config run => (accepted_of_closed_groups _ closes
    (roleGroups_clients servers roles) equivariant alike turns elapsed events config run).2.1
  refine ⟨progressing_of_checked checks equivariant alike, fun settles => ?_, fun recurs => ?_⟩
  · subst settles
    exact Closure.settle_sound checks (fun ρ swaps => equivariant ρ swaps.2) alike uncanceled
  · subst recurs
    exact Closure.recur_sound checks (fun ρ swaps => equivariant ρ swaps.2) alike uncanceled

end Lynx.Servers

end
