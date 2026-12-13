module

import all Lynx.Concurrent.Closure.Reduced.Moves
import all Lynx.Concurrent.Closure.Fairness
import all Lynx.Concurrent.Closure.Progress
import all Lynx.Concurrent.Closure
import all Lynx.Concurrent.Closure.Core
import all Lynx.Concurrent.Memo
import all Lynx.Concurrent.Canonical
import all Lynx.Concurrent.Rename
import all Lynx.Concurrent.Turns
import all Lynx.Concurrent.Sleep
import all Lynx.Concurrent.Diamond
import all Lynx.Concurrent.Elapsed
import all Lynx.Concurrent.Forced
import all Lynx.Concurrent.Fair

/-! The soundness of the progress check (`progressCheck`), which takes forced
steps alone (`Fixed.reduce`): every client of a program the check accepts ends
or starts its next turn from any point of every fair path in which no loop runs
out of turns (`progress_sound`).

A path's configurations from its first running one on form a trail (`Trail`).
The search takes some forced steps earlier than the trail may, so no key covers
the trail's configuration itself. Each step of the trail has a stage instead
(`Stage`): in one run from where the start phase ends (`Setting`), a
shadow above the trail's configuration, with histories alike, and a
configuration a key covers, which the shadow reaches by the forced steps the
search took and the trail has yet to take (`PendingChain`). Where the run's
loops have too few turns left, the stage moves to a run with more
(`Stage.shift`).

A stage moves (`Micro.move`). When its key takes a forced step alone, it hops
along the key's edge, the step and the chain after it becoming pending
(`Stage.hop`). Otherwise the trail's step goes through the steps pending
(`PendingChain.pushStop`): it takes the first with its key, or reaches the
covered configuration, where it is a step of the key, along one of its edges
(`Stage.through`). Hops lead to keys found later, or to keys that take no
forced step alone, so the moves take every step of the trail
(`Micro.n_unbounded`), and edges again and again (`Micro.links`).

A step pending stays forced, and its actor enabled in the trail, until the
trail takes it, so fairness takes it: the first is not kept forever
(`Micro.not_kept_forever`). So every step pending is eventually one an edge
added after any given move (`Micro.flush`), and none ends a client that runs
without starting its next turn from some point on, nor starts that turn
(`Micro.no_stops`): the client runs at every covered configuration. The moves
along edges then walk the product of the closure graph with the client, which
keeps an actor able at every key and taken along none of its edges
(`Certificate.walk`). Once no step pending is its process's, the actor is
enabled in the trail at every step (`Micro.enables`), but for the sending of a
monitor signal a process parked while the process waits forever in the trail,
out of turns. A fair trail, which never runs out of turns, never keeps such a
process waiting while it runs: its own step stays enabled, and taking it would
leave it out of turns (`Trail.never_idles`, `Trail.stops_of_forever`). Fairness takes it, as a
step pending, which an edge of the walk added and so takes, or along an edge of
the walk, which does not take it: a contradiction. -/

namespace Lynx.Concurrent.Closure

-- Keys compare and hash terms as written.
attribute [local instance] Lynx.Term.decEqWritten Lynx.Term.hashableWritten
open Lynx

theorem Config.runs_of_Runs {config : Config Term} {processId : PID} (runs : config.Runs processId) :
    config.runs processId = true := by
  obtain ⟨task, inside⟩ := runs
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩
  · simp [Config.tasks] at inside
  · simp only [Config.runs, Kernel.any_eq, List.any_eq_true]
    exact ⟨_, inside, (Kernel.pidEq_iff _ _).mpr rfl⟩

/-- A configuration above one that runs a process runs it. -/
theorem runs_of_below {counts : Counts} {config config' : Config Term} (below : ConfigBelow counts config config')
    {processId : PID} (runs : config.runs processId = true) : config'.Runs processId := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩
  · simp [Config.runs] at runs
  rcases config' with _ | ⟨state', tasks', finished', exhausted'⟩
  · exact absurd below id
  obtain ⟨-, tasksBelow, -, -⟩ := below
  simp only [Config.runs, Kernel.any_eq, List.any_eq_true] at runs
  obtain ⟨⟨processId₀, task⟩, inside, same⟩ := runs
  have equal := (Kernel.pidEq_iff _ _).mp same
  subst equal
  obtain ⟨⟨other, task'⟩, inside', rfl, -⟩ := ListRel.mem tasksBelow _ inside
  exact ⟨task', inside'⟩

/-- A step that takes a forced step pending takes one with its key. -/
theorem Pushed.popped {key : Key} {pends pends' : List Pend} (pushed : Pushed key true pends pends') :
    ∃ pend ∈ pends, pend.key = key := by
  generalize flag : true = popped at pushed
  induction pushed with
  | nil => cases flag
  | pop same => exact ⟨_, List.mem_cons_self .., same⟩
  | keep _ _ _ _ _ ih =>
    obtain ⟨pend, inside, same⟩ := ih flag
    exact ⟨pend, List.mem_cons_of_mem _ inside, same⟩
  | drop _ _ ih =>
    obtain ⟨pend, inside, same⟩ := ih flag
    exact ⟨pend, List.mem_cons_of_mem _ inside, same⟩

/-- What the progress check finding every client progresses computes from the
keys it explored, taking forced steps alone. -/
theorem progress_data {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : Fixed}
    (reduced : fixed.reduce = true) {clients : List PID} {seen : Std.HashMap Canonical.Key Nat} {stats : ProgressStats}
    (found : (let ordered := seen.fold (init := Array.replicate seen.size none) fun ordered key index =>
          ordered.set! index (some key)
        let numbered := seen.fold (init := true) fun numbered key index =>
          numbered && match ordered[index]? with
            | some (some key') => decide (key' = key)
            | _ => false
        match ordered.toList.mapM fun key => key.bind (edgesOf elapsed roots fixed seen) with
        | some keys => if numbered then productVerdict clients keys.toArray else .unexplored
        | none => .unexplored) = .progresses stats) :
    ∃ keys, ∃ certificate : Certificate, KeyDataR elapsed roots fixed seen keys ∧
      certificate.verify clients keys = true := by
  simp only at found
  generalize orderedEq : seen.fold (init := Array.replicate seen.size none) (fun ordered key index =>
    ordered.set! index (some key)) = ordered at found
  split at found
  · rename_i keys mapped
    split at found
    · rename_i numbered
      rw [Std.HashMap.fold_eq_foldl_toList] at numbered
      have each := List.foldl_and_true (fun (entry : Canonical.Key × Nat) => match ordered[entry.2]? with
        | some (some key') => decide (key' = entry.1)
        | _ => false) _ _ numbered
      obtain ⟨certificate, verified⟩ : ∃ certificate : Certificate, certificate.verify clients keys = true := by
        unfold productVerdict at found
        simp only at found
        split at found
        · cases found
        · split at found
          · rename_i verified
            exact ⟨_, by simpa using verified⟩
          · cases found
      refine ⟨keys, certificate, ?_, verified⟩
      intro key index indexed
      have entry := each (key, index) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by
        rw [← Std.HashMap.get?_eq_getElem?]; exact indexed))
      simp only at entry
      split at entry
      · rename_i key' at'
        simp only [decide_eq_true_eq] at entry
        subst entry
        have listed : ordered.toList[index]? = some (some key') := by simpa using at'
        obtain ⟨data, edged, foundData⟩ := List.mapM_getElem?_some mapped listed
        simp only [Option.bind_some] at edged
        unfold edgesOf at edged
        rw [indexed] at edged
        simp only [reduced, ↓reduceIte] at edged
        split at edged
        · rename_i config hist _ rebuilt
          have all : (config.taggedSteps.mapM fun step => (edgeOf fixed seen config hist step).map (·.1)).map
              (config, able config.taggedSteps, ·) = some data → ∃ config' hist' edges,
                configOf elapsed roots key' = some (config', hist') ∧
                keys[index]? = some (config', able config'.taggedSteps, edges) ∧
                (config'.taggedSteps.mapM (fun step => (edgeOf fixed seen config' hist' step).map (·.1)) =
                  some edges ∨ ∃ step edge endKey, forcedPick config' hist' = some step ∧
                    edgeOf fixed seen config' hist' step = some (edge, endKey) ∧ edges = [edge] ∧
                    (index < edge.target ∨ unforced elapsed roots endKey = true)) := by
            cases mapping : config.taggedSteps.mapM fun step => (edgeOf fixed seen config hist step).map (·.1) with
            | none => simp
            | some edges =>
              simp only [Option.map_some, Option.some.injEq]
              intro same
              subst same
              exact ⟨config, hist, edges, rebuilt, by simpa using foundData, .inl mapping⟩
          split at edged
          · rename_i step picked
            split at edged
            · rename_i edge endKey edgeEq
              split at edged
              · rename_i early
                obtain rfl := Option.some.inj ‹some index = some _›
                simp only [Option.some.injEq] at edged
                subst edged
                refine ⟨config, hist, [edge], rebuilt, by simpa using foundData,
                  .inr ⟨step, edge, endKey, by rw [forcedPick_eq]; exact picked, edgeEq, rfl, by simpa using early⟩⟩
              · exact all edged
            · cases edged
          · exact all edged
        · cases edged
      · cases entry
    · cases found
  · cases found

section Moves

variable {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)}
    {rootsR : Nat → List (PID × Task Term)} {fixed : Fixed} {computation : Result Term}
    {base : Nat → Config Term × Hist} {seen : Std.HashMap Canonical.Key Nat}
    {keys : List (Config Term × List Actor × List Edge)}

/-- No client starves along a fair trail when a certificate the search's keys
verify says so: the moves along edges walk the closure graph, the client alive
at each of their keys, which keeps an actor able at each and taken along none,
able in the trail from some point on, never taken. -/
theorem Setting.progress (setting : Setting elapsed roots rootsR fixed computation base seen keys) {trail : Trail}
    (fair : ∀ actor start, (∀ k, start ≤ k → (trail.config k).Enables actor) →
      ∃ k, start ≤ k ∧ (trail.event k).actor = actor)
    {first : Micro} (valid : first.Valid trail elapsed rootsR fixed base seen) (empty : first.pends = [])
    {clients : List PID} {certificate : Certificate} (verified : certificate.verify clients keys = true)
    (clientsRenamed : ∀ ρ : Renaming, RootSwaps fixed.groups ρ → ∀ processId, ρ.name processId ∈ clients →
      processId ∈ clients)
    {client : PID} (member : client ∈ clients) (since : Nat)
    (runs : ∀ k, since ≤ k → (trail.config k).runs client = true)
    (waits : ∀ k, since ≤ k → (trail.event k).iterates client = false) : False := by
  obtain ⟨micro, edgeAt, rfl, valid, moves, taken⟩ := Micro.moves setting valid
  -- From some move on, the client runs at every shadow, and so at every key.
  obtain ⟨i₀, big⟩ := Micro.n_unbounded setting valid moves since
  have late : ∀ i, i₀ ≤ i → since ≤ (micro i).n := fun i le => Nat.le_trans big (Micro.n_mono moves le)
  have reachable : ∀ i, (micro i).shadow.1.Reachable elapsed := fun i =>
    ((valid i).1.shadowPath.steps.ready (setting.readyBase _)).1
  have runsShadow : ∀ i, i₀ ≤ i → (micro i).shadow.1.Runs client := fun i le =>
    runs_of_below (valid i).1.below (runs _ (late i le))
  have noStops := Micro.no_stops setting valid moves fair runsShadow fun i le => waits _ (late i le)
  have runsCovered : ∀ i, i₀ ≤ i → (micro i).covered.1.Runs client := by
    intro i le
    apply Classical.byContradiction
    intro notRuns
    obtain ⟨state, tasks, finished, same, -⟩ := (valid i).1.coveredAt.keyed
    obtain ⟨index, stops⟩ := Stops.of_gone (valid i).1.pending (reachable i) (runsShadow i le) notRuns
      ⟨state, tasks, finished, same⟩
    exact noStops i le index stops
  have named : ∀ i, i₀ ≤ i → ∀ configK histK, configOf elapsed roots (micro i).key = some (configK, histK) →
      ∃ processId ∈ pidsOf configK, (micro i).ρ.name processId = client := fun i le configK histK rebuilt =>
    (able_of_covered setting.ignores setting.rooted (setting.rootsBelow _) (setting.rootsChoose _)
      (valid i).1.coveredAt rebuilt).2 client (Config.runs_of_Runs (runsCovered i le))
  -- The moves along edges, one after another, from then on.
  have least : ∀ j, ∃ i, j ≤ i ∧ (edgeAt i).isSome ∧ ∀ i', j ≤ i' → i' < i → edgeAt i' = none := by
    intro j
    obtain ⟨i, le, some⟩ := Micro.links taken j
    obtain ⟨i', ⟨le', some'⟩, first⟩ := Nat.exists_least (P := fun i => j ≤ i ∧ (edgeAt i).isSome) i i
      (Nat.le_refl _) ⟨le, some⟩
    exact ⟨i', le', some', fun i'' le'' lt =>
      Option.not_isSome_iff_eq_none.mp fun some'' => first i'' lt ⟨le'', some''⟩⟩
  let next := fun j => Classical.choose (least j)
  have nextSpec := fun j => Classical.choose_spec (least j)
  -- The `k`-th move along an edge from `i₀` on.
  let linkAt : Nat → Nat := fun k => Nat.rec (next i₀) (fun _ link => next (link + 1)) k
  have nextLink : ∀ k, linkAt (k + 1) = next (linkAt k + 1) := fun _ => rfl
  have linked : ∀ k, (edgeAt (linkAt k)).isSome := fun k => by
    cases k with
    | zero => exact (nextSpec i₀).2.1
    | succ k => rw [nextLink]; exact (nextSpec _).2.1
  have linksAscend : ∀ k, linkAt k + 1 ≤ linkAt (k + 1) := fun k => by rw [nextLink]; exact (nextSpec _).1
  have noEdgeBetween : ∀ k i, linkAt k + 1 ≤ i → i < linkAt (k + 1) → edgeAt i = none := fun k i le lt => by
    rw [nextLink] at lt
    exact (nextSpec _).2.2 i le lt
  have linksLate : ∀ k, i₀ ≤ linkAt k := by
    intro k
    induction k with
    | zero => exact (nextSpec i₀).1
    | succ k ih => have := linksAscend k; omega
  -- Between two moves along edges, moves take forced steps pending, at the same key.
  have pops : ∀ k d, linkAt k + 1 + d ≤ linkAt (k + 1) → (micro (linkAt k + 1 + d)).key = (micro (linkAt k + 1)).key ∧
      (micro (linkAt k + 1 + d)).ρ = (micro (linkAt k + 1)).ρ ∧ (micro (linkAt k + 1 + d)).index = (micro (linkAt k + 1)).index := by
    intro k d
    induction d with
    | zero => intro _; exact ⟨rfl, rfl, rfl⟩
    | succ d ih =>
      intro le
      obtain ⟨sameKey, sameρ, sameIndex⟩ := ih (by omega)
      have pop := taken (linkAt k + 1 + d)
      rw [noEdgeBetween k _ (by omega) (by omega)] at pop
      obtain ⟨-, keptKey, keptρ, keptIndex, -⟩ := pop
      exact ⟨keptKey.trans sameKey, keptρ.trans sameρ, keptIndex.trans sameIndex⟩
  have reach : ∀ k, (micro (linkAt (k + 1))).key = (micro (linkAt k + 1)).key ∧
      (micro (linkAt (k + 1))).ρ = (micro (linkAt k + 1)).ρ ∧ (micro (linkAt (k + 1))).index = (micro (linkAt k + 1)).index := fun k => by
    have := pops k (linkAt (k + 1) - (linkAt k + 1)) (by have := linksAscend k; omega)
    rwa [show linkAt k + 1 + (linkAt (k + 1) - (linkAt k + 1)) = linkAt (k + 1) by have := linksAscend k; omega] at this
  -- The walk of the closure graph along them, with the client named at each key.
  let edge : Nat → Edge := fun k => (edgeAt (linkAt k)).get (linked k)
  have chosen : ∀ k, edgeAt (linkAt k) = some (edge k) := fun k => (Option.some_get _).symm
  have along : ∀ k, Micro.Along trail elapsed roots keys (linkAt k) (micro (linkAt k)) (micro (linkAt k + 1)) (edge k) := fun k => by
    have := taken (linkAt k)
    rw [chosen k] at this
    exact this
  have each : ∀ k, ∃ entry : Config Term × List Edge × Hist × PID,
      configOf elapsed roots (micro (linkAt k)).key = some (entry.1, entry.2.2.1) ∧
      keys[(micro (linkAt k)).index]? = some (entry.1, able entry.1.taggedSteps, entry.2.1) ∧ edge k ∈ entry.2.1 ∧
      entry.2.2.2 ∈ pidsOf entry.1 ∧ (micro (linkAt k)).ρ.name entry.2.2.2 = client := by
    intro k
    obtain ⟨configK, edges, ⟨histK, rebuilt⟩, foundK, edgeIn, -⟩ := (along k).1
    obtain ⟨processId, inside, name⟩ := named (linkAt k) (linksLate k) configK histK rebuilt
    exact ⟨(configK, edges, histK, processId), rebuilt, foundK, edgeIn, inside, name⟩
  let entry := fun k => Classical.choose (each k)
  have entrySpec := fun k => Classical.choose_spec (each k)
  obtain ⟨first₀, actor, walked⟩ := Certificate.walk verified (fun k => (micro (linkAt k)).index)
    (fun k => (entry k).2.2.2) edge (fun k => (entry k).1) (fun k => able (entry k).1.taggedSteps)
    (fun k => (entry k).2.1) (fun k => (entrySpec k).2.1) (fun k => (entrySpec k).2.2.1)
    (fun k => by
      obtain ⟨-, -, -, -, -, target, -⟩ := (along k).1
      rw [target, (reach k).2.2])
    (fun k => (entrySpec k).2.2.2.1)
    (fun k => clientsRenamed _ (valid (linkAt k)).1.coveredAt.fits.rootSwaps _ (by
      rw [(entrySpec k).2.2.2.2]; exact member))
    (fun k inside => by
      have name := (entrySpec k).2.2.2.2
      rcases (along k).2.2.1 _ inside with ⟨-, iterates⟩ | ⟨pend, mem, iterates⟩
      · rw [name, waits _ (late _ (linksLate k))] at iterates
        cases iterates
      · rw [name] at iterates
        obtain ⟨before, after, same⟩ := List.append_of_mem mem
        have chain := (valid (linkAt k + 1)).1.pending
        rw [same] at chain
        obtain ⟨index, stops⟩ := Stops.of_iterates chain (reachable _)
          (runsShadow _ (by have := linksLate k; omega)) iterates
        rw [← same] at stops
        exact noStops _ (by have := linksLate k; omega) index stops)
    (fun k => by
      obtain ⟨-, -, -, -, -, -, names, -, pids⟩ := (along k).1
      obtain ⟨rebuilt', -, -, inside', named'⟩ := entrySpec (k + 1)
      rw [pidsOf_configOf rebuilt'] at inside'
      obtain ⟨processId, found⟩ := pids _ (by rw [← (reach k).1]; exact inside')
      have same := names _ _ found
      rw [← (reach k).2.1, named', ← (entrySpec k).2.2.2.2] at same
      rw [← Renaming.name_injective _ same] at found
      exact found)
  -- The actor kept along the walk is one process's, named alike all along.
  have renamedAlong : ∀ k, first₀ ≤ k →
      (actor k).rename (micro (linkAt k)).ρ = (actor first₀).rename (micro (linkAt first₀)).ρ := by
    intro k le
    induction le with
    | refl => rfl
    | @step k le ih =>
      rw [← ih]
      obtain ⟨-, -, renamedK⟩ := walked k le
      obtain ⟨-, -, -, -, -, -, names, renamedE, -⟩ := (along k).1
      show (actor (k + 1)).rename (micro (linkAt (k + 1))).ρ = _
      rw [(reach k).2.1]
      revert renamedK
      cases actor k with
      | own processId =>
        simp only [renameActor, Kernel.lookup_eq, Option.map_eq_some_iff]
        rw [Kernel.pidBEq_eq]
        rintro ⟨processId', found, same⟩
        rw [← same]
        simp only [Actor.rename, names _ _ found]
      | handle processId =>
        simp only [renameActor, Kernel.lookup_eq, Option.map_eq_some_iff]
        rw [Kernel.pidBEq_eq]
        rintro ⟨processId', found, same⟩
        rw [← same]
        simp only [Actor.rename, names _ _ found]
      | ended processId =>
        simp only [renameActor, Kernel.lookup_eq]
        exact fun found => renamedE _ _ found
      | timer reference =>
        simp only [renameActor, Kernel.lookup_eq]
        exact fun found => renamedE _ _ found
      | commit =>
        simp only [renameActor, Option.some.injEq]
        intro same
        rw [← same]
        rfl
      | unpark processId =>
        simp only [renameActor, Kernel.lookup_eq, Option.map_eq_some_iff]
        rw [Kernel.pidBEq_eq]
        rintro ⟨processId', found, same⟩
        rw [← same]
        simp only [Actor.rename, names _ _ found]
  -- No edge of the walk takes it, nor, for a process's own steps, its handling of signals, nor, for the sending
  -- of a monitor signal a process parked, its own steps or its handling of signals.
  have notTaken : ∀ k, first₀ ≤ k → ∀ actor' ∈ (edge k).actors,
      actor'.rename (micro (linkAt k)).ρ ≠ (actor first₀).rename (micro (linkAt first₀)).ρ ∧
      (∀ processId, (actor first₀).rename (micro (linkAt first₀)).ρ = .own processId →
        actor'.rename (micro (linkAt k)).ρ ≠ .handle processId) ∧
      ∀ processId, (actor first₀).rename (micro (linkAt first₀)).ρ = .unpark processId →
        actor'.rename (micro (linkAt k)).ρ ≠ .own processId ∧ actor'.rename (micro (linkAt k)).ρ ≠ .handle processId := by
    intro k le actor' inside
    have taken' := (walked k le).2.1
    simp only [takes, Kernel.contains_eq, Bool.or_eq_false_iff] at taken'
    rw [← renamedAlong k le]
    refine ⟨fun same => ?_, fun processId own same => ?_, fun processId unpark => ⟨fun same => ?_, fun same => ?_⟩⟩
    · have := Actor.rename_inj _ same
      subst this
      have := taken'.1
      rw [List.contains_iff_mem.mpr inside] at this
      cases this
    · cases named : actor k with
      | own processId' =>
        rw [named] at own taken'
        simp only [Actor.rename, Actor.own.injEq] at own
        cases actor' with
        | handle processId'' =>
          simp only [Actor.rename, Actor.handle.injEq] at same
          have := Renaming.name_injective _ (same.trans own.symm)
          subst this
          have := taken'.2
          simp only at this
          rw [List.contains_iff_mem.mpr inside] at this
          cases this
        | _ => simp [Actor.rename] at same
      | _ => rw [named] at own; simp [Actor.rename] at own
    · cases named : actor k with
      | unpark processId' =>
        rw [named] at unpark taken'
        simp only [Actor.rename, Actor.unpark.injEq] at unpark
        cases actor' with
        | own processId'' =>
          simp only [Actor.rename, Actor.own.injEq] at same
          have := Renaming.name_injective _ (same.trans unpark.symm)
          subst this
          have := taken'.2
          simp only [Bool.or_eq_false_iff] at this
          rw [List.contains_iff_mem.mpr inside] at this
          cases this.1
        | _ => simp [Actor.rename] at same
      | _ => rw [named] at unpark; simp [Actor.rename] at unpark
    · cases named : actor k with
      | unpark processId' =>
        rw [named] at unpark taken'
        simp only [Actor.rename, Actor.unpark.injEq] at unpark
        cases actor' with
        | handle processId'' =>
          simp only [Actor.rename, Actor.handle.injEq] at same
          have := Renaming.name_injective _ (same.trans unpark.symm)
          subst this
          have := taken'.2
          simp only [Bool.or_eq_false_iff] at this
          rw [List.contains_iff_mem.mpr inside] at this
          cases this.2
        | _ => simp [Actor.rename] at same
      | _ => rw [named] at unpark; simp [Actor.rename] at unpark
  -- Where every move from the walk's start stands on it.
  have interval : ∀ i, linkAt first₀ ≤ i → ∃ k, first₀ ≤ k ∧ linkAt k ≤ i ∧ i < linkAt (k + 1) := by
    intro i le
    induction le with
    | refl => exact ⟨first₀, Nat.le_refl _, Nat.le_refl _, by have := linksAscend first₀; omega⟩
    | @step i le ih =>
      obtain ⟨k, le', fromLink, beforeNext⟩ := ih
      by_cases inside : i + 1 < linkAt (k + 1)
      · exact ⟨k, le', by omega, inside⟩
      · exact ⟨k + 1, by omega, by omega, by have := linksAscend (k + 1); omega⟩
  have onWalk : ∀ i, linkAt first₀ ≤ i → ∃ k, first₀ ≤ k ∧ (micro i).key = (micro (linkAt k)).key ∧
      (micro i).ρ = (micro (linkAt k)).ρ := by
    intro i le
    obtain ⟨k, le', fromLink, beforeNext⟩ := interval i le
    rcases Nat.eq_or_lt_of_le fromLink with atLink | after
    · rw [← atLink]; exact ⟨k, le', rfl, rfl⟩
    · obtain ⟨sameKey, sameρ, -⟩ := pops k (i - (linkAt k + 1)) (by omega)
      rw [show linkAt k + 1 + (i - (linkAt k + 1)) = i by omega] at sameKey sameρ
      exact ⟨k + 1, by omega, sameKey.trans (reach k).1.symm, sameρ.trans (reach k).2.1.symm⟩
  have onlyWalk : ∀ i, linkAt first₀ ≤ i → (edgeAt i).isSome → ∃ k, first₀ ≤ k ∧ linkAt k = i := by
    intro i le some
    obtain ⟨k, le', fromLink, beforeNext⟩ := interval i le
    rcases Nat.eq_or_lt_of_le fromLink with atLink | after
    · exact ⟨k, le', atLink⟩
    · rw [noEdgeBetween k i (by omega) beforeNext] at some; cases some
  -- Eventually, no forced step pending is the actor's process's.
  obtain ⟨settled, newer⟩ := Micro.flush setting valid moves fair (linkAt first₀)
  have others : ∀ i, settled ≤ i → ∀ pend ∈ (micro i).pends,
      pend.key.actor ≠ (actor first₀).rename (micro (linkAt first₀)).ρ ∧
      (∀ processId, (actor first₀).rename (micro (linkAt first₀)).ρ = .own processId → pend.key ≠ .handle processId) ∧
      ∀ processId, (actor first₀).rename (micro (linkAt first₀)).ρ = .unpark processId →
        pend.key ≠ .own processId ∧ pend.key ≠ .handle processId := by
    intro i le pend inside
    obtain ⟨-, e, chosenE, actor', inside', named'⟩ := Micro.tags taken empty i pend inside
    obtain ⟨k, le', atK⟩ := onlyWalk pend.tag (newer i le pend inside) (by rw [chosenE]; rfl)
    have sameE : e = edge k := by
      have := chosen k
      rw [atK, chosenE] at this
      exact Option.some.inj this
    subst sameE
    rw [← atK] at named'
    obtain ⟨differ, notHandle, notOwnHandle⟩ := notTaken k le' actor' inside'
    refine ⟨fun same => differ (named' ▸ same), fun processId own same => notHandle processId own ?_,
      fun processId unpark => ⟨fun same => (notOwnHandle processId unpark).1 ?_,
        fun same => (notOwnHandle processId unpark).2 ?_⟩⟩ <;> rw [← named', same] <;> rfl
  -- So the actor is enabled in the trail from then on, unless it sends the monitor signal a process parked, and
  -- the process waits forever in the trail.
  have enabledOr : ∀ p, (micro (settled + linkAt first₀)).n ≤ p →
      (trail.config p).Enables ((actor first₀).rename (micro (linkAt first₀)).ρ) ∨
        ∃ processId task, (actor first₀).rename (micro (linkAt first₀)).ρ = .unpark processId ∧
          (processId, task) ∈ (trail.config p).tasks ∧ task.WaitsForever := by
    intro p le
    obtain ⟨i, le', rfl, -⟩ := Micro.hits setting valid moves le
    obtain ⟨k, le'', sameKey, sameρ⟩ := onWalk i (by omega)
    have rebuilt : configOf elapsed roots (micro i).key = some ((entry k).1, (entry k).2.2.1) := by
      rw [sameKey]; exact (entrySpec k).1
    have := Micro.enables setting (valid i) rebuilt (walked k le'').1 fun pend inside processId => by
      obtain ⟨differ, notHandle, notOwnHandle⟩ := others i (by omega) pend inside
      rw [sameρ, renamedAlong k le'']
      refine ⟨fun own => ⟨fun same => differ ?_, notHandle processId own⟩, fun handle same => differ ?_,
        notOwnHandle processId⟩
      · rw [same, own]; rfl
      · rw [same, handle]; rfl
    rw [sameρ, renamedAlong k le''] at this
    exact this
  -- A process waiting forever in the fair trail stops running (`Trail.stops_of_forever`), but the sending of the
  -- monitor signal it parked needs it running, so the actor is enabled in the trail from then on.
  have fresh : ∀ p, (micro (settled + linkAt first₀)).n ≤ p → (trail.config p).Fresh := by
    intro p le
    obtain ⟨i, -, rfl, -⟩ := Micro.hits setting valid moves le
    exact fresh_of_below (valid i).1.below (reachable i).2
  have enabled : ∀ p, (micro (settled + linkAt first₀)).n ≤ p →
      (trail.config p).Enables ((actor first₀).rename (micro (linkAt first₀)).ρ) := by
    intro p le
    rcases enabledOr p le with enables | ⟨processId, task, unpark, inside, forever⟩
    · exact enables
    exfalso
    obtain ⟨k, later, gone⟩ := trail.stops_of_forever fair (fun k le' => fresh k (by omega)) inside forever
    rcases enabledOr k (by omega) with enables | ⟨processId', task', unpark', inside', -⟩
    · rw [unpark] at enables
      obtain ⟨forced, mem⟩ := trail.tagged k
      obtain ⟨state, tasks, finished, same⟩ := Config.Reachable.running mem
      rw [same] at enables gone
      obtain ⟨task', inside', -⟩ := able_of_enables_unpark enables
      exact gone _ inside'
    · rw [unpark, Actor.unpark.injEq] at unpark'
      subst unpark'
      exact gone _ inside'
  -- Fairness takes it, against the walk.
  obtain ⟨p, le, takenA⟩ := fair _ _ enabled
  obtain ⟨i, le', atP, nextP⟩ := Micro.hits setting valid moves le
  have takenI := taken i
  cases chosenI : edgeAt i with
  | none =>
    rw [chosenI] at takenI
    obtain ⟨-, -, -, -, pushed⟩ := takenI
    obtain ⟨pend, inside, same⟩ := pushed.popped
    obtain ⟨forced, mem⟩ := trail.tagged (micro i).n
    apply (others i (by omega) pend inside).1
    rw [same, ← tagged_actor mem, atP, takenA]
  | some e =>
    obtain ⟨k, le'', atK⟩ := onlyWalk i (by omega) (by rw [chosenI]; rfl)
    have sameE : e = edge k := by
      have := chosen k
      rw [atK, chosenI] at this
      exact Option.some.inj this
    subst sameE atK
    rw [chosenI] at takenI
    obtain ⟨-, actorE, -⟩ := takenI
    obtain ⟨actor', inside, same⟩ := actorE (by omega)
    apply (notTaken k le'' actor' inside).1
    rw [← same, atP, takenA]

end Moves

/-- Every client of `clients` progresses in every fair path of a program, in
which no loop runs out of turns, when the progress check finds that it does:
from any point on, the client ends, or starts its next turn. Clients are named
alike in every configuration the renamings of the search relate. The runs of
the program, as the closure search proves, never cancel a timer yet to fire,
whatever the time elapsed. -/
theorem progress_sound {groups : List (List Nat)} {computation : Result Term} {accept stuck : Config Term → Bool}
    {budget : Nat} {time : Nat → Nat} {clients : List PID}
    (checks : progressChecked computation accept budget clients time stuck groups = true)
    (equivariant : ∀ ρ : Renaming, RootSwaps groups ρ → Equivariant.Rel ρ [] computation computation)
    (alike : GhostsAlike computation time groups)
    (uncanceled : ∀ turns elapsed events config, Run (.start {} computation elapsed turns) events config →
      config.uncanceled = true)
    (clientsRenamed : ∀ ρ : Renaming, RootSwaps groups ρ → ∀ processId, ρ.name processId ∈ clients →
      processId ∈ clients) :
    ∀ turns elapsed (path : Path (.start {} computation elapsed (some turns))), path.Fair → path.Unspent →
      ∀ client ∈ clients, ∀ index, ∃ later, index ≤ later ∧
        ((path.config later).runs client = false ∨ (path.event later).iterates client = true) := by
  intro turns elapsedP path fair unspent client member index
  apply Classical.byContradiction
  intro starving
  simp only [not_exists, not_and, not_or, Bool.not_eq_false, Bool.not_eq_true] at starving
  -- The search, as the check ran it.
  obtain ⟨stats, verdict⟩ : ∃ stats, progressCheck computation accept budget clients time stuck groups =
      .progresses stats := by
    unfold progressChecked at checks
    revert checks
    cases progressCheck computation accept budget clients time stuck groups <;> simp
  have ignores : ∀ processId processId' count,
      (fun (_ : PID) count => time count) processId count = (fun (_ : PID) count => time count) processId' count :=
    fun _ _ _ => rfl
  unfold progressCheck withStart at verdict
  simp only at verdict
  unfold GhostsAlike at alike
  simp only at alike
  generalize (fun (_ : PID) count => time count) = elapsed at verdict alike ignores
  cases found : started computation elapsed with
  | none => rw [found] at verdict; cases verdict
  | some first =>
  rw [found] at verdict
  obtain ⟨state, processId, computation₀, rfl, -⟩ := started_go_turns (turns := some turns) 1000 {} computation _ found
  simp only at verdict
  generalize ghostsFor computation elapsed groups = ghosts at verdict alike
  generalize countsEq : keepRoot (fixedOf state) (ghostBound ghosts) = counts at verdict
  split at verdict
  case isFalse => cases verdict
  rename_i checked
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨rootPids, starts⟩, checkedGhosts⟩ := checked
  let identity : Renaming := ⟨fun _ n => n, fun _ _ _ same => same, fun _ => rfl, fun _ n => n,
    fun _ _ _ less => less, fun _ => rfl⟩
  have identitySwaps : RootSwaps groups identity := ⟨fun _ _ _ => Iff.rfl, fun _ _ => rfl⟩
  have rooted₀ := rooted_of_equivariant found starts equivariant
  obtain ⟨env', computation', same, owned, -⟩ := start_phase (ρ := identity) (fun _ _ => rfl) 1000 {} computation _
    found starts (equivariant identity identitySwaps) (envOf_empty identity)
  simp only [Config.running.injEq, List.cons.injEq, Prod.mk.injEq, and_true] at same
  obtain ⟨sameState, samePid, -⟩ := same
  rw [owned] at samePid
  subst samePid
  have within : state.elapsed = elapsed := by rw [sameState]; rfl
  have rootRenamed : ∀ ρ : Renaming, (∀ entry ∈ counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → RootSwaps groups ρ →
      TaskRenamed ρ [] (ResultRenamed.Same ρ) (Task.root computation₀ (some Canonical.turnsLeft))
        (Task.root computation₀ (some Canonical.turnsLeft)) := fun ρ fixes swaps =>
    (rooted₀ ρ fixes swaps [] _ (by simp)).2
  have boundFixed : ∀ ρ : Renaming, (∀ entry ∈ counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n) →
      ∀ n ≤ (counts.lookup []).getD 0, ρ.count [] n = n := by
    intro ρ fixes n le
    cases bound : counts.lookup [] with
    | none => rw [bound] at le; simp only [Option.getD_none, Nat.le_zero] at le; subst le; exact ρ.countZero []
    | some upTo => rw [bound] at le; exact fixes ([], upTo) (mem_of_lookup bound) n le
  have ghostRootIs : ghostRoot computation elapsed = some (Task.root computation₀ (some Canonical.turnsLeft)) := by
    unfold ghostRoot
    rw [found]
  rw [ghostRootIs] at alike
  simp only [Option.map_some, Option.some.injEq, List.map_inj_left, Prod.mk.injEq] at alike
  have alike' : ∀ ghost ∈ ghosts, (∀ pid, (replayAll elapsed (Task.root computation₀ (some Canonical.turnsLeft))
        ghost.2).replay elapsed (.spawn pid) =
      (replayAll elapsed (Task.root computation₀ (some Canonical.turnsLeft)) ghost.2).replay elapsed (.spawn [0])) ∧
      replayAll elapsed (Task.root computation₀ (some Canonical.turnsLeft)) (.child :: ghost.2) =
        replayAll elapsed (Task.root computation₀ (some Canonical.turnsLeft))
          (.child :: (representative groups ghosts ghost).2) := fun ghost inside =>
    ⟨fun pid => congrFun (alike ghost inside).1 pid, (alike ghost inside).2⟩
  -- The roots of the runs with each number of turns.
  have soundGhosts := fun (bigger : Nat) => ghosts_sound (reduce := true) (rootR := Task.root computation₀ (some bigger))
    ignores (.same (.top _ _ fun fuel => by rw [Option.getD_some, Option.getD_some]; exact slack_turnsLeft _))
    (fun chooses => (choosesNone_loop computation₀ some none (.top (some bigger))
      (.top (some Canonical.turnsLeft))).symm.trans chooses) rootRenamed boundFixed checkedGhosts alike'
  obtain ⟨rooted, -, -, -⟩ := soundGhosts 1
  revert verdict
  cases keyed : keyOf ⟨counts, groups, ghosts, true⟩
    (.running state [([], Task.root computation₀ (some Canonical.turnsLeft))] none false)
    (Hist.initial [([], Task.root computation₀ (some Canonical.turnsLeft))]) with
  | none => intro verdict; cases verdict
  | some start =>
  intro verdict
  simp only at verdict
  revert verdict
  cases searched : explore elapsed ([([], Task.root computation₀ (some Canonical.turnsLeft))] ++
      ghostRoots elapsed [([], Task.root computation₀ (some Canonical.turnsLeft))] ghosts)
    ⟨counts, groups, ghosts, true⟩ accept stuck budget (budget + 1) [start]
    (({} : Std.HashMap Canonical.Key Nat).insert start 0) with
  | none => intro verdict; cases verdict
  | some seen =>
  intro verdict
  simp only at verdict
  obtain ⟨keysL, certificate, data, verified⟩ := progress_data (fixed := ⟨counts, groups, ghosts, true⟩) rfl verdict
  obtain ⟨startMember, -⟩ := explore_start searched
  obtain ⟨index₀, indexed₀⟩ : ∃ index₀, seen.get? start = some index₀ :=
    Option.isSome_iff_exists.mp (by
      rw [Std.HashMap.get?_eq_getElem?]; exact Std.HashMap.mem_iff_isSome_getElem?.mp startMember)
  -- The start phase, for every number of turns and every time elapsed.
  have startedAt : ∀ turns', started.go (.start {} computation elapsed turns') 1000 =
      some (.running state [([], Task.root computation₀ turns')] none false) := by
    intro turns'
    obtain ⟨state', processId', computation', same', foundT⟩ :=
      started_go_turns (turns := turns') 1000 {} computation _ found
    simp only [Config.running.injEq, List.cons.injEq, Prod.mk.injEq, and_true] at same'
    obtain ⟨rfl, rfl, sameRoot⟩ := same'
    simp only [Task.root, Task.mk.injEq] at sameRoot
    obtain ⟨-, sameComputation, -⟩ := sameRoot
    rw [foundT]
    congr
    exact (eq_of_heq sameComputation).symm
  have startedP : ∀ turns', started.go (.start {} computation elapsedP turns') 1000 =
      some (.running { state with elapsed := elapsedP } [([], Task.root computation₀ turns')] none false) := by
    intro turns'
    have := started_go_retime elapsedP 1000 (.start {} computation elapsed turns')
    simp only [Config.withElapsed] at this
    rw [this, startedAt]
    rfl
  -- The path through the start phase.
  have pathStart := startedP (some turns)
  rw [← path.starts] at pathStart
  obtain ⟨m, -, starting, refilledM⟩ := path_starts path 1000 0 _ pathStart
  have later : m ≤ index := by
    apply Classical.byContradiction
    intro early
    obtain ⟨env, computation', elapsed', turns', same⟩ := starting index (Nat.zero_le _) (by omega)
    have := (starving index (Nat.le_refl _)).1
    rw [same] at this
    cases this
  obtain ⟨stateM, tasksM, finishedM, exhaustedM, runningM⟩ : ∃ stateM tasksM finishedM exhaustedM,
      path.config m = .running stateM tasksM finishedM exhaustedM := by
    revert refilledM
    rcases path.config m with _ | ⟨stateM, tasksM, finishedM, exhaustedM⟩
    · simp [Config.Refilled]
    · exact fun _ => ⟨_, _, _, _, rfl⟩
  obtain ⟨trail₀, next₀, configs₀, events₀, nexts₀, steps₀⟩ := trail_of_path path unspent runningM
  -- No configuration of the path cancels a timer yet to fire.
  have quiet : ∀ n, (trail₀.config n).cancelsTimer = false := by
    intro n
    obtain ⟨⟨eventsR, runR⟩, -⟩ := started_go 1000 {} computation (startedP (some (n + 1)))
    have below₀ : ConfigBelow (.above (0 + n)) (trail₀.config 0)
        (.running { state with elapsed := elapsedP } [([], Task.root computation₀ (some (n + 1)))] none false) := by
      rw [configs₀, Nat.add_zero]
      exact below_start refilledM (by omega)
    obtain ⟨configR, ⟨eventsR', runR'⟩, belowR⟩ := runShadow_later n 0 _ ⟨_, runR⟩ below₀
    cases cancels : (trail₀.config n).cancelsTimer
    · rfl
    · have cancelsR := cancelsTimer_below belowR cancels
      obtain ⟨event, next, step, canceled⟩ := Config.timerCanceled_of_cancelsTimer cancelsR
      have := uncanceled _ _ _ _ (runR'.join (.single step))
      rcases next with _ | ⟨stateN, tasksN, finishedN, _ | _⟩
      · exact absurd canceled id
      · simp only [Config.TimerCanceled] at canceled
        simp [Config.uncanceled, canceled] at this
      · simp [Config.uncanceled] at this
  -- The path for the time elapsed the search takes.
  obtain ⟨trail, configs, events, -⟩ := Trail.ofSteps (fun n => (trail₀.config n).withElapsed elapsed)
    (fun n => trail₀.event n) (fun n => (next₀ n).withElapsed elapsed)
    (fun n => by
      have := steps₀ n
      rw [← configs₀, ← events₀] at this
      exact step_retime (quiet n) this)
    (fun n => by rw [← nexts₀]; exact Config.Refilled.retime (trail₀.refilled n) elapsed)
    (fun n => by rw [unspent_retime]; exact trail₀.unspent n)
    (fun n => by
      obtain ⟨state', tasks', finished', same'⟩ : ∃ state' tasks' finished',
          trail₀.config n = .running state' tasks' finished' false := by
        obtain ⟨forced, mem⟩ := trail₀.tagged n
        revert mem
        rcases trail₀.config n with _ | ⟨state', tasks', finished', _ | _⟩
        · simp [Config.taggedSteps]
        · exact fun _ => ⟨_, _, _, rfl⟩
        · simp [Config.taggedSteps]
      rw [same']
      exact ⟨_, _, _, rfl⟩)
  have trailConfig : ∀ k, trail.config k = (path.config (m + k)).withElapsed elapsed := by
    intro k; rw [configs]; simp only; rw [configs₀]
  have trailEvent : ∀ k, trail.event k = path.event (m + k) := by
    intro k; rw [events]; simp only; rw [events₀]
  have quietP : ∀ k, (path.config (m + k)).cancelsTimer = false := fun k => by rw [← configs₀]; exact quiet k
  -- Where the start phase ends, with each number of turns.
  have stateBack : ({ { state with elapsed := elapsedP } with elapsed := elapsed } : State) = state := by
    rw [← within]
  let rootsR : Nat → List (PID × Task Term) := fun bigger =>
    ([], Task.root computation₀ (some bigger)) :: ghostRootsR elapsed (Task.root computation₀ (some bigger)) ghosts
  let base : Nat → Config Term × Hist := fun bigger =>
    (.running state [([], Task.root computation₀ (some bigger))] none false,
      Hist.initial [([], Task.root computation₀ (some bigger))])
  have runBase : ∀ bigger, ∃ events, Run (.start {} computation elapsed (some bigger)) events (base bigger).1 :=
    fun bigger => (started_go 1000 {} computation (startedAt (some bigger))).1
  have readyBase : ∀ bigger, (base bigger).1.Ready elapsed := fun bigger => by
    obtain ⟨_, runS⟩ := runBase bigger
    exact Config.Ready.run' (⟨⟨⟨rfl, trivial, trivial⟩, trivial⟩, trivial, trivial⟩ :
      (Config.start {} computation elapsed (some bigger) : Config Term).Ready elapsed) runS
  have explainedBase : ∀ bigger, Explained elapsed (rootsR bigger) (base bigger).1.tasks (base bigger).2 :=
    fun bigger => Explained.mono (roots := [([], Task.root computation₀ (some bigger))])
      (Explained.initial (readyBase bigger).1.2.1) (fun origin root found => by
        simp only [List.lookup_cons, List.lookup_nil] at found ⊢
        split at found
        · simp only [rootsR, List.lookup_cons, *]
        · cases found)
  have setting : Setting elapsed ([([], Task.root computation₀ (some Canonical.turnsLeft))] ++
      ghostRoots elapsed [([], Task.root computation₀ (some Canonical.turnsLeft))] ghosts) rootsR
      ⟨counts, groups, ghosts, true⟩ computation base seen keysL :=
    { ignores, rootPids, rooted
      rootsBelow := fun bigger => (soundGhosts bigger).2.1
      ghosts := fun bigger => (soundGhosts bigger).2.2.1
      rootsChoose := fun bigger => (soundGhosts bigger).2.2.2
      shifted := fun _ _ => rfl
      erasedBase := fun _ _ _ => rfl
      readyBase, explainedBase
      baseRun := runBase
      data }
  -- The first stage: the trail's first configuration, below where the start phase ends with a turn.
  obtain ⟨τ, tasksStart, permStart, renamedStart, fitsStart, -⟩ := keyOf_fits keyed ignores
  rw [List.singleton_perm] at permStart
  subst permStart
  have below₀ : ConfigBelow (.above 0) (trail.config 0) (base 1).1 := by
    rw [configs]
    simp only
    rw [configs₀, Nat.add_zero]
    have refilled := Config.Refilled.retime refilledM elapsed
    simp only [Config.withElapsed, stateBack] at refilled
    exact below_start refilled (by omega)
  have erased₀ : HistErased (base 1).2 (trail.hist (⟨counts, groups, ghosts, true⟩ : Fixed).fresh 0) := by
    show HistErased (Hist.initial [([], Task.root computation₀ (some 1))]) _
    have pids := below₀
    revert pids
    show _ → HistErased _ (Hist.initial (trail.config 0).tasks)
    rcases trail.config 0 with _ | ⟨state', tasks', finished', exhausted'⟩
    · exact fun below => absurd below id
    intro below
    obtain ⟨-, tasksBelow, -, -⟩ := below
    have same := pids_of_rel (first := fun entry : PID × Task Term => entry.1)
      (second := fun entry : PID × Task Term => entry.1) tasksBelow
    intro processId
    have initialPids : ∀ (l : List (PID × Task Term)), Hist.initial l =
        (l.map (·.1)).map fun processId => (processId, processId, ([] : List Input), hash processId) := by
      intro l; simp [Hist.initial, List.map_map, Function.comp_def]
    simp only [Config.tasks]
    rw [initialPids, initialPids, same]
  have sameKey : MemoKey.of state [([], Task.root computation₀ (some 1))]
      (Hist.initial [([], Task.root computation₀ (some 1))]) none false =
      MemoKey.of state [([], Task.root computation₀ (some Canonical.turnsLeft))]
        (Hist.initial [([], Task.root computation₀ (some Canonical.turnsLeft))]) none false := by
    simp only [MemoKey.of, Hist.initial, List.map_cons, List.map_nil]
  have stage₀ : Stage trail elapsed rootsR ⟨counts, groups, ghosts, true⟩ base 0 1 0 0 (base 1) (base 1) [] start τ :=
    { shadowPath := .refl _
      coveredPath := .refl _
      above := fun entry inside => by
        simp only [base, Config.tasks, List.mem_singleton] at inside
        subst inside
        exact .inl (by simp [Task.root, Loop.Above])
      below := below₀
      erased := erased₀
      pending := .nil _
      coveredAt := ⟨(readyBase 1).1, explainedBase 1, fitsStart, state, _, none, rfl, _, .refl _, by
        rw [sameKey]; exact renamedStart⟩ }
  have valid₀ : Micro.Valid trail elapsed rootsR ⟨counts, groups, ghosts, true⟩ base seen
      ⟨0, 1, 0, 0, base 1, base 1, [], start, τ, index₀⟩ := ⟨stage₀, indexed₀⟩
  -- The path is fair, and so is the trail.
  have fairT : ∀ actor start, (∀ k, start ≤ k → (trail.config k).Enables actor) →
      ∃ k, start ≤ k ∧ (trail.event k).actor = actor := by
    intro actor start enabled
    obtain ⟨later', le, takenP⟩ := fair actor (m + start) fun later' le => by
      obtain ⟨k, rfl⟩ : ∃ k, later' = m + k := ⟨later' - m, by omega⟩
      have := enabled k (by omega)
      rw [trailConfig] at this
      exact enables_of_retime (quietP k) this
    obtain ⟨k, rfl⟩ : ∃ k, later' = m + k := ⟨later' - m, by omega⟩
    exact ⟨k, by omega, by rw [trailEvent]; exact takenP⟩
  exact setting.progress fairT valid₀ rfl verified clientsRenamed member (index - m)
    (fun k le => by
      rw [trailConfig, runs_retime]
      exact (starving (m + k) (by omega)).1)
    (fun k le => by
      rw [trailEvent]
      exact (starving (m + k) (by omega)).2)

end Lynx.Concurrent.Closure
