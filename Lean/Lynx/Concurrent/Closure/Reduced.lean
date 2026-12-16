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
enabled in the trail at every step (`Micro.enables`). Fairness takes it, as a
step pending, which an edge of the walk added and so takes, or along an edge of
the walk, which does not take it: a contradiction (`Setting.unfair`).

The same walk shows that every fair path is, from some point on, where every
process in a turn of its loop started it with a state that has settled, when
the check, with `settle`, finds so (`settle_sound`). Otherwise the trail takes
steps that start such turns again and again, each along an edge of the moves,
or a forced step pending, which an edge taken earlier added, or some process
stays in such a turn from some step on (`Setting.unsettled_forever`), which
the key of every stage then shows, once no forced step pending starts its next
turn (`settled_of_covered`). Either way the moves take again and again edges
the settle certificate marks (`Setting.settles`), which keeps an actor able
along their walk and taken along none of its edges
(`SettleCertificate.walk`).

So does the walk of the product with a process that stays, from some step of
the trail on, in turns it started with a state its law's `infinitely_often`
rejects (`recur_sound`): the trail never starts its turn with a state the
predicate accepts, so eventually no forced step pending does either, nor ends
it (`Micro.no_stops`, with the selection of such states), and the process is
in such a turn at every key the moves reach, along edges that do not start its
turn with a state the predicate accepts (`Setting.recurs`). -/

namespace Lynx.Concurrent.Kernel.Closure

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
  | keep _ _ _ _ _ _ ih =>
    obtain ⟨pend, inside, same⟩ := ih flag
    exact ⟨pend, List.mem_cons_of_mem _ inside, same⟩
  | drop _ _ ih =>
    obtain ⟨pend, inside, same⟩ := ih flag
    exact ⟨pend, List.mem_cons_of_mem _ inside, same⟩

/-- What the progress check finding every client progresses computes from the
keys it explored, taking forced steps alone. -/
theorem progress_data {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : Fixed}
    (reduced : fixed.reduce = true) {clients : List PID} {settle recur : Bool} {seen : Std.HashMap Canonical.Key Nat}
    {stats : ProgressStats}
    (found : (let ordered := seen.fold (init := Array.replicate seen.size none) fun ordered key index =>
          ordered.set! index (some key)
        let numbered := seen.fold (init := true) fun numbered key index =>
          numbered && match ordered[index]? with
            | some (some key') => decide (key' = key)
            | _ => false
        match ordered.toList.mapM fun key => key.bind (edgesOf elapsed roots fixed seen) with
        | some keys => if numbered then verdictOf clients settle recur keys.toArray else .unexplored
        | none => .unexplored) = .progresses stats) :
    ∃ keys, KeyDataR elapsed roots fixed seen keys ∧ verdictOf clients settle recur keys.toArray = .progresses stats := by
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
      refine ⟨keys, ?_, found⟩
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

/-- What the progress check's verdict that every client progresses requires
of each part of the check. -/
theorem verdictOf_progresses {clients : List PID} {settle recur : Bool}
    {keys : Array (Config Term × List Actor × List Edge)} {stats : ProgressStats}
    (verdict : verdictOf clients settle recur keys = .progresses stats) :
    (∃ stats, clientVerdict clients keys = .progresses stats) ∧
    (settle = true → ∃ stats stats', settleVerdict stats keys = .progresses stats') ∧
    (recur = true → ∃ stats stats', recurVerdict stats keys = .progresses stats') := by
  unfold verdictOf at verdict
  split at verdict
  · rename_i stats₀ clientsHold
    split at verdict
    · rename_i stats₁ settled
      refine ⟨⟨_, clientsHold⟩, fun settles => ⟨stats₀, stats₁, by simpa [settles] using settled⟩,
        fun recurs => ⟨stats₁, stats, by simpa [recurs] using verdict⟩⟩
    · rename_i other
      exact absurd verdict (other _)
  · rename_i other
    exact absurd verdict (other _)

/-- A product's verdict that no process stays in one of its components comes
with a certificate that holds. -/
theorem productVerdict_certificate {candidates : Config Term → List PID} {isNode : Config Term → PID → Bool}
    {skips : Edge → List PID} {fails : ProgressStats → PID → List Nat → Verdict}
    (never : ∀ stats processId keys stats', fails stats processId keys ≠ .progresses stats')
    {keys : List (Config Term × List Actor × List Edge)} {stats : ProgressStats}
    (verdict : productVerdict candidates isNode skips fails keys.toArray = .progresses stats) :
    ∃ certificate : Certificate, certificate.verify isNode skips keys = true := by
  unfold productVerdict at verdict
  simp only at verdict
  split at verdict
  · exact absurd verdict (never _ _ _ _)
  · split at verdict
    · rename_i verified
      exact ⟨_, by simpa using verified⟩
    · cases verdict

/-- The progress check's verdict that every client progresses comes with a
certificate that holds. -/
theorem verdictOf_certificate {clients : List PID} {settle recur : Bool}
    {keys : List (Config Term × List Actor × List Edge)} {stats : ProgressStats}
    (verdict : verdictOf clients settle recur keys.toArray = .progresses stats) :
    ∃ certificate : Certificate,
      certificate.verify (clientNodes clients) Edge.iterates keys = true := by
  obtain ⟨⟨stats, clientsHold⟩, -, -⟩ := verdictOf_progresses verdict
  rw [clientVerdict] at clientsHold
  exact productVerdict_certificate (fails := .starves) (fun _ _ _ _ same => by cases same) clientsHold

/-- The progress check's verdict, with `settle`, that no fair path takes edges
along which a process starts its next turn with a state that has not settled
again and again comes with a settle certificate that holds. -/
theorem verdictOf_settle {clients : List PID} {recur : Bool} {keys : List (Config Term × List Actor × List Edge)}
    {stats : ProgressStats} (verdict : verdictOf clients true recur keys.toArray = .progresses stats) :
    ∃ certificate : SettleCertificate, certificate.verify keys = true := by
  obtain ⟨stats₀, stats₁, settled⟩ := (verdictOf_progresses verdict).2.1 rfl
  unfold settleVerdict at settled
  simp only at settled
  split at settled
  · cases settled
  · split at settled
    · rename_i verified
      exact ⟨_, by simpa using verified⟩
    · cases settled

/-- `recurVerdicts` finds that no process stays in turns it started with a
state rejected by the predicate at each position it checks. -/
theorem recurVerdicts_progresses {keys : Array (Config Term × List Actor × List Edge)} {stats : ProgressStats} :
    ∀ {obligations : List Nat} {stats' : ProgressStats}, recurVerdicts stats keys obligations = .progresses stats' →
      ∀ obligation ∈ obligations, ∃ stats'', recurVerdictAt obligation stats keys = .progresses stats''
  | [], _, _, _, inside => by cases inside
  | first :: rest, stats', verdict, obligation, inside => by
    unfold recurVerdicts at verdict
    split at verdict
    · rename_i stats'' held
      rcases List.mem_cons.mp inside with rfl | later
      · exact ⟨_, held⟩
      · exact recurVerdicts_progresses verdict obligation later
    · rename_i other
      exact absurd verdict (other _)

/-- A configuration of the keys in which a process is in a turn it started
with a state the `obligation`-th of its law's `infinitely_often` predicates
rejects has that many verdicts at least (`obligationsOf`). -/
theorem lt_obligationsOf {keys : List (Config Term × List Actor × List Edge)} {config : Config Term}
    {able : List Actor} {edges : List Edge} (inside : (config, able, edges) ∈ keys) {obligation : Nat}
    {processId : PID} (lapsed : lapsedNodes obligation config processId = true) :
    obligation < obligationsOf keys.toArray := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩
  · simp [lapsedNodes, Config.lapsed] at lapsed
  simp only [lapsedNodes, Config.lapsed, Kernel.any_eq, List.any_eq_true, Bool.and_eq_true] at lapsed
  obtain ⟨⟨other, task⟩, member, -, marked⟩ := lapsed
  have counted : obligation < loopObligations task := by
    simp only [Loop.lapsed, Loop.marks] at marked
    unfold loopObligations
    split at marked
    · rename_i argument found
      rw [found]
      exact lt_verdictCount marked
    · cases marked
  have inConfig : loopObligations task ≤ configObligations (.running state tasks finished exhausted) :=
    le_foldr_max (fun entry : PID × Task Term => loopObligations entry.2) member
  have inKeys : configObligations (.running state tasks finished exhausted) ≤ obligationsOf keys.toArray :=
    le_foldr_max (fun entry : Config Term × List Actor × List Edge => configObligations entry.1) inside
  omega

/-- An empty certificate holds of keys at which no process is a node. -/
theorem Certificate.verify_empty {nodes : Config Term → PID → Bool} {skips : Edge → List PID}
    {keys : List (Config Term × List Actor × List Edge)}
    (none : ∀ config able edges, (config, able, edges) ∈ keys → ∀ processId, nodes config processId = false) :
    Certificate.verify nodes skips keys ⟨#[]⟩ = true := by
  unfold Certificate.verify
  simp only [Kernel.all_eq, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  intro entry inside
  obtain ⟨⟨config, able, edges⟩, index⟩ := entry
  have member : (config, able, edges) ∈ keys := by
    rw [Kernel.zipIdx_eq] at inside
    exact List.fst_mem_of_mem_zipIdx inside
  refine ⟨fun processId _ => .inl (none config able edges member processId), ?_⟩
  simp

/-- The progress check's verdict, with `recur`, that no process stays in turns
it started with a state one of its law's `infinitely_often` predicates rejects
comes, for each position of those predicates, with a certificate of the
product with the processes in turns they started with a state the predicate
at that position rejects that holds: the one the check found up to the most
predicates a process of the keys has, and an empty one past it. -/
theorem verdictOf_recur {clients : List PID} {settle : Bool} {keys : List (Config Term × List Actor × List Edge)}
    {stats : ProgressStats} (verdict : verdictOf clients settle true keys.toArray = .progresses stats)
    (obligation : Nat) : ∃ certificate : Certificate,
      certificate.verify (lapsedNodes obligation) (Edge.recursAt · obligation) keys = true := by
  obtain ⟨stats₀, stats₁, recurs⟩ := (verdictOf_progresses verdict).2.2 rfl
  by_cases below : obligation < obligationsOf keys.toArray
  · obtain ⟨stats₂, held⟩ := recurVerdicts_progresses recurs obligation (List.mem_range.mpr below)
    unfold recurVerdictAt at held
    split at held
    · rename_i stats₃ product
      exact productVerdict_certificate (fun _ _ _ _ same => by cases same) product
    · rename_i other
      exact absurd held (other _)
  · refine ⟨⟨#[]⟩, Certificate.verify_empty fun config able edges inside processId => ?_⟩
    cases lapsed : lapsedNodes obligation config processId
    · rfl
    · exact absurd (lt_obligationsOf inside lapsed) below

/-! ### Turns started with an argument a selection picks

A process stays in the turn its loop is in until its own step starts the next
one, with the argument the step shows (`step_loop`), and forced steps pending
that do not start it keep it there (`PendingChain.unsettled`), or start it
with an argument the selection picks too (`PendingChain.marked`), as does a
key's configuration where a configuration it covers is there
(`marked_of_covered`). The selections are those of a state that has not
settled (`unsettledArgument`) and of one a law's `infinitely_often` rejects
(`lapsedArgument`). -/

section Turns

attribute [local instance high] Kernel.pidBEq

theorem continue_loop_other {β : Type} (loop : Loop β) (query : Request) (next : Term → Result β) (value : Term)
    (other : ∀ fuel argument, query ≠ .iterate fuel argument) : (loop.continue query next value).2 = loop := by
  cases query <;> first | rfl | exact absurd rfl (other _ _)

theorem continue_loop_marks {select : Term → Bool} {β : Type} (loop : Loop β) (fuel : Nat) (argument : Term)
    (next : Term → Result β) (value : Term)
    (marked : (loop.continue (.iterate fuel argument) next value).2.marks select = true) :
    select argument = true := by
  rcases loop with _ | ⟨_ | _, _, _⟩ | ⟨_ | _ | _⟩ <;>
    simp [Loop.continue, Loop.marks, Loop.argument] at marked ⊢ <;> exact marked

/-- A loop in a turn starts the next with the argument it is given. -/
theorem continue_loop_marks_forth {select : Term → Bool} {β : Type} (loop : Loop β) (fuel : Nat) (argument : Term)
    (next : Term → Result β) (value : Term) (marked : loop.marks select = true) (picked : select argument = true) :
    (loop.continue (.iterate fuel argument) next value).2.marks select = true := by
  rcases loop with _ | ⟨_ | _, _, _⟩ | ⟨_ | _ | _⟩ <;>
    simp [Loop.continue, Loop.marks, Loop.argument] at marked ⊢ <;> exact picked

theorem child_loop_marks {select : Term → Bool} {β : Type} (loop : Loop β) : loop.child.marks select = false := by
  cases loop <;> rfl

/-- A process's own step changes the turn its loop is in only as it starts
its next turn, with the state the step shows, and starts no process in a turn. -/
theorem own_loop {select : Term → Bool}
    {state : State} {processId : PID} {task : Task Term} {transition : Transition Term}
    (mem : transition ∈ task.own state processId) :
    ∀ entry ∈ transition.tasks, (entry.1 = processId →
      (transition.event.iterates processId = false → entry.2.loop.marks select = task.loop.marks select) ∧
      (entry.2.loop.marks select = true → task.loop.marks select = true ∨ transition.event.marks select = true) ∧
      (transition.event.iterates processId = true → entry.2.loop.marks select = true →
        transition.event.marks select = true) ∧
      (transition.event.iterates processId = true → task.loop.marks select = true →
        transition.event.marks select = true → entry.2.loop.marks select = true)) ∧
      (entry.1 ≠ processId → entry.2.loop.marks select = false) := by
  rcases task with ⟨computation, finish, wait, loop⟩
  cases wait with
  | some w => simp [Task.own] at mem
  | none =>
  cases computation with
  | request query next =>
    simp only [Task.own] at mem
    split at mem
    · rename_i value replied answered
      split at mem
      · rename_i alias target message rest fused
        simp only [List.mem_singleton] at mem; subst mem
        obtain ⟨rfl, -⟩ := State.fusedSend_eq_some fused
        intro entry inside
        simp only [List.mem_singleton] at inside; subst inside
        refine ⟨fun _ => ⟨fun _ => ?_, fun unsettled => .inl ?_, fun iterates => by simp [Event.iterates] at iterates,
          fun iterates => by simp [Event.iterates] at iterates⟩,
          fun differ => absurd rfl differ⟩
        · rw [continue_loop_other _ _ _ _ (by intro _ _ same; cases same)]
        · rwa [continue_loop_other _ _ _ _ (by intro _ _ same; cases same)] at unsettled
      · rename_i unfused
        clear unfused
        simp only [List.mem_singleton] at mem; subst mem
        intro entry inside
        simp only [List.mem_singleton] at inside; subst inside
        refine ⟨fun _ => ?_, fun differ => absurd rfl differ⟩
        cases query
        case iterate =>
          refine ⟨fun iterates => by simp [Event.iterates] at iterates, fun unsettled => .inr ?_,
            fun _ unsettled => ?_, fun _ marked picked =>
              continue_loop_marks_forth _ _ _ _ _ marked (by simpa [Event.marks] using picked)⟩ <;>
            simpa [Event.marks] using continue_loop_marks _ _ _ _ _ unsettled
        all_goals
          rw [continue_loop_other _ _ _ _ (by intro _ _ same; cases same)]
          exact ⟨fun _ => rfl, .inl, fun iterates => by simp [Event.iterates] at iterates,
          fun iterates => by simp [Event.iterates] at iterates⟩
    all_goals first
      | (simp at mem; done)
      | (simp only [List.mem_singleton] at mem; subst mem
         intro entry inside
         simp only [List.mem_singleton] at inside; subst inside
         exact ⟨fun _ => ⟨fun _ => rfl, .inl, fun iterates => by simp [Event.iterates] at iterates,
          fun iterates => by simp [Event.iterates] at iterates⟩,
           fun differ => absurd rfl differ⟩)
  | schedule options child next =>
    simp only [Task.own, List.mem_singleton] at mem; subst mem
    intro entry inside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl
    · exact ⟨fun _ => ⟨fun _ => rfl, .inl, fun iterates => by simp [Event.iterates] at iterates,
          fun iterates => by simp [Event.iterates] at iterates⟩,
           fun differ => absurd rfl differ⟩
    · refine ⟨fun same => ?_, fun _ => child_loop_marks loop⟩
      have := congrArg List.length same
      simp [State.spawnWith, Kernel.append_eq] at this
  | receive timeout selector next =>
    simp only [Task.own] at mem
    repeat' split at mem
    all_goals first
      | (simp at mem; done)
      | (simp only [List.mem_singleton] at mem; subst mem
         intro entry inside
         simp only [List.mem_singleton] at inside; subst inside
         exact ⟨fun _ => ⟨fun _ => rfl, .inl, fun iterates => by simp [Event.iterates] at iterates,
          fun iterates => by simp [Event.iterates] at iterates⟩,
           fun differ => absurd rfl differ⟩)
  | error e => cases e <;> simp [Task.own, Task.returned, Task.ended] at mem <;> subst mem <;> simp
  | _ =>
    simp [Task.own, Task.returned, Task.ended] at mem <;> subst mem <;> simp [Event.marks, Event.iterates]

/-- Handling a signal keeps the turn a process's loop is in. -/
theorem handle_loop {select : Term → Bool}
    {state : State} {processId : PID} {task : Task Term} {transition : Transition Term}
    (mem : transition ∈ task.handle state processId) :
    ∀ entry ∈ transition.tasks, entry.1 = processId ∧ entry.2.loop.marks select = task.loop.marks select := by
  obtain ⟨view, -, changed, -⟩ := Task.handle_change mem
  rw [changed]
  intro entry inside
  rcases task with ⟨computation, finish, wait, loop⟩
  obtain ⟨exits, resumed⟩ := view
  cases exits with
  | some => simp [handleChange] at inside
  | none =>
    rcases resumed with _ | value <;> rcases wait with _ | ⟨w, next⟩ <;>
      simp only [handleChange, List.mem_singleton] at inside <;> subst inside <;> exact ⟨rfl, rfl⟩

/-- An entry of tasks split around one of them, rebuilt with others in its place. -/
theorem mem_split {processId : PID} {tasks before after middle : List (PID × Task Term)} {task : Task Term}
    (distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1)
    (split : splitAt processId tasks = some (before, task, after)) {entry : PID × Task Term}
    (inside : entry ∈ before ++ middle ++ after) :
    (entry ∈ tasks ∧ entry.1 ≠ processId) ∨ entry ∈ middle := by
  have same := splitAt_eq split
  subst same
  simp only [List.mem_append] at inside
  rcases inside with (early | here) | late
  · refine .inl ⟨by simp [early], fun equal => ?_⟩
    have := (List.pairwise_append.mp distinct).2.2 entry early _ List.mem_cons_self
    exact this equal
  · exact .inr here
  · refine .inl ⟨by simp [late], fun equal => ?_⟩
    have := (List.pairwise_cons.mp (List.pairwise_append.mp distinct).2.1).1 entry late
    exact this equal.symm

theorem mem_rewriteTask {processId : PID} {change : Task Term → List (PID × Task Term)} :
    ∀ {tasks : List (PID × Task Term)}, tasks.Pairwise (fun entry entry' => entry.1 ≠ entry'.1) →
      ∀ {entry : PID × Task Term}, entry ∈ rewriteTask processId change tasks →
        (entry ∈ tasks ∧ entry.1 ≠ processId) ∨ ∃ task, (processId, task) ∈ tasks ∧ entry ∈ change task
  | [], _, _, inside => by simp [rewriteTask] at inside
  | (other, task) :: rest, distinct, entry, inside => by
    have above := List.pairwise_cons.mp distinct
    simp only [rewriteTask] at inside
    split at inside
    · rename_i same
      subst same
      rcases List.mem_append.mp inside with here | late
      · exact .inr ⟨task, List.mem_cons_self, here⟩
      · exact .inl ⟨List.mem_cons_of_mem _ late, fun equal => above.1 entry late equal.symm⟩
    · rename_i differ
      rcases List.mem_cons.mp inside with rfl | later
      · exact .inl ⟨List.mem_cons_self, differ⟩
      · rcases mem_rewriteTask above.2 later with ⟨inside', differ'⟩ | ⟨task₀, inside₀, here⟩
        · exact .inl ⟨List.mem_cons_of_mem _ inside', differ'⟩
        · exact .inr ⟨task₀, List.mem_cons_of_mem _ inside₀, here⟩

/-- A step leaves each process in the turn its loop was in, unless the step is
the process's own starting its next turn, which it does with the state the
step shows, and starts no process in a turn. -/
theorem step_loop {select : Term → Bool}
    {state : State} {tasks : List (PID × Task Term)} {finished : Option (Except Exception Term)}
    {key : Key} {event : Event} {state' : State} {tasks' : List (PID × Task Term)}
    {finished' : Option (Except Exception Term)} {exhausted' : Bool}
    (fresh : (Config.running state tasks finished false).Fresh)
    (found : (Config.running state tasks finished false).stepOf key =
      some (event, .running state' tasks' finished' exhausted'))
    {processId : PID} {task' : Task Term} (inside' : (processId, task') ∈ tasks') :
    (∃ task, (processId, task) ∈ tasks ∧
      (event.iterates processId = false → task'.loop.marks select = task.loop.marks select) ∧
      (task'.loop.marks select = true → task.loop.marks select = true ∨ event.marks select = true) ∧
      (key = .own processId → event.iterates processId = true → task'.loop.marks select = true →
        event.marks select = true) ∧
      (key = .own processId → event.iterates processId = true → task.loop.marks select = true →
        event.marks select = true → task'.loop.marks select = true)) ∨
    (task'.loop.marks select = false ∧ ∀ task, (processId, task) ∉ tasks) := by
  have kept : (processId, task') ∈ tasks → key ≠ .own processId → ∃ task, (processId, task) ∈ tasks ∧
      (event.iterates processId = false → task'.loop.marks select = task.loop.marks select) ∧
      (task'.loop.marks select = true → task.loop.marks select = true ∨ event.marks select = true) ∧
      (key = .own processId → event.iterates processId = true → task'.loop.marks select = true →
        event.marks select = true) ∧
      (key = .own processId → event.iterates processId = true → task.loop.marks select = true →
        event.marks select = true → task'.loop.marks select = true) :=
    fun inside other => ⟨task', inside, fun _ => rfl, .inl, fun same => absurd same other,
      fun same => absurd same other⟩
  cases key with
  | own other =>
    simp only [Config.stepOf, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨⟨before, task, after⟩, split, transition, head, rfl, applied⟩ := found
    have mem := List.mem_of_head? head
    unfold Transition.apply at applied
    split at applied
    · simp only [Config.running.injEq] at applied
      obtain ⟨-, rfl, -⟩ := applied
      cases inside'
    simp only [Config.running.injEq, Kernel.append_eq] at applied
    obtain ⟨-, rfl, -⟩ := applied
    rcases mem_split fresh.1 split inside' with ⟨inside, differ⟩ | here
    · exact .inl (kept inside fun same => differ (by cases same; rfl))
    · obtain ⟨own, child⟩ := own_loop mem _ here
      have lookup := lookup_of_splitAt split
      by_cases same : processId = other
      · subst same
        obtain ⟨iterates, unsettled, settles, forth⟩ := own rfl
        exact .inl ⟨task, Kernel.mem_of_lookup lookup, iterates, unsettled, fun _ => settles, fun _ => forth⟩
      · refine .inr ⟨child same, fun task₀ inside₀ => ?_⟩
        rcases Task.own_pids mem _ here with equal | ⟨equal, -⟩
        · exact same equal
        · exact fresh.child lookup (klookup_of_mem fresh.1 inside₀) equal.symm
  | handle other =>
    simp only [Config.stepOf, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨⟨before, task, after⟩, split, transition, head, rfl, applied⟩ := found
    have mem := List.mem_of_head? head
    unfold Transition.apply at applied
    split at applied
    · simp only [Config.running.injEq] at applied
      obtain ⟨-, rfl, -⟩ := applied
      cases inside'
    simp only [Config.running.injEq, Kernel.append_eq] at applied
    obtain ⟨-, rfl, -⟩ := applied
    rcases mem_split fresh.1 split inside' with ⟨inside, -⟩ | here
    · exact .inl (kept inside nofun)
    · obtain ⟨same, unsettled⟩ := handle_loop mem _ here
      simp only at same
      subst same
      exact .inl ⟨task, Kernel.mem_of_lookup (lookup_of_splitAt split), fun _ => unsettled, fun unsettled' =>
        .inl (unsettled ▸ unsettled'), nofun, nofun⟩
  | choose other index =>
    obtain ⟨task, domain, resume, value, lookup, -, -, -, applied⟩ := Config.stepOf_choose found
    simp only [Config.running.injEq] at applied
    obtain ⟨-, rfl, -⟩ := applied
    rcases mem_rewriteTask fresh.1 inside' with ⟨inside, -⟩ | ⟨task₀, inside₀, here⟩
    · exact .inl (kept inside nofun)
    · simp only [List.mem_singleton, Prod.mk.injEq] at here
      obtain ⟨rfl, rfl⟩ := here
      have := klookup_of_mem fresh.1 inside₀
      rw [lookup] at this
      cases this
      exact .inl ⟨task, Kernel.mem_of_lookup lookup, fun _ => rfl, .inl, nofun, nofun⟩
  | _ =>
    obtain ⟨state'', same⟩ := Config.stepOf_keeps rfl found
    simp only [Config.running.injEq] at same
    obtain ⟨-, rfl, -⟩ := same
    exact .inl (kept inside' nofun)

/-- Whether a process of a configuration is in a turn its loop started with an
argument `select` picks. -/
def _root_.Lynx.Concurrent.Kernel.Config.Marked (select : Term → Bool) (config : Config Term) (processId : PID) : Prop :=
  ∃ task, (processId, task) ∈ config.tasks ∧ task.loop.marks select = true

theorem settled_iff {config : Config Term} :
    config.settled = false ↔ ∃ processId, config.Marked unsettledArgument processId := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩
  · simp [Config.settled, Config.Marked, Config.tasks]
  · simp only [Config.settled, Kernel.all_eq, Config.Marked, Config.tasks]
    constructor
    · intro unsettled
      obtain ⟨⟨processId, task⟩, inside, unsettled⟩ := List.all_eq_false.mp unsettled
      exact ⟨processId, task, inside, by simpa using unsettled⟩
    · rintro ⟨processId, task, inside, unsettled⟩
      exact List.all_eq_false.mpr ⟨(processId, task), inside, by simp [unsettled]⟩

/-- A configuration below another has its processes in turns started alike. -/
theorem unsettled_below {select : Term → Bool}
    {counts : Counts} {config config' : Config Term} (below : ConfigBelow counts config config')
    {processId : PID} : config.Marked select processId ↔ config'.Marked select processId := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩
  · exact absurd below id
  rcases config' with _ | ⟨state', tasks', finished', exhausted'⟩
  · exact absurd below id
  obtain ⟨-, tasksBelow, -, -⟩ := below
  constructor
  · rintro ⟨task, inside, unsettled⟩
    obtain ⟨⟨other, task'⟩, inside', same, tasked⟩ := ListRel.mem tasksBelow _ inside
    simp only at same tasked
    subst same
    exact ⟨task', inside', by rw [Loop.marks, ← tasked.argument]; exact unsettled⟩
  · rintro ⟨task', inside', unsettled⟩
    obtain ⟨⟨other, task⟩, inside, same, tasked⟩ := ListRel.mem' tasksBelow _ inside'
    simp only at same tasked
    subst same
    exact ⟨task, inside, by rw [Loop.marks, tasked.argument]; exact unsettled⟩

theorem refilled_unsettled {select : Term → Bool} {config config' : Config Term} (refilled : config.Refilled config')
    {processId : PID} : config.Marked select processId ↔ config'.Marked select processId := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩ <;>
    rcases config' with _ | ⟨state', tasks', finished', exhausted'⟩
  all_goals simp only [Config.Refilled] at refilled
  · rw [refilled]
  · cases refilled
  · cases refilled
  obtain ⟨-, related, -, -⟩ := refilled
  have each : ∀ (task task' : Task Term), task.Refilled task' → task'.loop.marks select = task.loop.marks select := by
    intro task task' refilled
    cases refilled with
    | refill loops => simp only [Loop.marks, loops.argument]
  constructor
  · rintro ⟨task, inside, unsettled⟩
    obtain ⟨⟨other, task'⟩, inside', same, tasked⟩ := ListRel.mem related _ inside
    simp only at same tasked
    subst same
    exact ⟨task', inside', by rw [each _ _ tasked]; exact unsettled⟩
  · rintro ⟨task', inside', unsettled⟩
    obtain ⟨⟨other, task⟩, inside, same, tasked⟩ := ListRel.mem' related _ inside'
    simp only at same tasked
    subst same
    exact ⟨task, inside, by rw [← each _ _ tasked]; exact unsettled⟩

/-- A step that does not start a process's next turn keeps it in the turn it
was in, if it keeps it running. -/
theorem unsettled_forth {select : Term → Bool}
    {state : State} {tasks : List (PID × Task Term)} {finished : Option (Except Exception Term)}
    {key : Key} {event : Event} {next : Config Term} {forced : Bool}
    (fresh : (Config.running state tasks finished false).Fresh)
    (mem : (key, event, next, forced) ∈ (Config.running state tasks finished false).taggedSteps)
    {processId : PID} (unsettled : (Config.running state tasks finished false).Marked select processId)
    (waits : event.iterates processId = false) (runs : next.Runs processId) : next.Marked select processId := by
  have found := Config.stepOf_of_tagged fresh.1 mem
  obtain ⟨task, inside, unsettledT⟩ := unsettled
  rcases next with _ | ⟨state', tasks', finished', exhausted'⟩
  · obtain ⟨_, inside'⟩ := runs; cases inside'
  obtain ⟨task', inside'⟩ := runs
  rcases step_loop fresh found inside' with ⟨task₀, inside₀, kept, -, -, -⟩ | ⟨-, missing⟩
  · have same := (lookup_of_mem fresh.1 inside₀).symm.trans (lookup_of_mem fresh.1 inside)
    simp only [Option.some.injEq] at same
    subst same
    exact ⟨task', inside', by rw [kept waits]; exact unsettledT⟩
  · exact absurd inside (missing task)

/-- A process in a turn it started with an argument `select` picks after a
step was before it, and the step did not start its next turn, unless the step
starts a turn with an argument `select` picks. -/
theorem unsettled_back {select : Term → Bool}
    {state : State} {tasks : List (PID × Task Term)} {finished : Option (Except Exception Term)}
    {key : Key} {event : Event} {next : Config Term} {forced : Bool}
    (fresh : (Config.running state tasks finished false).Fresh)
    (mem : (key, event, next, forced) ∈ (Config.running state tasks finished false).taggedSteps)
    {processId : PID} (unsettled : next.Marked select processId) :
    event.marks select = true ∨
      ((Config.running state tasks finished false).Marked select processId ∧ event.iterates processId = false) := by
  have found := Config.stepOf_of_tagged fresh.1 mem
  obtain ⟨task', inside', unsettled'⟩ := unsettled
  rcases next with _ | ⟨state', tasks', finished', exhausted'⟩
  · cases inside'
  rcases step_loop fresh found inside' with ⟨task, inside, kept, -, settles, -⟩ | ⟨settled, -⟩
  · cases iterates : event.iterates processId
    · exact .inr ⟨⟨task, inside, by rw [← kept iterates]; exact unsettled'⟩, rfl⟩
    · exact .inl (settles (tagged_iterates mem iterates).1 iterates unsettled')
  · rw [settled] at unsettled'; cases unsettled'

/-- Forced steps pending, none of which starts a process's next turn, keep it
in the turn it was in, if they keep it running. -/
theorem PendingChain.unsettled {select : Term → Bool}
    {elapsed : PID → Nat → Nat} {first last : Config Term} {pends : List Pend}
    (pending : PendingChain first pends last) (reachable : first.Reachable elapsed) {processId : PID}
    (unsettled : first.Marked select processId) (waits : ∀ pend ∈ pends, pend.event.iterates processId = false)
    (runs : last.Runs processId) : last.Marked select processId := by
  induction pending with
  | nil => exact unsettled
  | @forced config next last pend rest processF kind mem busy rest' ih =>
    obtain ⟨state, tasks, finished, rfl⟩ := Config.Reachable.running mem
    have reachable' := reachable.step (Config.step_of_stepOf (reachable.stepOf mem))
    exact ih reachable' (unsettled_forth reachable.2 mem unsettled (waits pend List.mem_cons_self)
        (rest'.runs_back reachable' runs))
      (fun pend' inside => waits pend' (List.mem_cons_of_mem _ inside)) runs

/-- A step keeps a process in a turn it started with an argument `select`
picks, if it keeps it running, unless it starts the process's next turn with
an argument `select` does not pick. -/
theorem marked_step {select : Term → Bool} {state : State} {tasks : List (PID × Task Term)}
    {finished : Option (Except Exception Term)} {key : Key} {event : Event} {next : Config Term} {forced : Bool}
    (fresh : (Config.running state tasks finished false).Fresh)
    (mem : (key, event, next, forced) ∈ (Config.running state tasks finished false).taggedSteps)
    {processId : PID} (marked : (Config.running state tasks finished false).Marked select processId)
    (picks : event.iterates processId = true → event.marks select = true) (runs : next.Runs processId) :
    next.Marked select processId := by
  have found := Config.stepOf_of_tagged fresh.1 mem
  obtain ⟨task, inside, markedT⟩ := marked
  rcases next with _ | ⟨state', tasks', finished', exhausted'⟩
  · obtain ⟨_, inside'⟩ := runs; cases inside'
  obtain ⟨task', inside'⟩ := runs
  rcases step_loop fresh found inside' with ⟨task₀, inside₀, kept, -, -, forth⟩ | ⟨-, missing⟩
  · have same := (lookup_of_mem fresh.1 inside₀).symm.trans (lookup_of_mem fresh.1 inside)
    simp only [Option.some.injEq] at same
    subst same
    cases iterates : event.iterates processId
    · exact ⟨task', inside', by rw [kept iterates]; exact markedT⟩
    · exact ⟨task', inside', forth (tagged_iterates mem iterates).1 iterates markedT (picks iterates)⟩
  · exact absurd inside (missing task)

/-- Forced steps pending, none of which starts a process's next turn with an
argument `select` does not pick, keep it in a turn it started with one it
picks, if they keep it running. -/
theorem PendingChain.marked {select : Term → Bool} {elapsed : PID → Nat → Nat} {first last : Config Term}
    {pends : List Pend} (pending : PendingChain first pends last) (reachable : first.Reachable elapsed)
    {processId : PID} (marked : first.Marked select processId)
    (picks : ∀ pend ∈ pends, pend.event.iterates processId = true → pend.event.marks select = true)
    (runs : last.Runs processId) : last.Marked select processId := by
  induction pending with
  | nil => exact marked
  | @forced config next last pend rest processF kind mem busy rest' ih =>
    obtain ⟨state, tasks, finished, rfl⟩ := Config.Reachable.running mem
    have reachable' := reachable.step (Config.step_of_stepOf (reachable.stepOf mem))
    exact ih reachable' (marked_step reachable.2 mem marked (picks pend List.mem_cons_self)
        (rest'.runs_back reachable' runs))
      (fun pend' inside => picks pend' (List.mem_cons_of_mem _ inside)) runs

theorem lapsed_iff {config : Config Term} {processId : PID} {obligation : Nat} :
    config.lapsed processId obligation = true ↔ config.Marked (lapsedArgument obligation) processId := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩
  · simp [Config.lapsed, Config.Marked, Config.tasks]
  · simp only [Config.lapsed, Kernel.any_eq, List.any_eq_true, Bool.and_eq_true, Config.Marked, Config.tasks]
    constructor
    · rintro ⟨⟨other, task⟩, inside, same, lapsed⟩
      have := (Kernel.pidEq_iff _ _).mp same
      simp only at this
      subst this
      exact ⟨task, inside, lapsed⟩
    · rintro ⟨task, inside, lapsed⟩
      exact ⟨(processId, task), inside, (Kernel.pidEq_iff _ _).mpr rfl, lapsed⟩

end Turns

/-- A configuration a key covers in which a process is in a turn it started
with an argument a selection that renaming keeps picks has the process, as the
key names it, in such a turn there too. -/
theorem marked_of_covered {select : Term → Bool} (keeps : Renaming.Keeps select)
    {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : Fixed}
    (ignores : ∀ processId processId' count, elapsed processId count = elapsed processId' count)
    (rooted : ∀ ρ : Renaming, (∀ entry ∈ fixed.counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → RootSwaps fixed.groups ρ →
      ∀ origin root, roots.lookup origin = some root → ∃ root', roots.lookup (ρ.name origin) = some root' ∧
        TaskRenamed ρ origin (ResultRenamed.Same ρ) root root')
    {rootsR : List (PID × Task Term)} (rootsBelow : RootsBelow rootsR roots)
    (rootsChoose : ∀ origin rootR root, rootsR.lookup origin = some rootR → roots.lookup origin = some root →
      rootR.choosesNone = true → root.choosesNone = true)
    {key : Canonical.Key} {ρ : Renaming} {config : Config Term} {hist : Hist}
    (covered : CoveredAt elapsed rootsR fixed key ρ config hist)
    {configK : Config Term} {histK : Hist} (rebuilt : configOf elapsed roots key = some (configK, histK))
    {processId : PID} (unsettled : config.Marked select processId) :
    ∃ processD, configK.Marked select processD ∧ ρ.name processD = processId := by
  obtain ⟨reachable, explained, fitsK, state, tasks, finished, rfl, tasksV, permV, renamedK⟩ := covered
  have readyV := Config.Reachable.perm reachable permV
  obtain ⟨tasksX, stateD, tasksD, finishedD, rfl, timersD, tracks⟩ := Tracks.of_covered ignores rooted rootsBelow
    rootsChoose readyV (Explained.perm explained permV) fitsK renamedK rebuilt
  obtain ⟨task, inside, unsettledT⟩ := unsettled
  obtain ⟨⟨processX, taskX⟩, insideX, sameX, belowX⟩ := ListRel.mem tracks.below _ (permV.mem_iff.mp inside)
  simp only at sameX belowX
  subst sameX
  obtain ⟨⟨processD, taskD⟩, insideD, named, renamedD⟩ := ListRel.mem' tracks.renamed _ insideX
  simp only at renamedD named
  obtain ⟨related, -, -, -, loops⟩ := renamedD
  refine ⟨processD, ⟨taskD, insideD, ?_⟩, named.symm⟩
  rw [← loops.marks keeps, Loop.marks, ← belowX.argument]
  exact unsettledT

/-- A configuration a key covers in which a process is in a turn it started
with a state that has not settled has the key's configuration not settled. -/
theorem settled_of_covered {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {fixed : Fixed}
    (ignores : ∀ processId processId' count, elapsed processId count = elapsed processId' count)
    (rooted : ∀ ρ : Renaming, (∀ entry ∈ fixed.counts, ∀ n ≤ entry.2, ρ.count entry.1 n = n) → RootSwaps fixed.groups ρ →
      ∀ origin root, roots.lookup origin = some root → ∃ root', roots.lookup (ρ.name origin) = some root' ∧
        TaskRenamed ρ origin (ResultRenamed.Same ρ) root root')
    {rootsR : List (PID × Task Term)} (rootsBelow : RootsBelow rootsR roots)
    (rootsChoose : ∀ origin rootR root, rootsR.lookup origin = some rootR → roots.lookup origin = some root →
      rootR.choosesNone = true → root.choosesNone = true)
    {key : Canonical.Key} {ρ : Renaming} {config : Config Term} {hist : Hist}
    (covered : CoveredAt elapsed rootsR fixed key ρ config hist)
    {configK : Config Term} {histK : Hist} (rebuilt : configOf elapsed roots key = some (configK, histK))
    {processId : PID} (unsettled : config.Marked unsettledArgument processId) : configK.settled = false := by
  obtain ⟨processD, marked, -⟩ := marked_of_covered unsettledArgument_rename ignores rooted rootsBelow rootsChoose
    covered rebuilt unsettled
  exact settled_iff.mpr ⟨processD, marked⟩


section Moves

variable {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)}
    {rootsR : Nat → List (PID × Task Term)} {fixed : Fixed} {computation : Result Term}
    {base : Nat → Config Term × Hist} {seen : Std.HashMap Canonical.Key Nat}
    {keys : List (Config Term × List Actor × List Edge)}

/-- The moves along edges from a move on, one after another, each the first
along an edge after the one before. -/
theorem Micro.linksFrom {trail : Trail} {micro : Nat → Micro} {edgeAt : Nat → Option Edge}
    (taken : ∀ i, Micro.Taken trail elapsed roots keys i (micro i) (micro (i + 1)) (edgeAt i)) (start : Nat) :
    ∃ linkAt : Nat → Nat, start ≤ linkAt 0 ∧ (∀ k, (edgeAt (linkAt k)).isSome) ∧
      (∀ k, linkAt k + 1 ≤ linkAt (k + 1)) ∧ (∀ k i, linkAt k + 1 ≤ i → i < linkAt (k + 1) → edgeAt i = none) := by
  have least : ∀ j, ∃ i, j ≤ i ∧ (edgeAt i).isSome ∧ ∀ i', j ≤ i' → i' < i → edgeAt i' = none := by
    intro j
    obtain ⟨i, le, some⟩ := Micro.links taken j
    obtain ⟨i', ⟨le', some'⟩, first⟩ := Nat.exists_least (P := fun i => j ≤ i ∧ (edgeAt i).isSome) i i
      (Nat.le_refl _) ⟨le, some⟩
    exact ⟨i', le', some', fun i'' le'' lt =>
      Option.not_isSome_iff_eq_none.mp fun some'' => first i'' lt ⟨le'', some''⟩⟩
  let next := fun j => Classical.choose (least j)
  have nextSpec := fun j => Classical.choose_spec (least j)
  let linkAt : Nat → Nat := fun k => Nat.rec (next start) (fun _ link => next (link + 1)) k
  have nextLink : ∀ k, linkAt (k + 1) = next (linkAt k + 1) := fun _ => rfl
  refine ⟨linkAt, (nextSpec start).1, fun k => ?_, fun k => ?_, fun k i le lt => ?_⟩
  · cases k with
    | zero => exact (nextSpec start).2.1
    | succ k => rw [nextLink]; exact (nextSpec _).2.1
  · rw [nextLink]; exact (nextSpec _).1
  · rw [nextLink] at lt
    exact (nextSpec _).2.2 i le lt

/-- Between two moves along edges, moves take forced steps pending, at the
same key. -/
theorem Micro.between {trail : Trail} {micro : Nat → Micro} {edgeAt : Nat → Option Edge}
    (taken : ∀ i, Micro.Taken trail elapsed roots keys i (micro i) (micro (i + 1)) (edgeAt i))
    {linkAt : Nat → Nat} (noEdgeBetween : ∀ k i, linkAt k + 1 ≤ i → i < linkAt (k + 1) → edgeAt i = none) :
    ∀ k d, linkAt k + 1 + d ≤ linkAt (k + 1) → (micro (linkAt k + 1 + d)).key = (micro (linkAt k + 1)).key ∧
      (micro (linkAt k + 1 + d)).ρ = (micro (linkAt k + 1)).ρ ∧
      (micro (linkAt k + 1 + d)).index = (micro (linkAt k + 1)).index := by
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

/-- The move along an edge after another reaches the key the edge leads to. -/
theorem Micro.reach {trail : Trail} {micro : Nat → Micro} {edgeAt : Nat → Option Edge}
    (taken : ∀ i, Micro.Taken trail elapsed roots keys i (micro i) (micro (i + 1)) (edgeAt i))
    {linkAt : Nat → Nat} (linksAscend : ∀ k, linkAt k + 1 ≤ linkAt (k + 1))
    (noEdgeBetween : ∀ k i, linkAt k + 1 ≤ i → i < linkAt (k + 1) → edgeAt i = none) (k : Nat) :
    (micro (linkAt (k + 1))).key = (micro (linkAt k + 1)).key ∧
      (micro (linkAt (k + 1))).ρ = (micro (linkAt k + 1)).ρ ∧
      (micro (linkAt (k + 1))).index = (micro (linkAt k + 1)).index := by
  have := Micro.between taken noEdgeBetween k (linkAt (k + 1) - (linkAt k + 1)) (by have := linksAscend k; omega)
  rwa [show linkAt k + 1 + (linkAt (k + 1) - (linkAt k + 1)) = linkAt (k + 1) by have := linksAscend k; omega] at this

/-- A walk along the moves' edges that keeps, from some edge on, an actor able
at each of their keys, taken along none of them and renamed along each into
the next, is not fair. The actor is one process's, named alike all along.
Eventually, no forced step pending is its process's, so it is enabled in the
trail from then on. Fairness takes it, as a step pending, which an edge of the
walk added and so takes, or along an edge of the walk, which does not take it:
a contradiction. -/
theorem Setting.unfair (setting : Setting elapsed roots rootsR fixed computation base seen keys) {trail : Trail}
    (fair : ∀ actor start, (∀ k, start ≤ k → (trail.config k).Enables actor) →
      ∃ k, start ≤ k ∧ (trail.event k).actor = actor)
    {micro : Nat → Micro} {edgeAt : Nat → Option Edge}
    (valid : ∀ i, (micro i).Valid trail elapsed rootsR fixed base seen)
    (moves : ∀ i, Moves trail elapsed roots fixed seen keys i (micro i) (micro (i + 1)))
    (taken : ∀ i, Micro.Taken trail elapsed roots keys i (micro i) (micro (i + 1)) (edgeAt i))
    (empty : (micro 0).pends = [])
    {linkAt : Nat → Nat} (linksAscend : ∀ k, linkAt k + 1 ≤ linkAt (k + 1))
    (noEdgeBetween : ∀ k i, linkAt k + 1 ≤ i → i < linkAt (k + 1) → edgeAt i = none)
    {edge : Nat → Edge} (chosen : ∀ k, edgeAt (linkAt k) = some (edge k))
    {config : Nat → Config Term} {hist : Nat → Hist}
    (rebuiltAt : ∀ k, configOf elapsed roots (micro (linkAt k)).key = some (config k, hist k))
    {first₀ : Nat} {actor : Nat → Actor}
    (walked : ∀ k, first₀ ≤ k → actor k ∈ able (config k).taggedSteps ∧ takes (edge k).actors (actor k) = false ∧
      renameActor (edge k) (actor k) = some (actor (k + 1))) : False := by
  have pops := Micro.between taken noEdgeBetween
  have reach := Micro.reach taken linksAscend noEdgeBetween
  have along : ∀ k, Micro.Along trail elapsed roots keys (linkAt k) (micro (linkAt k)) (micro (linkAt k + 1)) (edge k) :=
    fun k => by
      have := taken (linkAt k)
      rw [chosen k] at this
      exact this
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
  -- No edge of the walk takes it, nor, for a process's own steps, its handling of signals.
  have notTaken : ∀ k, first₀ ≤ k → ∀ actor' ∈ (edge k).actors,
      actor'.rename (micro (linkAt k)).ρ ≠ (actor first₀).rename (micro (linkAt first₀)).ρ ∧
      (∀ processId, (actor first₀).rename (micro (linkAt first₀)).ρ = .own processId →
        actor'.rename (micro (linkAt k)).ρ ≠ .handle processId) := by
    intro k le actor' inside
    have taken' := (walked k le).2.1
    simp only [takes, Kernel.contains_eq, Bool.or_eq_false_iff] at taken'
    rw [← renamedAlong k le]
    refine ⟨fun same => ?_, fun processId own same => ?_⟩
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
      (∀ processId, (actor first₀).rename (micro (linkAt first₀)).ρ = .own processId → pend.key ≠ .handle processId) := by
    intro i le pend inside
    obtain ⟨-, e, chosenE, -, actor', inside', named'⟩ := Micro.tags taken empty i pend inside
    obtain ⟨k, le', atK⟩ := onlyWalk pend.tag (newer i le pend inside) (by rw [chosenE]; rfl)
    have sameE : e = edge k := by
      have := chosen k
      rw [atK, chosenE] at this
      exact Option.some.inj this
    subst sameE
    rw [← atK] at named'
    obtain ⟨differ, notHandle⟩ := notTaken k le' actor' inside'
    refine ⟨fun same => differ (named' ▸ same), fun processId own same => notHandle processId own ?_⟩
    rw [← named', same]; rfl
  -- So the actor is enabled in the trail from then on.
  have enabled : ∀ p, (micro (settled + linkAt first₀)).n ≤ p →
      (trail.config p).Enables ((actor first₀).rename (micro (linkAt first₀)).ρ) := by
    intro p le
    obtain ⟨i, le', rfl, -⟩ := Micro.hits setting valid moves le
    obtain ⟨k, le'', sameKey, sameρ⟩ := onWalk i (by omega)
    have rebuilt : configOf elapsed roots (micro i).key = some (config k, hist k) := by
      rw [sameKey]; exact rebuiltAt k
    have := Micro.enables setting (valid i) rebuilt (walked k le'').1 fun pend inside processId => by
      obtain ⟨differ, notHandle⟩ := others i (by omega) pend inside
      rw [sameρ, renamedAlong k le'']
      refine ⟨fun own => ⟨fun same => differ ?_, notHandle processId own⟩, fun handle same => differ ?_⟩
      · rw [same, own]; rfl
      · rw [same, handle]; rfl
    rw [sameρ, renamedAlong k le''] at this
    exact this
  -- Fairness takes it, against the walk.
  obtain ⟨p, le, takenA⟩ := fair _ _ enabled
  obtain ⟨i, le', atP, nextP⟩ := Micro.hits setting valid moves le
  have takenI := taken i
  cases chosenI : edgeAt i with
  | none =>
    rw [chosenI] at takenI
    obtain ⟨-, -, -, -, pushed, -⟩ := takenI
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


/-- No client starves along a fair trail when a certificate the search's keys
verify says so: the moves along edges walk the closure graph, the client alive
at each of their keys, which keeps an actor able at each and taken along none,
able in the trail from some point on, never taken. -/
theorem Setting.progress (setting : Setting elapsed roots rootsR fixed computation base seen keys) {trail : Trail}
    (fair : ∀ actor start, (∀ k, start ≤ k → (trail.config k).Enables actor) →
      ∃ k, start ≤ k ∧ (trail.event k).actor = actor)
    {first : Micro} (valid : first.Valid trail elapsed rootsR fixed base seen) (empty : first.pends = [])
    {clients : List PID} {certificate : Certificate}
    (verified : certificate.verify (clientNodes clients) Edge.iterates keys = true)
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
  have noStops := Micro.no_stops (select := fun _ => false) setting valid moves fair runsShadow
    fun i le iterates => by rw [waits _ (late i le)] at iterates; cases iterates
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
  obtain ⟨linkAt, linkStart, linked, linksAscend, noEdgeBetween⟩ := Micro.linksFrom taken i₀
  have linksLate : ∀ k, i₀ ≤ linkAt k := by
    intro k
    induction k with
    | zero => exact linkStart
    | succ k ih => have := linksAscend k; omega
  have reach := Micro.reach taken linksAscend noEdgeBetween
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
    (fun k => by
      rw [clientNodes, Kernel.contains_eq, Kernel.pidBEq_eq, List.contains_iff_mem]
      exact clientsRenamed _ (valid (linkAt k)).1.coveredAt.fits.rootSwaps _ (by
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
          (runsShadow _ (by have := linksLate k; omega)) iterates (marks_none _)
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
  exact setting.unfair fair valid moves taken empty linksAscend noEdgeBetween chosen (fun k => (entrySpec k).1)
    walked

/-- No fair trail keeps a process, from some step on, in turns of its loop it
started with a state its law's `infinitely_often` predicate rejects
(`Lynx.Concurrent.Kernel.Config.lapsed`), when a certificate of the product with the
processes in such turns the search's keys verify says so. The trail never
starts the process's next turn with a state the predicate accepts, as the
configuration after it would not be in such a turn, so eventually no forced
step pending does either, nor ends it (`Micro.no_stops`): the process is in
such a turn at every configuration covered (`PendingChain.marked`), and at every
key the moves reach, as the key names it (`marked_of_covered`). The moves along
edges then walk the product, along edges that do not start its next turn with
a state the predicate accepts, which keeps an actor able at every key and taken
along none of its edges (`Certificate.walk`), which no fair trail does
(`Setting.unfair`). -/
theorem Setting.recurs (setting : Setting elapsed roots rootsR fixed computation base seen keys) {trail : Trail}
    (fair : ∀ actor start, (∀ k, start ≤ k → (trail.config k).Enables actor) →
      ∃ k, start ≤ k ∧ (trail.event k).actor = actor)
    {first : Micro} (valid : first.Valid trail elapsed rootsR fixed base seen) (empty : first.pends = [])
    {obligation : Nat} {certificate : Certificate} (verified : certificate.verify (lapsedNodes obligation) (Edge.recursAt · obligation) keys = true)
    {processId : PID} (since : Nat)
    (lapsed : ∀ k, since ≤ k → (trail.config k).Marked (lapsedArgument obligation) processId) : False := by
  obtain ⟨micro, edgeAt, rfl, valid, moves, taken⟩ := Micro.moves setting valid
  -- From some move on, the process is in such a turn at every shadow.
  obtain ⟨i₀, big⟩ := Micro.n_unbounded setting valid moves (max since (micro 0).n)
  have late : ∀ i, i₀ ≤ i → max since (micro 0).n ≤ (micro i).n := fun i le =>
    Nat.le_trans big (Micro.n_mono moves le)
  have reachable : ∀ i, (micro i).shadow.1.Reachable elapsed := fun i =>
    ((valid i).1.shadowPath.steps.ready (setting.readyBase _)).1
  have lapsedShadow : ∀ i, i₀ ≤ i → (micro i).shadow.1.Marked (lapsedArgument obligation) processId := fun i le =>
    (unsettled_below (valid i).1.below).mp (lapsed _ (by have := late i le; omega))
  have runsShadow : ∀ i, i₀ ≤ i → (micro i).shadow.1.Runs processId := fun i le => by
    obtain ⟨task, inside, -⟩ := lapsedShadow i le
    exact ⟨task, inside⟩
  -- The trail never starts the process's next turn with a state the predicate accepts.
  have never : ∀ k, max since (micro 0).n ≤ k → (trail.event k).iterates processId = true →
      (trail.event k).marks (lapsedArgument obligation) = true := by
    intro k le iterates
    obtain ⟨i, -, atK, -⟩ := Micro.hits setting valid moves (show (micro 0).n ≤ k by omega)
    have freshK := fresh_of_below (valid i).1.below
      ((valid i).1.shadowPath.steps.ready (setting.readyBase _)).1.2
    rw [atK] at freshK
    obtain ⟨forced, mem⟩ := trail.tagged k
    obtain ⟨state, tasks, finished, same⟩ := Config.Reachable.running mem
    rw [same] at freshK mem
    rcases unsettled_back freshK mem ((refilled_unsettled (trail.refilled k)).mpr
        (lapsed (k + 1) (by omega))) with marked | ⟨-, waits⟩
    · exact marked
    · rw [waits] at iterates; cases iterates
  have noStops := Micro.no_stops setting valid moves fair runsShadow fun i le => never _ (late i le)
  -- So the process is in such a turn at every configuration covered, and at every key.
  have named : ∀ i, i₀ ≤ i → ∀ configK histK, configOf elapsed roots (micro i).key = some (configK, histK) →
      ∃ processD ∈ pidsOf configK, lapsedNodes obligation configK processD = true ∧ (micro i).ρ.name processD = processId := by
    intro i le configK histK rebuilt
    have runsCovered : (micro i).covered.1.Runs processId := by
      apply Classical.byContradiction
      intro notRuns
      obtain ⟨state, tasks, finished, same, -⟩ := (valid i).1.coveredAt.keyed
      obtain ⟨index, stops⟩ := Stops.of_gone (valid i).1.pending (reachable i) (runsShadow i le) notRuns
        ⟨state, tasks, finished, same⟩
      exact noStops i le index stops
    have picks : ∀ pend ∈ (micro i).pends, pend.event.iterates processId = true →
        pend.event.marks (lapsedArgument obligation) = true := by
      intro pend inside iterates
      cases marked : pend.event.marks (lapsedArgument obligation)
      · obtain ⟨before, after, same⟩ := List.append_of_mem inside
        have chain := (valid i).1.pending
        rw [same] at chain
        obtain ⟨index, stops⟩ := Stops.of_iterates chain (reachable i) (runsShadow i le) iterates marked
        rw [← same] at stops
        exact absurd stops (noStops i le index)
      · rfl
    obtain ⟨processD, markedD, nameD⟩ := marked_of_covered (lapsedArgument_rename obligation) setting.ignores setting.rooted
      (setting.rootsBelow _) (setting.rootsChoose _) (valid i).1.coveredAt rebuilt
      ((valid i).1.pending.marked (reachable i) (lapsedShadow i le) picks runsCovered)
    refine ⟨processD, ?_, lapsed_iff.mpr markedD, nameD⟩
    obtain ⟨task, insideD, -⟩ := markedD
    rcases configK with _ | ⟨stateK, tasksK, finishedK, exhaustedK⟩
    · cases insideD
    · exact List.mem_map.mpr ⟨_, insideD, rfl⟩
  -- The moves along edges, one after another, from then on.
  obtain ⟨linkAt, linkStart, linked, linksAscend, noEdgeBetween⟩ := Micro.linksFrom taken i₀
  have linksLate : ∀ k, i₀ ≤ linkAt k := by
    intro k
    induction k with
    | zero => exact linkStart
    | succ k ih => have := linksAscend k; omega
  have reach := Micro.reach taken linksAscend noEdgeBetween
  let edge : Nat → Edge := fun k => (edgeAt (linkAt k)).get (linked k)
  have chosen : ∀ k, edgeAt (linkAt k) = some (edge k) := fun k => (Option.some_get _).symm
  have along : ∀ k, Micro.Along trail elapsed roots keys (linkAt k) (micro (linkAt k)) (micro (linkAt k + 1)) (edge k) :=
    fun k => by
      have := taken (linkAt k)
      rw [chosen k] at this
      exact this
  have each : ∀ k, ∃ entry : Config Term × List Edge × Hist × PID,
      configOf elapsed roots (micro (linkAt k)).key = some (entry.1, entry.2.2.1) ∧
      keys[(micro (linkAt k)).index]? = some (entry.1, able entry.1.taggedSteps, entry.2.1) ∧ edge k ∈ entry.2.1 ∧
      entry.2.2.2 ∈ pidsOf entry.1 ∧ lapsedNodes obligation entry.1 entry.2.2.2 = true ∧
      (micro (linkAt k)).ρ.name entry.2.2.2 = processId := by
    intro k
    obtain ⟨configK, edges, ⟨histK, rebuilt⟩, foundK, edgeIn, -⟩ := (along k).1
    obtain ⟨processD, inside, node, name⟩ := named (linkAt k) (linksLate k) configK histK rebuilt
    exact ⟨(configK, edges, histK, processD), rebuilt, foundK, edgeIn, inside, node, name⟩
  let entry := fun k => Classical.choose (each k)
  have entrySpec := fun k => Classical.choose_spec (each k)
  obtain ⟨first₀, actor, walked⟩ := Certificate.walk verified (fun k => (micro (linkAt k)).index)
    (fun k => (entry k).2.2.2) edge (fun k => (entry k).1) (fun k => able (entry k).1.taggedSteps)
    (fun k => (entry k).2.1) (fun k => (entrySpec k).2.1) (fun k => (entrySpec k).2.2.1)
    (fun k => by
      obtain ⟨-, -, -, -, -, target, -⟩ := (along k).1
      rw [target, (reach k).2.2])
    (fun k => (entrySpec k).2.2.2.1) (fun k => (entrySpec k).2.2.2.2.1)
    (fun k inside => by
      have name := (entrySpec k).2.2.2.2.2
      rcases (along k).2.2.2.1 obligation _ inside with ⟨step, recurs⟩ | ⟨pend, mem, recurs⟩
      · rw [name] at recurs
        simp only [Event.recurs, Bool.and_eq_true, Bool.not_eq_true'] at recurs
        have le := late _ (linksLate k)
        rw [never _ le recurs.1] at recurs
        cases recurs.2
      · rw [name] at recurs
        simp only [Event.recurs, Bool.and_eq_true, Bool.not_eq_true'] at recurs
        obtain ⟨before, after, same⟩ := List.append_of_mem mem
        have chain := (valid (linkAt k + 1)).1.pending
        rw [same] at chain
        obtain ⟨index, stops⟩ := Stops.of_iterates chain (reachable _)
          (runsShadow _ (by have := linksLate k; omega)) recurs.1 recurs.2
        rw [← same] at stops
        exact noStops _ (by have := linksLate k; omega) index stops)
    (fun k => by
      obtain ⟨-, -, -, -, -, -, names, -, pids⟩ := (along k).1
      obtain ⟨rebuilt', -, -, inside', -, named'⟩ := entrySpec (k + 1)
      rw [pidsOf_configOf rebuilt'] at inside'
      obtain ⟨processId', found⟩ := pids _ (by rw [← (reach k).1]; exact inside')
      have same := names _ _ found
      rw [← (reach k).2.1, named', ← (entrySpec k).2.2.2.2.2] at same
      rw [← Renaming.name_injective _ same] at found
      exact found)
  exact setting.unfair fair valid moves taken empty linksAscend noEdgeBetween chosen (fun k => (entrySpec k).1)
    walked

/-- A process that stays, from some step of a trail on, in a turn it started
with a state that has not settled, when no step after it starts a turn with
such a state: the processes in such turns only leave them from then on, and
some are in one again and again. -/
theorem Setting.unsettled_forever (setting : Setting elapsed roots rootsR fixed computation base seen keys)
    {trail : Trail} {micro : Nat → Micro} (valid : ∀ i, (micro i).Valid trail elapsed rootsR fixed base seen)
    (moves : ∀ i, Moves trail elapsed roots fixed seen keys i (micro i) (micro (i + 1)))
    {quietFrom : Nat} (quiet : ∀ k, quietFrom ≤ k → (trail.event k).unsettled = false)
    (states : ∀ since, ∃ k, since ≤ k ∧ (trail.config k).settled = false) :
    ∃ start processId, ∀ k, start ≤ k → (trail.config k).Marked unsettledArgument processId ∧
      (trail.event k).iterates processId = false := by
  let start := max quietFrom (micro 0).n
  -- Each configuration of the trail from the first move on is fresh: a shadow is above it.
  have fresh : ∀ k, start ≤ k → ∃ state tasks finished, trail.config k = .running state tasks finished false ∧
      (Config.running state tasks finished false).Fresh := by
    intro k le
    obtain ⟨i, -, atK, -⟩ := Micro.hits setting valid moves (show (micro 0).n ≤ k by omega)
    have reachable := ((valid i).1.shadowPath.steps.ready (setting.readyBase _)).1
    have freshK := fresh_of_below (valid i).1.below reachable.2
    rw [atK] at freshK
    obtain ⟨forced, mem⟩ := trail.tagged k
    obtain ⟨state, tasks, finished, same⟩ := Config.Reachable.running mem
    rw [same] at freshK
    exact ⟨state, tasks, finished, same, freshK⟩
  -- A process in such a turn after a step was before it, and the step did not start its next one.
  have back : ∀ k processId, start ≤ k → (trail.config (k + 1)).Marked unsettledArgument processId →
      (trail.config k).Marked unsettledArgument processId ∧ (trail.event k).iterates processId = false := by
    intro k processId le unsettled
    obtain ⟨state, tasks, finished, same, freshK⟩ := fresh k le
    obtain ⟨forced, mem⟩ := trail.tagged k
    rw [same] at mem
    rcases unsettled_back (select := unsettledArgument) freshK mem
        ((refilled_unsettled (select := unsettledArgument) (trail.refilled k)).mpr unsettled) with loud | kept
    · rw [show (trail.event k).marks unsettledArgument = false from quiet k (by omega)] at loud; cases loud
    · rw [same]; exact kept
  have backs : ∀ d k processId, start ≤ k → (trail.config (k + d)).Marked unsettledArgument processId →
      (trail.config k).Marked unsettledArgument processId := by
    intro d
    induction d with
    | zero => exact fun _ _ _ unsettled => unsettled
    | succ d ih => exact fun k processId le unsettled => ih k processId le (back (k + d) processId (by omega) unsettled).1
  -- Some process is in such a turn from `start` on: otherwise each one leaves it, and none is later.
  have forever : ∃ processId, ∀ k, start ≤ k → (trail.config k).Marked unsettledArgument processId := by
    apply Classical.byContradiction
    intro none
    have leaves : ∀ processId, ∃ k, start ≤ k ∧ ¬ (trail.config k).Marked unsettledArgument processId := fun processId =>
      Classical.byContradiction fun stays => none ⟨processId, fun k le =>
        Classical.byContradiction fun left => stays ⟨k, le, left⟩⟩
    let leave := fun processId => Classical.choose (leaves processId)
    have leaveSpec := fun processId => Classical.choose_spec (leaves processId)
    let bound := fun (entries : List (PID × Task Term)) =>
      entries.foldr (fun entry later => max (leave entry.1) later) start
    have bounds : ∀ entries : List (PID × Task Term), start ≤ bound entries ∧
        ∀ entry ∈ entries, leave entry.1 ≤ bound entries := by
      intro entries
      induction entries with
      | nil => exact ⟨Nat.le_refl _, fun _ inside => by cases inside⟩
      | cons head rest ih =>
        refine ⟨Nat.le_trans ih.1 (Nat.le_max_right _ _), fun entry inside => ?_⟩
        rcases List.mem_cons.mp inside with rfl | later
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih.2 entry later) (Nat.le_max_right _ _)
    let last := bound (trail.config start).tasks
    obtain ⟨k, le, unsettledK⟩ := states last
    obtain ⟨processId, unsettled⟩ := settled_iff.mp unsettledK
    have atLast := backs (k - last) last processId (bounds _).1 (by rw [show last + (k - last) = k by omega]; exact unsettled)
    have atStart := backs (last - start) start processId (Nat.le_refl _)
      (by rw [show start + (last - start) = last by have := (bounds (trail.config start).tasks).1; omega]; exact atLast)
    obtain ⟨task, inside, -⟩ := atStart
    have early := (bounds _).2 _ inside
    obtain ⟨after, left⟩ := leaveSpec processId
    exact left (backs (last - leave processId) (leave processId) processId after
      (by rw [show leave processId + (last - leave processId) = last by simp only at early; omega]; exact atLast))
  obtain ⟨processId, stays⟩ := forever
  exact ⟨start, processId, fun k le => ⟨stays k le, (back k processId le (stays (k + 1) (by omega))).2⟩⟩

/-- No fair trail is again and again where a process is in a turn it started
with a state that has not settled (`Lynx.Concurrent.Kernel.Config.settled`), when a
settle certificate the search's keys verify says so. Either the trail takes
steps that start such turns again and again, each along an edge of the moves
or a forced step pending, which an edge taken earlier added, and every forced
step pending was eventually added after any given move (`Micro.flush`), so the
moves take edges along which a process starts such a turn again and again; or
some process stays in such a turn from some step on, never starting its next
one (`Setting.unsettled_forever`), so that, once no forced step pending starts
it (`Micro.no_stops`), every key the moves reach is not settled
(`settled_of_covered`). Their walk keeps an actor able at each of its keys and
taken along none of its edges (`SettleCertificate.walk`), which no fair trail
does (`Setting.unfair`). -/
theorem Setting.settles (setting : Setting elapsed roots rootsR fixed computation base seen keys) {trail : Trail}
    (fair : ∀ actor start, (∀ k, start ≤ k → (trail.config k).Enables actor) →
      ∃ k, start ≤ k ∧ (trail.event k).actor = actor)
    {first : Micro} (valid : first.Valid trail elapsed rootsR fixed base seen) (empty : first.pends = [])
    {certificate : SettleCertificate} (verified : certificate.verify keys = true)
    (states : ∀ since, ∃ k, since ≤ k ∧ (trail.config k).settled = false) : False := by
  obtain ⟨micro, edgeAt, rfl, valid, moves, taken⟩ := Micro.moves setting valid
  -- The moves along edges, one after another.
  obtain ⟨linkAt, -, linked, linksAscend, noEdgeBetween⟩ := Micro.linksFrom taken 0
  have reach := Micro.reach taken linksAscend noEdgeBetween
  have ascends : ∀ m k, m < k → linkAt m < linkAt k := by
    have more : ∀ m d, linkAt m < linkAt (m + d + 1) := by
      intro m d
      induction d with
      | zero => show linkAt m < linkAt (m + 1); have := linksAscend m; omega
      | succ d ih =>
        show linkAt m < linkAt (m + d + 1 + 1)
        have := linksAscend (m + d + 1)
        omega
    intro m k less
    obtain ⟨d, rfl⟩ : ∃ d, k = m + d + 1 := ⟨k - m - 1, by omega⟩
    exact more m d
  have grows : ∀ k, k ≤ linkAt k := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => have := linksAscend k; omega
  have onlyWalk : ∀ i, linkAt 0 ≤ i → (edgeAt i).isSome → ∃ k, linkAt k = i := by
    have interval : ∀ i, linkAt 0 ≤ i → ∃ k, linkAt k ≤ i ∧ i < linkAt (k + 1) := by
      intro i le
      induction le with
      | refl => exact ⟨0, Nat.le_refl _, by have := linksAscend 0; omega⟩
      | @step i le ih =>
        obtain ⟨k, fromLink, beforeNext⟩ := ih
        by_cases inside : i + 1 < linkAt (k + 1)
        · exact ⟨k, by omega, inside⟩
        · exact ⟨k + 1, by omega, by have := linksAscend (k + 1); omega⟩
    intro i le some
    obtain ⟨k, fromLink, beforeNext⟩ := interval i le
    rcases Nat.eq_or_lt_of_le fromLink with atLink | after
    · exact ⟨k, atLink⟩
    · rw [noEdgeBetween k i (by omega) beforeNext] at some; cases some
  -- The walk of the closure graph along them.
  let edge : Nat → Edge := fun k => (edgeAt (linkAt k)).get (linked k)
  have chosen : ∀ k, edgeAt (linkAt k) = some (edge k) := fun k => (Option.some_get _).symm
  have along : ∀ k, Micro.Along trail elapsed roots keys (linkAt k) (micro (linkAt k)) (micro (linkAt k + 1)) (edge k) :=
    fun k => by
      have := taken (linkAt k)
      rw [chosen k] at this
      exact this
  have each : ∀ k, ∃ entry : Config Term × List Edge × Hist,
      configOf elapsed roots (micro (linkAt k)).key = some (entry.1, entry.2.2) ∧
      keys[(micro (linkAt k)).index]? = some (entry.1, able entry.1.taggedSteps, entry.2.1) ∧ edge k ∈ entry.2.1 := by
    intro k
    obtain ⟨configK, edges, ⟨histK, rebuilt⟩, foundK, edgeIn, -⟩ := (along k).1
    exact ⟨(configK, edges, histK), rebuilt, foundK, edgeIn⟩
  let entry := fun k => Classical.choose (each k)
  have entrySpec := fun k => Classical.choose_spec (each k)
  have again : ∀ m, ∃ n, m ≤ n ∧ ((edge n).unsettled = true ∨ (entry n).1.settled = false) := by
    by_cases loud : ∀ since, ∃ k, since ≤ k ∧ (trail.event k).unsettled = true
    · -- The moves take edges along which a process starts such a turn again and again.
      intro m
      obtain ⟨settled, newer⟩ := Micro.flush setting valid moves fair (linkAt m)
      obtain ⟨k, le, unsettled⟩ := loud (micro (settled + linkAt m)).n
      obtain ⟨i, le', atK, nextK⟩ := Micro.hits setting valid moves le
      have bad : ∃ i, linkAt m ≤ i ∧ ∃ e, edgeAt i = some e ∧ e.unsettled = true := by
        have takenI := taken i
        cases chosenI : edgeAt i with
        | none =>
          rw [chosenI] at takenI
          obtain ⟨-, -, -, -, -, popped⟩ := takenI
          rw [atK] at popped
          obtain ⟨pend, inside, -, unsettledP⟩ := popped unsettled
          obtain ⟨-, e, chosenE, unsettledE, -⟩ := Micro.tags taken empty i pend inside
          exact ⟨pend.tag, newer i (by omega) pend inside, e, chosenE, unsettledE unsettledP⟩
        | some e =>
          rw [chosenI] at takenI
          obtain ⟨-, -, -, -, unsettledA, -⟩ := takenI
          exact ⟨i, by omega, e, chosenI, unsettledA (by rw [atK, nextK]) (by rw [atK]; exact unsettled)⟩
      obtain ⟨i, le, e, chosenE, unsettledE⟩ := bad
      have : linkAt 0 ≤ linkAt m := by
        rcases Nat.eq_zero_or_pos m with rfl | positive
        · exact Nat.le_refl _
        · exact Nat.le_of_lt (ascends 0 m positive)
      obtain ⟨k, rfl⟩ := onlyWalk i (by omega) (by rw [chosenE]; rfl)
      refine ⟨k, Nat.le_of_not_lt fun less => ?_, .inl ?_⟩
      · have := ascends k m less; omega
      · rw [chosen k] at chosenE
        cases chosenE
        exact unsettledE
    · -- Some process stays in such a turn, and every key the moves reach from some move on is not settled.
      obtain ⟨quietFrom, quiet⟩ : ∃ quietFrom, ∀ k, quietFrom ≤ k → (trail.event k).unsettled = false := by
        apply Classical.byContradiction
        intro noisy
        exact loud fun since => Classical.byContradiction fun none => noisy ⟨since, fun k le => by
          cases unsettled : (trail.event k).unsettled
          · rfl
          · exact absurd ⟨k, le, unsettled⟩ none⟩
      obtain ⟨start, processId, stays⟩ := setting.unsettled_forever valid moves quiet states
      obtain ⟨i₀, big⟩ := Micro.n_unbounded setting valid moves start
      have late : ∀ i, i₀ ≤ i → start ≤ (micro i).n := fun i le => Nat.le_trans big (Micro.n_mono moves le)
      have reachable : ∀ i, (micro i).shadow.1.Reachable elapsed := fun i =>
        ((valid i).1.shadowPath.steps.ready (setting.readyBase _)).1
      have unsettledShadow : ∀ i, i₀ ≤ i → (micro i).shadow.1.Marked unsettledArgument processId := fun i le =>
        (unsettled_below (select := unsettledArgument) (valid i).1.below).mp (stays _ (late i le)).1
      have runsShadow : ∀ i, i₀ ≤ i → (micro i).shadow.1.Runs processId := fun i le => by
        obtain ⟨task, inside, -⟩ := unsettledShadow i le
        exact ⟨task, inside⟩
      have noStops := Micro.no_stops (select := fun _ => false) setting valid moves fair runsShadow
        fun i le iterates => by rw [(stays _ (late i le)).2] at iterates; cases iterates
      have unsettledKey : ∀ i, i₀ ≤ i → ∀ configK histK,
          configOf elapsed roots (micro i).key = some (configK, histK) → configK.settled = false := by
        intro i le configK histK rebuilt
        have runsCovered : (micro i).covered.1.Runs processId := by
          apply Classical.byContradiction
          intro notRuns
          obtain ⟨state, tasks, finished, same, -⟩ := (valid i).1.coveredAt.keyed
          obtain ⟨index, stops⟩ := Stops.of_gone (valid i).1.pending (reachable i) (runsShadow i le) notRuns
            ⟨state, tasks, finished, same⟩
          exact noStops i le index stops
        have waits : ∀ pend ∈ (micro i).pends, pend.event.iterates processId = false := by
          intro pend inside
          cases iterates : pend.event.iterates processId
          · rfl
          · obtain ⟨before, after, same⟩ := List.append_of_mem inside
            have chain := (valid i).1.pending
            rw [same] at chain
            obtain ⟨index, stops⟩ := Stops.of_iterates chain (reachable i) (runsShadow i le) iterates (marks_none _)
            rw [← same] at stops
            exact absurd stops (noStops i le index)
        exact settled_of_covered setting.ignores setting.rooted (setting.rootsBelow _) (setting.rootsChoose _)
          (valid i).1.coveredAt rebuilt
          ((valid i).1.pending.unsettled (reachable i) (unsettledShadow i le) waits runsCovered)
      intro m
      refine ⟨max m i₀, Nat.le_max_left _ _, .inr ?_⟩
      exact unsettledKey _ (Nat.le_trans (Nat.le_max_right _ _) (grows _)) _ _ (entrySpec _).1
  obtain ⟨first₀, actor, walked⟩ := SettleCertificate.walk verified (fun k => (micro (linkAt k)).index) edge
    (fun k => (entry k).1) (fun k => able (entry k).1.taggedSteps) (fun k => (entry k).2.1)
    (fun k => (entrySpec k).2.1) (fun k => (entrySpec k).2.2)
    (fun k => by
      obtain ⟨-, -, -, -, -, target, -⟩ := (along k).1
      rw [target, (reach k).2.2]) again
  exact setting.unfair fair valid moves taken empty linksAscend noEdgeBetween chosen (fun k => (entrySpec k).1) walked

end Moves

/-- What the progress check finding that every client progresses gives of a
fair path of the program in which no loop runs out of turns: the trail of the
path's configurations from its first running one on, at the position `m`,
retimed to the time elapsed the search takes, the setting of the moves over
the keys the search explored, with a first stage at the trail's start, and
the verdict the check computed from those keys. -/
theorem checked_trail {groups : List (List Nat)} {computation : Result Term} {accept stuck : Config Term → Bool}
    {budget : Nat} {time : Nat → Nat} {clients : List PID} {settle recur : Bool} {stats : ProgressStats}
    (verdict : progressCheck computation accept budget clients time stuck groups settle recur = .progresses stats)
    (equivariant : ∀ ρ : Renaming, RootSwaps groups ρ → Equivariant.Rel ρ [] computation computation)
    (alike : GhostsAlike computation time groups)
    (uncanceled : ∀ turns elapsed events config, Run (.start {} computation elapsed turns) events config →
      config.uncanceled = true)
    {turns : Nat} {elapsedP : PID → Nat → Nat} (path : Path (.start {} computation elapsedP (some turns)))
    (fair : path.Fair) (unspent : path.Unspent) :
    ∃ (elapsed : PID → Nat → Nat) (roots : List (PID × Task Term)) (rootsR : Nat → List (PID × Task Term))
      (fixed : Fixed) (base : Nat → Config Term × Hist) (seen : Std.HashMap Canonical.Key Nat)
      (keys : List (Config Term × List Actor × List Edge)) (trail : Trail) (first : Micro) (m : Nat),
      Setting elapsed roots rootsR fixed computation base seen keys ∧ fixed.groups = groups ∧
      first.Valid trail elapsed rootsR fixed base seen ∧ first.pends = [] ∧
      verdictOf clients settle recur keys.toArray = .progresses stats ∧
      (∀ actor start, (∀ k, start ≤ k → (trail.config k).Enables actor) →
        ∃ k, start ≤ k ∧ (trail.event k).actor = actor) ∧
      (∀ k, trail.config k = (path.config (m + k)).withElapsed elapsed) ∧
      (∀ k, trail.event k = path.event (m + k)) ∧
      ∀ k, k < m → ∃ env computation' elapsed' turns', path.config k = .start env computation' elapsed' turns' := by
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
  obtain ⟨keysL, data, verdictK⟩ := progress_data (fixed := ⟨counts, groups, ghosts, true⟩) rfl verdict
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
  exact ⟨elapsed, _, rootsR, _, base, seen, keysL, trail, _, m, setting, rfl, valid₀, rfl, verdictK, fairT, trailConfig,
    trailEvent, fun k lt => starting k (Nat.zero_le _) lt⟩

/-- Every client of `clients` progresses in every fair path of a program, in
which no loop runs out of turns, when the progress check finds that it does:
from any point on, the client ends, or starts its next turn. Clients are named
alike in every configuration the renamings of the search relate. The runs of
the program, as the closure search proves, never cancel a timer yet to fire,
whatever the time elapsed. -/
theorem progress_sound {groups : List (List Nat)} {computation : Result Term} {accept stuck : Config Term → Bool}
    {budget : Nat} {time : Nat → Nat} {clients : List PID} {settle recur : Bool}
    (checks : progressChecked computation accept budget clients time stuck groups settle recur = true)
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
  obtain ⟨stats, verdict⟩ : ∃ stats, progressCheck computation accept budget clients time stuck groups settle recur =
      .progresses stats := by
    unfold progressChecked at checks
    revert checks
    cases progressCheck computation accept budget clients time stuck groups settle recur <;> simp
  obtain ⟨elapsed, roots, rootsR, fixed, base, seen, keys, trail, first, m, setting, sameGroups, valid₀, empty,
    verdictK, fairT, trailConfig, trailEvent, starting⟩ := checked_trail verdict equivariant alike uncanceled path fair
    unspent
  have later : m ≤ index := by
    apply Classical.byContradiction
    intro early
    obtain ⟨env, computation', elapsed', turns', same⟩ := starting index (by omega)
    have := (starving index (Nat.le_refl _)).1
    rw [same] at this
    cases this
  obtain ⟨certificate, verified⟩ := verdictOf_certificate verdictK
  exact setting.progress fairT valid₀ empty verified (fun ρ swaps => clientsRenamed ρ (sameGroups ▸ swaps)) member
    (index - m)
    (fun k le => by
      rw [trailConfig, runs_retime]
      exact (starving (m + k) (by omega)).1)
    (fun k le => by
      rw [trailEvent]
      exact (starving (m + k) (by omega)).2)

/-- Every fair path of a program in which no loop runs out of turns is, from
some point on, where every process in a turn of its loop started it with a
state that has settled (`Lynx.Concurrent.Kernel.Config.settled`), when the progress
check, with `settle`, finds so. The runs of the program, as the closure search
proves, never cancel a timer yet to fire, whatever the time elapsed. -/
theorem settle_sound {groups : List (List Nat)} {computation : Result Term} {accept stuck : Config Term → Bool}
    {budget : Nat} {time : Nat → Nat} {clients : List PID} {recur : Bool}
    (checks : progressChecked computation accept budget clients time stuck groups true recur = true)
    (equivariant : ∀ ρ : Renaming, RootSwaps groups ρ → Equivariant.Rel ρ [] computation computation)
    (alike : GhostsAlike computation time groups)
    (uncanceled : ∀ turns elapsed events config, Run (.start {} computation elapsed turns) events config →
      config.uncanceled = true) :
    ∀ turns elapsed (path : Path (.start {} computation elapsed (some turns))), path.Fair → path.Unspent →
      ∃ index, ∀ later, index ≤ later → (path.config later).settled = true := by
  intro turns elapsedP path fair unspent
  apply Classical.byContradiction
  intro unsettling
  have again : ∀ index, ∃ later, index ≤ later ∧ (path.config later).settled = false := fun index =>
    Classical.byContradiction fun none => unsettling ⟨index, fun later le => by
      cases settled : (path.config later).settled
      · exact absurd ⟨later, le, settled⟩ none
      · rfl⟩
  obtain ⟨stats, verdict⟩ : ∃ stats, progressCheck computation accept budget clients time stuck groups true recur =
      .progresses stats := by
    unfold progressChecked at checks
    revert checks
    cases progressCheck computation accept budget clients time stuck groups true recur <;> simp
  obtain ⟨elapsed, roots, rootsR, fixed, base, seen, keys, trail, first, m, setting, -, valid₀, empty,
    verdictK, fairT, trailConfig, -, -⟩ := checked_trail verdict equivariant alike uncanceled path fair unspent
  obtain ⟨certificate, verified⟩ := verdictOf_settle verdictK
  exact setting.settles fairT valid₀ empty verified fun since => by
    obtain ⟨later, le, unsettled⟩ := again (m + since)
    refine ⟨later - m, by omega, ?_⟩
    rw [trailConfig, show m + (later - m) = later by omega]
    revert unsettled
    rcases path.config later with _ | ⟨state, tasks, finished, exhausted⟩ <;> exact id

/-- No process of a fair path of a program in which no loop runs out of
turns stays, from some point on, in turns of its loop it started with a state
its law's `infinitely_often` predicate rejects (`Lynx.Concurrent.Kernel.Config.lapsed`),
when the progress check, with `recur`, finds so. The runs of the program, as
the closure search proves, never cancel a timer yet to fire, whatever the time
elapsed. -/
theorem recur_sound {groups : List (List Nat)} {computation : Result Term} {accept stuck : Config Term → Bool}
    {budget : Nat} {time : Nat → Nat} {clients : List PID} {settle : Bool}
    (checks : progressChecked computation accept budget clients time stuck groups settle true = true)
    (equivariant : ∀ ρ : Renaming, RootSwaps groups ρ → Equivariant.Rel ρ [] computation computation)
    (alike : GhostsAlike computation time groups)
    (uncanceled : ∀ turns elapsed events config, Run (.start {} computation elapsed turns) events config →
      config.uncanceled = true) :
    ∀ turns elapsed (path : Path (.start {} computation elapsed (some turns))), path.Fair → path.Unspent →
      ∀ processId obligation index, ∃ later, index ≤ later ∧ (path.config later).lapsed processId obligation = false := by
  intro turns elapsedP path fair unspent processId obligation index
  apply Classical.byContradiction
  intro lapsing
  simp only [not_exists, not_and, Bool.not_eq_false] at lapsing
  obtain ⟨stats, verdict⟩ : ∃ stats, progressCheck computation accept budget clients time stuck groups settle true =
      .progresses stats := by
    unfold progressChecked at checks
    revert checks
    cases progressCheck computation accept budget clients time stuck groups settle true <;> simp
  obtain ⟨elapsed, roots, rootsR, fixed, base, seen, keys, trail, first, m, setting, -, valid₀, empty,
    verdictK, fairT, trailConfig, -, -⟩ := checked_trail verdict equivariant alike uncanceled path fair unspent
  obtain ⟨certificate, verified⟩ := verdictOf_recur verdictK obligation
  exact setting.recurs fairT valid₀ empty verified index fun k le => by
    have := lapsing (m + k) (by omega)
    rw [trailConfig]
    revert this
    rcases path.config (m + k) with _ | ⟨state, tasks, finished, exhausted⟩ <;> exact lapsed_iff.mp

end Lynx.Concurrent.Kernel.Closure
