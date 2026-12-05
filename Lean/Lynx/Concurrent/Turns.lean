module

public import Lynx.Concurrent.Rename

/-! Configurations that differ by the turns their loops have left. A loop's
turns never see how many are left (`Loop.continue`), so a configuration whose
loops have fewer turns left takes the steps of one with more, until a loop runs
out, which then waits forever (`Loop.idle`) while the other takes its turn.
The one step the other does not match is the idle process starting to wait
for a choice from no values, which changes nothing else.

The closure search for laws over any number of moves explores configurations
whose loops have more turns left than any run of the law reaches, so every step
a reached configuration takes is one the explored configuration takes, or an
idle process starting to wait, after which the explored configuration still
covers it. -/

public section

namespace Lynx.Concurrent

/-- Loops alike, the second with at least as many turns left. -/
inductive LoopBelow {β : Type} : Loop β → Loop β → Prop
  | top : LoopBelow .top .top
  | turns {remaining remaining' : Nat} (body : Term → Result β) (le : remaining ≤ remaining') :
      LoopBelow (.turns remaining body) (.turns remaining' body)
  | withinNone : LoopBelow (.within none) (.within none)
  | withinSome {remaining remaining' : Nat} (le : remaining ≤ remaining') :
      LoopBelow (.within (some remaining)) (.within (some remaining'))

/-- Processes alike but for their loops' turns left, the second with at least
as many, or the first waiting forever, as its loop ran out (`Loop.idle`), where
the second took that turn and goes on, with any computation. The second ends
by a signal as the first would, with the same result, and its own steps are
never needed to match the first's. -/
inductive TaskBelow {α : Type} : Task α → Task α → Prop
  | same {β : Type} {computation : Result β} {finish : Except Exception β → Option (Except Exception α)}
      {wait : Option (Wait × (Term → Result β))} {loop loop' : Loop β} (loops : LoopBelow loop loop') :
      TaskBelow ⟨computation, finish, wait, loop⟩ ⟨computation, finish, wait, loop'⟩
  | idle {β : Type} {finish : Except Exception β → Option (Except Exception α)} {loop loop' : Loop β}
      {wait wait' : Option (Wait × (Term → Result β))} {computation' : Result β}
      (waits : wait = none ∨ wait = some (.choose [], fun _ => .error .exhausted)) :
      TaskBelow ⟨Loop.idle, finish, wait, loop⟩ ⟨computation', finish, wait', loop'⟩

/-- Processes alike, in order, each below the other's. -/
abbrev TasksBelow {α : Type} (tasks tasks' : List (PID × Task α)) : Prop :=
  ListRel (fun entry entry' => entry.1 = entry'.1 ∧ TaskBelow entry.2 entry'.2) tasks tasks'

/-- Running configurations alike, but for their loops' turns left. -/
def ConfigBelow {α : Type} : Config α → Config α → Prop
  | .running state tasks finished exhausted, .running state' tasks' finished' exhausted' =>
      state' = state ∧ TasksBelow tasks tasks' ∧ finished' = finished ∧ exhausted' = exhausted
  | _, _ => False

/-! ### Loops -/

/-- A loop with at least as many turns left continues alike, or the other one
runs out, waiting forever (`Loop.idle`) where it takes a turn. -/
theorem LoopBelow.continue {β : Type} {loop loop' : Loop β} (below : LoopBelow loop loop') (query : Request)
    (next : Term → Result β) (value : Term) :
    ((loop.continue query next value).1 = (loop'.continue query next value).1 ∧
      LoopBelow (loop.continue query next value).2 (loop'.continue query next value).2) ∨
    (∃ fuel argument, query = .iterate fuel argument ∧ (loop.continue query next value).1 = Loop.idle) := by
  cases query
  case iterate fuel argument =>
    cases below with
    | top => exact .inl ⟨rfl, .turns _ (Nat.le_refl _)⟩
    | turns body le =>
      rename_i remaining remaining'
      cases remaining with
      | zero => exact .inr ⟨fuel, argument, rfl, rfl⟩
      | succ remaining =>
        cases remaining' with
        | zero => omega
        | succ remaining' => exact .inl ⟨rfl, .turns _ (by omega)⟩
    | withinNone => exact .inl ⟨rfl, .withinSome (Nat.le_refl _)⟩
    | withinSome le =>
      rename_i remaining remaining'
      cases remaining with
      | zero => exact .inr ⟨fuel, argument, rfl, rfl⟩
      | succ remaining =>
        cases remaining' with
        | zero => omega
        | succ remaining' => exact .inl ⟨rfl, .withinSome (by omega)⟩
  all_goals exact .inl ⟨rfl, below⟩

/-- A spawned child's loop is alike. -/
theorem LoopBelow.child {β : Type} {loop loop' : Loop β} (below : LoopBelow loop loop') :
    LoopBelow loop.child loop'.child := by
  cases below <;> first | exact .top | exact .withinNone

/-! ### Processes -/

/-- Transitions alike, but for their processes' turns left. -/
def TransitionBelow {α : Type} (transition transition' : Transition α) : Prop :=
  transition'.event = transition.event ∧ transition'.state = transition.state ∧
    TasksBelow transition.tasks transition'.tasks ∧ transition'.finished = transition.finished ∧
    transition'.exhausted = transition.exhausted

theorem LoopBelow.refl {β : Type} : (loop : Loop β) → LoopBelow loop loop
  | .top => .top
  | .turns _ body => .turns body (Nat.le_refl _)
  | .within none => .withinNone
  | .within (some _) => .withinSome (Nat.le_refl _)

theorem TaskBelow.refl {α : Type} : (task : Task α) → TaskBelow task task
  | ⟨_, _, _, loop⟩ => .same (LoopBelow.refl loop)

/-- A process continuing alike, with loops alike. -/
private theorem proceed {α β : Type} {event : Event} {state : State} {processId : PID} {computation : Result β}
    {finish : Except Exception β → Option (Except Exception α)} {wait : Option (Wait × (Term → Result β))}
    {loop loop' : Loop β} (loops : LoopBelow loop loop') :
    TransitionBelow { event, state, tasks := [(processId, ⟨computation, finish, wait, loop⟩)] }
      { event, state, tasks := [(processId, ⟨computation, finish, wait, loop'⟩)] } :=
  ⟨rfl, rfl, .cons ⟨rfl, .same loops⟩ .nil, rfl, rfl⟩

private theorem own_same {α β : Type} (state : State) (processId : PID) {computation : Result β}
    {finish : Except Exception β → Option (Except Exception α)} {wait : Option (Wait × (Term → Result β))}
    {loop loop' : Loop β} (loops : LoopBelow loop loop') :
    ListRel TransitionBelow (Task.own state processId ⟨computation, finish, wait, loop⟩)
      (Task.own state processId ⟨computation, finish, wait, loop'⟩) := by
  cases wait with
  | some => exact .nil
  | none =>
  cases computation with
  | error exception => cases exception <;> exact .cons ⟨rfl, rfl, .nil, rfl, rfl⟩ .nil
  | ok => exact .cons ⟨rfl, rfl, .nil, rfl, rfl⟩ .nil
  | schedule options child next =>
    exact .cons ⟨rfl, rfl, .cons ⟨rfl, .same loops⟩ (.cons ⟨rfl, .same loops.child⟩ .nil), rfl, rfl⟩ .nil
  | request query next =>
    simp only [Task.own]
    split
    · rcases loops.continue query next ‹_› with ⟨same, loops⟩ | ⟨fuel, argument, -, idle⟩
      · rw [same]; exact .cons (proceed loops) .nil
      · rw [idle]; exact .cons ⟨rfl, rfl, .cons ⟨rfl, .idle (.inl rfl)⟩ .nil, rfl, rfl⟩ .nil
    all_goals first | exact .nil | exact .cons (proceed loops) .nil
  | receive timeout select next =>
    simp only [Task.own]
    repeat' split
    all_goals first | exact .nil | exact .cons (proceed loops) .nil
  | _ => exact .cons (proceed loops) .nil

/-- What handling a signal does to the state, and whether the process exits,
does not depend on what it waits for. -/
private theorem handle_waiting (state : State) (processId : PID) (waiting waiting' : Option Wait) (entry : Entry) :
    (state.handle processId waiting entry).1 = (state.handle processId waiting' entry).1 ∧
      (state.handle processId waiting entry).2.2 = (state.handle processId waiting' entry).2.2 := by
  obtain ⟨source, signal⟩ := entry
  cases signal <;> simp only [State.handle] <;> (repeat' split) <;> first | exact ⟨rfl, rfl⟩ | trivial | simp

/-- Handling a signal resumes no process waiting forever. -/
private theorem handle_idle (state : State) (processId : PID) {waiting : Option Wait}
    (idle : waiting = none ∨ waiting = some (.choose [])) (entry : Entry) :
    (state.handle processId waiting entry).2.1 = none := by
  obtain ⟨source, signal⟩ := entry
  rcases idle with rfl | rfl <;> cases signal <;> simp only [State.handle] <;> (try split) <;> rfl

private theorem handle_same {α β : Type} (state : State) (processId : PID) {computation : Result β}
    {finish : Except Exception β → Option (Except Exception α)} {wait : Option (Wait × (Term → Result β))}
    {loop loop' : Loop β} (loops : LoopBelow loop loop') :
    ListRel TransitionBelow (Task.handle state processId ⟨computation, finish, wait, loop⟩)
      (Task.handle state processId ⟨computation, finish, wait, loop'⟩) := by
  simp only [Task.handle]
  split
  · exact .nil
  · generalize State.handle .. = handled
    obtain ⟨handled, resumed, exits⟩ := handled
    rcases exits with _ | reason
    · rcases resumed with _ | value <;> rcases wait with _ | ⟨_, next⟩ <;> exact .cons (proceed loops) .nil
    · exact .cons ⟨rfl, rfl, .nil, rfl, rfl⟩ .nil

private theorem choices_same {α β : Type} (state : State) (processId : PID) {computation : Result β}
    {finish : Except Exception β → Option (Except Exception α)} {wait : Option (Wait × (Term → Result β))}
    {loop loop' : Loop β} (loops : LoopBelow loop loop') :
    ListRel TransitionBelow (Task.choices state processId ⟨computation, finish, wait, loop⟩)
      (Task.choices state processId ⟨computation, finish, wait, loop'⟩) := by
  rcases wait with _ | ⟨_ | _ | _ | domain, next⟩ <;> try exact .nil
  simp only [Task.choices, Kernel.map_eq]
  exact ListRel.map_self fun _ _ => proceed loops

/-- A process waiting forever handles signals as any process ending alike does. -/
private theorem handle_idle_below {α β : Type} (state : State) (processId : PID)
    {finish : Except Exception β → Option (Except Exception α)} {loop loop' : Loop β}
    {wait wait' : Option (Wait × (Term → Result β))} {computation' : Result β}
    (waits : wait = none ∨ wait = some (.choose [], fun _ => .error .exhausted)) :
    ListRel TransitionBelow (Task.handle state processId ⟨Loop.idle, finish, wait, loop⟩)
      (Task.handle state processId ⟨computation', finish, wait', loop'⟩) := by
  simp only [Task.handle]
  split
  · exact .nil
  · rename_i entry rest _
    have idle : Option.map (·.1) wait = none ∨ Option.map (·.1) wait = some (.choose []) := by
      rcases waits with rfl | rfl <;> simp
    obtain ⟨same, exits⟩ := handle_waiting
      (state.set processId { state.process processId with queue := rest }) processId
      (Option.map (·.1) wait) (Option.map (·.1) wait') entry
    have resumed := handle_idle (state.set processId { state.process processId with queue := rest }) processId
      idle entry
    generalize State.handle _ _ (Option.map (·.1) wait) entry = handled at same exits resumed
    generalize State.handle _ _ (Option.map (·.1) wait') entry = handled' at same exits
    obtain ⟨handled, resumedX, exitsX⟩ := handled
    obtain ⟨handled', resumed', exits'⟩ := handled'
    simp only at same exits resumed
    subst same exits resumed
    rcases exitsX with _ | reason
    · have tasks : TasksBelow [(processId, (⟨Loop.idle, finish, wait, loop⟩ : Task α))]
          [(processId, (⟨computation', finish, wait', loop'⟩ : Task α))] := .cons ⟨rfl, .idle waits⟩ .nil
      rcases resumed' with _ | value
      · exact .cons ⟨rfl, rfl, tasks, rfl, rfl⟩ .nil
      · rcases wait' with _ | ⟨_, next⟩
        · exact .cons ⟨rfl, rfl, tasks, rfl, rfl⟩ .nil
        · exact .cons ⟨rfl, rfl, .cons ⟨rfl, .idle waits⟩ .nil, rfl, rfl⟩ .nil
    · exact .cons ⟨rfl, rfl, .nil, rfl, rfl⟩ .nil

/-- Each step of a process below another is a step of the other, or the
process waiting forever starting to wait, which changes nothing but the process
itself. -/
theorem TaskBelow.transitions {α : Type} {task task' : Task α} (below : TaskBelow task task') (state : State)
    (processId : PID) {transition : Transition α} (mem : transition ∈ task.transitions state processId) :
    (∃ transition' ∈ task'.transitions state processId, TransitionBelow transition transition') ∨
    (transition.state = state ∧ transition.finished = none ∧ transition.exhausted = false ∧
      TasksBelow transition.tasks [(processId, task')]) := by
  cases below with
  | same loops =>
    refine .inl (ListRel.mem ?_ _ mem)
    simp only [Task.transitions, Kernel.append_eq]
    exact ((own_same state processId loops).append (handle_same state processId loops)).append
      (choices_same state processId loops)
  | idle waits =>
    simp only [Task.transitions, Kernel.append_eq, List.mem_append] at mem
    rcases mem with (own | handled) | chosen
    · rcases waits with rfl | rfl
      · simp only [Task.own, Loop.idle, State.request, List.mem_singleton] at own
        subst own
        exact .inr ⟨rfl, rfl, rfl, .cons ⟨rfl, .idle (.inr rfl)⟩ .nil⟩
      · simp [Task.own] at own
    · refine .inl ?_
      obtain ⟨transition', mem', below⟩ := ListRel.mem (handle_idle_below state processId waits) _ handled
      exact ⟨transition', by simp only [Task.transitions, Kernel.append_eq, List.mem_append]; exact .inl (.inr mem'),
        below⟩
    · rcases waits with rfl | rfl <;> simp [Task.choices, Kernel.map_eq] at chosen

/-! ### Configurations -/

/-- A process below another unparks only if the other does. -/
theorem TaskBelow.unparks {α : Type} {task task' : Task α} (below : TaskBelow task task') (state : State)
    (processId : PID) (unparks : task.unparks state processId = true) : task'.unparks state processId = true := by
  cases below with
  | @same β computation finish wait loop loop' _ =>
    have : ∀ loop : Loop β, Task.unparks state processId (⟨computation, finish, wait, loop⟩ : Task α) =
        Task.unparks state processId (⟨computation, finish, wait, .top⟩ : Task α) := by
      intro _
      unfold Task.unparks
      rcases wait with _ | ⟨_ | _ | _ | _, _⟩ <;> (try cases computation) <;> rfl
    rw [this] at unparks ⊢
    exact unparks
  | idle waits =>
    rcases waits with rfl | rfl <;>
      simp [Task.unparks, Loop.idle, Request.observesParked] at unparks

private theorem apply_below {α : Type} {transition transition' : Transition α}
    (below : TransitionBelow transition transition') {before after before' after' : List (PID × Task α)}
    (befores : TasksBelow before before') (afters : TasksBelow after after') (finished : Option (Except Exception α)) :
    ConfigBelow (transition.apply before after finished false) (transition'.apply before' after' finished false) := by
  obtain ⟨-, state, tasks, finishes, exhausts⟩ := below
  simp only [Transition.apply, exhausts, state, finishes]
  split
  · exact ⟨rfl, .nil, rfl, rfl⟩
  · simp only [Kernel.append_eq]
    exact ⟨rfl, (befores.append tasks).append afters, rfl, rfl⟩

theorem ConfigBelow.running {α : Type} {state : State} {tasks tasks' : List (PID × Task α)}
    {finished : Option (Except Exception α)} {exhausted : Bool} (below : TasksBelow tasks tasks') :
    ConfigBelow (.running state tasks finished exhausted) (.running state tasks' finished exhausted) :=
  ⟨rfl, below, rfl, rfl⟩

/-- Each step of a configuration below another is a step of the other, or a
an idle process starting to wait, which the other is still above. -/
theorem ConfigBelow.step {α : Type} {config config' next : Config α} {event : Event}
    (below : ConfigBelow config config')
    (normalized : ∀ state tasks finished, config = .running state tasks finished false → state.normalize = state)
    (step : Step config event next) :
    (∃ next', Step config' event next' ∧ ConfigBelow next next') ∨ ConfigBelow next config' := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩
  · cases below
  rcases config' with _ | ⟨state', tasks', finished', exhausted'⟩
  · cases below
  obtain ⟨h₁, tasksBelow, h₂, h₃⟩ := below
  subst state' finished' exhausted'
  cases exhausted
  case true => simp [Step, Config.successors] at step
  have normal := normalized state tasks finished rfl
  simp only [Step, Config.successors, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
    List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap, Prod.exists, Option.mem_toList] at step ⊢
  rcases step with (((⟨before, processId, task, after, inside, transition, possible, same⟩ |
    ⟨processId, process, recorded, phased⟩) | ⟨processId, task, inside, unparked⟩) | ⟨timer, fires, fired⟩) |
    ⟨update, staged, same⟩
  · simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    obtain ⟨⟨before', ⟨processId', task'⟩, after'⟩, inside', befores, ⟨same, tasked⟩, afters⟩ :=
      ListRel.mem (ListRel.splits tasksBelow) _ inside
    simp only at same tasked befores afters inside'
    subst same
    rcases tasked.transitions state processId possible with ⟨transition', possible', transitioned⟩ | stays
    · refine .inl ⟨_, .inl (.inl (.inl (.inl ⟨before', processId, task', after', inside', transition', possible',
        by rw [transitioned.1]⟩))), apply_below transitioned befores afters finished⟩
    · obtain ⟨state₁, finished₁, exhausted₁, stayed⟩ := stays
      refine .inr ?_
      rw [eq_of_mem_splits inside']
      simp only [Transition.apply, exhausted₁, state₁, finished₁, normal, Kernel.append_eq, Option.orElse,
        Bool.false_eq_true, ↓reduceIte]
      rw [show before' ++ (processId, task') :: after' = before' ++ [(processId, task')] ++ after' by simp]
      exact ⟨rfl, (befores.append stayed).append afters, rfl, rfl⟩
  · obtain ⟨phase, phases, same⟩ := phased
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact .inl ⟨_, .inl (.inl (.inl (.inr ⟨processId, process, recorded, phase, phases, rfl⟩))),
      .running tasksBelow⟩
  · split at unparked
    · rename_i unparks
      obtain ⟨parked, isParked, same⟩ := Option.map_eq_some_iff.mp unparked
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      obtain ⟨⟨processId', task'⟩, inside', same, tasked⟩ := ListRel.mem tasksBelow _ inside
      simp only at same tasked
      subst same
      refine .inl ⟨_, .inl (.inl (.inr ⟨processId, task', inside', ?_⟩)), .running tasksBelow⟩
      simp only [tasked.unparks state processId unparks, isParked, ↓reduceIte, Option.map_some]
    · cases unparked
  · simp only [Prod.mk.injEq] at fired
    obtain ⟨rfl, rfl⟩ := fired
    exact .inl ⟨_, .inl (.inr ⟨timer, fires, rfl⟩), .running tasksBelow⟩
  · simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact .inl ⟨_, .inr ⟨update, staged, rfl⟩, .running tasksBelow⟩

/-- Every configuration a run from a configuration below another reaches is below one the other
reaches, as long as the configurations of the run are normalized, which an
invariant `holds` of them gives. -/
theorem ConfigBelow.run {α : Type} {holds : Config α → Prop}
    (steps : ∀ {config next : Config α} {event : Event}, holds config → Step config event next → holds next)
    (normalized : ∀ {state tasks finished}, holds (.running state tasks finished false) → state.normalize = state) :
    ∀ {first last : Config α} {events : List Event}, Run first events last → holds first →
      ∀ {first' : Config α}, ConfigBelow first first' →
      ∃ events' last', Run first' events' last' ∧ ConfigBelow last last'
  | _, _, _, .refl, _, _, below => ⟨[], _, .refl, below⟩
  | _, _, _, .step step rest, holding, _, below =>
    match below.step (fun _ _ _ same => by subst same; exact normalized holding) step with
    | .inl ⟨_, step', below'⟩ =>
      let ⟨events', last', run', below''⟩ := ConfigBelow.run steps normalized rest (steps holding step) below'
      ⟨_, last', .step step' run', below''⟩
    | .inr below' => ConfigBelow.run steps normalized rest (steps holding step) below'

end Lynx.Concurrent
