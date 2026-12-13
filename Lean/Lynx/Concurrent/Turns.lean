module

public import Lynx.Concurrent.Rename

/-! Configurations that differ by the turns their loops have left. A loop's
turns never see how many are left (`Loop.continue`), so a configuration whose
loops have turns left whenever the other's do takes the steps of the other,
until a loop runs out, which then waits forever (`Loop.idle`) while the other
takes its turn. The one step the other does not match is the idle process
starting to wait for a choice from no values, which changes nothing else.

After a step, the turns left compare as `Counts.Steps` says: in no particular
way, or, when the other's loops had more turns left than some slack, with one
less. The closure search for laws over any number of turns rebuilds the
configurations it explores from keys whose loops have `Canonical.turnsLeft`
turns left, and follows far fewer steps from each, whatever turns a run of the
law has left. -/

public section

namespace Lynx.Concurrent

/-- How the turns two loops have left compare. -/
abbrev Counts := Nat → Nat → Prop

/-- The second loop has turns left whenever the first does. -/
abbrev Counts.positive : Counts := fun remaining remaining' => 0 < remaining → 0 < remaining'

/-- Any turns left. -/
abbrev Counts.any : Counts := fun _ _ => True

/-- The second loop has as many turns left as the first, or more than `n`:
after up to `n` turns taken alike, it still has turns left whenever the first
does. -/
abbrev Counts.slack (n : Nat) : Counts := fun remaining remaining' => remaining ≠ remaining' → n < remaining'

/-- How turns left compare after a step, `after`, given how they compared
before: the second loop had turns left whenever the first did, and taking a
turn alike, or none, keeps them compared by `after`. -/
structure Counts.Steps (before after : Counts) : Prop where
  positive : ∀ {remaining remaining'}, before remaining remaining' → 0 < remaining → 0 < remaining'
  weaker : ∀ {remaining remaining'}, before remaining remaining' → after remaining remaining'
  turn : ∀ {remaining remaining'}, before (remaining + 1) (remaining' + 1) → after remaining remaining'

theorem Counts.Steps.anyAfter : Counts.Steps .positive .any := ⟨id, fun _ => trivial, fun _ => trivial⟩

theorem Counts.Steps.slack (n : Nat) : Counts.Steps (.slack (n + 1)) (.slack n) where
  positive := by
    intro r r' related positive
    by_cases same : r = r'
    · subst same; exact positive
    · have := related same; omega
  weaker := by intro r r' related differ; have := related differ; omega
  turn := by intro r r' related differ; have := related (by omega); omega

theorem Counts.slack_positive {n remaining remaining' : Nat} (related : Counts.slack n remaining remaining') :
    Counts.positive remaining remaining' := by
  intro positive
  by_cases same : remaining = remaining'
  · subst same; exact positive
  · have := related same; omega

/-- Loops alike, but for their turns left, which compare by `counts`. Loops of
processes spawned inside a turn keep their counts, which keys do not erase. -/
inductive LoopBelow (counts : Counts) {β : Type} : Loop β → Loop β → Prop
  | top (chosen chosen' : Option Nat) (le : ∀ fuel, counts (chosen.getD fuel) (chosen'.getD fuel)) :
      LoopBelow counts (.top chosen) (.top chosen')
  | turns {remaining remaining' : Nat} (body : Term → Result β) (le : counts remaining remaining') :
      LoopBelow counts (.turns remaining body) (.turns remaining' body)
  | withinNone : LoopBelow counts (.within none) (.within none)
  | withinSome (remaining : Nat) : LoopBelow counts (.within (some remaining)) (.within (some remaining))

/-- Processes alike but for their loops' turns left, compared by `counts`, or
the first waiting forever for a choice from no values, as a loop out of turns
does (`Loop.idle`), where the second took that turn and goes on, with any
computation, waiting for nothing or for a choice from no values, as it took no
other step since. The second ends by a signal
as the first would, with the same result, and its own steps are never needed to
match the first's. -/
inductive TaskBelow (counts : Counts) {α : Type} : Task α → Task α → Prop
  | same {β : Type} {computation : Result β} {finish : Except Exception β → Option (Except Exception α)}
      {wait : Option (Wait × (Term → Result β))} {loop loop' : Loop β} (loops : LoopBelow counts loop loop') :
      TaskBelow counts ⟨computation, finish, wait, loop⟩ ⟨computation, finish, wait, loop'⟩
  | idle {β : Type} {finish : Except Exception β → Option (Except Exception α)} {loop loop' : Loop β}
      {next : Term → Result β} {wait wait' : Option (Wait × (Term → Result β))} {computation' : Result β}
      (waits : wait = none ∨ wait = some (.choose [], next)) (spent : loop.spent = true → loop'.spent = true)
      (fresh : wait' = none ∨ ∃ next', wait' = some (.choose [], next')) :
      TaskBelow counts ⟨.request (.choose []) next, finish, wait, loop⟩ ⟨computation', finish, wait', loop'⟩

/-- Processes alike, in order, each below the other's. -/
abbrev TasksBelow (counts : Counts) {α : Type} (tasks tasks' : List (PID × Task α)) : Prop :=
  ListRel (fun entry entry' => entry.1 = entry'.1 ∧ TaskBelow counts entry.2 entry'.2) tasks tasks'

/-- Running configurations alike, but for their loops' turns left. -/
def ConfigBelow (counts : Counts) {α : Type} : Config α → Config α → Prop
  | .running state tasks finished exhausted, .running state' tasks' finished' exhausted' =>
      state' = state ∧ TasksBelow counts tasks tasks' ∧ finished' = finished ∧ exhausted' = exhausted
  | _, _ => False

theorem LoopBelow.le_refl {β : Type} : (loop : Loop β) →
    LoopBelow (fun remaining remaining' => remaining ≤ remaining') loop loop
  | .top chosen => .top chosen chosen fun _ => Nat.le_refl _
  | .turns _ body => .turns body (Nat.le_refl _)
  | .within none => .withinNone
  | .within (some remaining) => .withinSome remaining

theorem LoopBelow.mono {counts counts' : Counts} {β : Type} {loop loop' : Loop β}
    (weaker : ∀ {remaining remaining'}, counts remaining remaining' → counts' remaining remaining') :
    LoopBelow counts loop loop' → LoopBelow counts' loop loop'
  | .top chosen chosen' le => .top chosen chosen' fun fuel => weaker (le fuel)
  | .turns body le => .turns body (weaker le)
  | .withinNone => .withinNone
  | .withinSome remaining => .withinSome remaining

theorem LoopBelow.any {counts : Counts} {β : Type} {loop loop' : Loop β} :
    LoopBelow counts loop loop' → LoopBelow .any loop loop' :=
  LoopBelow.mono fun _ => trivial

theorem TaskBelow.mono {counts counts' : Counts} {α : Type} {task task' : Task α}
    (weaker : ∀ {remaining remaining'}, counts remaining remaining' → counts' remaining remaining') :
    TaskBelow counts task task' → TaskBelow counts' task task'
  | .same loops => .same (loops.mono weaker)
  | .idle waits spent fresh => .idle waits spent fresh

theorem TaskBelow.any {counts : Counts} {α : Type} {task task' : Task α} :
    TaskBelow counts task task' → TaskBelow .any task task' :=
  TaskBelow.mono fun _ => trivial

/-- A process below another takes its last turn, spawned in a turn, only if
the other does. -/
theorem LoopBelow.spent {counts : Counts} {β : Type} {loop loop' : Loop β} (below : LoopBelow counts loop loop')
    (spent : loop.spent = true) : loop'.spent = true := by
  cases below <;> first | exact spent | simp [Loop.spent] at spent

theorem TaskBelow.spent {counts : Counts} {α : Type} {task task' : Task α} (below : TaskBelow counts task task')
    (spent : task.loop.spent = true) : task'.loop.spent = true := by
  cases below with
  | same loops => exact loops.spent spent
  | idle _ spents _ => exact spents spent

theorem TasksBelow.mono {counts counts' : Counts} {α : Type} {tasks tasks' : List (PID × Task α)}
    (weaker : ∀ {remaining remaining'}, counts remaining remaining' → counts' remaining remaining')
    (below : TasksBelow counts tasks tasks') : TasksBelow counts' tasks tasks' := by
  induction below with
  | nil => exact .nil
  | cons head _ ih => exact .cons ⟨head.1, head.2.mono weaker⟩ ih

theorem TasksBelow.any {counts : Counts} {α : Type} {tasks tasks' : List (PID × Task α)}
    (below : TasksBelow counts tasks tasks') : TasksBelow .any tasks tasks' :=
  below.mono fun _ => trivial

/-! ### Loops -/

/-- A loop with turns left whenever the other has continues alike, or the
other one runs out, waiting forever (`Loop.idle`) where it takes a turn. -/
theorem LoopBelow.continue {counts counts' : Counts} {β : Type} {loop loop' : Loop β}
    (below : LoopBelow counts loop loop') (steps : Counts.Steps counts counts')
    (query : Request) (next : Term → Result β) (value : Term) :
    ((loop.continue query next value).1 = (loop'.continue query next value).1 ∧
      LoopBelow counts' (loop.continue query next value).2 (loop'.continue query next value).2) ∨
    (∃ fuel argument, query = .iterate fuel argument ∧ (loop.continue query next value).1 = Loop.idle) := by
  cases query
  case iterate fuel argument =>
    cases below with
    | top chosen chosen' le => exact .inl ⟨rfl, by simp only [Loop.continue]; exact .turns _ (steps.weaker (le fuel))⟩
    | turns body le =>
      rename_i remaining remaining'
      cases remaining with
      | zero => exact .inr ⟨fuel, argument, rfl, rfl⟩
      | succ remaining =>
        cases remaining' with
        | zero => exact absurd (steps.positive le (Nat.succ_pos _)) (Nat.lt_irrefl _)
        | succ remaining' => exact .inl ⟨rfl, .turns _ (steps.turn le)⟩
    | withinNone => exact .inl ⟨rfl, .withinSome _⟩
    | withinSome remaining =>
      cases remaining with
      | zero => exact .inr ⟨fuel, argument, rfl, rfl⟩
      | succ remaining => exact .inl ⟨rfl, .withinSome _⟩
  all_goals exact .inl ⟨rfl, below.mono steps.weaker⟩

/-- A loop continued, below another, takes its last turn in another's turn
only if the other does. -/
theorem LoopBelow.continue_spent {counts : Counts} {β : Type} {loop loop' : Loop β} (below : LoopBelow counts loop loop')
    (query : Request) (next : Term → Result β) (value : Term) :
    (loop.continue query next value).2.spent = true → (loop'.continue query next value).2.spent = true := by
  intro spent
  cases query
  case iterate fuel argument =>
    cases below with
    | top => simp [Loop.continue, Loop.spent] at spent
    | turns body le =>
      rename_i remaining remaining'
      cases remaining <;> simp [Loop.continue, Loop.spent] at spent
    | withinNone => exact spent
    | withinSome remaining => exact spent
  all_goals simp only [Loop.continue] at spent ⊢; exact below.spent spent

/-- A spawned child's loop is alike. -/
theorem LoopBelow.child {counts counts' : Counts} {β : Type} {loop loop' : Loop β}
    (below : LoopBelow counts loop loop') (weaker : ∀ {remaining remaining'}, counts remaining remaining' →
      counts' remaining remaining') : LoopBelow counts' loop.child loop'.child := by
  cases below with
  | top chosen chosen' le => exact .top chosen chosen' fun fuel => weaker (le fuel)
  | _ => exact .withinNone

/-! ### Processes -/

/-- Transitions alike, but for their processes' turns left. -/
def TransitionBelow (counts : Counts) {α : Type} (transition transition' : Transition α) : Prop :=
  transition'.event = transition.event ∧ transition'.state = transition.state ∧
    TasksBelow counts transition.tasks transition'.tasks ∧ transition'.finished = transition.finished ∧
    transition'.exhausted = transition.exhausted

theorem LoopBelow.refl {β : Type} : (loop : Loop β) → LoopBelow .any loop loop
  | .top chosen => .top chosen chosen fun _ => trivial
  | .turns _ body => .turns body trivial
  | .within none => .withinNone
  | .within (some remaining) => .withinSome remaining

theorem TaskBelow.refl {α : Type} : (task : Task α) → TaskBelow .any task task
  | ⟨_, _, _, loop⟩ => .same (LoopBelow.refl loop)

/-- A process continuing alike, with loops alike. -/
private theorem proceed {counts : Counts} {α β : Type} {event : Event} {state : State} {processId : PID} {computation : Result β}
    {finish : Except Exception β → Option (Except Exception α)} {wait : Option (Wait × (Term → Result β))}
    {loop loop' : Loop β} (loops : LoopBelow counts loop loop') :
    TransitionBelow counts { event, state, tasks := [(processId, ⟨computation, finish, wait, loop⟩)] }
      { event, state, tasks := [(processId, ⟨computation, finish, wait, loop'⟩)] } :=
  ⟨rfl, rfl, .cons ⟨rfl, .same loops⟩ .nil, rfl, rfl⟩

private theorem own_same {counts counts' : Counts} {α β : Type} (state : State) (processId : PID) {computation : Result β}
    {finish : Except Exception β → Option (Except Exception α)} {wait : Option (Wait × (Term → Result β))}
    {loop loop' : Loop β} (loops : LoopBelow counts loop loop') (steps : Counts.Steps counts counts') :
    ListRel (TransitionBelow counts') (Task.own state processId ⟨computation, finish, wait, loop⟩)
      (Task.own state processId ⟨computation, finish, wait, loop'⟩) := by
  cases wait with
  | some => exact .nil
  | none =>
  cases computation with
  | error exception => cases exception <;> exact .cons ⟨rfl, rfl, .nil, rfl, rfl⟩ .nil
  | ok => exact .cons ⟨rfl, rfl, .nil, rfl, rfl⟩ .nil
  | schedule options child next =>
    exact .cons ⟨rfl, rfl, .cons ⟨rfl, .same (loops.mono steps.weaker)⟩
      (.cons ⟨rfl, .same (loops.child steps.weaker)⟩ .nil), rfl, rfl⟩ .nil
  | request query next =>
    simp only [Task.own]
    split
    · rcases loops.continue steps query next ‹_› with ⟨same, loops⟩ | ⟨fuel, argument, rfl, idle⟩
      · rw [same]
        split
        · exact .cons (proceed loops) .nil
        · exact .cons (proceed loops) .nil
      · simp only [State.fusedSend]
        rw [idle]
        exact .cons ⟨rfl, rfl, .cons ⟨rfl, .idle (.inl rfl) (‹LoopBelow counts _ _›.continue_spent _ next _)
          (.inl rfl)⟩ .nil, rfl, rfl⟩ .nil
    all_goals first | exact .nil | exact .cons (proceed (loops.mono steps.weaker)) .nil
  | receive timeout select next =>
    simp only [Task.own]
    repeat' split
    all_goals first | exact .nil | exact .cons (proceed (loops.mono steps.weaker)) .nil
  | _ => exact .cons (proceed (loops.mono steps.weaker)) .nil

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

private theorem handle_same {counts : Counts} {α β : Type} (state : State) (processId : PID) {computation : Result β}
    {finish : Except Exception β → Option (Except Exception α)} {wait : Option (Wait × (Term → Result β))}
    {loop loop' : Loop β} (loops : LoopBelow counts loop loop') :
    ListRel (TransitionBelow counts) (Task.handle state processId ⟨computation, finish, wait, loop⟩)
      (Task.handle state processId ⟨computation, finish, wait, loop'⟩) := by
  simp only [Task.handle]
  split
  · exact .nil
  · generalize State.handle .. = handled
    obtain ⟨handled, resumed, exits⟩ := handled
    rcases exits with _ | reason
    · rcases resumed with _ | value <;> rcases wait with _ | ⟨_, next⟩ <;> exact .cons (proceed loops) .nil
    · exact .cons ⟨rfl, rfl, .nil, rfl, rfl⟩ .nil

private theorem choices_same {counts : Counts} {α β : Type} (state : State) (processId : PID) {computation : Result β}
    {finish : Except Exception β → Option (Except Exception α)} {wait : Option (Wait × (Term → Result β))}
    {loop loop' : Loop β} (loops : LoopBelow counts loop loop') :
    ListRel (TransitionBelow counts) (Task.choices state processId ⟨computation, finish, wait, loop⟩)
      (Task.choices state processId ⟨computation, finish, wait, loop'⟩) := by
  rcases wait with _ | ⟨_ | _ | _ | domain, next⟩ <;> try exact .nil
  simp only [Task.choices, Kernel.map_eq]
  exact ListRel.map_self fun _ _ => proceed loops

/-- A process waiting forever handles signals as any process ending alike does. -/
private theorem handle_idle_below {counts : Counts} {α β : Type} (state : State) (processId : PID)
    {finish : Except Exception β → Option (Except Exception α)} {loop loop' : Loop β}
    {wait wait' : Option (Wait × (Term → Result β))} {computation' : Result β}
    {next : Term → Result β} (waits : wait = none ∨ wait = some (.choose [], next))
    (spent : loop.spent = true → loop'.spent = true) (fresh : wait' = none ∨ ∃ next', wait' = some (.choose [], next')) :
    ListRel (TransitionBelow counts) (Task.handle state processId ⟨.request (.choose []) next, finish, wait, loop⟩)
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
    · have tasks : TasksBelow counts [(processId, (⟨.request (.choose []) next, finish, wait, loop⟩ : Task α))]
          [(processId, (⟨computation', finish, wait', loop'⟩ : Task α))] := .cons ⟨rfl, .idle waits spent fresh⟩ .nil
      rcases resumed' with _ | value
      · exact .cons ⟨rfl, rfl, tasks, rfl, rfl⟩ .nil
      · rcases wait' with _ | ⟨_, next⟩
        · exact .cons ⟨rfl, rfl, tasks, rfl, rfl⟩ .nil
        · exact .cons ⟨rfl, rfl, .cons ⟨rfl, .idle waits spent (.inl rfl)⟩ .nil, rfl, rfl⟩ .nil
    · exact .cons ⟨rfl, rfl, .nil, rfl, rfl⟩ .nil

/-- Each step of a process below another is a step of the other, or the
process waiting forever starting to wait, which changes nothing but the process
itself. -/
theorem TaskBelow.transitions {counts counts' : Counts} {α : Type} {task task' : Task α}
    (below : TaskBelow counts task task') (steps : Counts.Steps counts counts') (state : State)
    (processId : PID) {transition : Transition α} (mem : transition ∈ task.transitions state processId) :
    (∃ transition' ∈ task'.transitions state processId, TransitionBelow counts' transition transition') ∨
    (transition.state = state ∧ transition.finished = none ∧ transition.exhausted = false ∧
      TasksBelow counts transition.tasks [(processId, task')]) := by
  cases below with
  | same loops =>
    refine .inl (ListRel.mem ?_ _ mem)
    simp only [Task.transitions, Kernel.append_eq]
    exact ((own_same state processId loops steps).append (handle_same state processId (loops.mono steps.weaker))).append
      (choices_same state processId (loops.mono steps.weaker))
  | idle waits spent fresh =>
    simp only [Task.transitions, Kernel.append_eq, List.mem_append] at mem
    rcases mem with (own | handled) | chosen
    · rcases waits with rfl | rfl
      · simp only [Task.own, State.request, List.mem_singleton] at own
        subst own
        exact .inr ⟨rfl, rfl, rfl, .cons ⟨rfl, .idle (.inr rfl) spent fresh⟩ .nil⟩
      · simp [Task.own] at own
    · refine .inl ?_
      obtain ⟨transition', mem', below⟩ := ListRel.mem (handle_idle_below state processId waits spent fresh) _ handled
      exact ⟨transition', by simp only [Task.transitions, Kernel.append_eq, List.mem_append]; exact .inl (.inr mem'),
        below⟩
    · rcases waits with rfl | rfl <;> simp [Task.choices, Kernel.map_eq] at chosen

/-! ### Configurations -/

/-- Whether a process may send the monitor signal it parked does not read its loop. -/
private theorem Task.unparks_loop {α β : Type} {state : State} {processId : PID} {computation : Result β}
    {finish : Except Exception β → Option (Except Exception α)} {wait : Option (Wait × (Term → Result β))}
    (loop loop' : Loop β) :
    Task.unparks state processId (⟨computation, finish, wait, loop⟩ : Task α) =
      Task.unparks state processId (⟨computation, finish, wait, loop'⟩ : Task α) := by
  unfold Task.unparks
  rcases wait with _ | ⟨_ | _ | _ | _, _⟩ <;> (try cases computation) <;> rfl

/-- A process below another unparks only if the other does. -/
theorem TaskBelow.unparks {counts : Counts} {α : Type} {task task' : Task α} (below : TaskBelow counts task task') (state : State)
    (processId : PID) (unparks : task.unparks state processId = true) : task'.unparks state processId = true := by
  cases below with
  | same => exact (Task.unparks_loop _ _).trans unparks
  | idle waits =>
    rcases waits with rfl | rfl <;>
      simp [Task.unparks, Request.observesParked] at unparks

private theorem apply_below {counts : Counts} {α : Type} {transition transition' : Transition α}
    (below : TransitionBelow counts transition transition') {before after before' after' : List (PID × Task α)}
    (befores : TasksBelow counts before before') (afters : TasksBelow counts after after')
    (finished : Option (Except Exception α)) :
    ConfigBelow counts (transition.apply before after finished false) (transition'.apply before' after' finished false) := by
  obtain ⟨-, state, tasks, finishes, exhausts⟩ := below
  simp only [Transition.apply, exhausts, state, finishes]
  split
  · exact ⟨rfl, .nil, rfl, rfl⟩
  · simp only [Kernel.append_eq]
    exact ⟨rfl, (befores.append tasks).append afters, rfl, rfl⟩

theorem ConfigBelow.running {counts : Counts} {α : Type} {state : State} {tasks tasks' : List (PID × Task α)}
    {finished : Option (Except Exception α)} {exhausted : Bool} (below : TasksBelow counts tasks tasks') :
    ConfigBelow counts (.running state tasks finished exhausted) (.running state tasks' finished exhausted) :=
  ⟨rfl, below, rfl, rfl⟩

/-- Each step of a configuration below another is a step of the other, or a
an idle process starting to wait, which the other is still above. -/
theorem ConfigBelow.step {α : Type} {config config' next : Config α} {event : Event}
    (below : ConfigBelow .positive config config')
    (normalized : ∀ state tasks finished, config = .running state tasks finished false → state.normalize = state)
    (step : Step config event next) :
    (∃ next', Step config' event next' ∧ ConfigBelow .any next next') ∨ ConfigBelow .any next config' := by
  have steps := Counts.Steps.anyAfter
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
    rcases tasked.transitions steps state processId possible with ⟨transition', possible', transitioned⟩ | stays
    · refine .inl ⟨_, .inl (.inl (.inl (.inl ⟨before', processId, task', after', inside', transition', possible',
        by rw [transitioned.1]⟩))), apply_below transitioned (TasksBelow.any befores) (TasksBelow.any afters) finished⟩
    · obtain ⟨state₁, finished₁, exhausted₁, stayed⟩ := stays
      refine .inr ?_
      rw [eq_of_mem_splits inside']
      simp only [Transition.apply, exhausted₁, state₁, finished₁, normal, Kernel.append_eq, Option.orElse,
        Bool.false_eq_true, ↓reduceIte]
      rw [show before' ++ (processId, task') :: after' = before' ++ [(processId, task')] ++ after' by simp]
      exact ⟨rfl, ((TasksBelow.any befores).append stayed.any).append (TasksBelow.any afters), rfl, rfl⟩
  · obtain ⟨phase, phases, same⟩ := phased
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact .inl ⟨_, .inl (.inl (.inl (.inr ⟨processId, process, recorded, phase, phases, rfl⟩))),
      .running (TasksBelow.any tasksBelow)⟩
  · split at unparked
    · rename_i unparks
      obtain ⟨parked, isParked, same⟩ := Option.map_eq_some_iff.mp unparked
      simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      obtain ⟨⟨processId', task'⟩, inside', same, tasked⟩ := ListRel.mem tasksBelow _ inside
      simp only at same tasked
      subst same
      refine .inl ⟨_, .inl (.inl (.inr ⟨processId, task', inside', ?_⟩)), .running (TasksBelow.any tasksBelow)⟩
      simp only [tasked.unparks state processId unparks, isParked, ↓reduceIte, Option.map_some]
    · cases unparked
  · simp only [Prod.mk.injEq] at fired
    obtain ⟨rfl, rfl⟩ := fired
    exact .inl ⟨_, .inl (.inr ⟨timer, fires, rfl⟩), .running (TasksBelow.any tasksBelow)⟩
  · simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact .inl ⟨_, .inr ⟨update, staged, rfl⟩, .running (TasksBelow.any tasksBelow)⟩

/-! ### Steps of the configuration above -/

/-- A process below another that does not wait forever can step whenever the
other can, and unparks or steps whenever the other unparks. -/
theorem TaskBelow.back {α : Type} {task task' : Task α} (below : TaskBelow .positive task task')
    (busy : task.idle = false) (state : State) (processId : PID) :
    ((∃ transition', transition' ∈ task'.transitions state processId) →
      ∃ transition, transition ∈ task.transitions state processId) ∧
    (task'.unparks state processId = true → task.unparks state processId = true ∨
      ∃ transition, transition ∈ task.transitions state processId) := by
  cases below with
  | @same β computation finish wait loop loop' loops =>
    refine ⟨fun ⟨transition', possible'⟩ => ?_, fun unparks => .inl ?_⟩
    · have related : ListRel (TransitionBelow .any) (Task.transitions state processId ⟨computation, finish, wait, loop⟩)
          (Task.transitions state processId ⟨computation, finish, wait, loop'⟩) := by
        simp only [Task.transitions, Kernel.append_eq]
        exact ((own_same state processId loops .anyAfter).append (handle_same state processId loops.any)).append
          (choices_same state processId loops.any)
      obtain ⟨transition, possible, -⟩ := ListRel.mem' related _ possible'
      exact ⟨transition, possible⟩
    · exact (Task.unparks_loop _ _).trans unparks
  | @idle β finish loop loop' next wait wait' computation' waits spent =>
    rcases waits with rfl | rfl
    · have possible : ∃ transition, transition ∈ Task.transitions state processId
          (⟨.request (.choose []) next, finish, none, loop⟩ : Task α) := by
        have owns : Task.own state processId (⟨.request (.choose []) next, finish, none, loop⟩ : Task α) ≠ [] := by
          simp [Task.own, State.request]
        obtain ⟨transition, possible⟩ := List.exists_mem_of_ne_nil _ owns
        exact ⟨transition, by
          simp only [Task.transitions, Kernel.append_eq, List.mem_append]; exact .inl (.inl possible)⟩
      exact ⟨fun _ => possible, fun _ => .inr possible⟩
    · simp [Task.idle] at busy

/-- A configuration below another, none of whose processes waits forever, can
step whenever the other can. -/
theorem ConfigBelow.has_step {α : Type} {config config' next' : Config α} {event' : Event}
    (below : ConfigBelow .positive config config')
    (busy : ∀ state tasks finished, config = .running state tasks finished false → ∀ entry ∈ tasks, entry.2.idle = false)
    (step : Step config' event' next') : ∃ event next, Step config event next := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩
  · cases below
  rcases config' with _ | ⟨state', tasks', finished', exhausted'⟩
  · cases below
  obtain ⟨h₁, tasksBelow, h₂, h₃⟩ := below
  subst state' finished' exhausted'
  cases exhausted
  case true => simp [Step, Config.successors] at step
  have busy := busy state tasks finished rfl
  -- A step of one of its own processes, which the first has.
  have own : ∀ before processId task after, (before, (processId, task), after) ∈ splits tasks →
      (∃ transition, transition ∈ task.transitions state processId) →
      ∃ event next, Step (Config.running state tasks finished false) event next := by
    intro before processId task after inside ⟨transition, possible⟩
    refine ⟨transition.event, transition.apply before after finished false, ?_⟩
    simp only [Step, Config.successors, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, List.mem_append,
      List.mem_flatMap, List.mem_map, Prod.exists]
    exact .inl (.inl (.inl (.inl ⟨before, processId, task, after, inside, transition, possible, rfl⟩)))
  simp only [Step, Config.successors, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
    List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap, Prod.exists, Option.mem_toList] at step
  rcases step with (((⟨before', processId, task', after', inside', transition', possible', -⟩ |
    ⟨processId, process, recorded, phased⟩) | ⟨processId, task', inside', unparked⟩) | ⟨timer, fires, fired⟩) |
    ⟨update, staged, -⟩
  · obtain ⟨⟨before, ⟨processId₀, task⟩, after⟩, inside, -, ⟨same, tasked⟩, -⟩ :=
      ListRel.mem' (ListRel.splits tasksBelow) _ inside'
    simp only at same tasked inside
    subst same
    have idle := busy (processId₀, task) (by rw [eq_of_mem_splits inside]; simp)
    exact own before processId₀ task after inside ((tasked.back idle state processId₀).1 ⟨transition', possible'⟩)
  · obtain ⟨phase, phases, -⟩ := phased
    refine ⟨.phase processId, .running phase.normalize tasks finished false, ?_⟩
    simp only [Step, Config.successors, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
      List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap, Prod.exists]
    exact .inl (.inl (.inl (.inr ⟨processId, process, recorded, phase, phases, rfl⟩)))
  · split at unparked
    · rename_i unparks
      obtain ⟨parked, isParked, -⟩ := Option.map_eq_some_iff.mp unparked
      obtain ⟨⟨processId₀, task⟩, inside, same, tasked⟩ := ListRel.mem' tasksBelow _ inside'
      simp only at same tasked
      subst same
      have idle := busy (processId₀, task) inside
      rcases (tasked.back idle state processId₀).2 unparks with unparks | possible
      · refine ⟨.unpark processId₀, .running (state.unpark processId₀).normalize tasks finished false, ?_⟩
        simp only [Step, Config.successors, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq,
          Kernel.filterMap_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap, Prod.exists]
        refine .inl (.inl (.inr ⟨processId₀, task, inside, ?_⟩))
        simp only [unparks, isParked, ↓reduceIte, Option.map_some]
      · obtain ⟨before, after, split⟩ : ∃ before after, (before, (processId₀, task), after) ∈ splits tasks := by
          obtain ⟨before, after, same⟩ := List.append_of_mem inside
          exact ⟨before, after, same ▸ mem_splits⟩
        exact own before processId₀ task after split possible
    · cases unparked
  · refine ⟨.fire timer.reference, .running (state.fire timer).normalize tasks finished false, ?_⟩
    simp only [Step, Config.successors, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
      List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap, Prod.exists]
    exact .inl (.inr ⟨timer, fires, rfl⟩)
  · refine ⟨.commit update.owner, .running state.commit.normalize tasks finished false, ?_⟩
    simp only [Step, Config.successors, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
      List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap, Prod.exists, Option.mem_toList]
    exact .inr ⟨update, staged, rfl⟩

end Lynx.Concurrent
