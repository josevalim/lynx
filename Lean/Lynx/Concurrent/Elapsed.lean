module

public import Lynx.Concurrent
public import Lynx.Concurrent.Reduction
import Lynx.Concurrent.Termination
import Lynx.Concurrent.Frames
import Lynx.Concurrent.Forced

/-! Only canceling a timer yet to fire, asking the time it had left (`Request.cancelTimer`), reads the time elapsed (`State.elapsed`),
and it marks the state (`State.timerCanceled`). So a run for one elapsed time
that never cancels one is, step by step, a run for any other, which lets a
check evaluated for one elapsed time hold for every one. -/

namespace Lynx.Concurrent.Kernel

open Lynx

attribute [local instance high] Kernel.pidBEq

/-- Every run of a program that `check` accepts ends in an accepted
configuration. -/
public theorem check_sound {accept : Config α → Bool} {depth : Nat} {env : Environment}
    {computation : Result α} {elapsed : PID → Nat → Nat} {last : Config α} {events : List Event}
    (checked : check accept depth (.start env computation elapsed) = true)
    (run : Run (.start env computation elapsed) events last) (stuck : last.successors = []) :
    accept last = true :=
  checkSleep_sound checked run stuck

/-- The same state for another elapsed time. -/
private def State.retime (state : State) (elapsed : PID → Nat → Nat) : State := { state with elapsed }

section
variable (state : State) (elapsed : PID → Nat → Nat)

/-! What a state reads besides the elapsed time is the same. -/

@[simp] private theorem State.record_retime (processId : PID) :
    (state.retime elapsed).record processId = state.record processId := rfl

@[simp] private theorem State.process_retime (processId : PID) :
    (state.retime elapsed).process processId = state.process processId := rfl

@[simp] private theorem State.eagerLink_retime (processId target : PID) (reason : Term) :
    (state.retime elapsed).eagerLink processId target reason = state.eagerLink processId target reason := rfl

/-! Steps that keep the elapsed time. -/

private theorem State.retime_set (processId : PID) (process : ProcessState) :
    (state.retime elapsed).set processId process = (state.set processId process).retime elapsed := rfl

private theorem State.retime_remove (processId : PID) :
    (state.retime elapsed).remove processId = (state.remove processId).retime elapsed := rfl

private theorem State.retime_modify (processId : PID) (change : ProcessState → ProcessState) :
    (state.retime elapsed).modify processId change = (state.modify processId change).retime elapsed := by
  unfold State.modify
  rw [State.record_retime]
  cases state.record processId <;> rfl

private theorem State.retime_store (processId : PID) (env : Environment) :
    (state.retime elapsed).store processId env = (state.store processId env).retime elapsed :=
  State.retime_modify ..

private theorem State.retime_append (processId source : PID) (message : Term) :
    (state.retime elapsed).append processId source message = (state.append processId source message).retime elapsed :=
  State.retime_modify ..

private theorem State.retime_allocate (processId : PID) :
    (state.retime elapsed).allocate processId =
      ((state.allocate processId).1, ((state.allocate processId).2).retime elapsed) := by
  simp only [State.allocate, State.retime_modify]; rfl

private theorem State.retime_fallback (source target : PID) (signal : Signal) :
    (state.retime elapsed).fallback source target signal =
      (state.fallback source target signal).retime elapsed := by
  cases signal <;> simp only [State.fallback, State.retime_modify] <;> rfl

private theorem State.retime_enqueue (source target : PID) (signal : Signal) :
    (state.retime elapsed).enqueue source target signal =
      (state.enqueue source target signal).retime elapsed := by
  unfold State.enqueue
  rw [State.record_retime]
  cases state.record target with
  | none => exact State.retime_fallback ..
  | some process =>
    simp only
    split
    · rfl
    · exact State.retime_fallback ..

private theorem State.retime_unpark (processId : PID) :
    (state.retime elapsed).unpark processId = (state.unpark processId).retime elapsed := by
  unfold State.unpark
  rw [State.process_retime]
  split
  · rw [State.retime_modify, State.retime_enqueue]
  · rfl

private theorem State.retime_send (source target : PID) (signal : Signal) :
    (state.retime elapsed).send source target signal = (state.send source target signal).retime elapsed := by
  unfold State.send
  rw [State.process_retime]
  split
  · split
    · rw [State.retime_unpark, State.retime_enqueue]
    · exact State.retime_enqueue ..
  · exact State.retime_enqueue ..

private theorem State.retime_linkExit (processId target : PID) (reason : Term) :
    (state.retime elapsed).linkExit processId target reason =
      (state.linkExit processId target reason).retime elapsed := by
  unfold State.linkExit
  rw [State.eagerLink_retime]
  split
  · exact State.retime_modify ..
  · exact State.retime_send ..

end

/-- Folding steps that keep the elapsed time keeps it. -/
private theorem State.retime_foldl {γ : Type} (step : State → γ → State)
    (retimed : ∀ state elapsed item, step (state.retime elapsed) item = (step state item).retime elapsed)
    (elapsed : PID → Nat → Nat) (items : List γ) (state state' : State) (same : state' = state.retime elapsed) :
    Kernel.foldl step state' items = (Kernel.foldl step state items).retime elapsed := by
  subst same
  simp only [Kernel.foldl_eq]
  induction items generalizing state with
  | nil => rfl
  | cons item rest ih => simp only [List.foldl_cons, retimed, ih]

private theorem State.retime_terminate (state : State) (elapsed : PID → Nat → Nat) (processId : PID)
    (reason : Term) :
    (state.retime elapsed).terminate processId reason = (state.terminate processId reason).retime elapsed := by
  simp only [State.terminate, State.process_retime]
  refine State.retime_foldl _ (fun state elapsed target => ?_) elapsed _ _ _ rfl
  rw [State.eagerLink_retime]
  split
  · rw [State.retime_modify, State.retime_linkExit]
  · rfl

private theorem State.retime_die (state : State) (elapsed : PID → Nat → Nat) (processId : PID) (reason : Term) :
    (state.retime elapsed).die processId reason = (state.die processId reason).retime elapsed := by
  unfold State.die
  exact State.retime_modify { state with timers := Kernel.filter (·.destination != processId) state.timers }
    elapsed processId _

private theorem State.retime_stop (state : State) (elapsed : PID → Nat → Nat) (processId : PID) (reason : Term) :
    (state.retime elapsed).stop processId reason = (state.stop processId reason).retime elapsed := by
  unfold State.stop
  rw [show (state.retime elapsed).ownsTables processId = state.ownsTables processId from rfl]
  split
  · exact State.retime_die ..
  · exact State.retime_terminate ..

section
variable (state : State) (elapsed : PID → Nat → Nat)

@[simp] private theorem State.alive_retime (processId : PID) :
    (state.retime elapsed).alive processId = state.alive processId := rfl

@[simp] private theorem State.running_retime (processId : PID) :
    (state.retime elapsed).running processId = state.running processId := rfl

@[simp] private theorem State.timers_retime : (state.retime elapsed).timers = state.timers := rfl

@[simp] private theorem State.persistent_retime : (state.retime elapsed).persistent = state.persistent := rfl

@[simp] private theorem State.view_retime (processId : PID) :
    (state.retime elapsed).view processId = state.view processId := rfl

private theorem State.retime_answer (processId : PID) (entry : Entry) :
    (state.retime elapsed).answer processId entry = (state.answer processId entry).retime elapsed := by
  unfold State.answer
  split <;> first | rfl | exact State.retime_send ..

private theorem State.retime_linkPhase (processId target : PID) :
    (state.retime elapsed).linkPhase processId target =
      (state.linkPhase processId target).map (·.retime elapsed) := by
  unfold State.linkPhase
  rw [State.record_retime]
  cases state.record processId with
  | none => rfl
  | some process =>
    simp only
    split
    · split
      · rw [State.retime_set, State.retime_linkExit]; rfl
      · rfl
    · rfl

private theorem State.retime_phase (processId : PID) :
    (state.retime elapsed).phase processId = (state.phase processId).map (·.retime elapsed) := by
  unfold State.phase
  rw [State.record_retime]
  cases state.record processId with
  | none => rfl
  | some process =>
    simp only
    split
    · split
      · rfl
      · rw [State.retime_set, State.retime_send]; rfl
      · split
        · rw [State.retime_set, State.retime_answer]; rfl
        · rfl
    · split
      · rw [show (state.retime elapsed).ownsTables processId = state.ownsTables processId from rfl]
        split
        · rfl
        · rw [State.retime_terminate]; rfl
      · rfl

private theorem State.retime_releasePhase (processId : PID) (reference : List Nat) :
    (state.retime elapsed).releasePhase processId reference =
      (state.releasePhase processId reference).map (·.retime elapsed) := by
  unfold State.releasePhase
  rw [State.record_retime]
  cases state.record processId with
  | none => rfl
  | some process =>
    rw [show (state.retime elapsed).tables = state.tables from rfl]
    simp only
    split
    · simp only [Option.map_some, Option.some.injEq]
      unfold State.bequeath State.release
      simp only [show (state.retime elapsed).tables = state.tables from rfl,
        show ∀ heir, (state.retime elapsed).running heir = state.running heir from fun _ => rfl]
      repeat' split
      all_goals first | rfl | exact State.retime_send { state with tables := _ } elapsed processId _ _
    · rfl

private theorem State.retime_phases (processId : PID) :
    (state.retime elapsed).phases processId = (state.phases processId).map (·.retime elapsed) := by
  unfold State.phases
  have links : (state.retime elapsed).linkPhase processId = fun target =>
      (state.linkPhase processId target).map (·.retime elapsed) := funext (State.retime_linkPhase _ _ _)
  have releases : (state.retime elapsed).releasePhase processId = fun reference =>
      (state.releasePhase processId reference).map (·.retime elapsed) := funext (State.retime_releasePhase _ _ _)
  simp only [show (state.retime elapsed).exitLinks processId = state.exitLinks processId from rfl,
    show (state.retime elapsed).releases processId = state.releases processId from rfl,
    State.retime_phase, links, releases, Kernel.append_eq, Kernel.filterMap_eq, List.map_append, List.map_filterMap]
  congr 2
  cases state.phase processId <;> rfl

private theorem State.retime_normalize : (state.retime elapsed).normalize = state.normalize.retime elapsed := rfl

private theorem State.retime_commit : (state.retime elapsed).commit = state.commit.retime elapsed := by
  unfold State.commit
  rw [State.persistent_retime]
  cases state.persistent.staged <;> rfl

private theorem State.retime_spawnWith (processId : PID) (options : SpawnOptions) :
    (state.retime elapsed).spawnWith processId options =
      ((state.spawnWith processId options).1, (state.spawnWith processId options).2.retime elapsed) := by
  unfold State.spawnWith
  simp only [State.process_retime, State.retime_set]
  cases options.link <;> cases options.monitor <;>
    simp only [Bool.false_eq_true, ↓reduceIte, State.retime_modify, State.retime_allocate] <;> rfl

private theorem State.retime_fire (timer : Timer) :
    (state.retime elapsed).fire timer = (state.fire timer).retime elapsed := by
  unfold State.fire
  exact State.retime_enqueue { state with timers := Kernel.filter (·.reference != timer.reference) state.timers }
    elapsed clock timer.destination (.message timer.message)

end

/-- The same answer for another elapsed time. -/
private def Answer.retime (elapsed : PID → Nat → Nat) : Answer β → Answer β
  | .reply value state => .reply value (state.retime elapsed)
  | .wait awaited state => .wait awaited (state.retime elapsed)
  | .continue computation state => .continue computation (state.retime elapsed)
  | .suspended => .suspended

/-- Whether a request cancels a timer yet to fire, which replies with the time left. -/
private def requestCancelsTimer (state : State) : Request → Bool
  | .cancelTimer reference => (Kernel.find? (·.reference == reference) state.timers).isSome
  | _ => false

section
variable (state : State) (elapsed : PID → Nat → Nat)

private theorem State.retime_stage (processId : PID) (key : Term) (value : Option Term) (next : Term → Result β)
    (reply : Term) : (state.retime elapsed).stage processId key value next reply =
      (state.stage processId key value next reply).retime elapsed := by
  unfold State.stage
  rw [State.retime_unpark]
  rfl

private theorem State.retime_forgetMonitor (watcher : PID) (target : Option PID) (reference : List Nat) :
    (state.retime elapsed).forgetMonitor watcher target reference =
      (state.forgetMonitor watcher target reference).retime elapsed := by
  unfold State.forgetMonitor
  cases target with
  | none => rfl
  | some target => dsimp only; split <;> first | rfl | exact State.retime_modify (state := state) (elapsed := elapsed) _ _

private theorem State.retime_request (processId : PID) (next : Term → Result β) (query : Request)
    (quiet : requestCancelsTimer state query = false) :
    (state.retime elapsed).request processId next query =
      (state.request processId next query).retime elapsed := by
  cases query
  case cancelTimer reference =>
    simp only [requestCancelsTimer, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at quiet
    simp only [State.request, State.timers_retime, quiet]
    rfl
  case dropTimer reference =>
    simp only [State.request, State.timers_retime]
    rfl
  case dropTimerStatus reference =>
    simp only [State.request, State.timers_retime]
    rfl
  case demonitor reference flush info =>
    simp only [State.request, State.retime_modify, State.retime_forgetMonitor, State.process_retime]
    split <;> rfl
  case atomics reference op =>
    simp only [State.request, show (state.retime elapsed).atomics = state.atomics from rfl]
    split
    · split <;> rfl
    · rfl
  case ets reference op =>
    simp only [State.request, show (state.retime elapsed).tables = state.tables from rfl]
    repeat' split
    all_goals rfl
  case etsGiveAway reference target gift =>
    simp only [State.request, show (state.retime elapsed).tables = state.tables from rfl,
      show (state.retime elapsed).running target = state.running target from rfl]
    split
    · split
      · exact congrArg (Answer.reply _) (State.retime_send { state with tables := _ } elapsed processId target _)
      · rfl
    · rfl
  all_goals
    simp only [State.request, State.retime_modify, State.retime_send, State.retime_enqueue,
      State.retime_unpark, State.retime_allocate, State.retime_stage, State.process_retime,
      State.alive_retime, State.persistent_retime, State.running_retime]
    (repeat' split) <;> simp_all [Answer.retime] <;> rfl

private theorem State.retime_exitSignal (target source : PID) (reason : Term) (linked normalKills : Bool) :
    (state.retime elapsed).exitSignal target source reason linked normalKills =
      ((state.exitSignal target source reason linked normalKills).1.retime elapsed,
        (state.exitSignal target source reason linked normalKills).2) := by
  cases linked <;> cases normalKills <;>
    simp only [State.exitSignal, State.process_retime, Bool.false_and, Bool.true_and, Bool.false_eq_true,
      ↓reduceIte, Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true, State.retime_modify,
      State.retime_append] <;>
    (repeat' split) <;> simp_all <;> rfl

private theorem State.retime_handle (processId : PID) (waiting : Option Wait) (entry : Entry) :
    (state.retime elapsed).handle processId waiting entry =
      ((state.handle processId waiting entry).1.retime elapsed, (state.handle processId waiting entry).2) := by
  unfold State.handle
  simp only [State.process_retime, State.retime_exitSignal, State.retime_modify, State.retime_append,
    State.retime_send, State.down]
  (repeat' split) <;> simp_all [State.retime_send] <;> rfl

end

/-! ### Steps of processes -/

/-- The same transition for another elapsed time. -/
private def Transition.retime (elapsed : PID → Nat → Nat) (transition : Transition α) : Transition α :=
  { transition with state := transition.state.retime elapsed }

/-- Whether the next step of a process of its own cancels a timer yet to fire. -/
private def Task.cancelsTimer (state : State) : Task α → Bool
  | ⟨.request query _, _, none, _⟩ => requestCancelsTimer state query
  | _ => false

private theorem Task.retime_ended {γ : Type} (finish : Except Exception γ → Option (Except Exception α))
    (event : Event) (state : State) (elapsed : PID → Nat → Nat) (processId : PID) (reason : Term)
    (result : Except Exception γ) :
    Task.ended finish event (state.retime elapsed) processId reason result =
      (Task.ended finish event state processId reason result).retime elapsed := by
  simp only [Task.ended, State.retime_stop]; rfl

private theorem Task.retime_returned {γ : Type} (finish : Except Exception γ → Option (Except Exception α))
    (event : Event) (state : State) (elapsed : PID → Nat → Nat) (processId : PID) (reason : Term)
    (result : Except Exception γ) :
    Task.returned finish event (state.retime elapsed) processId reason result =
      (Task.returned finish event state processId reason result).retime elapsed := by
  simp only [Task.returned, Task.ended, State.retime_stop]
  rw [show (state.retime elapsed).process processId = state.process processId from rfl]
  cases (state.process processId).recorded <;> rfl

private theorem Task.retime_own (state : State) (elapsed : PID → Nat → Nat) (processId : PID) (task : Task α)
    (quiet : task.cancelsTimer state = false) :
    task.own (state.retime elapsed) processId = (task.own state processId).map (Transition.retime elapsed) := by
  obtain ⟨computation, finish, wait, loop⟩ := task
  cases wait with
  | some => rfl
  | none =>
    cases computation with
    | ok value => simp only [Task.own, Task.retime_returned, List.map_cons, List.map_nil]
    | error exception =>
      cases exception <;> simp only [Task.own, Task.retime_returned, List.map_cons, List.map_nil] <;> rfl
    | get next =>
      simp only [Task.own, List.map_cons, List.map_nil]
      rw [show (state.retime elapsed).view processId = state.view processId from rfl]
      cases next (state.view processId) <;> simp only [State.read, State.retime_store] <;> rfl
    | set updated next => simp only [Task.own, State.retime_store, List.map_cons, List.map_nil]; rfl
    | schedule options child next =>
      simp only [Task.own, State.retime_spawnWith, List.map_cons, List.map_nil]; rfl
    | send destination message next =>
      simp only [Task.own, State.retime_send, List.map_cons, List.map_nil]; rfl
    | receive timeout select next =>
      simp only [Task.own, State.view_retime, State.process_retime,
        show (state.retime elapsed).awaitedEntry processId = state.awaitedEntry processId from rfl]
      split
      · simp only [State.retime_modify, List.map_cons, List.map_nil]; rfl
      · (repeat' split) <;> first | rfl | (simp only [State.retime_unpark, List.map_cons, List.map_nil]; rfl)
    | request query next =>
      simp only [Task.cancelsTimer] at quiet
      simp only [Task.own]
      rw [State.retime_request _ _ _ _ _ quiet]
      simp only [State.fusedSend_congr (state := state.retime elapsed) (state' := state) rfl]
      cases state.request processId next query <;> try rfl
      simp only [Answer.retime]
      split <;> simp only [List.map_cons, List.map_nil, State.retime_send] <;> rfl

private theorem Task.retime_handle (state : State) (elapsed : PID → Nat → Nat) (processId : PID)
    (task : Task α) :
    task.handle (state.retime elapsed) processId = (task.handle state processId).map (Transition.retime elapsed) := by
  unfold Task.handle
  simp only [State.process_retime]
  split
  · rfl
  · rw [State.retime_set, State.retime_handle]
    generalize ((state.set processId _).handle processId _ _) = result
    obtain ⟨handled, resumed, exits⟩ := result
    cases exits with
    | some reason => simp only [Task.retime_ended, List.map_cons, List.map_nil]
    | none =>
      obtain ⟨computation, finish, wait, loop⟩ := task
      cases resumed <;> cases wait <;> rfl

private theorem Task.retime_choices (state : State) (elapsed : PID → Nat → Nat) (processId : PID)
    (task : Task α) :
    task.choices (state.retime elapsed) processId = (task.choices state processId).map (Transition.retime elapsed) := by
  obtain ⟨computation, finish, wait, loop⟩ := task
  cases wait with
  | none => simp [Task.choices]
  | some pair =>
    obtain ⟨wait, next⟩ := pair
    cases wait <;> simp [Task.choices, Kernel.map_eq, Transition.retime, Function.comp_def]

private theorem Task.retime_transitions (state : State) (elapsed : PID → Nat → Nat) (processId : PID)
    (task : Task α) (quiet : task.cancelsTimer state = false) :
    task.transitions (state.retime elapsed) processId =
      (task.transitions state processId).map (Transition.retime elapsed) := by
  simp only [Task.transitions, Kernel.append_eq, List.map_append, Task.retime_own _ _ _ _ quiet,
    Task.retime_handle, Task.retime_choices]

/-! ### Steps of configurations -/

/-- The same configuration, for another time elapsed when timers are canceled. -/
@[expose] public def Config.withElapsed (elapsed : PID → Nat → Nat) : Config α → Config α
  | .start env computation _ turns => .start env computation elapsed turns
  | .running state tasks finished exhausted => .running { state with elapsed } tasks finished exhausted

private theorem Config.withElapsed_running (state : State) (tasks : List (PID × Task α))
    (finished : Option (Except Exception α)) (exhausted : Bool) (elapsed : PID → Nat → Nat) :
    (Config.running state tasks finished exhausted).withElapsed elapsed =
      .running (state.retime elapsed) tasks finished exhausted := rfl

private theorem Transition.retime_apply (transition : Transition α) (elapsed : PID → Nat → Nat)
    (before after : List (PID × Task α)) (finished : Option (Except Exception α)) (exhausted : Bool) :
    (transition.retime elapsed).apply before after finished exhausted =
      (transition.apply before after finished exhausted).withElapsed elapsed := by
  cases exhausted' : transition.exhausted <;>
    simp only [Transition.apply, show (transition.retime elapsed).exhausted = transition.exhausted from rfl,
      exhausted', Bool.false_eq_true, ↓reduceIte] <;> rfl

private theorem flatMap_congr {items : List γ} {first second : γ → List δ}
    (same : ∀ item ∈ items, first item = second item) : items.flatMap first = items.flatMap second := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    simp only [List.flatMap_cons, same item (by simp), ih fun other mem => same other (by simp [mem])]

private theorem filterMap_congr {items : List γ} {first second : γ → Option δ}
    (same : ∀ item ∈ items, first item = second item) : items.filterMap first = items.filterMap second := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    simp only [List.filterMap_cons, same item (by simp), ih fun other mem => same other (by simp [mem])]

/-- Whether some process's next step of its own cancels a timer yet to fire. -/
private def Config.cancelsTimer : Config α → Bool
  | .running state tasks _ false => Kernel.any tasks fun (_, task) => task.cancelsTimer state
  | _ => false

private theorem Config.cancelsTimer_retime (config : Config α) (elapsed : PID → Nat → Nat) :
    (config.withElapsed elapsed).cancelsTimer = config.cancelsTimer := by
  cases config with
  | start => rfl
  | running state tasks finished exhausted => cases exhausted <;> rfl

private theorem Config.retime_successors (config : Config α) (elapsed : PID → Nat → Nat)
    (quiet : config.cancelsTimer = false) :
    (config.withElapsed elapsed).successors =
      config.successors.map fun (event, next) => (event, next.withElapsed elapsed) := by
  cases config with
  | start env computation elapsed' turns =>
    simp only [Config.withElapsed, Config.successors]
    split
    · rfl
    · rfl
    · split <;> rfl
  | running state tasks finished exhausted =>
    cases exhausted
    case true => rfl
    simp only [Config.cancelsTimer, Kernel.any_eq, List.any_eq_false, Bool.not_eq_true] at quiet
    simp only [Config.withElapsed_running, Config.successors, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq,
      Kernel.filterMap_eq, List.map_append, List.map_flatMap, List.map_map, List.map_filterMap,
      Function.comp_def]
    congr 1
    congr 1
    congr 1
    congr 1
    · refine flatMap_congr fun ⟨before, ⟨processId, task⟩, after⟩ mem => ?_
      have inside : (processId, task) ∈ tasks := by rw [eq_of_mem_splits mem]; simp
      simp only [Task.retime_transitions _ _ _ _ (quiet _ inside), List.map_map, Function.comp_def,
        Transition.retime_apply]
      rfl
    · refine flatMap_congr fun ⟨processId, _⟩ _ => ?_
      simp only [State.retime_phases, List.map_map, Function.comp_def, State.retime_normalize]
    · refine filterMap_congr fun ⟨processId, _⟩ _ => ?_
      simp only [State.process_retime, State.retime_unpark, State.retime_normalize]
      cases (state.process processId).parked <;> rfl
    · simp only [show (state.retime elapsed).firing = state.firing from rfl, State.retime_fire,
        State.retime_normalize]
    · simp only [State.persistent_retime, State.retime_commit, State.retime_normalize]

/-! ### Runs -/

/-- A process that cancels a timer yet to fire can take that step, which marks the state. -/
private theorem Config.timerCanceled_of_cancelsTimer {config : Config α}
    (cancelsTimer : config.cancelsTimer = true) :
    ∃ event next, Step config event next ∧ next.TimerCanceled := by
  cases config with
  | start => simp [Config.cancelsTimer] at cancelsTimer
  | running state tasks finished exhausted =>
    cases exhausted
    case true => simp [Config.cancelsTimer] at cancelsTimer
    simp only [Config.cancelsTimer, Kernel.any_eq, List.any_eq_true] at cancelsTimer
    obtain ⟨⟨processId, task⟩, inside, cancelsTimer⟩ := cancelsTimer
    obtain ⟨computation, finish, wait, loop⟩ := task
    cases wait
    case some => simp [Task.cancelsTimer] at cancelsTimer
    cases computation
    all_goals try simp [Task.cancelsTimer] at cancelsTimer
    rename_i query next
    cases query
    all_goals first | (simp [requestCancelsTimer] at cancelsTimer; done) | skip
    rename_i reference
    obtain ⟨timer, found⟩ : ∃ timer, Kernel.find? (·.reference == reference) state.timers = some timer :=
      Option.isSome_iff_exists.mp cancelsTimer
    obtain ⟨before, after, split⟩ := List.append_of_mem inside
    let transition : Transition α := {
      event := .request processId (.cancelTimer reference)
        (some (.integer (timer.duration - state.elapsed processId (state.process processId).cancels)))
      state := ({ state with timers := Kernel.filter (·.reference != reference) state.timers
                             timerCanceled := true }.modify processId fun process =>
        { process with cancels := process.cancels + 1 })
      tasks := [(processId, ⟨next (.integer (timer.duration - state.elapsed processId
        (state.process processId).cancels)), finish, none, loop⟩)] }
    refine ⟨transition.event, transition.apply before after finished false, ?_, ?_⟩
    · simp only [Step, Config.successors, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, List.mem_append,
        List.mem_flatMap, List.mem_map]
      refine .inl (.inl (.inl (.inl ⟨(before, (processId, ⟨.request (.cancelTimer reference) next, finish, none, loop⟩),
        after), ?_, transition, ?_, rfl⟩)))
      · rw [split]; exact mem_splits
      · simp only [Task.transitions, Kernel.append_eq, List.mem_append, Task.own, State.request, found,
          State.fusedSend]
        exact .inl (.inl (by simp [transition, Loop.continue]))
    · show transition.state.normalize.timerCanceled = true
      simp only [transition, State.modify]
      split <;> rfl

/-- Some run from every configuration ends. -/
private theorem Config.exists_stuck (config : Config α) :
    ∃ events last, Run config events last ∧ last.successors = [] := by
  induction config using Config.terminates.induction with
  | _ config ih =>
    cases found : config.successors with
    | nil => exact ⟨[], config, .refl, found⟩
    | cons head rest =>
      obtain ⟨event, next⟩ := head
      have step : Step config event next := by simp [Step, found]
      obtain ⟨events, last, run, stuck⟩ := ih next ⟨event, step⟩
      exact ⟨event :: events, last, .step step run, stuck⟩

private theorem Run.join {first middle last : Config α} {events events' : List Event}
    (run : Run first events middle) (rest : Run middle events' last) : Run first (events ++ events') last := by
  induction run with
  | refl => exact rest
  | step step _ ih => exact .step step (ih rest)

private theorem Run.single {first next : Config α} {event : Event} (step : Step first event next) :
    Run first [event] next :=
  .step step .refl

/-! ### Checking for one elapsed time -/

end Lynx.Concurrent.Kernel

public section

namespace Lynx.Concurrent.Kernel

theorem Config.outcome_withElapsed (config : Config α) (elapsed : PID → Nat → Nat) :
    (config.withElapsed elapsed).outcome = config.outcome := by
  cases config with
  | start env computation _ _ => cases computation <;> rfl
  | running state tasks finished exhausted =>
    cases exhausted <;> cases tasks <;> (try rcases finished with _ | _ | _) <;> rfl

/-- Whether a configuration without steps returned without canceling a timer
yet to fire, whose reply depends on the time elapsed. -/
@[expose] def Config.uncanceled : Config α → Bool
  | .running state _ _ false => !state.timerCanceled
  | .running _ _ _ true => false
  | .start .. => true

/-- A check of the runs for one elapsed time, accepting only configurations
that never canceled a timer yet to fire, covers the runs for every elapsed time: each step but
canceling a timer yet to fire is the same step for another. -/
theorem check_sound_uncanceled {accept : Config α → Bool} {depth : Nat} {env : Environment}
    {computation : Result α} {elapsed₀ elapsed : PID → Nat → Nat} {last : Config α} {events : List Event}
    (ignores : ∀ config : Config α, accept (config.withElapsed elapsed₀) = accept config)
    (checked : check (fun last => accept last && last.uncanceled) depth (.start env computation elapsed₀) = true)
    (run : Run (.start env computation elapsed) events last) (stuck : last.successors = []) :
    accept last = true := by
  have sound : ∀ {events last}, Run (.start env computation elapsed₀) events last → last.successors = [] →
      (accept last && last.uncanceled) = true := fun run stuck => check_sound checked run stuck
  suffices mirrored : ∀ {config events last}, Run config events last → last.successors = [] →
      (∃ events₀, Run (.start env computation elapsed₀) events₀ (config.withElapsed elapsed₀)) → accept last = true from
    mirrored run stuck ⟨[], .refl⟩
  intro config events last run stuck reached
  induction run with
  | @refl current =>
    obtain ⟨events₀, run₀⟩ := reached
    have quiet : current.cancelsTimer = false := by
      cases cancelsTimer : current.cancelsTimer
      · rfl
      · obtain ⟨_, _, step, -⟩ := Config.timerCanceled_of_cancelsTimer cancelsTimer
        simp [Step, stuck] at step
    have stuck₀ : (current.withElapsed elapsed₀).successors = [] := by
      rw [Config.retime_successors _ _ quiet, stuck]; rfl
    have accepted := sound run₀ stuck₀
    rw [Bool.and_eq_true] at accepted
    rw [← ignores]
    cases current <;> exact accepted.1
  | @step first event next events' last' step rest ih =>
    obtain ⟨events₀, run₀⟩ := reached
    cases cancelsTimer : first.cancelsTimer
    · have step₀ : Step (first.withElapsed elapsed₀) event (next.withElapsed elapsed₀) := by
        unfold Step
        rw [Config.retime_successors _ _ cancelsTimer]
        exact List.mem_map.mpr ⟨(event, next), step, rfl⟩
      exact ih stuck ⟨_, run₀.join (.single step₀)⟩
    · have cancels₀ : (first.withElapsed elapsed₀).cancelsTimer = true := by
        rw [Config.cancelsTimer_retime]; exact cancelsTimer
      obtain ⟨event₀, canceledNext, cancelingStep, timerCanceled⟩ :=
        Config.timerCanceled_of_cancelsTimer cancels₀
      obtain ⟨events', last', run', stuck'⟩ := Config.exists_stuck canceledNext
      have timerCanceled' : last'.TimerCanceled :=
        Run.invariant (fun _ _ _ canceled step => canceled.step step) run' timerCanceled
      have accepted := sound ((run₀.join (.single cancelingStep)).join run') stuck'
      rw [Bool.and_eq_true] at accepted
      exfalso
      cases last' with
      | start => exact timerCanceled'
      | running state tasks finished exhausted =>
        cases exhausted
        · have : state.timerCanceled = true := timerCanceled'
          simp [Config.uncanceled, this] at accepted
        · simp [Config.uncanceled] at accepted

/-- Every run of a closed program ends in an accepted configuration, as `check`
establishes it: for every time elapsed before timers are canceled, as
`lynx_concurrent_kernel` and `cbv` prove it, or for one, when no run cancels a timer yet
to fire (`check_sound_uncanceled`), as `lynx_concurrent_native` proves it. -/
inductive Checked (accept : Config α → Bool) (depth : Nat) (computation : Result α) : Prop where
  | everyElapsed (checked : ∀ elapsed, check accept depth (.start {} computation elapsed) = true)
  | uncanceled (checked : check (fun last => accept last && last.uncanceled) depth
      (.start {} computation fun _ _ => 0) = true)

/-- Every run of a checked program that ends does so in an accepted configuration. -/
theorem Checked.sound {accept : Config α → Bool} {depth : Nat} {computation : Result α}
    {elapsed : PID → Nat → Nat} {events : List Event} {last : Config α}
    (checked : Checked accept depth computation)
    (ignores : ∀ config : Config α, accept (config.withElapsed fun _ _ => 0) = accept config)
    (run : Run (.start {} computation elapsed) events last) (stuck : last.successors = []) :
    accept last = true := by
  cases checked with
  | everyElapsed checked => exact check_sound (checked elapsed) run stuck
  | uncanceled checked => exact check_sound_uncanceled ignores checked run stuck

end Lynx.Concurrent.Kernel
