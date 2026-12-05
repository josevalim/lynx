module

public import Lynx.Servers
public import Lynx.Concurrent.Elapsed
public import Lynx.Concurrent.Equivariant
public import Lynx.Concurrent.Closure
import all Lynx.Concurrent.Closure
import all Lynx.Concurrent.Rename

public section

/-! Laws over a fixed number of clients, each taking any number of moves:
every configuration every run reaches is safe (`Lynx.Servers.safe`), as the
closure search proves when it closes over the law's runs
(`Lynx.Servers.safely_of_closed`). -/

namespace Lynx.Servers

open Lynx Lynx.Concurrent

/-- Whether a configuration of a law with `servers` servers and `clients`
clients is safe: the root has not ended, as it would once a server it is
linked to crashed or a check of the law failed, every server it started is
still running, and every client it started is running or ended without
failing, as it recorded (`Client.done`). Servers and clients are the root's
children, in order. A run that has not started them yet is safe. As in
`settled`, a server that stops, even normally, is not safe, though OTP would
not end the root. Nor is a process started in another's turn, such as a server
a client starts, that takes the last turn the call depth gives it
(`Lynx.Concurrent.Loop.spent`), as its later turns are not explored. -/
@[expose] def safe (servers clients : Nat) : Config Term → Bool
  | .running state tasks finished false =>
      let spawned := (state.process []).children
      finished.isNone && tasks.all (fun entry => !entry.2.loop.spent) &&
      (List.range servers).all (fun server => spawned < server + 1 || tasks.any (·.1 == [server + 1])) &&
      (List.range clients).all fun client => spawned < servers + client + 1 ||
        tasks.any (·.1 == [servers + client + 1]) || ended (publishedOf [servers + client + 1] state.published)
  | .running _ _ _ true => false
  | .start .. => true

/-- Whether a process may be left once a law's run has nothing left to do:
the root, or a server waiting in its loop (`Lynx.Concurrent.Task.inLoop`). -/
@[expose] def left (servers : Nat) (entry : PID × Concurrent.Task Term) : Bool :=
  entry.1 == [] || ((List.range servers).any (fun server => entry.1 == [server + 1]) && entry.2.inLoop)

/-- Whether a configuration of a law with `servers` servers and `clients`
clients has nothing left to do once it has no steps: the root started every
server and client, every client ended, and the processes left are the root and
the servers, each waiting in its loop for its next message. One with no steps
otherwise deadlocks, as when a server's `c:GenServer.init/1` never returns,
every client waits for a reply that never comes, a server waits in a
callback, or a process a server or client started waits forever. -/
@[expose] def done (servers clients : Nat) : Config Term → Bool
  | .running state tasks _ _ => (state.process []).children == servers + clients &&
      ((List.range clients).all fun client => !tasks.any (·.1 == [servers + client + 1])) &&
      tasks.all (left servers)
  | .start .. => true

/-- Whether a law's check of the states its servers and clients published
holds of a configuration, returning `true`, as its `always` property does
(`Lynx.Servers.always`), which holds until every client published. A run that
has not started yet holds. -/
@[expose] def checked (check : List (PID × Term) → Term) : Config Term → Bool
  | .running state _ _ _ => match check state.published with
    | .atom "true" => true
    | _ => false
  | .start .. => true

/-- Every configuration every run of a law reaches is safe and meets `check`,
the law's `always` property of the published states. One without steps, none
of whose processes waits forever as a loop out of turns does, is also done.
This holds whatever number of turns the loops of its servers and clients take
(`Lynx.Concurrent.Loop.top`), and for every time elapsed. -/
def safely (servers clients : Nat) (computation : Result)
    (check : List (PID × Term) → Term := fun _ => .atom "true") : Prop :=
  ∀ (turns : Nat) elapsed events last, Run (.start {} computation elapsed (some turns)) events last →
    safe servers clients last = true ∧ checked check last = true ∧
    ∀ state tasks finished, last = .running state tasks finished false → (∀ entry ∈ tasks, entry.2.idle = false) →
      (∀ event next, ¬ Step last event next) → done servers clients last = true

/-! ### Safety is kept by what the closure search relates -/

private theorem safe_withElapsed (servers clients : Nat) (elapsed : PID → Nat → Nat) (config : Config Term) :
    safe servers clients (config.withElapsed elapsed) = safe servers clients config := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩
  · rfl
  · cases exhausted <;> rfl

private theorem any_pid {tasks tasks' : List (PID × Concurrent.Task Term)} (pids : tasks.map (·.1) = tasks'.map (·.1))
    (processId : PID) : tasks.any (·.1 == processId) = tasks'.any (·.1 == processId) := by
  have mapped : ∀ l : List (PID × Concurrent.Task Term), l.any (·.1 == processId) = (l.map (·.1)).any (· == processId) := by
    intro l; simp [List.any_map, Function.comp_def]
  rw [mapped, mapped, pids]

private theorem spent_below {tasks tasks' : List (PID × Concurrent.Task Term)}
    (below : TasksBelow .positive tasks tasks') (none' : tasks'.all (fun entry => !entry.2.loop.spent) = true) :
    tasks.all (fun entry => !entry.2.loop.spent) = true := by
  induction below with
  | nil => rfl
  | cons head _ ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at none' ⊢
    exact ⟨Bool.eq_false_iff.mpr fun spent => by simp [head.2.spent spent] at none', ih none'.2⟩

private theorem loop_spent_renamed {ρ : Renaming} {owner : PID} {β β' : Type} {related : β → β' → Prop}
    {loop : Loop β} {loop' : Loop β'} (loops : LoopRenamed ρ owner related loop loop') : loop'.spent = loop.spent := by
  cases loops with
  | within remaining => rcases remaining with _ | _ | _ <;> rfl
  | _ => rfl

private theorem spent_renamed {ρ : Renaming} {outcome : Term → Term → Prop}
    {tasks tasks' : List (PID × Concurrent.Task Term)} (renamed : TasksRenamed ρ outcome tasks tasks') :
    tasks'.all (fun entry => !entry.2.loop.spent) = tasks.all (fun entry => !entry.2.loop.spent) := by
  unfold TasksRenamed at renamed
  induction renamed with
  | nil => rfl
  | cons head _ ih =>
    obtain ⟨-, related, -, -, -, loops⟩ := head
    simp only [List.all_cons, ih, loop_spent_renamed loops]

private theorem safe_below (servers clients : Nat) {config config' : Config Term}
    (below : ConfigBelow .positive config config') (safe' : safe servers clients config' = true) :
    safe servers clients config = true := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩ <;>
    rcases config' with _ | ⟨state', tasks', finished', exhausted'⟩
  all_goals try exact absurd below id
  obtain ⟨rfl, tasksBelow, rfl, rfl⟩ := below
  have pids := Closure.pids_of_rel (first := fun entry : PID × Concurrent.Task Term => entry.1)
    (second := fun entry : PID × Concurrent.Task Term => entry.1) tasksBelow
  cases exhausted'
  · simp only [safe, Bool.and_eq_true] at safe' ⊢
    obtain ⟨⟨⟨finishes, none'⟩, served⟩, clients'⟩ := safe'
    refine ⟨⟨⟨finishes, spent_below tasksBelow none'⟩, ?_⟩, ?_⟩ <;> simp only [any_pid pids] <;> assumption
  · simp [safe] at safe'

/-- A configuration is safe, and its check holds, when they do after a
process's own forced step or forced handling of a signal, which keeps the
processes, the published states, and the root's children. -/
private theorem safe_forced (servers clients : Nat) (check : List (PID × Term) → Term) {elapsed : PID → Nat → Nat}
    {state : State} {tasks : List (PID × Concurrent.Task Term)} {finished : Option (Except Exception Term)}
    {key : Key} {event : Event} {next : Config Term}
    (reachable : (Config.running state tasks finished false).Reachable elapsed) (alone : key.takenAlone = true)
    (forced : (key, event, next, true) ∈ (Config.running state tasks finished false).taggedSteps)
    (accepted : (safe servers clients next && checked check next) = true) :
    (safe servers clients (.running state tasks finished false) &&
      checked check (.running state tasks finished false)) = true := by
  obtain ⟨state', tasks', rfl, published, children, related⟩ := Closure.forced_keeps reachable alone forced
  have pids := Closure.pids_of_rel (first := fun entry : PID × Concurrent.Task Term => entry.1)
    (second := fun entry : PID × Concurrent.Task Term => entry.1) related
  have spent : ∀ {l l' : List (PID × Concurrent.Task Term)},
      ListRel (fun entry entry' => entry.1 = entry'.1 ∧ (entry.2.loop.spent = true → entry'.2.loop.spent = true)) l l' →
      l'.all (fun entry => !entry.2.loop.spent) = true → l.all (fun entry => !entry.2.loop.spent) = true := by
    intro l l' rel none'
    induction rel with
    | nil => rfl
    | cons head _ ih =>
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at none' ⊢
      exact ⟨Bool.eq_false_iff.mpr fun spent => by simp [head.2 spent] at none', ih none'.2⟩
  simp only [safe, checked, Bool.and_eq_true] at accepted ⊢
  obtain ⟨⟨⟨⟨finishes, none'⟩, served⟩, clients'⟩, checks⟩ := accepted
  rw [published, children] at *
  refine ⟨⟨⟨⟨finishes, spent related none'⟩, ?_⟩, ?_⟩, checks⟩ <;> simp only [any_pid pids] <;> assumption

private theorem ended_rename (ρ : Renaming) (published : Option Term) :
    ended (published.map (Term.rename ρ)) = ended published := by
  rcases published with _ | term
  · rfl
  simp only [Option.map_some]
  cases term with
  | tuple elements =>
    obtain ⟨list⟩ := elements
    match list with
    | [] => simp [ended, Term.rename, Term.mapNames, Term.mapNamesList]
    | [_] => simp [ended, Term.rename, Term.mapNames, Term.mapNamesList]
    | [first, _] =>
      cases first with
      | atom name =>
        by_cases done : name = "lynx_done"
        · subst done; simp [ended, Term.rename, Term.mapNames, Term.mapNamesList]
        · simp [ended, done, Term.rename, Term.mapNames, Term.mapNamesList]
      | _ => simp [ended, Term.rename, Term.mapNames, Term.mapNamesList]
    | _ :: _ :: _ :: _ => simp [ended, Term.rename, Term.mapNames, Term.mapNamesList]
  | _ => simp [ended, Term.rename, Term.mapNames]

private theorem publishedOf_rename (ρ : Renaming) (children : ∀ n, ρ.number [] n = n) (index : Nat)
    (published : List (PID × Term)) :
    publishedOf [index] (published.map fun entry => (ρ.name entry.1, entry.2.rename ρ)) =
      (publishedOf [index] published).map (Term.rename ρ) := by
  have named : ρ.name [index] = [index] := by
    show [ρ.number [] index] = [index]
    rw [children]
  have decided : ∀ first second, Kernel.pidEq first second = decide (first = second) := by
    intro first second
    rw [Bool.eq_iff_iff, Kernel.pidEq_iff]
    simp
  have same : ∀ processId, Kernel.pidEq (ρ.name processId) [index] = Kernel.pidEq processId [index] := by
    intro processId
    rw [decided, decided, decide_eq_decide]
    constructor
    · intro renamed
      rw [← named] at renamed
      exact ρ.name_inj.mp renamed
    · intro same
      rw [same, named]
  simp only [publishedOf, Kernel.find?_eq, List.find?_map, Function.comp_def, same, Option.map_map]

private theorem anyPid_renamed {ρ : Renaming} (children : ∀ n, ρ.number [] n = n)
    {tasks tasks' : List (PID × Concurrent.Task Term)} {outcome : Term → Term → Prop}
    (tasksRenamed : TasksRenamed ρ outcome tasks tasks') (index : Nat) :
    tasks'.any (·.1 == [index]) = tasks.any (·.1 == [index]) := by
  have pids := Closure.pids_of_renamed tasksRenamed
  have mapped : tasks'.any (·.1 == [index]) = (tasks'.map (·.1)).any (· == [index]) := by
    simp [List.any_map, Function.comp_def]
  rw [mapped, pids, List.any_map]
  congr 1
  funext entry
  simp only [Function.comp_def]
  have named : ρ.name [index] = [index] := by
    show [ρ.number [] index] = [index]
    rw [children]
  by_cases same : entry.1 = [index]
  · simp [same, named]
  · have renamed : ρ.name entry.1 ≠ [index] := fun equal => same (ρ.name_inj.mp (equal.trans named.symm))
    rw [beq_false_of_ne renamed, beq_false_of_ne same]

private theorem children_renamed {ρ : Renaming} (children : ∀ n, ρ.number [] n = n) (state : State) :
    ((ρ.state state).process []).children = (state.process []).children := by
  have := ρ.process_state state []
  rw [Renaming.name_nil] at this
  rw [this]
  exact children _

private theorem done_withElapsed (servers clients : Nat) (elapsed : PID → Nat → Nat) (config : Config Term) :
    done servers clients (config.withElapsed elapsed) = done servers clients config := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩ <;> rfl

private theorem all_of_rel {γ δ : Type 1} {related : γ → δ → Prop} {p : γ → Bool} {q : δ → Bool}
    {l : List γ} {l' : List δ} (rel : ListRel related l l') (each : ∀ a b, related a b → p a = true → q b = true)
    (all : l.all p = true) : l'.all q = true := by
  induction rel with
  | nil => rfl
  | cons head _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at all ⊢
    exact ⟨each _ _ head all.1, ih all.2⟩

private theorem all_of_rel_back {γ δ : Type 1} {related : γ → δ → Prop} {p : γ → Bool} {q : δ → Bool}
    {l : List γ} {l' : List δ} (rel : ListRel related l l') (each : ∀ a b, related a b → q b = true → p a = true)
    (all : l'.all q = true) : l.all p = true := by
  induction rel with
  | nil => rfl
  | cons head _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at all ⊢
    exact ⟨each _ _ head all.1, ih all.2⟩

private theorem inLoop_loop {β : Type} (computation : Result β)
    (finish : Except Exception β → Option (Except Exception Term)) (wait : Option (Wait × (Term → Result β)))
    (loop loop' : Loop β) :
    (⟨computation, finish, wait, loop'⟩ : Concurrent.Task Term).inLoop =
      (⟨computation, finish, wait, loop⟩ : Concurrent.Task Term).inLoop := by
  rcases wait with _ | ⟨w, next⟩
  · cases computation with
    | receive timeout => cases timeout <;> rfl
    | request query =>
      cases query
      case choose domain => cases domain <;> rfl
      all_goals rfl
    | _ => rfl
  · cases w
    case choose domain => cases domain <;> rfl
    all_goals rfl

private theorem inLoop_below {task task' : Concurrent.Task Term} (below : TaskBelow .positive task task')
    (inLoop' : task'.inLoop = true) : task.inLoop = true := by
  cases below with
  | @same β computation finish wait loop loop' _ => rw [inLoop_loop computation finish wait loop' loop]; exact inLoop'
  | idle waits _ => rcases waits with rfl | rfl <;> rfl

private theorem inLoop_renamed {ρ : Renaming} {owner : PID} {task task' : Concurrent.Task Term}
    (renamed : TaskRenamed ρ owner (ResultRenamed.Same ρ) task task') (inLoop : task.inLoop = true) :
    task'.inLoop = true := by
  obtain ⟨computation, finish, wait, loop⟩ := task
  obtain ⟨computation', finish', wait', loop'⟩ := task'
  obtain ⟨related, computes, -, waits, -⟩ := renamed
  simp only at computes waits
  cases waits with
  | none =>
    cases computes <;> simp_all [Concurrent.Task.inLoop, Renaming.RequestRenamed, Renaming.request]
    all_goals (split at inLoop <;> simp_all)
  | some related' =>
    rename_i waiting waiting'
    obtain ⟨w, next⟩ := waiting
    obtain ⟨w', next'⟩ := waiting'
    obtain ⟨sameWait, -⟩ := related'
    simp only at sameWait
    subst sameWait
    cases w with
    | choose domain =>
      cases domain with
      | nil => rfl
      | cons => simp [Concurrent.Task.inLoop] at inLoop
    | _ => simp [Concurrent.Task.inLoop] at inLoop

private theorem left_renamed (servers : Nat) {ρ : Renaming} (children : ∀ n, ρ.number [] n = n)
    {entry entry' : PID × Concurrent.Task Term}
    (renamed : entry'.1 = ρ.name entry.1 ∧ TaskRenamed ρ entry.1 (ResultRenamed.Same ρ) entry.2 entry'.2)
    (left' : left servers entry = true) : left servers entry' = true := by
  obtain ⟨pid, task⟩ := entry
  obtain ⟨pid', task'⟩ := entry'
  obtain ⟨rfl, tasked⟩ := renamed
  simp only [left, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq] at left' ⊢
  rcases left' with root | ⟨⟨server, inside, same⟩, inLoop⟩
  · subst root; exact .inl (Renaming.name_nil ρ)
  · subst same
    refine .inr ⟨⟨server, inside, ?_⟩, inLoop_renamed tasked inLoop⟩
    show [ρ.number [] server.succ] = _
    rw [children]

private theorem done_below (servers clients : Nat) {config config' : Config Term}
    (below : ConfigBelow .positive config config') (done' : done servers clients config' = true) :
    done servers clients config = true := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩ <;>
    rcases config' with _ | ⟨state', tasks', finished', exhausted'⟩
  all_goals try exact absurd below id
  obtain ⟨rfl, tasksBelow, rfl, rfl⟩ := below
  have pids := Closure.pids_of_rel (first := fun entry : PID × Concurrent.Task Term => entry.1)
    (second := fun entry : PID × Concurrent.Task Term => entry.1) tasksBelow
  simp only [done, Bool.and_eq_true] at done' ⊢
  refine ⟨⟨done'.1.1, by simpa only [any_pid pids] using done'.1.2⟩, ?_⟩
  refine all_of_rel_back tasksBelow (fun entry entry' related left' => ?_) done'.2
  obtain ⟨pid, task⟩ := entry
  obtain ⟨pid', task'⟩ := entry'
  obtain ⟨same, below⟩ := related
  simp only at same below
  subst same
  simp only [left, Bool.or_eq_true, Bool.and_eq_true] at left' ⊢
  rcases left' with root | ⟨server, inLoop⟩
  · exact .inl root
  · exact .inr ⟨server, inLoop_below below inLoop⟩

private theorem done_renamed (servers clients : Nat) {ρ : Renaming} (children : ∀ n, ρ.number [] n = n)
    {config config' : Config Term} (renamed : ConfigRenamed ρ (ResultRenamed.Same ρ) config config')
    (done' : done servers clients config = true) : done servers clients config' = true := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩ <;>
    rcases config' with _ | ⟨state', tasks', finished', exhausted'⟩
  all_goals try exact absurd renamed id
  obtain ⟨rfl, tasksRenamed, -, rfl⟩ := renamed
  simp only [done, Bool.and_eq_true] at done' ⊢
  refine ⟨⟨by rw [children_renamed children]; exact done'.1.1,
    by simpa only [anyPid_renamed children tasksRenamed] using done'.1.2⟩, ?_⟩
  exact all_of_rel tasksRenamed (fun _ _ related left' => left_renamed servers children related left') done'.2

private theorem checked_withElapsed (check : List (PID × Term) → Term) (elapsed : PID → Nat → Nat)
    (config : Config Term) : checked check (config.withElapsed elapsed) = checked check config := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩ <;> rfl

private theorem checked_below (check : List (PID × Term) → Term) {config config' : Config Term}
    (below : ConfigBelow .positive config config') (checked' : checked check config' = true) :
    checked check config = true := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩ <;>
    rcases config' with _ | ⟨state', tasks', finished', exhausted'⟩
  all_goals try exact absurd below id
  obtain ⟨rfl, -, rfl, rfl⟩ := below
  exact checked'

private theorem checked_renamed (check : List (PID × Term) → Term) {ρ : Renaming}
    (checks : ρ.CheckRenamed ⟨check⟩ ⟨check⟩) {config config' : Config Term}
    (renamed : ConfigRenamed ρ (ResultRenamed.Same ρ) config config') (checked' : checked check config = true) :
    checked check config' = true := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩ <;>
    rcases config' with _ | ⟨state', tasks', finished', exhausted'⟩
  all_goals try exact absurd renamed id
  obtain ⟨rfl, -, -, rfl⟩ := renamed
  have published : (ρ.state state).published =
      state.published.map fun entry => (ρ.name entry.1, entry.2.rename ρ) := rfl
  have renamedCheck : check (ρ.state state).published = (check state.published).rename ρ := by
    rw [published]; exact checks state.published
  simp only [checked] at checked' ⊢
  rw [renamedCheck]
  split at checked'
  · rename_i holds
    rw [holds]; rfl
  · cases checked'

private theorem safe_renamed (servers clients : Nat) {ρ : Renaming} (children : ∀ n, ρ.number [] n = n)
    {state : State} {tasks : List (PID × Concurrent.Task Term)} {finished : Option (Except Exception Term)} {exhausted : Bool}
    {config' : Config Term}
    (renamed : ConfigRenamed ρ (ResultRenamed.Same ρ) (.running state tasks finished exhausted) config')
    (safe' : safe servers clients (.running state tasks finished exhausted) = true) :
    safe servers clients config' = true := by
  rcases config' with _ | ⟨state', tasks', finished', exhausted'⟩
  · exact absurd renamed id
  obtain ⟨rfl, tasksRenamed, finishes, rfl⟩ := renamed
  rw [← safe']
  cases exhausted'
  · have spawned : ((ρ.state state).process []).children = (state.process []).children := by
      have := ρ.process_state state []
      rw [Renaming.name_nil] at this
      rw [this]
      exact children _
    have pids := Closure.pids_of_renamed tasksRenamed
    have anyPid : ∀ index, tasks'.any (·.1 == [index]) = tasks.any (·.1 == [index]) := by
      intro index
      have mapped : tasks'.any (·.1 == [index]) = (tasks'.map (·.1)).any (· == [index]) := by
        simp [List.any_map, Function.comp_def]
      rw [mapped, pids, List.any_map]
      congr 1
      funext entry
      simp only [Function.comp_def]
      have named : ρ.name [index] = [index] := by
        show [ρ.number [] index] = [index]
        rw [children]
      by_cases same : entry.1 = [index]
      · simp [same, named]
      · have renamed : ρ.name entry.1 ≠ [index] := fun equal => same (ρ.name_inj.mp (equal.trans named.symm))
        rw [beq_false_of_ne renamed, beq_false_of_ne same]
    have isNone : finished'.isNone = finished.isNone := by cases finishes <;> rfl
    have published : (ρ.state state).published =
        state.published.map fun entry => (ρ.name entry.1, entry.2.rename ρ) := rfl
    simp only [safe, spawned, isNone, anyPid, published, publishedOf_rename ρ children, ended_rename,
      spent_renamed tasksRenamed]
  · rfl

/-- Prove the root of a law whose clients take any number of moves related to
itself by every renaming that keeps the root's children, as
`Lynx.Servers.safely_of_closed` needs (`Lynx.Servers.root.equivariant`): the
names, modules and arguments of its servers and roles have no pids or
references, and each callback, its `always` property, if any, and each entry
of the program's function table (`Lynx.Term.FunTable.Equivariant`) are proven
by `lynx_internal_equivariant` from the equivariance of the functions it
calls. -/
syntax "lynx_root_equivariant" : tactic

/-- Prove a law's check of the published states related to itself by every
renaming that keeps the root's children, as `Lynx.Servers.safely_of_closed`
needs: a law without an `always` property checks nothing, and one with it
checks a property `lynx_internal_equivariant` proves equivariant
(`Lynx.Servers.always_rename`). -/
syntax "lynx_check_equivariant" : tactic

/-- A law's runs are all safe, and done once they have no steps, when the
closure search closes over them, accepting only configurations that are safe
and never read the time a timer yet to fire had left, and finding those without steps done,
and the law's root computation is related to itself by every renaming that
keeps the root's children, which the law names
(`Lynx.Concurrent.Equivariant.Rel`), as `lynx_root_equivariant` proves when it
is not given. -/
theorem safely_of_closed {computation : Result} {servers clients budget : Nat}
    {check : List (PID × Term) → Term}
    (closes : Closure.closed computation
      (fun config => (safe servers clients config && checked check config) && config.uncanceled) budget
      (stuck := done servers clients) = true)
    (equivariant : ∀ ρ : Renaming, (∀ n, ρ.number [] n = n) → Equivariant.Rel ρ [] computation computation := by
      lynx_root_equivariant)
    (checks : ∀ ρ : Renaming, (∀ n, ρ.number [] n = n) → ρ.CheckRenamed ⟨check⟩ ⟨check⟩ := by
      lynx_check_equivariant) :
    safely servers clients computation check := fun turns elapsed events last run => by
  obtain ⟨accepted, stops⟩ := Closure.closed_sound_uncanceled closes equivariant (fun _ _ _ => by simp [safe, checked])
    (fun _ _ _ _ _ _ _ children renamed accepted => by
      simp only [Bool.and_eq_true] at accepted ⊢
      exact ⟨safe_renamed servers clients children renamed accepted.1,
        checked_renamed check (checks _ children) renamed accepted.2⟩)
    (fun _ _ below accepted => by
      simp only [Bool.and_eq_true] at accepted ⊢
      exact ⟨safe_below servers clients below accepted.1, checked_below check below accepted.2⟩)
    (fun config => by simp only [safe_withElapsed, checked_withElapsed])
    (fun _ _ _ children renamed done' => done_renamed servers clients children renamed done')
    (fun _ _ below done' => done_below servers clients below done')
    (fun config => done_withElapsed servers clients _ config)
    (fun _ _ _ _ _ _ reachable alone forced accepted =>
      safe_forced servers clients check reachable alone forced accepted)
    (some turns) elapsed events last run
  simp only [Bool.and_eq_true] at accepted
  exact ⟨accepted.1, accepted.2, stops⟩

end Lynx.Servers

end
