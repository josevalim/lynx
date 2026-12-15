module

public import Lynx.Servers
public import Lynx.Concurrent.Elapsed
public import Lynx.Concurrent.Equivariant
public import Lynx.Concurrent.Closure
public import Lynx.Concurrent.Fair
import all Lynx.Concurrent.Closure
import all Lynx.Concurrent.Rename

public section

/-! Laws over a fixed number of clients, each taking any number of turns:
every configuration every run reaches is safe (`Lynx.Servers.safe`), as the
closure search proves when it closes over the law's runs
(`Lynx.Servers.safely_of_closed`). -/

namespace Lynx.Servers

open Lynx Lynx.Concurrent Lynx.Concurrent.Kernel

/-- Whether a configuration of a law with `servers` servers and `clients`
clients is safe: the root has not ended, as it would once a server it is
linked to crashed or failed its invariant, and still runs, every server it started is
still running, and every client it started is running or ended without
failing, as it recorded (`Client.done`). Servers and clients are the root's
children, in order. A run that has not started them yet is safe. As in
`settled`, a server that stops, even normally, is not safe, though OTP would
not end the root. Nor is a process started in another's turn, such as a server
a client starts, that takes the last turn the call depth gives it
(`Lynx.Concurrent.Kernel.Loop.spent`), as its later turns are not explored. -/
@[expose] def safe (servers clients : Nat) : Config Term → Bool
  | .running state tasks finished false =>
      let spawned := (state.process []).children
      finished.isNone && tasks.any (·.1 == []) && tasks.all (fun entry => !entry.2.loop.spent) &&
      (List.range servers).all (fun server => spawned < server + 1 || tasks.any (·.1 == [server + 1])) &&
      (List.range clients).all fun client => spawned < servers + client + 1 ||
        tasks.any (·.1 == [servers + client + 1]) || ended (publishedOf [servers + client + 1] state.published)
  | .running _ _ _ true => false
  | .start .. => true

/-- Whether a process may be left once a law's run has nothing left to do:
the root, or a server waiting in its loop (`Lynx.Concurrent.Kernel.Task.inLoop`), in
a turn it started with a state that has settled, for a law that states what
its servers' states settle into (`Lynx.Concurrent.Kernel.Loop.unsettled`), and that
each of its law's `infinitely_often` predicates accepts, for a law that states
what its servers' states return to (`Lynx.Concurrent.Kernel.Loop.lapsing`). -/
@[expose] def left (servers : Nat) (entry : PID × Concurrent.Kernel.Task Term) : Bool :=
  entry.1 == [] || ((List.range servers).any (fun server => entry.1 == [server + 1]) && entry.2.inLoop &&
    !entry.2.loop.unsettled && !entry.2.loop.lapsing)

/-- Whether a configuration of a law with `servers` servers and `clients`
clients has nothing left to do once it has no steps: the root started every
server and client, every client ended, and the processes left are the root,
still running, and the servers, each waiting in its loop for its next message,
with a state that has settled, for a law that states what it settles into, and
that it returns to, for a law that states that (`left`). One with no steps
otherwise deadlocks, as when a server's `c:GenServer.init/1` never returns,
every client waits for a reply that never comes, a server waits in a callback,
or a process a server or client started waits forever, or ends with a server
whose state has not settled or is not one it returns to. -/
@[expose] def done (servers clients : Nat) : Config Term → Bool
  | .running state tasks _ _ => (state.process []).children == servers + clients && tasks.any (·.1 == []) &&
      ((List.range clients).all fun client => !tasks.any (·.1 == [servers + client + 1])) &&
      tasks.all (left servers)
  | .start .. => true

/-- Every configuration every run of a law with `servers` servers and roles of
`roles` instances each reaches is safe. One without steps, none of whose
processes waits forever as a loop out of turns does, is also done. This holds
whatever number of turns the loops of its servers and clients take
(`Lynx.Concurrent.Kernel.Loop.top`), and for every time elapsed. -/
def safely (servers : Nat) (roles : List Nat) (computation : Result) : Prop :=
  ∀ (turns : Nat) elapsed events last, Run (.start {} computation elapsed (some turns)) events last →
    safe servers roles.sum last = true ∧
    ∀ state tasks finished, last = .running state tasks finished false → (∀ entry ∈ tasks, entry.2.idle = false) →
      (∀ event next, ¬ Step last event next) → done servers roles.sum last = true

/-- Every client of a law with `servers` servers and roles of `roles` instances
each makes progress in every fair path (`Lynx.Concurrent.Kernel.Path.Fair`) along
which no loop runs out of turns (`Lynx.Concurrent.Kernel.Path.Unspent`): from any
point on, it ends, or starts its next turn (`Lynx.Concurrent.Kernel.Event.iterates`).
A client the root has not started yet has no task, so it holds of it until
then. Paths stand for runs in which the loops of the servers and clients take
any number of turns, as each may be given more after any step
(`Lynx.Concurrent.Kernel.Config.Refilled`). -/
def progresses (servers : Nat) (roles : List Nat) (computation : Result) : Prop :=
  ∀ (turns : Nat) elapsed (path : Path (.start {} computation elapsed (some turns))), path.Fair → path.Unspent →
    ∀ client, client < roles.sum → ∀ index, ∃ later, index ≤ later ∧
      ((path.config later).runs [servers + client + 1] = false ∨
        (path.event later).iterates [servers + client + 1] = true)

/-- A law's runs are safe (`safely`), and its clients make progress in every
fair path (`progresses`). -/
def progressing (servers : Nat) (roles : List Nat) (computation : Result) : Prop :=
  safely servers roles computation ∧ progresses servers roles computation

/-- In every fair path (`Lynx.Concurrent.Kernel.Path.Fair`) along which no loop runs
out of turns (`Lynx.Concurrent.Kernel.Path.Unspent`), from some point on, always, the
state of every server of a law satisfies what the law states it settles into:
every configuration is settled (`Lynx.Concurrent.Kernel.Config.settled`), as no server
is in a turn of its loop it started with a state its law's `eventually_always`
predicate, given the state and the server's history, does not return `true`
of. Each server of such a law starts each turn with what the predicate
returned, which its turn keeps (`Lynx.Servers.GenServer.turn`), so its state
is the one its latest callback returned. A run that ends does so with its
servers' states settled (`done`). -/
def settles (computation : Result) : Prop :=
  ∀ (turns : Nat) elapsed (path : Path (.start {} computation elapsed (some turns))), path.Fair → path.Unspent →
    ∃ index, ∀ later, index ≤ later → (path.config later).settled = true

/-- In every fair path (`Lynx.Concurrent.Kernel.Path.Fair`) along which no loop runs
out of turns (`Lynx.Concurrent.Kernel.Path.Unspent`), the state of every server of a
law satisfies again and again each of what the law states it returns to,
apart: no process stays, from some point on, in turns of its loop it started
with a state the `obligation`-th of its law's `infinitely_often` predicates for
it, from zero, given the state and the server's history, does not return
`true` of (`Lynx.Concurrent.Kernel.Config.lapsed`). Each server of such a law starts
each turn with what each of those predicates returned, in order, which its turn
keeps (`Lynx.Servers.GenServer.turn`), and only those servers start turns with
such verdicts. A run that ends does so with its servers' states satisfying
their predicates (`done`), as the run then stays there. -/
def recurs (computation : Result) : Prop :=
  ∀ (turns : Nat) elapsed (path : Path (.start {} computation elapsed (some turns))), path.Fair → path.Unspent →
    ∀ processId obligation index, ∃ later, index ≤ later ∧ (path.config later).lapsed processId obligation = false

/-- A law's runs are safe, ending only with its servers in states their
predicates accept, its clients make progress in every fair path
(`progressing`), with `settle`, its servers' states settle in every fair path
(`settles`), and with `recur`, they return again and again to states their
`infinitely_often` predicates accept (`recurs`). -/
def settling (servers : Nat) (roles : List Nat) (settle recur : Bool) (computation : Result) : Prop :=
  progressing servers roles computation ∧ (settle = true → settles computation) ∧
    (recur = true → recurs computation)

/-- The groups of a law's clients the closure search permutes: the instances
of each role with more than one, which the root spawns in turn after its
`servers` servers. -/
@[expose] def roleGroups (servers : Nat) : List Nat → List (List Nat)
  | [] => []
  | instances :: roles =>
    (if 2 ≤ instances then [(List.range instances).map (servers + 1 + ·)] else []) ++
      roleGroups (servers + instances) roles

private theorem roleGroups_clients : ∀ (servers : Nat) (roles : List Nat),
    ∀ group ∈ roleGroups servers roles, ∀ n ∈ group, servers < n ∧ n ≤ servers + roles.sum
  | _, [] => fun _ inside => by cases inside
  | servers, instances :: roles => by
    intro group inside n member
    simp only [roleGroups, List.mem_append] at inside
    rcases inside with own | rest
    · split at own
      · simp only [List.mem_singleton] at own
        subst own
        simp only [List.mem_map, List.mem_range] at member
        obtain ⟨index, lt, rfl⟩ := member
        simp only [List.sum_cons]
        omega
      · cases own
    · have := roleGroups_clients (servers + instances) roles group rest n member
      simp only [List.sum_cons]
      omega

/-! ### Safety is kept by what the closure search relates -/

private theorem safe_withElapsed (servers clients : Nat) (elapsed : PID → Nat → Nat) (config : Config Term) :
    safe servers clients (config.withElapsed elapsed) = safe servers clients config := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩
  · rfl
  · cases exhausted <;> rfl

private theorem any_pid {tasks tasks' : List (PID × Concurrent.Kernel.Task Term)} (pids : tasks.map (·.1) = tasks'.map (·.1))
    (processId : PID) : tasks.any (·.1 == processId) = tasks'.any (·.1 == processId) := by
  have mapped : ∀ l : List (PID × Concurrent.Kernel.Task Term), l.any (·.1 == processId) = (l.map (·.1)).any (· == processId) := by
    intro l; simp [List.any_map, Function.comp_def]
  rw [mapped, mapped, pids]

private theorem spent_below {tasks tasks' : List (PID × Concurrent.Kernel.Task Term)}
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
    {tasks tasks' : List (PID × Concurrent.Kernel.Task Term)} (renamed : TasksRenamed ρ outcome tasks tasks') :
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
  have pids := Closure.pids_of_rel (first := fun entry : PID × Concurrent.Kernel.Task Term => entry.1)
    (second := fun entry : PID × Concurrent.Kernel.Task Term => entry.1) tasksBelow
  cases exhausted'
  · simp only [safe, Bool.and_eq_true] at safe' ⊢
    obtain ⟨⟨⟨⟨finishes, rooted⟩, none'⟩, served⟩, clients'⟩ := safe'
    refine ⟨⟨⟨⟨finishes, ?_⟩, spent_below tasksBelow none'⟩, ?_⟩, ?_⟩ <;> simp only [any_pid pids] <;> assumption
  · simp [safe] at safe'

/-- A configuration is safe when it is after a process's own forced step or
forced handling of a signal, which keeps the processes, the published states,
and the root's children. -/
private theorem safe_forced (servers clients : Nat) {elapsed : PID → Nat → Nat}
    {state : State} {tasks : List (PID × Concurrent.Kernel.Task Term)} {finished : Option (Except Exception Term)}
    {key : Key} {event : Event} {next : Config Term}
    (reachable : (Config.running state tasks finished false).Reachable elapsed) (alone : key.takenAlone = true)
    (forced : (key, event, next, true) ∈ (Config.running state tasks finished false).taggedSteps)
    (accepted : safe servers clients next = true) :
    safe servers clients (.running state tasks finished false) = true := by
  obtain ⟨state', tasks', rfl, published, children, related⟩ := Closure.forced_keeps reachable alone forced
  have pids := Closure.pids_of_rel (first := fun entry : PID × Concurrent.Kernel.Task Term => entry.1)
    (second := fun entry : PID × Concurrent.Kernel.Task Term => entry.1) related
  have spent : ∀ {l l' : List (PID × Concurrent.Kernel.Task Term)},
      ListRel (fun entry entry' => entry.1 = entry'.1 ∧ (entry.2.loop.spent = true → entry'.2.loop.spent = true)) l l' →
      l'.all (fun entry => !entry.2.loop.spent) = true → l.all (fun entry => !entry.2.loop.spent) = true := by
    intro l l' rel none'
    induction rel with
    | nil => rfl
    | cons head _ ih =>
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at none' ⊢
      exact ⟨Bool.eq_false_iff.mpr fun spent => by simp [head.2 spent] at none', ih none'.2⟩
  simp only [safe, Bool.and_eq_true] at accepted ⊢
  obtain ⟨⟨⟨⟨finishes, rooted⟩, none'⟩, served⟩, clients'⟩ := accepted
  rw [published, children] at *
  refine ⟨⟨⟨⟨finishes, ?_⟩, spent related none'⟩, ?_⟩, ?_⟩ <;> simp only [any_pid pids] <;> assumption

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

private theorem publishedOf_name (ρ : Renaming) (processId : PID) (published : List (PID × Term)) :
    publishedOf (ρ.name processId) (published.map fun entry => (ρ.name entry.1, entry.2.rename ρ)) =
      (publishedOf processId published).map (Term.rename ρ) := by
  have decided : ∀ first second, Kernel.pidEq first second = decide (first = second) := by
    intro first second
    rw [Bool.eq_iff_iff, Kernel.pidEq_iff]
    simp
  have same : ∀ other, Kernel.pidEq (ρ.name other) (ρ.name processId) = Kernel.pidEq other processId := by
    intro other
    rw [decided, decided, decide_eq_decide]
    exact ρ.name_inj
  simp only [publishedOf, Kernel.find?_eq, List.find?_map, Function.comp_def, same, Option.map_map]

private theorem publishedOf_state (ρ : Renaming) (state : State) (processId : PID) :
    publishedOf processId (ρ.state state).published =
      publishedOf processId (state.published.map fun entry => (ρ.name entry.1, entry.2.rename ρ)) := by
  simp only [publishedOf, Kernel.find?_eq, Renaming.state, find?_sortRecords]

private theorem anyPid_name {ρ : Renaming} {tasks tasks' : List (PID × Concurrent.Kernel.Task Term)}
    {outcome : Term → Term → Prop} (tasksRenamed : TasksRenamed ρ outcome tasks tasks') (processId : PID) :
    tasks'.any (·.1 == ρ.name processId) = tasks.any (·.1 == processId) := by
  have pids := Closure.pids_of_renamed tasksRenamed
  have mapped : tasks'.any (·.1 == ρ.name processId) = (tasks'.map (·.1)).any (· == ρ.name processId) := by
    simp [List.any_map, Function.comp_def]
  rw [mapped, pids, List.any_map]
  congr 1
  funext entry
  show (ρ.name entry.1 == ρ.name processId) = _
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ρ.name_inj

/-- An injective map of the numbers up to `bound` into themselves reaches each. -/
private theorem onto_of_injective {f : Nat → Nat} (injective : ∀ a b, f a = f b → a = b) {bound : Nat}
    (inside : ∀ p ≤ bound, f p ≤ bound) : ∀ q ≤ bound, ∃ p ≤ bound, f p = q := by
  intro q le
  apply Classical.byContradiction
  intro missing
  have nodup : ((List.range (bound + 1)).map f).Nodup :=
    List.pairwise_map.mpr (List.nodup_range.imp fun differ same => differ (injective _ _ same))
  have subset : (List.range (bound + 1)).map f ⊆ (List.range (bound + 1)).erase q := by
    intro x member
    obtain ⟨p, inRange, rfl⟩ := List.mem_map.mp member
    have le' : p ≤ bound := by simp at inRange; omega
    refine (List.mem_erase_of_ne fun same => missing ⟨p, le', same⟩).mpr ?_
    have := inside p le'
    simp only [List.mem_range]
    omega
  have := nodup.length_le_of_subset subset
  have inRange : q ∈ List.range (bound + 1) := by simp only [List.mem_range]; omega
  simp only [List.length_map, List.length_erase, inRange, ↓reduceIte, List.length_range] at this
  omega

/-- A renaming that fits a state where the root is alive and permutes each group
of its children among itself keeps the children the root has not spawned, and
permutes those it has. -/
private theorem spawned_swaps {groups : List (List Nat)} {ρ : Renaming} {state : State} (fits : ρ.Fits state)
    (swaps : Closure.RootSwaps groups ρ) (alive : state.alive [] = true) :
    (∀ n, (state.process []).children < n → ρ.number [] n = n) ∧
      ∀ q ≤ (state.process []).children, ∃ p ≤ (state.process []).children, ρ.number [] p = q := by
  have shift := ρ.number_shift_of_alive fits alive
  have next := Closure.next_root_fixed swaps shift
  have above : ∀ n, (state.process []).children < n → ρ.number [] n = n := by
    intro n lt
    obtain ⟨k, rfl⟩ : ∃ k, n = (state.process []).children + 1 + k := ⟨n - (state.process []).children - 1, by omega⟩
    rw [ρ.number_shift (fun m le => shift m (Nat.le_trans (Renaming.nextFree_le _) le)) k, next]
  refine ⟨above, onto_of_injective (ρ.injective []) fun p le => ?_⟩
  apply Nat.le_of_not_lt
  intro lt
  have := ρ.injective [] _ _ (above _ lt)
  omega

/-- The root's counter of children, renamed by a renaming that keeps the child
it spawns next. -/
private theorem children_kept {ρ : Renaming} {state : State}
    (next : ρ.number [] ((state.process []).children + 1) = (state.process []).children + 1) :
    ((ρ.state state).process []).children = (state.process []).children := by
  have := ρ.process_state state []
  rw [Renaming.name_nil] at this
  rw [this, Renaming.process_children]
  unfold Renaming.renameChildren
  split <;> simp_all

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
    (⟨computation, finish, wait, loop'⟩ : Concurrent.Kernel.Task Term).inLoop =
      (⟨computation, finish, wait, loop⟩ : Concurrent.Kernel.Task Term).inLoop := by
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

private theorem inLoop_below {task task' : Concurrent.Kernel.Task Term} (below : TaskBelow .positive task task')
    (inLoop' : task'.inLoop = true) : task.inLoop = true := by
  cases below with
  | @same β computation finish wait loop loop' _ => rw [inLoop_loop computation finish wait loop' loop]; exact inLoop'
  | idle waits _ => rcases waits with rfl | rfl <;> rfl

private theorem inLoop_renamed {ρ : Renaming} {owner : PID} {task task' : Concurrent.Kernel.Task Term}
    (renamed : TaskRenamed ρ owner (ResultRenamed.Same ρ) task task') (inLoop : task.inLoop = true) :
    task'.inLoop = true := by
  obtain ⟨computation, finish, wait, loop⟩ := task
  obtain ⟨computation', finish', wait', loop'⟩ := task'
  obtain ⟨related, computes, -, waits, -⟩ := renamed
  simp only at computes waits
  cases waits with
  | none =>
    cases computes <;> simp_all [Concurrent.Kernel.Task.inLoop, Renaming.request]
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
      | cons => simp [Concurrent.Kernel.Task.inLoop] at inLoop
    | _ => simp [Concurrent.Kernel.Task.inLoop] at inLoop

private theorem left_renamed (servers : Nat) {ρ : Renaming}
    (serverFixed : ∀ server < servers, ρ.number [] (server + 1) = server + 1)
    {entry entry' : PID × Concurrent.Kernel.Task Term}
    (renamed : entry'.1 = ρ.name entry.1 ∧ TaskRenamed ρ entry.1 (ResultRenamed.Same ρ) entry.2 entry'.2)
    (left' : left servers entry = true) : left servers entry' = true := by
  obtain ⟨pid, task⟩ := entry
  obtain ⟨pid', task'⟩ := entry'
  obtain ⟨rfl, tasked⟩ := renamed
  simp only [left, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq,
    Bool.not_eq_true'] at left' ⊢
  rcases left' with root | ⟨⟨⟨⟨server, inside, same⟩, inLoop⟩, settled⟩, recurred⟩
  · subst root; exact .inl (Renaming.name_nil ρ)
  · subst same
    obtain ⟨_, _, _, _, loops⟩ := id tasked
    refine .inr ⟨⟨⟨⟨server, inside, ?_⟩, inLoop_renamed tasked inLoop⟩,
      by rw [show task'.loop.unsettled = task.loop.unsettled from loops.marks unsettledArgument_rename]; exact settled⟩,
      by rw [show task'.loop.lapsing = task.loop.lapsing from loops.marks lapsingArgument_rename]; exact recurred⟩
    show [ρ.number [] server.succ] = _
    rw [serverFixed server inside]

private theorem done_below (servers clients : Nat) {config config' : Config Term}
    (below : ConfigBelow .positive config config') (done' : done servers clients config' = true) :
    done servers clients config = true := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩ <;>
    rcases config' with _ | ⟨state', tasks', finished', exhausted'⟩
  all_goals try exact absurd below id
  obtain ⟨rfl, tasksBelow, rfl, rfl⟩ := below
  have pids := Closure.pids_of_rel (first := fun entry : PID × Concurrent.Kernel.Task Term => entry.1)
    (second := fun entry : PID × Concurrent.Kernel.Task Term => entry.1) tasksBelow
  simp only [done, Bool.and_eq_true] at done' ⊢
  refine ⟨⟨⟨done'.1.1.1, by simpa only [any_pid pids] using done'.1.1.2⟩,
    by simpa only [any_pid pids] using done'.1.2⟩, ?_⟩
  refine all_of_rel_back tasksBelow (fun entry entry' related left' => ?_) done'.2
  obtain ⟨pid, task⟩ := entry
  obtain ⟨pid', task'⟩ := entry'
  obtain ⟨same, below⟩ := related
  simp only at same below
  subst same
  simp only [left, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at left' ⊢
  rcases left' with root | ⟨⟨⟨server, inLoop⟩, settled⟩, recurred⟩
  · exact .inl root
  · exact .inr ⟨⟨⟨server, inLoop_below below inLoop⟩,
      by show task.loop.marks _ = _; rw [Loop.marks, below.argument]; exact settled⟩,
      by show task.loop.marks _ = _; rw [Loop.marks, below.argument]; exact recurred⟩

/-- What a renaming that fits a configuration's state and permutes each group
of the root's clients among itself does to the configuration, while the root
runs: it keeps the root's servers and counter of children, and every client the
root spawned is the renaming of one it spawned. -/
private theorem renamed_clients (servers clients : Nat) {groups : List (List Nat)}
    (grouped : ∀ group ∈ groups, ∀ n ∈ group, servers < n ∧ n ≤ servers + clients) {ρ : Renaming} {state : State}
    {tasks : List (PID × Concurrent.Kernel.Task Term)} (fits : ρ.Fits state) (swaps : Closure.RootSwaps groups ρ)
    (alive : ∀ entry ∈ tasks, state.alive entry.1 = true) (rooted : tasks.any (·.1 == []) = true) :
    ((ρ.state state).process []).children = (state.process []).children ∧
      (∀ server < servers, ρ.number [] (server + 1) = server + 1) ∧
      ∀ client < clients, servers + client + 1 ≤ (state.process []).children →
        ∃ index < clients, ρ.name [servers + index + 1] = [servers + client + 1] ∧
          servers + index + 1 ≤ (state.process []).children := by
  have rootAlive : state.alive [] = true := by
    obtain ⟨entry, inside, same⟩ := List.any_eq_true.mp rooted
    simp only [beq_iff_eq] at same
    rw [← same]
    exact alive entry inside
  obtain ⟨above, onto⟩ := spawned_swaps fits swaps rootAlive
  refine ⟨children_kept (above _ (Nat.lt_succ_self _)), fun server lt => ?_, fun client lt spawned => ?_⟩
  · exact swaps.2 _ fun group inside member => by have := (grouped group inside _ member).1; omega
  · obtain ⟨p, le, same⟩ := onto (servers + client + 1) spawned
    -- The client it renames is a client too.
    have clientP : servers < p ∧ p ≤ servers + clients := by
      by_cases inGroup : ∃ group ∈ groups, servers + client + 1 ∈ group
      · obtain ⟨group, inside, member⟩ := inGroup
        exact grouped group inside p ((swaps.1 group inside p).mp (same ▸ member))
      · have fixed := swaps.2 (servers + client + 1) fun group inside member => inGroup ⟨group, inside, member⟩
        have : p = servers + client + 1 := ρ.injective [] _ _ (same.trans fixed.symm)
        omega
    refine ⟨p - servers - 1, by omega, ?_, by omega⟩
    show [ρ.number [] _] = _
    rw [show servers + (p - servers - 1) + 1 = p by omega, same]

private theorem done_renamed (servers clients : Nat) {groups : List (List Nat)}
    (grouped : ∀ group ∈ groups, ∀ n ∈ group, servers < n ∧ n ≤ servers + clients) {ρ : Renaming}
    {state : State} {tasks : List (PID × Concurrent.Kernel.Task Term)} {finished : Option (Except Exception Term)}
    {exhausted : Bool} {config' : Config Term} (fits : ρ.Fits state) (swaps : Closure.RootSwaps groups ρ)
    (alive : ∀ entry ∈ tasks, state.alive entry.1 = true)
    (renamed : ConfigRenamed ρ (ResultRenamed.Same ρ) (.running state tasks finished exhausted) config')
    (done' : done servers clients (.running state tasks finished exhausted) = true) :
    done servers clients config' = true := by
  rcases config' with _ | ⟨state', tasks', finished', exhausted'⟩
  · exact absurd renamed id
  obtain ⟨rfl, tasksRenamed, -, rfl⟩ := renamed
  simp only [done, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.not_eq_eq_eq_not,
    Bool.not_true] at done' ⊢
  obtain ⟨⟨⟨count, rooted⟩, gone⟩, left'⟩ := done'
  obtain ⟨spawned, serverFixed, preimage⟩ := renamed_clients servers clients grouped fits swaps alive rooted
  refine ⟨⟨⟨by rw [spawned]; exact count, by rw [← Renaming.name_nil ρ, anyPid_name tasksRenamed]; exact rooted⟩,
    fun client lt => ?_⟩, List.all_eq_true.mp (all_of_rel tasksRenamed
      (fun _ _ related left' => left_renamed servers serverFixed related left') (List.all_eq_true.mpr left'))⟩
  obtain ⟨index, lt', named, -⟩ := preimage client lt (by omega)
  rw [← named, anyPid_name tasksRenamed]
  exact gone index lt'

private theorem safe_renamed (servers clients : Nat) {groups : List (List Nat)}
    (grouped : ∀ group ∈ groups, ∀ n ∈ group, servers < n ∧ n ≤ servers + clients) {ρ : Renaming}
    {state : State} {tasks : List (PID × Concurrent.Kernel.Task Term)} {finished : Option (Except Exception Term)}
    {exhausted : Bool} {config' : Config Term} (fits : ρ.Fits state) (swaps : Closure.RootSwaps groups ρ)
    (alive : ∀ entry ∈ tasks, state.alive entry.1 = true)
    (renamed : ConfigRenamed ρ (ResultRenamed.Same ρ) (.running state tasks finished exhausted) config')
    (safe' : safe servers clients (.running state tasks finished exhausted) = true) :
    safe servers clients config' = true := by
  rcases config' with _ | ⟨state', tasks', finished', exhausted'⟩
  · exact absurd renamed id
  obtain ⟨rfl, tasksRenamed, finishes, rfl⟩ := renamed
  cases exhausted'
  · simp only [safe, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
      at safe' ⊢
    obtain ⟨⟨⟨⟨finishes', rooted⟩, none'⟩, served⟩, clients'⟩ := safe'
    obtain ⟨spawned, serverFixed, preimage⟩ := renamed_clients servers clients grouped fits swaps alive rooted
    have isNone : finished'.isNone = finished.isNone := by cases finishes <;> rfl
    refine ⟨⟨⟨⟨by rw [isNone]; exact finishes', ?_⟩,
      List.all_eq_true.mp (by rw [spent_renamed tasksRenamed]; exact List.all_eq_true.mpr none')⟩,
      fun server lt => ?_⟩, fun client lt => ?_⟩
    · rw [← Renaming.name_nil ρ, anyPid_name tasksRenamed]; exact rooted
    · rw [spawned]
      rcases served server lt with early | present
      · exact .inl early
      · right
        have named : ρ.name [server + 1] = [server + 1] := by
          show [ρ.number [] (server + 1)] = _
          rw [serverFixed server lt]
        rw [← named, anyPid_name tasksRenamed]
        exact present
    · rw [spawned]
      by_cases early : (state.process []).children < servers + client + 1
      · exact .inl (.inl early)
      · obtain ⟨index, lt', named, spawnedIndex⟩ := preimage client lt (by omega)
        rcases clients' index lt' with (late | present) | ended'
        · omega
        · left; right
          rw [← named, anyPid_name tasksRenamed]
          exact present
        · right
          rw [← named, publishedOf_state, publishedOf_name, ended_rename]
          exact ended'
  · simp [safe] at safe'

/-- Prove the root of a law whose clients take any number of turns related to
itself by every renaming that keeps the root's children but the instances of
each role (`Lynx.Servers.roleGroups`), as `Lynx.Servers.safely_of_closed` needs
(`Lynx.Servers.root.equivariant`). A root that publishes checks the pids it
spawned, so only renamings that keep every child relate it. The names,
modules and arguments of its servers and roles, and the argument of its
collector, if any, have no pids or references, and each callback, the
collector's included, and each entry of the program's function table
(`Lynx.Term.FunTable.Equivariant`) are proven by `lynx_injected_equivariant`
from the equivariance of the functions it calls. -/
syntax "lynx_injected_root_equivariant" : tactic

/-- Prove what the closure search assumes of a law's ghosts
(`Lynx.Concurrent.Kernel.Closure.GhostsAlike`), as `Lynx.Servers.safely_of_closed`
needs: evaluation in the kernel shows the root goes on alike whatever pid it
spawns an instance of a role with, and that the instances of a role start
alike. The runner implements it (`Lynx.Concurrent.evalGhostsAlike`). -/
syntax (name := ghostsAlikeTactic) "lynx_injected_ghosts_alike" : tactic

private theorem safe_perm (servers clients : Nat) {state : State} {tasks tasks' : List (PID × Concurrent.Kernel.Task Term)}
    {finished : Option (Except Exception Term)} {exhausted : Bool} (perm : tasks.Perm tasks') :
    safe servers clients (.running state tasks finished exhausted) =
      safe servers clients (.running state tasks' finished exhausted) := by
  cases exhausted
  · simp only [safe, perm.all_eq, perm.any_eq]
  · rfl

private theorem done_perm (servers clients : Nat) {state : State} {tasks tasks' : List (PID × Concurrent.Kernel.Task Term)}
    {finished : Option (Except Exception Term)} {exhausted : Bool} (perm : tasks.Perm tasks') :
    done servers clients (.running state tasks finished exhausted) =
      done servers clients (.running state tasks' finished exhausted) := by
  simp only [done, perm.all_eq, perm.any_eq]

/-- What `Lynx.Concurrent.Kernel.Closure.closed_sound_uncanceled` gives of a law's runs. -/
private theorem accepted_of_closed_groups {computation : Result} {servers : Nat} {roles : List Nat} {budget : Nat}
    {reduce : Bool} (groups : List (List Nat))
    (closes : Closure.closed computation
      (fun config => safe servers roles.sum config && config.uncanceled) budget
      (stuck := done servers roles.sum) (groups := groups) (reduce := reduce) = true)
    (grouped : ∀ group ∈ groups, ∀ n ∈ group, servers < n ∧ n ≤ servers + roles.sum)
    (equivariant : ∀ ρ : Renaming, (∀ n, (∀ group ∈ groups, n ∉ group) → ρ.number [] n = n) →
      Equivariant.Rel ρ [] computation computation)
    (alike : Closure.GhostsAlike computation (fun _ => 0) groups) :
    ∀ turns elapsed events config, Run (.start {} computation elapsed turns) events config →
      safe servers roles.sum config = true ∧ config.uncanceled = true ∧ Closure.StuckMeets (done servers roles.sum) config :=
  Closure.closed_sound_uncanceled closes
    (fun ρ swaps => equivariant ρ swaps.2) alike (fun _ _ _ => by simp [safe])
    (fun _ _ _ _ _ _ fits swaps alive renamed accepted =>
      safe_renamed servers roles.sum grouped fits swaps alive renamed accepted)
    (fun _ _ below accepted => safe_below servers roles.sum below accepted)
    (fun config => by simp only [safe_withElapsed])
    (fun _ _ _ _ _ _ fits swaps alive renamed done' => done_renamed servers roles.sum grouped fits swaps alive renamed done')
    (fun _ _ below done' => done_below servers roles.sum below done')
    (fun config => done_withElapsed servers roles.sum _ config)
    (fun _ _ _ _ _ perm accepted => (safe_perm servers roles.sum perm).trans accepted)
    (fun _ _ _ _ _ perm done' => (done_perm servers roles.sum perm).trans done')
    (fun _ _ _ _ _ _ reachable alone forced accepted =>
      safe_forced servers roles.sum reachable alone forced accepted)

private theorem safely_of_closed_groups {computation : Result} {servers : Nat} {roles : List Nat} {budget : Nat}
    {reduce : Bool} (groups : List (List Nat))
    (closes : Closure.closed computation
      (fun config => safe servers roles.sum config && config.uncanceled) budget
      (stuck := done servers roles.sum) (groups := groups) (reduce := reduce) = true)
    (grouped : ∀ group ∈ groups, ∀ n ∈ group, servers < n ∧ n ≤ servers + roles.sum)
    (equivariant : ∀ ρ : Renaming, (∀ n, (∀ group ∈ groups, n ∉ group) → ρ.number [] n = n) →
      Equivariant.Rel ρ [] computation computation)
    (alike : Closure.GhostsAlike computation (fun _ => 0) groups) :
    safely servers roles computation := fun turns elapsed events last run => by
  obtain ⟨accepted, -, stops⟩ := accepted_of_closed_groups groups closes grouped equivariant alike (some turns) elapsed
    events last run
  exact ⟨accepted, stops⟩

/-- A law's runs are all safe, and done once they have no steps, when the
closure search closes over them, accepting only configurations that are safe
and never read the time a timer yet to fire had left, and finding those without
steps done, and the law's root computation is related to itself by every
renaming that keeps the root's children outside the groups of its clients, as
`lynx_injected_root_equivariant` proves when it is not given
(`Lynx.Concurrent.Equivariant.Rel`). The search makes one the configurations
that differ by a permutation of the instances of each role (`roleGroups`): the
root's history as it spawns each starts the instance fresh
(`Lynx.Concurrent.Kernel.Closure.ghostsFor`), and evaluation shows that the root goes
on alike whatever pid it spawned, and that the instances of a role start alike
(`lynx_injected_ghosts_alike`). -/
theorem safely_of_closed {computation : Result} {servers : Nat} {roles : List Nat} {budget : Nat}
    (closes : Closure.closed computation
      (fun config => safe servers roles.sum config && config.uncanceled) budget
      (stuck := done servers roles.sum) (groups := roleGroups servers roles) = true)
    (equivariant : ∀ ρ : Renaming, (∀ n, (∀ group ∈ roleGroups servers roles, n ∉ group) → ρ.number [] n = n) →
      Equivariant.Rel ρ [] computation computation := by lynx_injected_root_equivariant)
    (alike : Closure.GhostsAlike computation (fun _ => 0) (roleGroups servers roles) := by lynx_injected_ghosts_alike) :
    safely servers roles computation :=
  safely_of_closed_groups _ closes (roleGroups_clients servers roles) equivariant alike

end Lynx.Servers

end
