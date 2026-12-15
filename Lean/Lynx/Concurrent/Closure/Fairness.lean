module

public import Lynx.Concurrent.Closure
public import Lynx.Concurrent.Closure.Progress
public import Lynx.Concurrent.Fair
public import Lynx.Concurrent.Elapsed
public import Lynx.Concurrent.Equivariant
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

/-! Fair paths against the closure graph, for the soundness of the progress
check (`progress_sound`, `Lynx/Concurrent/Closure/Reduced.lean`).

A path's configurations from its first running one on (`Trail`), retimed to
the time elapsed the search takes, which they read nowhere as they cancel no
timer yet to fire, are each below one a run with more turns reaches, with
histories alike once keys erase them, which takes the trail's steps alike
(`Shadow.step`). A client that waits from some point on walks the product
graph along edges where it does not start its next turn, so the certificate
keeps an actor able at every node and taken along none of its edges
(`Certificate.walk`), and so does a settle certificate along a walk of the
closure graph that takes again and again edges along which a process starts
its next turn with a state that has not settled, or that leave a key whose
configuration is not settled (`SettleCertificate.walk`). -/

namespace Lynx.Concurrent.Kernel.Closure

-- Keys compare and hash terms as written.
attribute [local instance] Lynx.Term.decEqWritten Lynx.Term.hashableWritten
open Lynx

/-- Loops above `slack` turns, whatever the other's have. -/
abbrev _root_.Lynx.Concurrent.Kernel.Counts.above (slack : Nat) : Counts := fun _ remaining' => slack < remaining'

/-- The steps of a path from a running configuration on, each with the key of
the step the configuration takes, and what it reaches, which the path gives
more turns. -/
structure Trail where
  config : Nat → Config Term
  event : Nat → Event
  key : Nat → Key
  next : Nat → Config Term
  tagged : ∀ n, ∃ forced, (key n, event n, next n, forced) ∈ (config n).taggedSteps
  refilled : ∀ n, (next n).Refilled (config (n + 1))
  unspent : ∀ n, (config n).unspent = true

/-- The histories after a step of a configuration. -/
def histStep (config : Config Term) (hist : Hist) (key : Key) (event : Event)
    (fresh : PID → List Input → PID → Bool) : Hist :=
  match config with
  | .running state tasks _ _ => hist.step state tasks key event fresh
  | .start .. => hist

/-- The histories of a trail's processes. -/
def Trail.hist (trail : Trail) (fresh : PID → List Input → PID → Bool) : Nat → Hist
  | 0 => Hist.initial (trail.config 0).tasks
  | n + 1 => histStep (trail.config n) (trail.hist fresh n) (trail.key n) (trail.event n) fresh

/-- Histories alike as keys erase them. -/
def HistErased (hist hist' : Hist) : Prop :=
  ∀ processId, (hist.lookup processId).map eraseHistory = (hist'.lookup processId).map eraseHistory

/-- A run of a program with `turns` turns, whose configuration is above a
trail's at a step, with loops above `slack` turns, and has histories alike. -/
structure Shadow (trail : Trail) (fixed : Fixed) (computation : Result Term) (elapsed : PID → Nat → Nat)
    (rootsR : List (PID × Task Term)) (turns slack n : Nat) (config : Config Term) (hist : Hist) : Prop where
  run : ∃ events, Run (.start {} computation elapsed (some turns)) events config
  explained : Explained elapsed rootsR config.tasks hist
  below : ConfigBelow (.above slack) (trail.config n) config
  erased : HistErased hist (trail.hist fixed.fresh n)

/-! ### Facts about lists and numbers -/

/-- A sequence of numbers that never increases is constant from some point on. -/
theorem _root_.Nat.eventually_constant {f : Nat → Nat} (antitone : ∀ n, f (n + 1) ≤ f n) :
    ∃ start, ∀ n, start ≤ n → f n = f start := by
  have below : ∀ n m, n ≤ m → f m ≤ f n := by
    intro n m le
    induction le with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans (antitone _) ih
  suffices ∀ bound start, f start ≤ bound → ∃ start', ∀ n, start' ≤ n → f n = f start' from this _ 0 (Nat.le_refl _)
  intro bound
  induction bound with
  | zero =>
    intro start zero
    refine ⟨start, fun n le => ?_⟩
    have := below start n le
    omega
  | succ bound ih =>
    intro start le
    by_cases stays : ∀ n, start ≤ n → f n = f start
    · exact ⟨start, stays⟩
    · simp only [Classical.not_forall] at stays
      obtain ⟨n, le', differs⟩ := stays
      have := below start n le'
      exact ih n (by omega)

/-- A property that holds somewhere holds first somewhere. -/
theorem _root_.Nat.exists_least {P : Nat → Prop} :
    ∀ bound n, n ≤ bound → P n → ∃ least, P least ∧ ∀ earlier < least, ¬ P earlier
  | 0, n, _, holds => ⟨n, holds, fun _ lt => absurd lt (by omega)⟩
  | bound + 1, n, le, holds => by
    by_cases before : ∃ earlier < n, P earlier
    · obtain ⟨earlier, lt, holds'⟩ := before
      exact Nat.exists_least bound earlier (by omega) holds'
    · exact ⟨n, holds, fun earlier lt holds' => before ⟨earlier, lt, holds'⟩⟩

theorem _root_.List.mapM_some_mem {γ δ : Type _} {f : γ → Option δ} :
    ∀ {l : List γ} {l' : List δ}, l.mapM f = some l' → ∀ {x}, x ∈ l → ∃ y ∈ l', f x = some y
  | [], _, _, _, inside => by cases inside
  | head :: rest, l', mapped, x, inside => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at mapped
    obtain ⟨y, found, ys, rest', rfl⟩ := mapped
    rcases List.mem_cons.mp inside with rfl | later
    · exact ⟨y, List.mem_cons_self, found⟩
    · obtain ⟨z, member, found'⟩ := List.mapM_some_mem rest' later
      exact ⟨z, List.mem_cons_of_mem _ member, found'⟩

theorem _root_.List.foldl_and_true {γ : Type _} (p : γ → Bool) :
    ∀ (l : List γ) (init : Bool), l.foldl (fun ok x => ok && p x) init = true → ∀ x ∈ l, p x = true
  | [], _, _, _, inside => by cases inside
  | head :: rest, init, holds, x, inside => by
    simp only [List.foldl_cons] at holds
    have early : ∀ (l : List γ) (b : Bool), l.foldl (fun ok x => ok && p x) b = true → b = true := by
      intro l
      induction l with
      | nil => intro b h; exact h
      | cons y ys ih => intro b h; have := ih _ h; simp only [Bool.and_eq_true] at this; exact this.1
    rcases List.mem_cons.mp inside with rfl | later
    · have := early rest _ holds
      simp only [Bool.and_eq_true] at this
      exact this.2
    · exact List.foldl_and_true p rest _ holds x later

theorem _root_.List.mapM_getElem?_some {γ δ : Type _} {f : γ → Option δ} :
    ∀ {l : List γ} {l' : List δ}, l.mapM f = some l' → ∀ {index : Nat} {x : γ}, l[index]? = some x →
      ∃ y, f x = some y ∧ l'[index]? = some y
  | [], _, _, _, _, found => by simp at found
  | head :: rest, l', mapped, index, x, found => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at mapped
    obtain ⟨y, found', ys, rest', rfl⟩ := mapped
    cases index with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst found
      exact ⟨y, found', rfl⟩
    | succ index =>
      simp only [List.getElem?_cons_succ] at found ⊢
      exact List.mapM_getElem?_some rest' found

/-- What a certificate checks of one key's entry for a client. -/
private theorem verify_entry {nodes : Config Term → PID → Bool} {skips : Edge → List PID}
    {keys : List (Config Term × List Actor × List Edge)}
    {certificate : Certificate} (verified : certificate.verify nodes skips keys = true) {index : Nat}
    {config : Config Term} {able : List Actor} {edges : List Edge}
    (found : keys[index]? = some (config, able, edges)) :
    (∀ client ∈ pidsOf config, nodes config client = true →
      ∃ entry, List.lookup client (certificate.entries.getD index []) = some entry) ∧
    ∀ client rank starved, List.lookup client (certificate.entries.getD index []) = some (rank, starved) →
      (∀ actor ∈ starved, actor ∈ able) ∧ ∀ edge ∈ edges, client ∉ skips edge →
        ∀ client', List.lookup client edge.rename = some client' →
          ∀ rank' starved', List.lookup client' (certificate.entries.getD edge.target []) = some (rank', starved') →
            rank' ≤ rank ∧ (rank' = rank → starved ≠ [] ∧ ∀ actor ∈ starved, takes edge.actors actor = false ∧
              ∃ renamed, renameActor edge actor = some renamed ∧ renamed ∈ starved') := by
  simp only [Certificate.verify, Kernel.all_eq, Kernel.zipIdx_eq, List.all_eq_true] at verified
  rw [Kernel.pidBEq_eq] at verified
  have each := verified ((config, able, edges), index) (List.mem_zipIdx_iff_getElem?.mpr found)
  simp only [Kernel.contains_eq, Kernel.lookup_eq, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem, Option.isSome_iff_exists] at each
  obtain ⟨complete, entries⟩ := each
  refine ⟨fun client alive member => ?_, fun client rank starved lookup => ?_⟩
  · rcases complete client alive with outside | present
    · rw [member] at outside; cases outside
    · exact present
  · obtain ⟨starvedAble, edged⟩ := entries (client, rank, starved) (mem_of_lookup lookup)
    refine ⟨starvedAble, fun edge inside waiting client' renames rank' starved' lookup' => ?_⟩
    rcases edged edge inside with iterating | kept
    · exact absurd iterating waiting
    simp only [renames, lookup'] at kept
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, List.all_eq_true] at kept
    obtain ⟨le, differ | ⟨nonempty, each⟩⟩ := kept
    · exact ⟨le, fun same => absurd same differ⟩
    refine ⟨le, fun _ => ⟨nonempty, fun actor member => ?_⟩⟩
    have := each actor member
    revert this
    cases renameActor edge actor with
    | none => simp
    | some renamed => simp only [List.contains_iff_mem]; exact fun ⟨a, b⟩ => ⟨a, _, rfl, b⟩

/-- A walk of a process's nodes of the product of the closure graph, along
edges that do not skip it, keeps, from some node on, an actor able at every
node it passes, taken along none of its edges, and renamed along each into the
next. -/
theorem Certificate.walk {nodes : Config Term → PID → Bool} {skips : Edge → List PID}
    {keys : List (Config Term × List Actor × List Edge)}
    {certificate : Certificate} (verified : certificate.verify nodes skips keys = true)
    (index : Nat → Nat) (client : Nat → PID) (edge : Nat → Edge)
    (config : Nat → Config Term) (able : Nat → List Actor) (edges : Nat → List Edge)
    (found : ∀ n, keys[index n]? = some (config n, able n, edges n))
    (along : ∀ n, edge n ∈ edges n) (target : ∀ n, (edge n).target = index (n + 1))
    (alive : ∀ n, client n ∈ pidsOf (config n)) (isClient : ∀ n, nodes (config n) (client n) = true)
    (waits : ∀ n, client n ∉ skips (edge n))
    (renamed : ∀ n, List.lookup (client n) (edge n).rename = some (client (n + 1))) :
    ∃ start, ∃ actor : Nat → Actor, ∀ n, start ≤ n → actor n ∈ able n ∧
      takes (edge n).actors (actor n) = false ∧ renameActor (edge n) (actor n) = some (actor (n + 1)) := by
  have entryOf : ∀ n, ∃ rank starved,
      List.lookup (client n) (certificate.entries.getD (index n) []) = some (rank, starved) := fun n => by
    obtain ⟨⟨rank, starved⟩, found'⟩ := (verify_entry verified (found n)).1 _ (alive n) (isClient n)
    exact ⟨rank, starved, found'⟩
  let rank := fun n => Classical.choose (entryOf n)
  let starved := fun n => Classical.choose (Classical.choose_spec (entryOf n))
  have entry : ∀ n, List.lookup (client n) (certificate.entries.getD (index n) []) = some (rank n, starved n) :=
    fun n => Classical.choose_spec (Classical.choose_spec (entryOf n))
  have step := fun n => ((verify_entry verified (found n)).2 _ _ _ (entry n)).2 (edge n) (along n) (waits n) _
    (renamed n) (rank (n + 1)) (starved (n + 1)) (by rw [target]; exact entry (n + 1))
  have able' := fun n => ((verify_entry verified (found n)).2 _ _ _ (entry n)).1
  obtain ⟨start, constant⟩ := Nat.eventually_constant (fun n => (step n).1)
  have same : ∀ n, start ≤ n → rank (n + 1) = rank n := fun n le =>
    (constant (n + 1) (by omega)).trans (constant n le).symm
  obtain ⟨first, firstMem⟩ := List.exists_mem_of_ne_nil _ ((step start).2 (same start (Nat.le_refl _))).1
  let seq : Nat → Actor := fun k => Nat.rec first (fun k actor => (renameActor (edge (start + k)) actor).getD actor) k
  have seq_succ : ∀ k, seq (k + 1) = (renameActor (edge (start + k)) (seq k)).getD (seq k) := fun _ => rfl
  have inside : ∀ k, seq k ∈ starved (start + k) := by
    intro k
    induction k with
    | zero => exact firstMem
    | succ k ih =>
      obtain ⟨-, renamed', h, mem⟩ := ((step (start + k)).2 (same _ (by omega))).2 _ ih
      rw [seq_succ, h]
      exact mem
  have along' : ∀ k, renameActor (edge (start + k)) (seq k) = some (seq (k + 1)) ∧
      takes (edge (start + k)).actors (seq k) = false := by
    intro k
    obtain ⟨taken, renamed', h, -⟩ := ((step (start + k)).2 (same _ (by omega))).2 _ (inside k)
    rw [seq_succ, h]
    exact ⟨rfl, taken⟩
  refine ⟨start, fun n => seq (n - start), fun n le => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = start + k := ⟨n - start, by omega⟩
  have shift : start + k + 1 - start = k + 1 := by omega
  simp only [Nat.add_sub_cancel_left, shift]
  exact ⟨able' _ _ (inside k), (along' k).2, (along' k).1⟩

/-- What a settle certificate checks of one key's entry. -/
private theorem settle_verify_entry {keys : List (Config Term × List Actor × List Edge)}
    {certificate : SettleCertificate} (verified : certificate.verify keys = true) {index : Nat}
    {config : Config Term} {able : List Actor} {edges : List Edge}
    (found : keys[index]? = some (config, able, edges)) :
    (∀ actor ∈ (certificate.entry index).2, actor ∈ able) ∧
    ∀ edge ∈ edges, (certificate.entry edge.target).1 ≤ (certificate.entry index).1 ∧
      ((certificate.entry edge.target).1 = (certificate.entry index).1 →
        (edge.unsettled = true ∨ config.settled = false → (certificate.entry index).2 ≠ []) ∧
        ∀ actor ∈ (certificate.entry index).2, takes edge.actors actor = false ∧
          ∃ renamed, renameActor edge actor = some renamed ∧
            renamed ∈ (certificate.entry edge.target).2) := by
  simp only [SettleCertificate.verify, Kernel.all_eq, Kernel.zipIdx_eq, List.all_eq_true] at verified
  have each := verified ((config, able, edges), index) (List.mem_zipIdx_iff_getElem?.mpr found)
  simp only [Kernel.contains_eq, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at each
  obtain ⟨starvedAble, edged⟩ := each
  refine ⟨starvedAble, fun edge inside => ?_⟩
  have kept := edged edge inside
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, List.all_eq_true] at kept
  obtain ⟨le, differ | ⟨settled, each⟩⟩ := kept
  · exact ⟨le, fun same => absurd same differ⟩
  refine ⟨le, fun _ => ⟨fun unsettled => ?_, fun actor member => ?_⟩⟩
  · rcases settled with ⟨settledE, settledC⟩ | nonempty
    · rcases unsettled with unsettled | unsettled
      · rw [settledE] at unsettled; cases unsettled
      · rw [settledC] at unsettled; cases unsettled
    · exact nonempty
  · have := each actor member
    revert this
    cases renameActor edge actor with
    | none => simp
    | some renamed => simp only [List.contains_iff_mem]; exact fun ⟨a, b⟩ => ⟨a, _, rfl, b⟩

/-- A walk of the closure graph that takes again and again edges along which
a process starts its next turn with a state that has not settled, or that
leave a key whose configuration is not settled, keeps, from some key on, an
actor able at every key it passes, taken along none of its edges, and renamed
along each into the next. -/
theorem SettleCertificate.walk {keys : List (Config Term × List Actor × List Edge)}
    {certificate : SettleCertificate} (verified : certificate.verify keys = true)
    (index : Nat → Nat) (edge : Nat → Edge)
    (config : Nat → Config Term) (able : Nat → List Actor) (edges : Nat → List Edge)
    (found : ∀ n, keys[index n]? = some (config n, able n, edges n))
    (along : ∀ n, edge n ∈ edges n) (target : ∀ n, (edge n).target = index (n + 1))
    (again : ∀ m, ∃ n, m ≤ n ∧ ((edge n).unsettled = true ∨ (config n).settled = false)) :
    ∃ start, ∃ actor : Nat → Actor, ∀ n, start ≤ n → actor n ∈ able n ∧
      takes (edge n).actors (actor n) = false ∧ renameActor (edge n) (actor n) = some (actor (n + 1)) := by
  let rank := fun n => (certificate.entry (index n)).1
  let starved := fun n => (certificate.entry (index n)).2
  have step := fun n => (settle_verify_entry verified (found n)).2 (edge n) (along n)
  have able' := fun n => (settle_verify_entry verified (found n)).1
  have stepAt : ∀ n, rank (n + 1) ≤ rank n ∧ (rank (n + 1) = rank n →
      ((edge n).unsettled = true ∨ (config n).settled = false → starved n ≠ []) ∧
        ∀ actor ∈ starved n, takes (edge n).actors actor = false ∧
        ∃ renamed, renameActor (edge n) actor = some renamed ∧ renamed ∈ starved (n + 1)) := by
    intro n
    have := step n
    rw [target] at this
    exact this
  obtain ⟨settled, constant⟩ := Nat.eventually_constant (fun n => (stepAt n).1)
  have same : ∀ n, settled ≤ n → rank (n + 1) = rank n := fun n le =>
    (constant (n + 1) (by omega)).trans (constant n le).symm
  obtain ⟨start, le, unsettled⟩ := again settled
  obtain ⟨first, firstMem⟩ := List.exists_mem_of_ne_nil _ (((stepAt start).2 (same start le)).1 unsettled)
  let seq : Nat → Actor := fun k => Nat.rec first (fun k actor => (renameActor (edge (start + k)) actor).getD actor) k
  have seq_succ : ∀ k, seq (k + 1) = (renameActor (edge (start + k)) (seq k)).getD (seq k) := fun _ => rfl
  have inside : ∀ k, seq k ∈ starved (start + k) := by
    intro k
    induction k with
    | zero => exact firstMem
    | succ k ih =>
      obtain ⟨-, renamed', h, mem⟩ := ((stepAt (start + k)).2 (same _ (by omega))).2 _ ih
      rw [seq_succ, h]
      exact mem
  have along' : ∀ k, renameActor (edge (start + k)) (seq k) = some (seq (k + 1)) ∧
      takes (edge (start + k)).actors (seq k) = false := by
    intro k
    obtain ⟨taken, renamed', h, -⟩ := ((stepAt (start + k)).2 (same _ (by omega))).2 _ (inside k)
    rw [seq_succ, h]
    exact ⟨rfl, taken⟩
  refine ⟨start, fun n => seq (n - start), fun n le' => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = start + k := ⟨n - start, by omega⟩
  have shift : start + k + 1 - start = k + 1 := by omega
  simp only [Nat.add_sub_cancel_left, shift]
  exact ⟨able' _ _ (inside k), (along' k).2, (along' k).1⟩

/-! ### Actors of steps -/

/-- The actor a step's key stands for (`Lynx.Concurrent.Kernel.Event.actor`). -/
def _root_.Lynx.Concurrent.Kernel.Key.actor : Key → Actor
  | .own processId | .choose processId _ => .own processId
  | .handle processId => .handle processId
  | .link processId _ | .phase processId | .release processId _ => .ended processId
  | .unpark processId => .unpark processId
  | .fire reference => .timer reference
  | .commit => .commit

theorem renameKey_actor (ρ : Renaming) (key : Key) : (renameKey ρ key).actor = key.actor.rename ρ := by
  cases key <;> rfl

theorem Actor.rename_inj (ρ : Renaming) {actor actor' : Actor} (same : actor.rename ρ = actor'.rename ρ) :
    actor = actor' := by
  cases actor <;> cases actor' <;> simp_all [Actor.rename]

/-- A process's own step is its own. -/
theorem own_actor {state : State} {processId : PID} {task : Task Term} {transition : Transition Term}
    (mem : transition ∈ task.own state processId) : transition.event.actor = .own processId := by
  rcases task with ⟨computation, finish, wait, loop⟩
  cases wait with
  | some w => simp [Task.own] at mem
  | none =>
  cases computation with
  | receive timeout select next =>
    simp only [Task.own] at mem
    split at mem
    · simp at mem; subst mem; rfl
    · repeat' split at mem
      all_goals first
        | simp at mem; done
        | (simp at mem; subst mem; rfl)
  | request query next =>
    simp only [Task.own] at mem
    repeat' split at mem
    all_goals first
      | (simp at mem; done)
      | (simp at mem; subst mem; rfl)
  | error e => cases e <;> simp [Task.own, Task.returned, Task.ended] at mem <;> subst mem <;> rfl
  | _ => simp [Task.own, Task.returned, Task.ended] at mem <;> subst mem <;> rfl

/-- Handling a signal is the process's handling. -/
theorem handle_actor {state : State} {processId : PID} {task : Task Term} {transition : Transition Term}
    (mem : transition ∈ task.handle state processId) : transition.event.actor = .handle processId := by
  simp only [Task.handle] at mem
  split at mem
  · cases mem
  · repeat' split at mem
    all_goals (simp only [List.mem_singleton] at mem; subst mem; rfl)

/-- The event of a step is its key's actor's. -/
theorem tagged_actor {config : Config Term} {key : Key} {event : Event} {next : Config Term} {forced : Bool}
    (mem : (key, event, next, forced) ∈ config.taggedSteps) : event.actor = key.actor := by
  match config, mem with
  | .start .., mem => simp [Config.taggedSteps] at mem
  | .running _ _ _ true, mem => simp [Config.taggedSteps] at mem
  | .running state tasks finished false, mem =>
  simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
    Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
    Prod.mk.injEq] at mem
  rcases mem with ((((⟨⟨before, ⟨processId, task⟩, after⟩, split, (own | choose) | handle⟩ |
    ⟨⟨processId, _⟩, -, (link | phase) | release⟩) | ⟨⟨processId, task⟩, -, unpark⟩) | ⟨timer, -, rfl, rfl, rfl, -⟩) |
    ⟨update, -, rfl, rfl, rfl, -⟩)
  · obtain ⟨transition, inside, rfl, rfl, rfl, -⟩ := own
    exact own_actor inside
  · obtain ⟨⟨transition, index⟩, inside, rfl, rfl, rfl, -⟩ := choose
    rcases task with ⟨computation, finish, wait, loop⟩
    rcases wait with _ | ⟨_ | _ | _ | domain, next⟩
    all_goals try (simp [Task.choices] at inside)
    have found := List.mem_zipIdx_iff_getElem?.mp inside
    simp only [List.getElem?_map, Option.map_eq_some_iff] at found
    obtain ⟨value, -, rfl⟩ := found
    rfl
  · obtain ⟨transition, inside, rfl, rfl, rfl, -⟩ := handle
    exact handle_actor inside
  · obtain ⟨target, -, found⟩ := link
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨_, -, rfl, rfl, rfl, -⟩ := found
    rfl
  · split at phase
    · simp only [List.mem_singleton, Prod.mk.injEq] at phase
      obtain ⟨rfl, rfl, rfl, -⟩ := phase
      rfl
    · cases phase
  · obtain ⟨target, -, found⟩ := release
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨_, -, rfl, rfl, rfl, -⟩ := found
    rfl
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at unpark
    obtain ⟨_, -, rfl, rfl, rfl, -⟩ := unpark
    rfl
  · rfl
  · rfl

/-! ### Paths from their first running configuration -/

theorem Counts.Steps.above (slack : Nat) : Counts.Steps (.above (slack + 1)) (.above slack) :=
  ⟨fun more _ => by omega, fun more => by omega, fun more => by omega⟩

/-- What every configuration of a shadow's run satisfies. -/
theorem Shadow.ready {trail : Trail} {fixed : Fixed} {computation : Result Term} {elapsed : PID → Nat → Nat}
    {rootsR : List (PID × Task Term)} {turns slack n : Nat} {config : Config Term} {hist : Hist}
    (shadow : Shadow trail fixed computation elapsed rootsR turns slack n config hist) : config.Ready elapsed := by
  obtain ⟨events, run⟩ := shadow.run
  exact Config.Ready.run' (⟨⟨⟨rfl, trivial, trivial⟩, trivial⟩, trivial, trivial⟩ :
    (Config.start {} computation elapsed (some turns) : Config Term).Ready elapsed) run

theorem HistErased.symm {hist hist' : Hist} (erased : HistErased hist hist') : HistErased hist' hist :=
  fun processId => (erased processId).symm

theorem HistErased.extend {hist hist' : Hist} (erased : HistErased hist hist') (processId : PID)
    {input input' : Input} (same : eraseStep input = eraseStep input') :
    HistErased (hist.extend processId input) (hist'.extend processId input') := by
  intro other
  rw [lookup_extend, lookup_extend]
  split
  · rename_i equal
    subst equal
    have := erased other
    revert this
    cases hist.lookup other <;> cases hist'.lookup other <;> simp [eraseHistory]
    rename_i history history'
    intro sameOrigin sameInputs
    rw [pushInput_filterMap eraseStep_kinds eraseStep_dropped, pushInput_filterMap eraseStep_kinds eraseStep_dropped,
      same, sameInputs]
    exact ⟨sameOrigin, rfl⟩
  · exact erased other

/-- Inputs alike but for turns are erased alike. -/
theorem eraseStep_of_eraseTurns {input input' : Input} (same : input.eraseTurns = input'.eraseTurns) :
    eraseStep input = eraseStep input' := by
  simp only [eraseStep]
  by_cases waits : input = .wait (.choose [])
  · subst waits
    have := eraseTurns_wait same.symm
    subst this
    rfl
  · have waits' : input' ≠ .wait (.choose []) := fun equal => by
      subst equal
      exact waits (eraseTurns_wait same)
    simp only [waits, waits', ↓reduceIte, same]

/-- Two processes below one another are both or neither found. -/
theorem lookup_below {counts : Counts} {tasks tasks' : List (PID × Task Term)} (below : TasksBelow counts tasks tasks')
    (processId : PID) :
    (tasks.lookup processId = none ∧ tasks'.lookup processId = none) ∨ ∃ task task',
      tasks.lookup processId = some task ∧ tasks'.lookup processId = some task' ∧ TaskBelow counts task task' := by
  have related := ListRel.lookup (related := fun _ task task' => TaskBelow counts task task')
    (f := id) (fun _ _ same => same) (fun _ _ rel => ⟨rel.1.symm, rel.2⟩) processId below
  simp only [id] at related
  revert related
  cases tasks.lookup processId <;> cases tasks'.lookup processId <;> intro related <;> cases related
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨_, _, rfl, rfl, by assumption⟩

/-- Histories alike as keys erase them stay so after a step of processes
alike but for their turns, which take in the same inputs but for turns. -/
theorem histStep_erased {counts : Counts} {state : State} {tasks tasks' : List (PID × Task Term)}
    (below : TasksBelow counts tasks tasks') {hist hist' : Hist} (erased : HistErased hist hist') {key : Key}
    {event event' : Event} {fresh : PID → List Input → PID → Bool}
    (freshErased : ∀ origin inputs inputs' child, inputs.filterMap eraseStep = inputs'.filterMap eraseStep →
      fresh origin inputs child = fresh origin inputs' child)
    (owns : ∀ processId, key = .own processId → ∀ task task', tasks.lookup processId = some task →
      tasks'.lookup processId = some task' →
      (task.ownInput state processId).eraseTurns = (task'.ownInput state processId).eraseTurns) :
    HistErased (hist.step state tasks key event fresh) (hist'.step state tasks' key event' fresh) := by
  cases key with
  | own processId =>
    unfold Hist.step
    rcases lookup_below below processId with ⟨found, found'⟩ | ⟨task, task', found, found', -⟩
    · simp only [found, found']
      exact erased
    simp only [found, found']
    have same := owns processId rfl task task' found found'
    have extended := erased.extend processId (eraseStep_of_eraseTurns same)
    generalize task.ownInput state processId = input at same extended ⊢
    generalize task'.ownInput state processId = input' at same extended ⊢
    have lookupsSame := erased processId
    by_cases spawning : ∃ child, input = .spawn child
    · obtain ⟨child, rfl⟩ := spawning
      have := eraseTurns_spawn same.symm
      subst this
      revert lookupsSame
      cases hist.lookup processId <;> cases hist'.lookup processId <;> simp [eraseHistory]
      · exact extended
      rename_i history history'
      obtain ⟨origin, inputs, digest⟩ := history
      obtain ⟨origin', inputs', digest'⟩ := history'
      simp only
      intro sameOrigin sameInputs
      subst sameOrigin
      rw [freshErased origin inputs inputs' child sameInputs]
      split
      · intro other
        simp only [List.lookup_cons]
        split
        · rfl
        · exact erased.extend processId rfl other
      · intro other
        simp only [List.lookup_cons]
        split
        · simp [eraseHistory, eraseStep, sameInputs]
        · exact extended other
    · have spawning' : ¬ ∃ child, input' = .spawn child := fun ⟨child, equal⟩ => by
        subst equal
        exact spawning ⟨child, eraseTurns_spawn same⟩
      split <;> split
      all_goals first
        | exact extended
        | (exfalso; simp_all)
  | handle processId =>
    unfold Hist.step
    rcases lookup_below below processId with ⟨found, found'⟩ | ⟨task, task', found, found', taskBelow⟩
    · simp only [found, found']
      exact erased
    simp only [found, found']
    rw [handleInput_below state processId taskBelow]
    cases task'.handleInput state processId with
    | none => exact erased
    | some input => exact erased.extend processId rfl
  | choose processId index =>
    unfold Hist.step
    rcases lookup_below below processId with ⟨found, found'⟩ | ⟨task, task', found, found', taskBelow⟩
    · simp only [found, found']
      exact erased
    simp only [found, found']
    cases taskBelow with
    | same loops =>
      rename_i wait _ _
      rcases wait with _ | ⟨_ | _ | _ | domain, next⟩
      all_goals try exact erased
      simp only
      cases domain[index]? with
      | none => exact erased
      | some value => exact erased.extend processId rfl
    | idle waits spent fresh' =>
      rcases waits with rfl | rfl <;> rcases fresh' with rfl | ⟨next', rfl⟩ <;> simp <;> exact erased
  | _ => exact erased

theorem LoopBelow.refilled_above {slack : Nat} {β : Type} {loop loop' loop₂ : Loop β}
    (below : LoopBelow (.above slack) loop loop')
    (refilled : LoopBelow (fun remaining remaining' => remaining ≤ remaining') loop loop₂) :
    LoopBelow (.above slack) loop₂ loop' := by
  cases refilled with
  | top chosen chosen₂ _ => cases below with | top _ chosen' le => exact .top chosen₂ chosen' le
  | turns body _ => cases below with | turns _ le => exact .turns body le
  | withinNone => exact below
  | withinSome _ => exact below

theorem LoopBelow.spent_of_refilled {β : Type} {loop loop₂ : Loop β}
    (refilled : LoopBelow (fun remaining remaining' => remaining ≤ remaining') loop loop₂)
    (spent : loop₂.spent = true) : loop.spent = true := by
  cases refilled <;> first | exact spent | simp [Loop.spent] at spent

theorem TaskBelow.refilled {slack : Nat} {task task' task₂ : Task Term} (below : TaskBelow (.above slack) task task')
    (refilled : task.Refilled task₂) : TaskBelow (.above slack) task₂ task' := by
  cases refilled with
  | refill loops =>
    cases below with
    | same loops' => exact .same (LoopBelow.refilled_above loops' loops)
    | idle waits spent fresh argument =>
      exact .idle waits (fun spent₂ => spent (LoopBelow.spent_of_refilled loops spent₂)) fresh
        (loops.argument.symm.trans argument)

theorem ConfigBelow.refilled {slack : Nat} {config config' config₂ : Config Term}
    (below : ConfigBelow (.above slack) config config') (refilled : config.Refilled config₂) :
    ConfigBelow (.above slack) config₂ config' := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩ <;>
    rcases config' with _ | ⟨state', tasks', finished', exhausted'⟩
  all_goals try exact absurd below id
  rcases config₂ with _ | ⟨state₂, tasks₂, finished₂, exhausted₂⟩
  · exact absurd refilled (by simp [Config.Refilled])
  obtain ⟨rfl, tasksBelow, rfl, rfl⟩ := below
  obtain ⟨rfl, tasksRefilled, rfl, rfl⟩ := refilled
  refine ⟨rfl, ?_, rfl, rfl⟩
  induction tasksBelow generalizing tasks₂ with
  | nil => cases tasksRefilled; exact .nil
  | cons head _ ih =>
    cases tasksRefilled with
    | cons head₂ rest₂ => exact .cons ⟨head₂.1.symm.trans head.1, TaskBelow.refilled head.2 head₂.2⟩ (ih _ rest₂)

/-- Starting to wait for a choice from no values leaves the process waiting
forever. -/
theorem own_choose_none {state : State} {processId : PID} {task : Task Term} {transition : Transition Term}
    (mem : transition ∈ task.own state processId) (event : transition.event = .request processId (.choose []) none) :
    transition.exhausted = false ∧ ∃ entry ∈ transition.tasks, entry.2.idle = true := by
  rcases task with ⟨computation, finish, wait, loop⟩
  cases wait with
  | some w => simp [Task.own] at mem
  | none =>
  cases computation with
  | request query next =>
    simp only [Task.own] at mem
    split at mem
    · split at mem <;> simp only [List.mem_singleton] at mem <;> subst mem
      · cases event
      simp only [Event.request.injEq] at event
      obtain ⟨-, rfl, reply⟩ := event
      cases reply
    · simp only [List.mem_singleton] at mem; subst mem
      simp only [Event.request.injEq, true_and] at event
      obtain ⟨rfl, -⟩ := event
      rename_i answered
      simp [State.request] at answered
    · rename_i wait' state' answered
      simp only [List.mem_singleton] at mem; subst mem
      simp only [Event.request.injEq, true_and] at event
      obtain ⟨rfl, -⟩ := event
      simp only [State.request, Answer.wait.injEq] at answered
      obtain ⟨rfl, -⟩ := answered
      exact ⟨rfl, _, List.mem_singleton_self _, rfl⟩
    · cases mem
  | receive timeout select next =>
    simp only [Task.own] at mem
    split at mem
    · simp at mem; subst mem; cases event
    · repeat' split at mem
      all_goals first
        | simp at mem; done
        | (simp at mem; subst mem; cases event)
  | error e => cases e <;> simp [Task.own, Task.returned, Task.ended] at mem <;> subst mem <;> cases event
  | _ => simp [Task.own, Task.returned, Task.ended] at mem <;> subst mem <;> cases event

/-- A step whose event starts waiting for a choice from no values leaves a
process waiting forever. -/
theorem tagged_choose_none {state : State} {tasks : List (PID × Task Term)} {finished : Option (Except Exception Term)}
    {key : Key} {processId : PID} {next : Config Term} {forced : Bool}
    (mem : (key, .request processId (.choose []) none, next, forced) ∈
      (Config.running state tasks finished false).taggedSteps) :
    ∃ entry ∈ next.tasks, entry.2.idle = true := by
  simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
    Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
    Prod.mk.injEq] at mem
  rcases mem with ((((⟨⟨before, ⟨processId', task⟩, after⟩, split, (own | choose) | handle⟩ |
    ⟨⟨_, _⟩, -, (link | phase) | release⟩) | ⟨⟨_, _⟩, -, unpark⟩) | ⟨_, -, -, event, -⟩) | ⟨_, -, -, event, -⟩)
  · obtain ⟨transition, inside, -, event, rfl, -⟩ := own
    have same : processId' = processId := by
      have := own_actor inside
      rw [event] at this
      simp only [Event.actor, Actor.own.injEq] at this
      exact this.symm
    subst same
    obtain ⟨notExhausted, entry, member, idle⟩ := own_choose_none inside event
    refine ⟨entry, ?_, idle⟩
    simp only [Transition.apply, notExhausted, Bool.false_eq_true, ↓reduceIte, Config.tasks, Kernel.append_eq,
      List.mem_append]
    exact .inl (.inr member)
  · obtain ⟨⟨transition, index⟩, inside, -, event, -⟩ := choose
    rcases task with ⟨computation, finish, wait, loop⟩
    rcases wait with _ | ⟨_ | _ | _ | domain, next⟩
    all_goals try (simp [Task.choices] at inside)
    have found := List.mem_zipIdx_iff_getElem?.mp inside
    simp only [List.getElem?_map, Option.map_eq_some_iff] at found
    obtain ⟨value, -, rfl⟩ := found
    simp at event
  · obtain ⟨transition, inside, -, event, -⟩ := handle
    have := handle_actor inside
    rw [event] at this
    cases this
  · obtain ⟨_, -, found⟩ := link
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨_, -, -, event, -⟩ := found
    cases event
  · split at phase
    · simp only [List.mem_singleton, Prod.mk.injEq] at phase
      obtain ⟨-, event, -⟩ := phase
      cases event
    · cases phase
  · obtain ⟨_, -, found⟩ := release
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨_, -, -, event, -⟩ := found
    cases event
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at unpark
    obtain ⟨_, -, -, event, -⟩ := unpark
    cases event
  · cases event
  · cases event

/-- A configuration with a process waiting forever, given more turns, still has it. -/
theorem spent_of_refilled {config config₂ : Config Term} (refilled : config.Refilled config₂)
    {entry : PID × Task Term} (member : entry ∈ config.tasks) (idle : entry.2.idle = true) :
    config₂.unspent = false := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩
  · simp [Config.tasks] at member
  rcases config₂ with _ | ⟨state₂, tasks₂, finished₂, exhausted₂⟩
  · exact absurd refilled (by simp [Config.Refilled])
  obtain ⟨-, related, -, -⟩ := refilled
  simp only [Config.tasks] at member
  simp only [Config.unspent, Kernel.all_eq, List.all_eq_false]
  induction related with
  | nil => cases member
  | cons head _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · refine ⟨_, List.mem_cons_self, ?_⟩
      have same : ∀ {task task' : Task Term}, task.Refilled task' → task'.idle = task.idle := by
        intro task task' refill
        cases refill with
        | refill loops =>
          rename_i _ _ _ wait _ _
          rcases wait with _ | ⟨w, next⟩
          · rfl
          cases w
          all_goals try rfl
          rename_i domain
          cases domain <;> rfl
      simp [Task.unspent, same head.2, idle]
    · obtain ⟨x, inside, bad⟩ := ih later
      exact ⟨x, List.mem_cons_of_mem _ inside, bad⟩

/-- Whether a request starts a loop's next turn. -/
def _root_.Lynx.Request.isIterate : Request → Bool
  | .iterate .. => true
  | _ => false

/-- Whether a process is about to start its loop's next turn. -/
def _root_.Lynx.Concurrent.Kernel.Task.iterating {α : Type} (task : Task α) : Bool :=
  match task.wait, task.computation with
  | none, .request query _ => query.isIterate
  | _, _ => false

theorem request_iterates (processId other : PID) (query : Request) (reply : Option Term) :
    (Event.request processId query reply).iterates other =
      (query.isIterate && reply.isSome && decide (processId = other)) := by
  cases query <;> cases reply <;> try rfl
  show Kernel.pidEq processId other = _
  rw [Bool.eq_iff_iff, Kernel.pidEq_iff]
  simp [Request.isIterate]

/-- A process's own step starts its next turn exactly when it is about to. -/
theorem own_iterates {state : State} {processId other : PID} {task : Task Term} {transition : Transition Term}
    (mem : transition ∈ task.own state processId) :
    transition.event.iterates other = true ↔ other = processId ∧ task.iterating = true := by
  have actor := own_actor mem
  rcases task with ⟨computation, finish, wait, loop⟩
  cases wait with
  | some w => simp [Task.own] at mem
  | none =>
  cases computation with
  | request query next =>
    simp only [Task.own] at mem
    have plain : (⟨.request query next, finish, none, loop⟩ : Task Term).iterating = query.isIterate := rfl
    rw [plain]
    split at mem
    · split at mem
      · rename_i fused
        simp only [List.mem_singleton] at mem; subst mem
        obtain ⟨rfl, -⟩ := State.fusedSend_eq_some fused
        simp [Event.iterates, Request.isIterate]
      simp only [List.mem_singleton] at mem; subst mem
      show (Event.request processId query (some _)).iterates other = true ↔ _
      rw [request_iterates]
      simp only [Option.isSome_some, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro ⟨iterate, same⟩; exact ⟨same.symm, iterate⟩
      · intro ⟨same, iterate⟩; exact ⟨iterate, same.symm⟩
    all_goals first
      | (simp only [List.mem_singleton] at mem; subst mem
         rename_i answered
         show (Event.request processId query none).iterates other = true ↔ _
         rw [request_iterates]
         simp only [Option.isSome_none, Bool.and_false, Bool.false_and, Bool.false_eq_true, false_iff, not_and]
         intro _ iterate
         cases query <;> simp_all [Request.isIterate, State.request])
      | (simp at mem)
  | receive timeout select next =>
    simp only [Task.own] at mem
    split at mem
    · simp at mem; subst mem; simp [Event.iterates, Task.iterating]
    · repeat' split at mem
      all_goals first
        | simp at mem; done
        | (simp at mem; subst mem; simp [Event.iterates, Task.iterating])
  | error e => cases e <;> simp [Task.own, Task.returned, Task.ended] at mem <;> subst mem <;>
      simp [Event.iterates, Task.iterating]
  | _ => simp [Task.own, Task.returned, Task.ended] at mem <;> subst mem <;> simp [Event.iterates, Task.iterating]

/-- A process renamed is about to start its next turn as the other is. -/
theorem iterating_renamed {ρ : Renaming} {owner : PID} {outcome : Term → Term → Prop} {task task' : Task Term}
    (renamed : TaskRenamed ρ owner outcome task task') (iterating : task.iterating = true) : task'.iterating = true := by
  obtain ⟨computation, finish, wait, loop⟩ := task
  obtain ⟨computation', finish', wait', loop'⟩ := task'
  obtain ⟨related, computes, -, waits, -⟩ := renamed
  simp only at computes waits
  cases waits with
  | some => simp [Task.iterating] at iterating
  | none =>
    cases computes <;> simp_all [Task.iterating, Renaming.request]
    rename_i query _ _ _
    cases query <;> simp_all [Request.isIterate]

/-- A process below another about to start its next turn is about to, or
waits forever. -/
theorem iterating_below {counts : Counts} {task task' : Task Term} (below : TaskBelow counts task task')
    (iterating : task'.iterating = true) : task.iterating = true ∨ task.WaitsForever := by
  cases below with
  | same =>
    left
    revert iterating
    rename_i computation _ wait _ _ _
    rcases wait with _ | ⟨_, _⟩ <;> cases computation <;> exact id
  | idle waits => exact .inr (.mk waits)

/-- A step whose event starts a process's next turn is that process's own
step, which is about to start it. -/
theorem tagged_iterates {state : State} {tasks : List (PID × Task Term)} {finished : Option (Except Exception Term)}
    {key : Key} {event : Event} {next : Config Term} {forced : Bool} {processId : PID}
    (mem : (key, event, next, forced) ∈ (Config.running state tasks finished false).taggedSteps)
    (iterates : event.iterates processId = true) :
    key = .own processId ∧ ∃ task, (processId, task) ∈ tasks ∧ task.iterating = true := by
  simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
    Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
    Prod.mk.injEq] at mem
  rcases mem with ((((⟨⟨before, ⟨processId', task⟩, after⟩, split, (own | choose) | handle⟩ |
    ⟨⟨_, _⟩, -, (link | phase) | release⟩) | ⟨⟨_, _⟩, -, unpark⟩) | ⟨_, -, -, rfl, -⟩) | ⟨_, -, -, rfl, -⟩)
  · obtain ⟨transition, inside, rfl, rfl, -, -⟩ := own
    obtain ⟨rfl, iterating⟩ := (own_iterates inside).mp iterates
    exact ⟨rfl, task, by rw [eq_of_mem_splits split]; exact List.mem_append_right _ List.mem_cons_self, iterating⟩
  · obtain ⟨⟨transition, index⟩, inside, -, rfl, -⟩ := choose
    rcases task with ⟨computation, finish, wait, loop⟩
    rcases wait with _ | ⟨_ | _ | _ | domain, next⟩
    all_goals try (simp [Task.choices] at inside)
    have found := List.mem_zipIdx_iff_getElem?.mp inside
    simp only [List.getElem?_map, Option.map_eq_some_iff] at found
    obtain ⟨value, -, rfl⟩ := found
    simp [Event.iterates] at iterates
  · obtain ⟨transition, inside, -, rfl, -⟩ := handle
    have := handle_actor inside
    revert iterates this
    cases transition.event <;> simp [Event.iterates, Event.actor]
  · obtain ⟨_, -, found⟩ := link
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨_, -, -, rfl, -⟩ := found
    simp [Event.iterates] at iterates
  · split at phase
    · simp only [List.mem_singleton, Prod.mk.injEq] at phase
      obtain ⟨-, rfl, -⟩ := phase
      simp [Event.iterates] at iterates
    · cases phase
  · obtain ⟨_, -, found⟩ := release
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨_, -, -, rfl, -⟩ := found
    simp [Event.iterates] at iterates
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at unpark
    obtain ⟨_, -, -, rfl, -⟩ := unpark
    simp [Event.iterates] at iterates
  · simp [Event.iterates] at iterates
  · simp [Event.iterates] at iterates

/-- A process's own step, of a process about to start its next turn, starts
it, and of one waiting forever, starts waiting. -/
theorem tagged_own {state : State} {tasks : List (PID × Task Term)} {finished : Option (Except Exception Term)}
    {processId : PID} {event : Event} {next : Config Term} {forced : Bool} {task : Task Term}
    (distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1)
    (mem : (.own processId, event, next, forced) ∈ (Config.running state tasks finished false).taggedSteps)
    (inside : (processId, task) ∈ tasks) :
    (task.iterating = true → event.iterates processId = true) ∧
      (task.WaitsForever → event = .request processId (.choose []) none) := by
  simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
    Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
    Prod.mk.injEq] at mem
  rcases mem with ((((⟨⟨before, ⟨processId', task'⟩, after⟩, split, (own | choose) | handle⟩ |
    ⟨⟨_, _⟩, -, (link | phase) | release⟩) | ⟨⟨_, _⟩, -, unpark⟩) | ⟨_, -, key, -⟩) | ⟨_, -, key, -⟩)
  · obtain ⟨transition, possible, keyed, rfl, -, -⟩ := own
    simp only [Key.own.injEq] at keyed
    subst keyed
    have same : task' = task := by
      have here : (processId', task') ∈ tasks := by
        rw [eq_of_mem_splits split]; exact List.mem_append_right _ List.mem_cons_self
      have := (lookup_of_mem distinct here).symm.trans (lookup_of_mem distinct inside)
      simpa using this
    subst same
    exact ⟨fun iterating => (own_iterates possible).mpr ⟨rfl, iterating⟩,
      fun forever => (Task.WaitsForever.own forever possible).1⟩
  all_goals first
    | (obtain ⟨_, -, key, -⟩ := choose; cases key)
    | (obtain ⟨_, -, key, -⟩ := handle; cases key)
    | (obtain ⟨_, -, found⟩ := link
       simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
       obtain ⟨_, -, key, -⟩ := found
       cases key)
    | (split at phase
       · simp only [List.mem_singleton, Prod.mk.injEq] at phase
         obtain ⟨key, -⟩ := phase
         cases key
       · cases phase)
    | (obtain ⟨_, -, found⟩ := release
       simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
       obtain ⟨_, -, key, -⟩ := found
       cases key)
    | (simp only [Option.map_eq_some_iff, Prod.mk.injEq] at unpark
       obtain ⟨_, -, key, -⟩ := unpark
       cases key)
    | cases key

/-- Whether a request starts a loop's next turn with an argument `select`
picks, as the step that answers it shows (`Lynx.Concurrent.Kernel.Event.marks`). -/
def _root_.Lynx.Request.starting (select : Term → Bool) (query : Request) : Bool :=
  (Event.request [] query (some .nil)).marks select

/-- Whether a process is about to start its loop's next turn with an argument
`select` picks. -/
def _root_.Lynx.Concurrent.Kernel.Task.starting {α : Type} (select : Term → Bool) (task : Task α) : Bool :=
  match task.wait, task.computation with
  | none, .request query _ => query.starting select
  | _, _ => false

theorem request_marks (select : Term → Bool) (processId : PID) (query : Request) (reply : Option Term) :
    (Event.request processId query reply).marks select = (query.starting select && reply.isSome) := by
  cases query <;> cases reply <;> simp [Event.marks, Request.starting]

/-- A process's own step starts its next turn with an argument `select`
picks exactly when it is about to. -/
theorem own_marks {select : Term → Bool}
    {state : State} {processId : PID} {task : Task Term} {transition : Transition Term}
    (mem : transition ∈ task.own state processId) : transition.event.marks select = task.starting select := by
  rcases task with ⟨computation, finish, wait, loop⟩
  cases wait with
  | some w => simp [Task.own] at mem
  | none =>
  cases computation with
  | request query next =>
    simp only [Task.own] at mem
    have plain : (⟨.request query next, finish, none, loop⟩ : Task Term).starting select = query.starting select := rfl
    rw [plain]
    split at mem
    · split at mem
      · rename_i fused
        simp only [List.mem_singleton] at mem; subst mem
        obtain ⟨rfl, -⟩ := State.fusedSend_eq_some fused
        rfl
      simp only [List.mem_singleton] at mem; subst mem
      show (Event.request processId query (some _)).marks select = _
      rw [request_marks]
      simp
    all_goals first
      | (simp only [List.mem_singleton] at mem; subst mem
         rename_i answered
         show (Event.request processId query none).marks select = _
         rw [request_marks]
         simp only [Option.isSome_none, Bool.and_false]
         cases query <;> simp_all [Request.starting, Event.marks, State.request])
      | (simp at mem)
  | receive timeout selector next =>
    simp only [Task.own] at mem
    split at mem
    · simp at mem; subst mem; simp [Event.marks, Task.starting]
    · repeat' split at mem
      all_goals first
        | simp at mem; done
        | (simp at mem; subst mem; simp [Event.marks, Task.starting])
  | error e => cases e <;> simp [Task.own, Task.returned, Task.ended] at mem <;> subst mem <;>
      simp [Event.marks, Task.starting]
  | _ => simp [Task.own, Task.returned, Task.ended] at mem <;> subst mem <;> simp [Event.marks, Task.starting]

/-- A process renamed is about to start its next turn with an argument `select`
picks as the other is. -/
theorem starting_renamed {select : Term → Bool}
    {ρ : Renaming} {owner : PID} {outcome : Term → Term → Prop} {task task' : Task Term}
    (keeps : Renaming.Keeps select) (renamed : TaskRenamed ρ owner outcome task task') :
    task'.starting select = task.starting select := by
  obtain ⟨computation, finish, wait, loop⟩ := task
  obtain ⟨computation', finish', wait', loop'⟩ := task'
  obtain ⟨related, computes, -, waits, -⟩ := renamed
  simp only at computes waits
  cases waits with
  | some => rfl
  | none =>
    cases computes <;> simp_all [Task.starting, Renaming.request]
    rename_i query _ _ _
    cases query <;> simp_all [Request.starting, Event.marks]
    exact keeps _ _

/-- A process below another is about to start its next turn with a state that
has not settled only if the other is. -/
theorem starting_below {select : Term → Bool}
    {counts : Counts} {task task' : Task Term} (below : TaskBelow counts task task')
    (starting : task.starting select = true) : task'.starting select = true := by
  cases below with
  | same =>
    revert starting
    rename_i computation _ wait _ _ _
    rcases wait with _ | ⟨_, _⟩ <;> cases computation <;> exact id
  | idle waits =>
    rcases waits with rfl | rfl <;> simp [Task.starting, Request.starting, Event.marks] at starting

/-- A step whose event starts a process's next turn with an argument `select`
picks is that process's own step, which is about to. -/
theorem tagged_marks {select : Term → Bool}
    {state : State} {tasks : List (PID × Task Term)} {finished : Option (Except Exception Term)}
    {key : Key} {event : Event} {next : Config Term} {forced : Bool}
    (mem : (key, event, next, forced) ∈ (Config.running state tasks finished false).taggedSteps)
    (marked : event.marks select = true) :
    ∃ processId task, key = .own processId ∧ (processId, task) ∈ tasks ∧ task.starting select = true := by
  simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
    Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
    Prod.mk.injEq] at mem
  rcases mem with ((((⟨⟨before, ⟨processId', task⟩, after⟩, split, (own | choose) | handle⟩ |
    ⟨⟨_, _⟩, -, (link | phase) | release⟩) | ⟨⟨_, _⟩, -, unpark⟩) | ⟨_, -, -, rfl, -⟩) | ⟨_, -, -, rfl, -⟩)
  · obtain ⟨transition, inside, rfl, rfl, -, -⟩ := own
    rw [own_marks inside] at marked
    exact ⟨processId', task, rfl, by rw [eq_of_mem_splits split]; exact List.mem_append_right _ List.mem_cons_self,
      marked⟩
  · obtain ⟨⟨transition, index⟩, inside, -, rfl, -⟩ := choose
    rcases task with ⟨computation, finish, wait, loop⟩
    rcases wait with _ | ⟨_ | _ | _ | domain, next⟩
    all_goals try (simp [Task.choices] at inside)
    have found := List.mem_zipIdx_iff_getElem?.mp inside
    simp only [List.getElem?_map, Option.map_eq_some_iff] at found
    obtain ⟨value, -, rfl⟩ := found
    simp [Event.marks] at marked
  · obtain ⟨transition, inside, -, rfl, -⟩ := handle
    have := handle_actor inside
    revert marked this
    cases transition.event <;> simp [Event.marks, Event.actor]
  · obtain ⟨_, -, found⟩ := link
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨_, -, -, rfl, -⟩ := found
    simp [Event.marks] at marked
  · split at phase
    · simp only [List.mem_singleton, Prod.mk.injEq] at phase
      obtain ⟨-, rfl, -⟩ := phase
      simp [Event.marks] at marked
    · cases phase
  · obtain ⟨_, -, found⟩ := release
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨_, -, -, rfl, -⟩ := found
    simp [Event.marks] at marked
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at unpark
    obtain ⟨_, -, -, rfl, -⟩ := unpark
    simp [Event.marks] at marked
  · simp [Event.marks] at marked
  · simp [Event.marks] at marked

/-- A process's own step is the step of one of its tasks, which is about to
start its next turn with an argument `select` picks exactly when the step
does. -/
theorem tagged_own_task {select : Term → Bool} {state : State} {tasks : List (PID × Task Term)}
    {finished : Option (Except Exception Term)} {processId : PID} {event : Event} {next : Config Term}
    {forced : Bool}
    (mem : (.own processId, event, next, forced) ∈ (Config.running state tasks finished false).taggedSteps) :
    ∃ task, (processId, task) ∈ tasks ∧ event.marks select = task.starting select := by
  simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
    Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
    Prod.mk.injEq] at mem
  rcases mem with ((((⟨⟨before, ⟨processId', task'⟩, after⟩, split, (own | choose) | handle⟩ |
    ⟨⟨_, _⟩, -, (link | phase) | release⟩) | ⟨⟨_, _⟩, -, unpark⟩) | ⟨_, -, key, -⟩) | ⟨_, -, key, -⟩)
  · obtain ⟨transition, possible, keyed, rfl, -, -⟩ := own
    simp only [Key.own.injEq] at keyed
    subst keyed
    exact ⟨task', by rw [eq_of_mem_splits split]; exact List.mem_append_right _ List.mem_cons_self,
      own_marks possible⟩
  all_goals first
    | (obtain ⟨_, -, key, -⟩ := choose; cases key)
    | (obtain ⟨_, -, key, -⟩ := handle; cases key)
    | (obtain ⟨_, -, found⟩ := link
       simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
       obtain ⟨_, -, key, -⟩ := found
       cases key)
    | (split at phase
       · simp only [List.mem_singleton, Prod.mk.injEq] at phase
         obtain ⟨key, -⟩ := phase
         cases key
       · cases phase)
    | (obtain ⟨_, -, found⟩ := release
       simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
       obtain ⟨_, -, key, -⟩ := found
       cases key)
    | (simp only [Option.map_eq_some_iff, Prod.mk.injEq] at unpark
       obtain ⟨_, -, key, -⟩ := unpark
       cases key)
    | cases key

/-- A process's own step starts its next turn with an argument `select`
picks exactly when the process is about to. -/
theorem tagged_own_marks {select : Term → Bool} {state : State} {tasks : List (PID × Task Term)}
    {finished : Option (Except Exception Term)} {processId : PID} {event : Event} {next : Config Term}
    {forced : Bool} {task : Task Term} (distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1)
    (mem : (.own processId, event, next, forced) ∈ (Config.running state tasks finished false).taggedSteps)
    (inside : (processId, task) ∈ tasks) : event.marks select = task.starting select := by
  obtain ⟨task', inside', same⟩ := tagged_own_task mem
  have := (lookup_of_mem distinct inside').symm.trans (lookup_of_mem distinct inside)
  simp only [Option.some.injEq] at this
  rw [same, this]

/-- No step of a trail starts waiting for a choice from no values, which would
leave a process waiting forever. -/
theorem Trail.never_idles (trail : Trail) (n : Nat) (processId : PID) :
    trail.event n ≠ .request processId (.choose []) none := by
  intro same
  obtain ⟨forced, mem⟩ := trail.tagged n
  rw [same] at mem
  have refilled := trail.refilled n
  have unspent := trail.unspent (n + 1)
  revert mem
  generalize trail.config n = current
  intro mem
  rcases current with _ | ⟨state, tasks, finished, _ | _⟩
  · simp [Config.taggedSteps] at mem
  rotate_left
  · simp [Config.taggedSteps] at mem
  obtain ⟨entry, member, idle⟩ := tagged_choose_none mem
  rw [spent_of_refilled refilled member idle] at unspent
  cases unspent

/-- The key `keyOfAny` gives is the one `namedKey` gives. -/
theorem keyOfAny_namedKey (fixed : Fixed) (config : Config Term) (hist : Hist) :
    keyOfAny fixed config hist = (namedKey fixed config hist).map (·.1) := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩
  · rfl
  simp only [keyOfAny, namedKey]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

theorem Shadow.step {trail : Trail} {fixed : Fixed} {computation : Result Term} {elapsed : PID → Nat → Nat}
    {rootsR : List (PID × Task Term)} {turns slack n : Nat} {config : Config Term} {hist : Hist}
    (ghosts : GhostsFit elapsed rootsR fixed)
    (shadow : Shadow trail fixed computation elapsed rootsR turns (slack + 1) n config hist) :
    ∃ forced next, (trail.key n, trail.event n, next, forced) ∈ config.taggedSteps ∧
      Shadow trail fixed computation elapsed rootsR turns slack (n + 1) next
        (histStep config hist (trail.key n) (trail.event n) fixed.fresh) := by
  obtain ⟨forcedPath, memPath⟩ := trail.tagged n
  have ready := shadow.ready
  have below := shadow.below
  have refilled := trail.refilled n
  have unspent := trail.unspent (n + 1)
  have erasedNext : trail.hist fixed.fresh (n + 1) =
      histStep (trail.config n) (trail.hist fixed.fresh n) (trail.key n) (trail.event n) fixed.fresh := rfl
  have erased := shadow.erased
  revert memPath below erased erasedNext
  generalize trail.config n = current
  generalize trail.hist fixed.fresh n = histPath
  intro memPath below erasedNext erased
  rcases current with _ | ⟨state, tasks, finished, _ | _⟩
  · simp [Config.taggedSteps] at memPath
  rotate_left
  · simp [Config.taggedSteps] at memPath
  rcases config with _ | ⟨stateR, tasksR, finishedR, exhaustedR⟩
  · exact absurd below id
  obtain ⟨sameState, tasksBelow, sameFinished, sameExhausted⟩ := below
  subst sameState sameFinished sameExhausted
  have reachable := ready.1
  have within : stateR.elapsed = elapsed := reachable.1.1.2.1
  have normal : stateR.normalize = stateR := reachable.1.2.1
  have distinctR : tasksR.Pairwise fun entry entry' => entry.1 ≠ entry'.1 := reachable.2.1
  have pids := pids_of_rel (first := fun entry : PID × Task Term => entry.1)
    (second := fun entry : PID × Task Term => entry.1) tasksBelow
  have distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1 := by
    have mapped := List.pairwise_map.mpr distinctR
    rw [← pids] at mapped
    exact List.pairwise_map.mp mapped
  rcases taggedStep_below tasksBelow (Counts.Steps.above slack) normal memPath with
    ⟨next', forced', memR, belowNext, owns⟩ | ⟨processId, task, keyed, inside, forever, eventEq, -⟩
  · refine ⟨forced', next', memR, ?_⟩
    have step := Config.step_of_stepOf (Config.stepOf_of_tagged distinctR memR)
    refine ⟨?_, ?_, ConfigBelow.refilled belowNext refilled, ?_⟩
    · obtain ⟨events, run⟩ := shadow.run
      exact ⟨_, run.join (.single step)⟩
    · obtain ⟨state', tasks', finished', exhausted', rfl⟩ := Config.successors_running (_, next') step
      exact Explained.step shadow.explained within ghosts.templates distinctR memR
        (distinctTasks_of_pairwise (reachable.step step).2.1)
    · show HistErased _ (trail.hist fixed.fresh (n + 1))
      rw [erasedNext]
      simp only [histStep]
      refine HistErased.symm (histStep_erased (event := trail.event n) (event' := trail.event n) tasksBelow
        erased.symm ?_ ?_)
      · intro origin inputs inputs' child same
        simp only [Fixed.fresh, same]
      · intro processId keyed task task' found found'
        obtain ⟨task₀, task₀', inside, inside', same⟩ := owns processId keyed
        rw [lookup_of_mem distinct inside] at found
        rw [lookup_of_mem distinctR inside'] at found'
        cases found
        cases found'
        exact same
  · exfalso
    rw [eventEq] at memPath
    obtain ⟨entry, member, idle⟩ := tagged_choose_none memPath
    exact absurd unspent (by rw [spent_of_refilled refilled member idle]; simp)

/-- Keys see only the processes' pids, and their histories erased. -/
theorem erase_ofMemo_congr {state : State} {tasks tasks' : List (PID × Task Term)} {hist hist' : Hist}
    {finished : Option (Except Exception Term)} {exhausted : Bool} (pids : tasks.map (·.1) = tasks'.map (·.1))
    (erased : HistErased hist hist') :
    Canonical.erase (Canonical.Key.ofMemo (MemoKey.of state tasks hist finished exhausted)) =
      Canonical.erase (Canonical.Key.ofMemo (MemoKey.of state tasks' hist' finished exhausted)) := by
  rw [erase_ofMemo, erase_ofMemo]
  have each : ∀ (h : Hist) (l : List (PID × Task Term)), l.map (fun entry => (entry.1, (h.lookup entry.1).map
      fun history => (history.1, eraseInputs history.2.1))) =
      (l.map (·.1)).map fun processId => (processId, (h.lookup processId).map eraseHistory) := by
    intro h l
    simp only [List.map_map]
    congr 1
    funext entry
    simp only [Function.comp, eraseInputs_filterMap]
    rfl
  rw [each, each, pids]
  congr 2
  funext processId
  rw [erased processId]

/-- What holds of where `withStart` starts a search, given its checks, holds
of another search from there. -/
theorem withStart_imp {β γ : Type} {computation : Result Term} {time : Nat → Nat} {groups : List (List Nat)}
    {reduce : Bool} {fail : β} {guard : Bool → β → β}
    {explored : (PID → Nat → Nat) → List (PID × Task Term) → Fixed → Canonical.Key → β}
    {fail' : γ} {guard' : Bool → γ → γ}
    {explored' : (PID → Nat → Nat) → List (PID × Task Term) → Fixed → Canonical.Key → γ}
    (P : β → Prop) (Q : γ → Prop) (failed : ¬ P fail) (guarded : ∀ checked value, P (guard checked value) →
      checked = true ∧ P value)
    (guarded' : ∀ value, Q value → Q (guard' true value))
    (each : ∀ elapsed roots fixed start, P (explored elapsed roots fixed start) → Q (explored' elapsed roots fixed start))
    (holds : P (withStart computation time groups reduce fail guard explored)) :
    Q (withStart computation time groups reduce fail' guard' explored') := by
  unfold withStart at holds ⊢
  dsimp only at holds
  dsimp only
  split at holds
  · rename_i state tasks finished exhausted found
    obtain ⟨checked, inner⟩ := guarded _ _ holds
    rw [checked]
    refine guarded' _ ?_
    split at inner
    · exact each _ _ _ _ inner
    · exact absurd inner failed
  · exact absurd holds failed

theorem lookup_map_back {γ : Type _} {back : PID → PID} :
    ∀ {l : List (PID × γ)} {processId processId' : PID},
      List.lookup processId (l.map fun entry => (back entry.1, entry.1)) = some processId' →
        back processId' = processId ∧ processId' ∈ l.map (·.1)
  | [], _, _, found => by simp at found
  | (p, x) :: rest, processId, processId', found => by
    simp only [List.map_cons, List.lookup_cons] at found
    split at found
    · rename_i same
      simp only [Option.some.injEq] at found
      subst found
      exact ⟨(beq_iff_eq.mp same).symm, by simp⟩
    · obtain ⟨same, inside⟩ := lookup_map_back found
      exact ⟨same, List.mem_cons_of_mem _ inside⟩

theorem lookup_back {γ : Type _} {back : PID → PID} (injective : ∀ p q, back p = back q → p = q) :
    ∀ {l : List (PID × γ)} {processId : PID}, processId ∈ l.map (·.1) →
      List.lookup (back processId) (l.map fun entry => (back entry.1, entry.1)) = some processId
  | [], _, inside => by cases inside
  | (p, x) :: rest, processId, inside => by
    simp only [List.map_cons, List.lookup_cons]
    split
    · rename_i same
      exact congrArg some (injective _ _ (beq_iff_eq.mp same)).symm
    · rename_i differ
      rcases List.mem_cons.mp inside with rfl | later
      · simp at differ
      · exact lookup_back injective later

theorem mem_collect {γ : Type _} (pick : γ → Option Actor) {actor : Actor} :
    ∀ (l : List γ) (found : List Actor), actor ∈ l.foldl (fun found x =>
        match pick x with
        | some picked => if found.contains picked then found else found ++ [picked]
        | none => found) found → actor ∈ found ∨ ∃ x ∈ l, pick x = some actor
  | [], _, member => .inl member
  | x :: rest, found, member => by
    rcases mem_collect pick rest _ member with earlier | later
    · simp only at earlier
      revert earlier
      cases picked : pick x with
      | none => intro earlier; exact .inl earlier
      | some actor' =>
        simp only
        split
        · intro earlier; exact .inl earlier
        · intro earlier
          rcases List.mem_append.mp earlier with old | new
          · exact .inl old
          · simp only [List.mem_singleton] at new
            subst new
            exact .inr ⟨x, List.mem_cons_self, picked⟩
    · obtain ⟨y, inside, picked⟩ := later
      exact .inr ⟨y, List.mem_cons_of_mem _ inside, picked⟩

/-- An actor `able` counts is a process's own step, choice, or handling of a
signal, the sending of a monitor signal it parked, a phase of a process that
ended, a timer firing, or the staged persistent term update becoming visible,
among the steps. -/
theorem mem_able {tagged : List (Key × Event × Config Term × Bool)} {actor : Actor} (inside : actor ∈ able tagged) :
    ∃ step ∈ tagged, ∃ processId, (actor = .own processId ∧ (step.1 = .own processId ∨ ∃ index, step.1 = .choose processId index)) ∨
      (actor = .handle processId ∧ step.1 = .handle processId) ∨ (actor = .unpark processId ∧ step.1 = .unpark processId) ∨
      (actor = .ended processId ∧ (step.1 = .phase processId ∨ (∃ target, step.1 = .link processId target) ∨
        ∃ reference, step.1 = .release processId reference)) ∨
      (∃ reference, actor = .timer reference ∧ step.1 = .fire reference) ∨ (actor = .commit ∧ step.1 = .commit) := by
  rcases mem_collect (fun step : Key × Event × Config Term × Bool => match step.1 with
      | .own processId | .choose processId _ => some (.own processId)
      | .handle processId => some (.handle processId)
      | .link processId _ | .phase processId | .release processId _ => some (.ended processId)
      | .fire reference => some (.timer reference)
      | .commit => some .commit
      | .unpark processId => some (.unpark processId)) tagged [] inside with none | ⟨⟨key, event, next, forced⟩, member, picked⟩
  · cases none
  refine ⟨_, member, ?_⟩
  cases key <;> simp only [Option.some.injEq] at picked <;> subst picked
  · exact ⟨_, .inl ⟨rfl, .inl rfl⟩⟩
  · exact ⟨_, .inr (.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨_, .inr (.inr (.inr (.inl ⟨rfl, .inr (.inl ⟨_, rfl⟩)⟩)))⟩
  · exact ⟨_, .inr (.inr (.inr (.inl ⟨rfl, .inl rfl⟩)))⟩
  · exact ⟨_, .inr (.inr (.inr (.inl ⟨rfl, .inr (.inr ⟨_, rfl⟩)⟩)))⟩
  · exact ⟨_, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩
  · exact ⟨[], .inr (.inr (.inr (.inr (.inl ⟨_, rfl, rfl⟩))))⟩
  · exact ⟨[], .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))⟩
  · exact ⟨_, .inl ⟨rfl, .inr ⟨_, rfl⟩⟩⟩

/-- What a step with a process's key says of the process's task. -/
theorem tagged_task {state : State} {tasks : List (PID × Task Term)} {finished : Option (Except Exception Term)}
    {key : Key} {event : Event} {next : Config Term} {forced : Bool}
    (mem : (key, event, next, forced) ∈ (Config.running state tasks finished false).taggedSteps) :
    (∀ processId, key = .own processId → ∃ task, (processId, task) ∈ tasks ∧ task.own state processId ≠ []) ∧
    (∀ processId index, key = .choose processId index → ∃ task, (processId, task) ∈ tasks ∧
      task.choices state processId ≠ []) ∧
    (∀ processId, key = .handle processId → ∃ task, (processId, task) ∈ tasks ∧
      (state.process processId).queue ≠ []) := by
  simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
    Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
    Prod.mk.injEq] at mem
  have member : ∀ {before after : List (PID × Task Term)} {entry : PID × Task Term},
      (before, entry, after) ∈ splits tasks → entry ∈ tasks := fun split => by
    rw [eq_of_mem_splits split]; exact List.mem_append_right _ List.mem_cons_self
  have none : ∀ {key : Key}, (∀ processId, key ≠ .own processId) → (∀ processId index, key ≠ .choose processId index) →
      (∀ processId, key ≠ .handle processId) →
      (∀ processId, key = .own processId → ∃ task, (processId, task) ∈ tasks ∧ task.own state processId ≠ []) ∧
      (∀ processId index, key = .choose processId index → ∃ task, (processId, task) ∈ tasks ∧
        task.choices state processId ≠ []) ∧
      (∀ processId, key = .handle processId → ∃ task, (processId, task) ∈ tasks ∧
        (state.process processId).queue ≠ []) :=
    fun own choose handle => ⟨fun p same => absurd same (own p), fun p i same => absurd same (choose p i),
      fun p same => absurd same (handle p)⟩
  rcases mem with ((((⟨⟨before, ⟨processId', task⟩, after⟩, split, (own | choose) | handle⟩ |
    ⟨⟨_, _⟩, -, (link | phase) | release⟩) | ⟨⟨_, _⟩, -, unpark⟩) | ⟨_, -, rfl, -⟩) | ⟨_, -, rfl, -⟩)
  · obtain ⟨transition, possible, rfl, -⟩ := own
    refine ⟨fun processId same => ?_, fun _ _ same => ?_, fun _ same => ?_⟩
    · cases same
      exact ⟨task, member split, List.ne_nil_of_mem possible⟩
    · cases same
    · cases same
  · obtain ⟨⟨transition, index⟩, possible, rfl, -⟩ := choose
    refine ⟨fun _ same => ?_, fun processId index' same => ?_, fun _ same => ?_⟩
    · cases same
    rotate_left
    · cases same
    cases same
    exact ⟨task, member split, List.ne_nil_of_mem (List.mem_iff_getElem?.mpr
      ⟨index, (List.mem_zipIdx_iff_getElem?.mp possible)⟩)⟩
  · obtain ⟨transition, possible, rfl, -⟩ := handle
    refine ⟨fun _ same => ?_, fun _ _ same => ?_, fun processId same => ?_⟩
    · cases same
    · cases same
    cases same
    refine ⟨task, member split, fun empty => ?_⟩
    simp [Task.handle, empty] at possible
  · obtain ⟨_, -, found⟩ := link
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨_, -, rfl, -⟩ := found
    exact none (by intros; simp) (by intros; simp) (by intros; simp)
  · split at phase
    · simp only [List.mem_singleton, Prod.mk.injEq] at phase
      obtain ⟨rfl, -⟩ := phase
      exact none (by intros; simp) (by intros; simp) (by intros; simp)
    · cases phase
  · obtain ⟨_, -, found⟩ := release
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨_, -, rfl, -⟩ := found
    exact none (by intros; simp) (by intros; simp) (by intros; simp)
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at unpark
    obtain ⟨_, -, rfl, -⟩ := unpark
    exact none (by intros; simp) (by intros; simp) (by intros; simp)
  · exact none (by intros; simp) (by intros; simp) (by intros; simp)
  · exact none (by intros; simp) (by intros; simp) (by intros; simp)

/-- A process with an own step, a choice, or a signal queued enables its actor. -/
theorem enables_of_task {state : State} {tasks : List (PID × Task Term)} {finished : Option (Except Exception Term)}
    (distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1) {processId : PID} {task : Task Term}
    (inside : (processId, task) ∈ tasks) :
    (task.own state processId ≠ [] → (Config.running state tasks finished false).Enables (.own processId)) ∧
    (task.choices state processId ≠ [] → (Config.running state tasks finished false).Enables (.own processId)) ∧
    ((state.process processId).queue ≠ [] →
      (Config.running state tasks finished false).Enables (.handle processId)) := by
  obtain ⟨before, after, rfl⟩ := List.mem_iff_append.mp inside
  have split := mem_splits (before := before) (after := after) (item := (processId, task))
  have taggedOf : ∀ {key event next forced}, (key, event, next, forced) ∈
      (Config.running state (before ++ (processId, task) :: after) finished false).taggedSteps →
      (Config.running state (before ++ (processId, task) :: after) finished false).Enables key.actor :=
    fun mem => ⟨_, _, Config.step_of_stepOf (Config.stepOf_of_tagged distinct mem), tagged_actor mem⟩
  refine ⟨fun own => ?_, fun chooses => ?_, fun queued => ?_⟩
  · obtain ⟨transition, possible⟩ := List.exists_mem_of_ne_nil _ own
    obtain ⟨forced, mem⟩ : ∃ forced, (Key.own processId, transition.event,
        transition.apply before after finished false, forced) ∈
        (Config.running state (before ++ (processId, task) :: after) finished false).taggedSteps := ⟨_, by
      simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
        Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
        Prod.mk.injEq]
      exact .inl (.inl (.inl (.inl ⟨_, split, .inl (.inl ⟨transition, possible, rfl, rfl, rfl, rfl⟩)⟩)))⟩
    exact taggedOf mem
  · obtain ⟨transition, possible⟩ := List.exists_mem_of_ne_nil _ chooses
    obtain ⟨index, found⟩ := List.mem_iff_getElem?.mp possible
    refine taggedOf (key := .choose processId index) (event := transition.event)
      (next := transition.apply before after finished false) (forced := false) ?_
    simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
      Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
      Prod.mk.injEq]
    exact .inl (.inl (.inl (.inl ⟨_, split, .inl (.inr ⟨(transition, index),
      List.mem_zipIdx_iff_getElem?.mpr found, rfl, rfl, rfl, trivial⟩)⟩)))
  · have handled : task.handle state processId ≠ [] := by
      simp only [Task.handle]
      split
      · contradiction
      · repeat' split
        all_goals simp
    obtain ⟨transition, possible⟩ := List.exists_mem_of_ne_nil _ handled
    obtain ⟨forced, mem⟩ : ∃ forced, (Key.handle processId, transition.event,
        transition.apply before after finished false, forced) ∈
        (Config.running state (before ++ (processId, task) :: after) finished false).taggedSteps := ⟨_, by
      simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
        Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
        Prod.mk.injEq]
      exact .inl (.inl (.inl (.inl ⟨_, split, .inr ⟨transition, possible, rfl, rfl, rfl, rfl⟩⟩)))⟩
    exact taggedOf mem

/-- The progress check finding that every client progresses closes the
closure search over the program's runs. -/
theorem closed_of_progressChecked {computation : Result Term} {accept stuck : Config Term → Bool} {budget : Nat}
    {time : Nat → Nat} {clients : List PID} {groups : List (List Nat)} {settle recur : Bool}
    (checks : progressChecked computation accept budget clients time stuck groups settle recur = true) :
    closed computation accept budget time stuck groups = true := by
  unfold progressChecked at checks
  have holds : ∃ stats, progressCheck computation accept budget clients time stuck groups settle recur =
      .progresses stats := by
    revert checks
    cases progressCheck computation accept budget clients time stuck groups settle recur <;> simp
  unfold progressCheck at holds
  unfold closed
  refine withStart_imp (fun verdict : Verdict => ∃ stats, verdict = .progresses stats) (· = true)
    (fun failed => by obtain ⟨_, same⟩ := failed; cases same) (fun checked verdict holds => ?_)
    (fun _ holds => by simp [holds]) (fun elapsed roots fixed start holds => ?_) holds
  · cases checked
    · obtain ⟨_, same⟩ := holds; cases same
    · exact ⟨rfl, holds⟩
  · obtain ⟨stats, same⟩ := holds
    revert same
    cases explore elapsed roots fixed accept stuck budget (budget + 1) [start]
      (({} : Std.HashMap Canonical.Key Nat).insert start 0) <;> simp


/-! ### From paths to trails -/

/-- The start phase goes alike for every time elapsed. -/
theorem started_go_retime (elapsed : PID → Nat → Nat) :
    ∀ (fuel : Nat) (config : Config Term),
      started.go (config.withElapsed elapsed) fuel = (started.go config fuel).map (·.withElapsed elapsed)
  | 0, _ => rfl
  | fuel + 1, config => by
    rcases config with ⟨env, computation, elapsed', turns⟩ | ⟨state, tasks, finished, exhausted⟩
    · simp only [started.go]
      have quiet : (Config.start env computation elapsed' turns : Config Term).cancelsTimer = false := rfl
      rw [Config.retime_successors _ _ quiet]
      cases (Config.start env computation elapsed' turns).successors with
      | nil => rfl
      | cons first rest =>
        cases rest with
        | nil => exact started_go_retime elapsed fuel first.2
        | cons => rfl
    · rfl

/-- A path goes through the start phase, its configurations before running
ones starting, to one with more turns than where the phase ends. -/
theorem path_starts {first : Config Term} (path : Path first) :
    ∀ (fuel index : Nat) (result : Config Term), started.go (path.config index) fuel = some result →
      ∃ start, index ≤ start ∧ (∀ other, index ≤ other → other < start →
        ∃ env computation elapsed turns, path.config other = .start env computation elapsed turns) ∧
        result.Refilled (path.config start)
  | 0, _, _, found => by simp [started.go] at found
  | fuel + 1, index, result, found => by
    simp only [started.go] at found
    split at found
    · simp only [Option.some.injEq] at found
      subst found
      refine ⟨index, Nat.le_refl _, fun other le lt => by omega, ?_⟩
      rename_i same
      rw [same]
      exact Config.Refilled.refl _
    · rename_i env computation elapsed turns same
      split at found
      · rename_i event next only
        obtain ⟨next', step, refilled⟩ := path.steps index
        unfold Step at step
        rw [only] at step
        simp only [List.mem_singleton, Prod.mk.injEq] at step
        obtain ⟨-, rfl⟩ := step
        rcases next' with ⟨env', computation', elapsed'', turns'⟩ | ⟨state, tasks, finished, exhausted⟩
        · have equal : path.config (index + 1) = .start env' computation' elapsed'' turns' := refilled.symm
          rw [← equal] at found
          obtain ⟨start, le, starting, refilledEnd⟩ := path_starts path fuel (index + 1) result found
          refine ⟨start, by omega, fun other le' lt => ?_, refilledEnd⟩
          by_cases equal : other = index
          · subst equal; exact ⟨_, _, _, _, same⟩
          · exact starting other (by omega) lt
        · cases fuel with
          | zero => simp [started.go] at found
          | succ fuel =>
            simp only [started.go, Option.some.injEq] at found
            subst found
            refine ⟨index + 1, by omega, fun other le lt => ?_, refilled⟩
            have : other = index := by omega
            subst this
            exact ⟨_, _, _, _, same⟩
      · simp at found

/-- Configurations that keep running, each stepping to one the next refills. -/
theorem Trail.ofSteps (config : Nat → Config Term) (event : Nat → Event) (next : Nat → Config Term)
    (steps : ∀ n, Step (config n) (event n) (next n)) (refilled : ∀ n, (next n).Refilled (config (n + 1)))
    (unspent : ∀ n, (config n).unspent = true)
    (running : ∀ n, ∃ state tasks finished, config n = .running state tasks finished false) :
    ∃ trail : Trail, trail.config = config ∧ trail.event = event ∧ trail.next = next := by
  have tagged : ∀ n, ∃ key forced, (key, event n, next n, forced) ∈ (config n).taggedSteps := by
    intro n
    obtain ⟨state, tasks, finished, same⟩ := running n
    have step := steps n
    rw [same] at step ⊢
    exact Config.tagged_of_step step
  exact ⟨⟨config, event, fun n => Classical.choose (tagged n), next,
    fun n => Classical.choose_spec (tagged n), refilled, unspent⟩, rfl, rfl, rfl⟩

/-- A path whose configuration runs from some point on is a trail from there. -/
theorem trail_of_path {first : Config Term} (path : Path first) (unspent : path.Unspent) {start : Nat}
    {state : State} {tasks : List (PID × Task Term)} {finished : Option (Except Exception Term)} {exhausted : Bool}
    (running : path.config start = .running state tasks finished exhausted) :
    ∃ (trail : Trail) (next : Nat → Config Term), (∀ n, trail.config n = path.config (start + n)) ∧
      (∀ n, trail.event n = path.event (start + n)) ∧ (∀ n, trail.next n = next n) ∧
      ∀ n, Step (path.config (start + n)) (path.event (start + n)) (next n) := by
  have stepping := fun index => path.steps index
  let next := fun n => Classical.choose (stepping (start + n))
  have spec := fun n => Classical.choose_spec (stepping (start + n))
  have runs : ∀ n, ∃ state tasks finished, path.config (start + n) = .running state tasks finished false := by
    intro n
    have runsAny : ∃ state tasks finished exhausted, path.config (start + n) =
        .running state tasks finished exhausted := by
      induction n with
      | zero => exact ⟨_, _, _, _, running⟩
      | succ n ih =>
        obtain ⟨state, tasks, finished, exhausted, same⟩ := ih
        obtain ⟨nextN, step, refilled⟩ := stepping (start + n)
        rw [same] at step
        cases exhausted
        · obtain ⟨state', tasks', finished', exhausted', running'⟩ := Config.successors_running _ step
          simp only at running'
          rw [running'] at refilled
          rcases current : path.config (start + (n + 1)) with _ | ⟨s, t, f, e⟩
          · rw [show start + n + 1 = start + (n + 1) from rfl, current] at refilled
            exact absurd refilled (by simp [Config.Refilled])
          · exact ⟨s, t, f, e, rfl⟩
        · simp [Step, Config.successors] at step
    obtain ⟨state, tasks, finished, exhausted, same⟩ := runsAny
    obtain ⟨nextN, step, -⟩ := stepping (start + n)
    rw [same] at step
    cases exhausted
    · exact ⟨_, _, _, same⟩
    · simp [Step, Config.successors] at step
  obtain ⟨trail, configs, events, nexts⟩ := Trail.ofSteps (fun n => path.config (start + n))
    (fun n => path.event (start + n)) next (fun n => (spec n).1) (fun n => (spec n).2) (fun n => unspent _) runs
  exact ⟨trail, next, fun n => by rw [configs], fun n => by rw [events], fun n => by rw [nexts], fun n => (spec n).1⟩

/-- A run with more turns takes a trail's steps alike, above it. -/
theorem runShadow_step {trail : Trail} {computation : Result Term} {elapsed : PID → Nat → Nat} {turns slack n : Nat}
    {config : Config Term} (run : ∃ events, Run (.start {} computation elapsed (some turns)) events config)
    (below : ConfigBelow (.above (slack + 1)) (trail.config n) config) :
    ∃ next, (∃ events, Run (.start {} computation elapsed (some turns)) events next) ∧
      ConfigBelow (.above slack) (trail.config (n + 1)) next := by
  obtain ⟨events, runR⟩ := run
  have ready := Config.Ready.run' (⟨⟨⟨rfl, trivial, trivial⟩, trivial⟩, trivial, trivial⟩ :
    (Config.start {} computation elapsed (some turns) : Config Term).Ready elapsed) runR
  obtain ⟨forcedPath, memPath⟩ := trail.tagged n
  have refilled := trail.refilled n
  revert memPath below
  generalize trail.config n = current
  intro below memPath
  rcases current with _ | ⟨state, tasks, finished, _ | _⟩
  · simp [Config.taggedSteps] at memPath
  rotate_left
  · simp [Config.taggedSteps] at memPath
  rcases config with _ | ⟨stateR, tasksR, finishedR, exhaustedR⟩
  · exact absurd below id
  obtain ⟨sameState, tasksBelow, sameFinished, sameExhausted⟩ := below
  subst sameState sameFinished sameExhausted
  have normal : stateR.normalize = stateR := ready.1.1.2.1
  have distinctR : tasksR.Pairwise fun entry entry' => entry.1 ≠ entry'.1 := ready.1.2.1
  rcases taggedStep_below tasksBelow (Counts.Steps.above slack) normal memPath with
    ⟨next', forced', memR, belowNext, -⟩ | ⟨processId, task, -, -, -, eventEq, -⟩
  · have step := Config.step_of_stepOf (Config.stepOf_of_tagged distinctR memR)
    exact ⟨next', ⟨_, runR.join (.single step)⟩, ConfigBelow.refilled belowNext refilled⟩
  · exact absurd eventEq (trail.never_idles n processId)

/-- A process below another cancels a timer yet to fire only if the other does. -/
theorem cancelsTimer_below {counts : Counts} {config config' : Config Term} (below : ConfigBelow counts config config')
    (cancels : config.cancelsTimer = true) : config'.cancelsTimer = true := by
  rcases config with _ | ⟨state, tasks, finished, _ | _⟩
  · simp [Config.cancelsTimer] at cancels
  rotate_left
  · simp [Config.cancelsTimer] at cancels
  rcases config' with _ | ⟨state', tasks', finished', exhausted'⟩
  · exact absurd below id
  obtain ⟨rfl, tasksBelow, rfl, rfl⟩ := below
  simp only [Config.cancelsTimer, Kernel.any_eq, List.any_eq_true] at cancels ⊢
  obtain ⟨⟨processId, task⟩, inside, cancelsTask⟩ := cancels
  obtain ⟨⟨processId', task'⟩, inside', -, tasked⟩ := ListRel.mem tasksBelow _ inside
  refine ⟨_, inside', ?_⟩
  simp only at tasked cancelsTask ⊢
  cases tasked with
  | same loops =>
    revert cancelsTask
    rename_i computation _ wait _ _
    rcases wait with _ | ⟨_, _⟩ <;> cases computation <;> exact id
  | idle waits =>
    rcases waits with rfl | rfl <;> simp [Task.cancelsTimer, requestCancelsTimer] at cancelsTask

/-- The configuration where the start phase ends, given more turns, is below
one with any number of turns above `slack`. -/
theorem below_start {state : State} {computation₀ : Result Term} {turns : Nat} {config : Config Term}
    (refilled : (Config.running state [([], Task.root computation₀ (some turns))] none false).Refilled config)
    {slack bigger : Nat} (more : slack < bigger) :
    ConfigBelow (.above slack) config (.running state [([], Task.root computation₀ (some bigger))] none false) := by
  rcases config with _ | ⟨state', tasks', finished', exhausted'⟩
  · exact absurd refilled (by simp [Config.Refilled])
  obtain ⟨rfl, tasksRefilled, rfl, rfl⟩ := refilled
  refine ⟨rfl, ?_, rfl, rfl⟩
  cases tasksRefilled with
  | @cons _ entry _ _ head rest =>
    cases rest
    obtain ⟨processId, task⟩ := entry
    obtain ⟨same, refill⟩ := head
    refine .cons ⟨same.symm, ?_⟩ .nil
    simp only at refill ⊢
    cases refill with
    | refill loops =>
      cases loops with
      | top _ chosen _ => exact .same (.top chosen (some bigger) fun _ => more)

theorem runShadow_later {trail : Trail} {computation : Result Term} {elapsed : PID → Nat → Nat} {turns : Nat} :
    ∀ n slack (config : Config Term), (∃ events, Run (.start {} computation elapsed (some turns)) events config) →
      ConfigBelow (.above (slack + n)) (trail.config 0) config →
      ∃ config', (∃ events, Run (.start {} computation elapsed (some turns)) events config') ∧
        ConfigBelow (.above slack) (trail.config n) config'
  | 0, _, config, run, below => ⟨config, run, below⟩
  | n + 1, slack, config, run, below => by
    obtain ⟨config', run', below'⟩ := runShadow_later n (slack + 1) config run
      (by rw [show slack + 1 + n = slack + (n + 1) by omega]; exact below)
    exact runShadow_step run' below'

/-- The processes of the configuration a key stands for are the key's. -/
theorem pidsOf_configOf {elapsed : PID → Nat → Nat} {roots : List (PID × Task Term)} {key : Canonical.Key}
    {config : Config Term} {hist : Hist} (rebuilt : configOf elapsed roots key = some (config, hist)) :
    pidsOf config = key.tasks.map (·.1) := by
  unfold configOf at rebuilt
  cases mapped : key.tasks.mapM (entryOf elapsed roots) with
  | none => rw [mapped] at rebuilt; cases rebuilt
  | some entries =>
    rw [mapped] at rebuilt
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at rebuilt
    obtain ⟨rfl, -⟩ := rebuilt
    simp only [pidsOf, List.map_map]
    suffices ∀ (l : List (PID × Option (PID × List Input))) entries, l.mapM (entryOf elapsed roots) = some entries →
        entries.map (fun entry => entry.1.1) = l.map (·.1) from this _ _ mapped
    intro l
    induction l with
    | nil => intro entries mapped; simp at mapped; subst mapped; rfl
    | cons head rest ih =>
      intro entries mapped
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at mapped
      obtain ⟨entry, found, entries', rest', rfl⟩ := mapped
      simp only [List.map_cons, ih _ rest', List.cons.injEq, and_true]
      obtain ⟨processId, history⟩ := head
      cases history with
      | none => simp [entryOf] at found
      | some history =>
        simp only [entryOf, Option.map_eq_some_iff] at found
        obtain ⟨_, -, rfl⟩ := found
        rfl

theorem Config.Refilled.retime {config config' : Config Term} (refilled : config.Refilled config')
    (elapsed : PID → Nat → Nat) : (config.withElapsed elapsed).Refilled (config'.withElapsed elapsed) := by
  rcases config with ⟨env, computation, elapsed', turns⟩ | ⟨state, tasks, finished, exhausted⟩ <;>
    rcases config' with ⟨env', computation', elapsed'', turns'⟩ | ⟨state', tasks', finished', exhausted'⟩
  all_goals simp only [Config.Refilled, Config.withElapsed] at refilled ⊢
  · cases refilled; rfl
  · cases refilled
  · cases refilled
  · obtain ⟨rfl, tasksRefilled, rfl, rfl⟩ := refilled
    exact ⟨rfl, tasksRefilled, rfl, rfl⟩

theorem unspent_retime (config : Config Term) (elapsed : PID → Nat → Nat) :
    (config.withElapsed elapsed).unspent = config.unspent := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩ <;> rfl

theorem runs_retime (config : Config Term) (elapsed : PID → Nat → Nat) (processId : PID) :
    (config.withElapsed elapsed).runs processId = config.runs processId := by
  rcases config with _ | ⟨state, tasks, finished, exhausted⟩ <;> rfl

/-- An actor a configuration enables for another time elapsed it enables, when
it cancels no timer yet to fire. -/
theorem enables_of_retime {config : Config Term} {elapsed : PID → Nat → Nat} (quiet : config.cancelsTimer = false)
    {actor : Actor} (enables : (config.withElapsed elapsed).Enables actor) : config.Enables actor := by
  obtain ⟨event, next, step, same⟩ := enables
  unfold Step at step
  rw [Config.retime_successors _ _ quiet] at step
  obtain ⟨⟨event', next'⟩, step', equal⟩ := List.mem_map.mp step
  simp only [Prod.mk.injEq] at equal
  exact ⟨event', next', step', equal.1 ▸ same⟩

theorem step_retime {config next : Config Term} {event : Event} {elapsed : PID → Nat → Nat}
    (quiet : config.cancelsTimer = false) (step : Step config event next) :
    Step (config.withElapsed elapsed) event (next.withElapsed elapsed) := by
  unfold Step at step ⊢
  rw [Config.retime_successors _ _ quiet]
  exact List.mem_map.mpr ⟨_, step, rfl⟩

end Lynx.Concurrent.Kernel.Closure
