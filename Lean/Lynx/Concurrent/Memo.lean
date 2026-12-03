module

public import Lynx.Concurrent.Reduction
public import Std.Data.HashMap
import all Lynx.Concurrent.Diamond
import all Lynx.Concurrent.Sleep

/-! Checking runs with memoization. `checkMemo` follows the runs `checkSleep`
follows, but skips a configuration it has already checked with fewer steps
asleep, as configurations that converge by different orders of steps are
common (a `DOWN` handled before or after a `demonitor`, two clients served in
either order). It runs in compiled code (`lynx_native`), as it keeps the
configurations it checked in a hash map, and accepts only what `check`
accepts (`check_of_checkMemo`).

A configuration holds each process's computation as a Lean function, which
cannot be compared. A computation is however determined by what it took in
since its process started (`Input`): the values its requests returned, the
messages it received, the environments it read. So configurations are keyed
by their records and, for each process, the inputs its computation took in,
which `Task.replay` replays from the process's first task. -/

namespace Lynx.Term

mutual
/-- Whether two terms are the same term, as written. -/
def same : Term → Term → Bool
  | .integer a, .integer b => a == b
  | .float a, .float b => decide (a = b)
  | .atom a, .atom b => a == b
  | .reference a, .reference b => a == b
  | .pid a, .pid b => a == b
  | .function e m n r ⟨c⟩, .function e' m' n' r' ⟨c'⟩ =>
    e == e' && m == m' && n == n' && r == r' && sameList c c'
  | .tuple ⟨a⟩, .tuple ⟨b⟩ => sameList a b
  | .map a, .map b => samePairs a b
  | .nil, .nil => Bool.true
  | .cons h t, .cons h' t' => same h h' && same t t'
  | .bitstring b l _, .bitstring b' l' _ => b.data == b'.data && l == l'
  | _, _ => Bool.false
def sameList : List Term → List Term → Bool
  | [], [] => Bool.true
  | x :: xs, y :: ys => same x y && sameList xs ys
  | _, _ => Bool.false
def samePairs : List (Term × Term) → List (Term × Term) → Bool
  | [], [] => Bool.true
  | (x, x') :: xs, (y, y') :: ys => same x y && same x' y' && samePairs xs ys
  | _, _ => Bool.false
end

mutual
theorem eq_of_same (a b : Term) (h : same a b = Bool.true) : a = b := by
  cases a <;> cases b <;> simp only [same, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h <;>
    (try simp only [Bool.false_eq_true] at h)
  case integer.integer => rw [h]
  case float.float => rw [h]
  case atom.atom => rw [h]
  case reference.reference => rw [h]
  case pid.pid => rw [h]
  case function.function e m n r c e' m' n' r' c' =>
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h⟩ := h
    rcases c with ⟨c⟩; rcases c' with ⟨c'⟩
    rw [eq_of_sameList c c' h]
  case tuple.tuple a b =>
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    rw [eq_of_sameList a b h]
  case map.map a b => rw [eq_of_samePairs a b h]
  case nil.nil => rfl
  case cons.cons x t x' t' => rw [eq_of_same x x' h.1, eq_of_same t t' h.2]
  case bitstring.bitstring b l v b' l' v' =>
    rcases b with ⟨b⟩; rcases b' with ⟨b'⟩
    obtain ⟨rfl, rfl⟩ := h
    rfl
theorem eq_of_sameList : (a b : List Term) → sameList a b = Bool.true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [sameList, Bool.and_eq_true] at h
    rw [eq_of_same x y h.1, eq_of_sameList xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [sameList] at h
theorem eq_of_samePairs : (a b : List (Term × Term)) → samePairs a b = Bool.true → a = b
  | [], [], _ => rfl
  | (x, x') :: xs, (y, y') :: ys, h => by
    simp only [samePairs, Bool.and_eq_true] at h
    rw [eq_of_same x y h.1.1, eq_of_same x' y' h.1.2, eq_of_samePairs xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [samePairs] at h
end

mutual
theorem same_refl (a : Term) : same a a = Bool.true := by
  cases a <;> simp only [same, Bool.and_eq_true, beq_self_eq_true, decide_true, and_self, true_and]
  case function e m n r c => rcases c with ⟨c⟩; exact sameList_refl c
  case tuple a => rcases a with ⟨a⟩; exact sameList_refl a
  case map a => exact samePairs_refl a
  case cons x t => exact ⟨same_refl x, same_refl t⟩
theorem sameList_refl : (a : List Term) → sameList a a = Bool.true
  | [] => rfl
  | x :: xs => by simp only [sameList, Bool.and_eq_true]; exact ⟨same_refl x, sameList_refl xs⟩
theorem samePairs_refl : (a : List (Term × Term)) → samePairs a a = Bool.true
  | [] => rfl
  | (x, x') :: xs => by
    simp only [samePairs, Bool.and_eq_true]; exact ⟨⟨same_refl x, same_refl x'⟩, samePairs_refl xs⟩
end

/-- Terms compared as written, for memoizing configurations. -/
instance instDecidableEq : DecidableEq Term := fun a b =>
  if h : same a b = Bool.true then isTrue (eq_of_same a b h)
  else isFalse fun e => h (e ▸ same_refl a)

/-- A hash of a term as written, for memoizing configurations. -/
partial def hashTerm : Term → UInt64
  | .integer n => mixHash 1 (hash n)
  | .float f => mixHash 2 (mixHash (hash f.negative) (mixHash (hash f.exponent.val) (hash f.fraction.val)))
  | .atom a => mixHash 3 (hash a)
  | .reference r => mixHash 4 (hash r)
  | .function e m n a c => mixHash 5 (c.foldl (fun h t => mixHash h (hashTerm t)) (hash (e, m, n, a)))
  | .pid p => mixHash 6 (hash p)
  | .tuple a => a.foldl (fun h t => mixHash h (hashTerm t)) 7
  | .map es => es.foldl (fun h (k, v) => mixHash h (mixHash (hashTerm k) (hashTerm v))) 8
  | .nil => 9
  | .cons x xs => mixHash 10 (mixHash (hashTerm x) (hashTerm xs))
  | .bitstring b l _ => mixHash 11 (mixHash (hash b) (hash l.val))

instance instHashable : Hashable Term := ⟨hashTerm⟩

end Lynx.Term

namespace Lynx.Concurrent

deriving instance DecidableEq for Exception
deriving instance DecidableEq for Environment
deriving instance DecidableEq for Wait
deriving instance DecidableEq for Signal
deriving instance DecidableEq for Entry
deriving instance DecidableEq for Exiting
deriving instance DecidableEq for ProcessState
deriving instance DecidableEq for Timer
deriving instance DecidableEq for Update
deriving instance DecidableEq for PersistentTerms
deriving instance Hashable for Exception
deriving instance Hashable for Environment
deriving instance Hashable for Wait
deriving instance Hashable for Signal
deriving instance Hashable for Entry
deriving instance Hashable for Exiting
deriving instance Hashable for ProcessState
deriving instance Hashable for Timer
deriving instance Hashable for Update
deriving instance Hashable for PersistentTerms

/-- The records, timers, persistent terms and published states of a runtime:
everything but the time elapsed, which no step changes. -/
structure StateKey where
  processes : List (PID × ProcessState)
  timers : List Timer
  persistent : PersistentTerms
  timerCanceled : Bool
  published : List (PID × Term)
deriving DecidableEq, Hashable

/-- A state without the time elapsed. -/
def State.key (state : State) : StateKey :=
  ⟨state.processes, state.timers, state.persistent, state.timerCanceled, state.published⟩

/-- The state of a key, with the time elapsed. -/
def StateKey.state (key : StateKey) (elapsed : PID → Nat → Nat) : State :=
  { processes := key.processes, timers := key.timers, persistent := key.persistent,
    timerCanceled := key.timerCanceled, published := key.published, elapsed }

theorem State.key_state (state : State) : state.key.state state.elapsed = state := rfl

/-- What a process's computation takes in at a step. -/
inductive Input where
  | env (view : Environment)
  | next
  | spawn (child : PID)
  | receive (view : Environment) (message : Term)
  | timeout
  | reply (value : Term)
  | wait (wait : Wait)
  | answer (processId : PID) (state : StateKey)
  | child
  /-- The first turn of a process's loop, which starts it (`Loop.top`). -/
  | start (remaining : Nat) (argument : Term)
  /-- A later turn of a process's loop, which goes on from its body whatever
  happened since the turn before. -/
  | turn (remaining : Nat) (argument : Term)
deriving DecidableEq, Hashable

/-- The task a task becomes as it takes in an input. -/
def Task.replay (elapsed : PID → Nat → Nat) : Task α → Input → Task α
  | ⟨.get next, finish, none, loop⟩, .env view => ⟨next view, finish, none, loop⟩
  | ⟨.set _ next, finish, none, loop⟩, .next => ⟨next, finish, none, loop⟩
  | ⟨.send _ _ next, finish, none, loop⟩, .next => ⟨next, finish, none, loop⟩
  | ⟨.schedule _ _ next, finish, none, loop⟩, .spawn child => ⟨next child, finish, none, loop⟩
  | ⟨.schedule _ child _, _, none, loop⟩, .child => Task.child child loop.child
  | ⟨.receive _ select next, finish, none, loop⟩, .receive view message =>
      ⟨next (select view message), finish, none, loop⟩
  | ⟨.receive _ _ next, finish, none, loop⟩, .timeout => ⟨next none, finish, none, loop⟩
  | ⟨.request query next, finish, none, loop⟩, .reply value =>
      ⟨(loop.continue query next value).1, finish, none, (loop.continue query next value).2⟩
  | ⟨.request query next, finish, none, loop⟩, .wait wait => ⟨.request query next, finish, some (wait, next), loop⟩
  | ⟨.request query next, finish, none, loop⟩, .answer processId key =>
      match (key.state elapsed).request processId next query with
      | .continue computation _ => ⟨computation, finish, none, loop⟩
      | _ => ⟨.request query next, finish, none, loop⟩
  | ⟨_, finish, some (_, next), loop⟩, .reply value => ⟨next value, finish, none, loop⟩
  | ⟨.request (.iterate _ _) next, finish, none, .top⟩, .start remaining argument =>
      ⟨next (.tuple #[.integer remaining, argument]), finish, none, .turns remaining next⟩
  | ⟨_, finish, _, .turns _ body⟩, .turn remaining argument =>
      ⟨body (.tuple #[.integer remaining, argument]), finish, none, .turns remaining body⟩
  | task, _ => task

theorem selectMessage_select {select : Term → Option β} :
    ∀ {mailbox : List Term} {message : Term} {value : β} {rest : List Term},
      selectMessage select mailbox = some (message, value, rest) → select message = some value
  | [], _, _, _, h => by simp [selectMessage] at h
  | m :: ms, message, value, rest, h => by
    simp only [selectMessage] at h
    split at h
    · rename_i v found; simp at h; obtain ⟨rfl, rfl, -⟩ := h; exact found
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨m', v', r'⟩, inner, eq⟩ := h
      simp at eq; obtain ⟨rfl, rfl, -⟩ := eq
      exact selectMessage_select inner

/-- What a process takes in as its request returns a value: a turn of its loop,
when the request starts one, or the value. -/
def Loop.input (loop : Loop β) (query : Request) (value : Term) : Input :=
  match query, loop with
  | .iterate fuel argument, .top => .start fuel argument
  | .iterate _ argument, .turns (remaining + 1) _ => .turn remaining argument
  | _, _ => .reply value

/-- What a process takes in at its own step. -/
def Task.ownInput (state : State) (processId : PID) : Task α → Input
  | ⟨computation, _, _, loop⟩ =>
    match computation with
    | .get _ => .env (state.view processId)
    | .schedule options _ _ => .spawn (state.spawnWith processId options).1
    | .receive _ select _ =>
        match selectMessage (select (state.view processId)) (state.process processId).mailbox with
        | some (message, _, _) => .receive (state.view processId) message
        | none => .timeout
    | .request query next =>
        match state.request processId next query with
        | .reply value _ => loop.input query value
        | .wait wait _ => .wait wait
        | .continue _ _ => .answer processId state.key
        | .suspended => .next
    | _ => .next

/-- A process's own step leaves it, and any process it spawns, as their
tasks replay the inputs it took in. -/
theorem Task.own_replay {state : State} {processId : PID} {task : Task α} {transition : Transition α}
    (mem : transition ∈ task.own state processId) :
    ∀ entry ∈ transition.tasks,
      (entry.1 = processId ∧ entry.2 = task.replay state.elapsed (task.ownInput state processId)) ∨
      (entry.1 ≠ processId ∧ transition.event = .spawn processId entry.1 ∧
        entry.2 = task.replay state.elapsed .child) := by
  intro entry member
  rcases task with ⟨computation, finish, wait, loop⟩
  cases wait with
  | some w => simp [Task.own] at mem
  | none =>
  cases computation with
  | ok v => simp [Task.own, Task.returned, Task.ended] at mem; subst mem; simp at member
  | error e =>
    cases e <;> simp [Task.own, Task.returned, Task.ended] at mem <;> subst mem <;> simp at member
  | get next =>
    simp [Task.own] at mem; subst mem
    simp at member; subst member
    left; exact ⟨rfl, rfl⟩
  | set env next =>
    simp [Task.own] at mem; subst mem
    simp at member; subst member
    left; exact ⟨rfl, rfl⟩
  | schedule options child next =>
    simp [Task.own] at mem; subst mem
    simp at member
    rcases member with rfl | rfl
    · left; exact ⟨rfl, rfl⟩
    · right; refine ⟨?_, rfl, rfl⟩
      simp [State.spawnWith]
  | send destination message next =>
    simp [Task.own] at mem; subst mem
    simp at member; subst member
    left; exact ⟨rfl, rfl⟩
  | receive timeout select next =>
    simp only [Task.own] at mem
    split at mem
    · rename_i message value rest found
      simp at mem; subst mem; simp at member; subst member
      left; refine ⟨rfl, ?_⟩
      simp [Task.ownInput, found, Task.replay, selectMessage_select found]
    · rename_i none
      split at mem
      · simp at mem
      · split at mem
        · simp at mem
        · simp at mem; subst mem; simp at member; subst member
          left; refine ⟨rfl, ?_⟩
          simp [Task.ownInput, none, Task.replay]
  | request query next =>
    simp only [Task.own] at mem
    split at mem
    · rename_i value state' answer
      simp at mem; subst mem; simp at member; subst member
      left; refine ⟨rfl, ?_⟩
      simp only [Task.ownInput, answer]
      cases query
      case iterate fuel argument =>
        simp only [State.request, Answer.reply.injEq] at answer
        obtain ⟨rfl, -⟩ := answer
        rcases loop with _ | ⟨_ | remaining, body⟩ | remaining
        · rfl
        · rfl
        · rfl
        · rcases remaining with _ | _ | remaining <;> rfl
      all_goals rfl
    · rename_i computation state' answer
      simp at mem; subst mem; simp at member; subst member
      left; exact ⟨rfl, by simp [Task.ownInput, answer, Task.replay, State.key_state]⟩
    · rename_i wait state' answer
      simp at mem; subst mem; simp at member; subst member
      left; exact ⟨rfl, by simp [Task.ownInput, answer, Task.replay]⟩
    · simp at mem

/-- What a process takes in as it handles its oldest signal: the value it
resumes with, if any. -/
def Task.handleInput (state : State) (processId : PID) (task : Task α) : Option Input :=
  let process := state.process processId
  match process.queue with
  | [] => none
  | entry :: rest =>
    match (state.set processId { process with queue := rest }).handle processId (task.wait.map (·.1)) entry,
      task.wait with
    | (_, some value, none), some _ => some (.reply value)
    | _, _ => none

/-- What a process takes in as it handles a signal is the value it resumes with. -/
theorem handleInput_reply {state : State} {processId : PID} {task : Task α} {input : Input}
    (found : task.handleInput state processId = some input) : ∃ value, input = .reply value := by
  simp only [Task.handleInput] at found
  split at found
  · cases found
  · split at found
    · cases found; exact ⟨_, rfl⟩
    · cases found

/-- Handling a signal leaves the process as its task replays what it took in. -/
theorem Task.handle_replay {state : State} {processId : PID} {task : Task α} {transition : Transition α}
    (mem : transition ∈ task.handle state processId) :
    ∀ entry ∈ transition.tasks, entry.1 = processId ∧
      entry.2 = ((task.handleInput state processId).elim task (task.replay state.elapsed)) := by
  intro entry member
  simp only [Task.handle] at mem
  split at mem
  · simp at mem
  · rename_i first rest queue
    simp only [Task.handleInput, queue]
    generalize (state.set processId { state.process processId with queue := rest }).handle processId
      (task.wait.map (·.1)) first = handled at mem ⊢
    obtain ⟨handled, resumed, exits⟩ := handled
    cases exits with
    | some reason =>
      simp [Task.ended] at mem; subst mem; simp at member
    | none =>
      rcases task with ⟨computation, finish, wait, loop⟩
      cases resumed with
      | none =>
        simp at mem; subst mem; simp at member; subst member
        cases wait <;> simp
      | some value =>
        cases wait with
        | none => simp at mem; subst mem; simp at member; subst member; simp
        | some w =>
          obtain ⟨w, next⟩ := w
          simp at mem; subst mem; simp at member; subst member
          simp [Task.replay]

/-- Choosing a value leaves the process as its task replays the value. -/
theorem Task.choices_replay {state : State} {processId : PID} {task : Task α} {transition : Transition α}
    (mem : transition ∈ task.choices state processId) :
    ∃ domain value, transition.event = .request processId (.choose domain) (some value) ∧
      transition.tasks = [(processId, task.replay state.elapsed (.reply value))] := by
  rcases task with ⟨computation, finish, wait, loop⟩
  rcases wait with _ | ⟨wait, next⟩
  · simp [Task.choices] at mem
  · cases wait with
    | choose domain =>
      simp only [Task.choices, Kernel.map_eq, List.mem_map] at mem
      obtain ⟨value, -, rfl⟩ := mem
      exact ⟨domain, value, rfl, by simp [Task.replay]⟩
    | _ => simp [Task.choices] at mem


/-- Exploring with more steps asleep visits fewer steps, each with more asleep. -/
private theorem explore_mono {visit visit' : List Key → Config α → Bool}
    {stays : Key → Config α → Key → Bool}
    (hv : ∀ (sleep sleep' : List Key) (config : Config α), (∀ k ∈ sleep', k ∈ sleep) →
      visit sleep' config = true → visit' sleep config = true) :
    ∀ (steps : List (Key × Event × Config α)) (sleep sleep' done done' : List Key),
      (∀ k ∈ sleep', k ∈ sleep) → (∀ k ∈ sleep' ++ done', k ∈ sleep ++ done) →
      explore visit stays sleep' done' steps = true → explore visit' stays sleep done steps = true
  | [], _, _, _, _, _, _, _ => rfl
  | (key, event, next) :: rest, sleep, sleep', done, done', sub, union, h => by
    simp only [explore, Kernel.contains_eq] at h ⊢
    by_cases big : List.contains sleep key = true
    · simp only [big, ite_true]
      by_cases small : List.contains sleep' key = true
      · simp only [small, ite_true] at h
        exact explore_mono hv rest sleep sleep' done done' sub union h
      · simp only [small, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
        refine explore_mono hv rest sleep sleep' done (Kernel.append done' [key]) sub ?_ h.2
        intro k mem
        simp only [Kernel.append_eq, List.mem_append, List.mem_singleton] at mem
        rcases mem with mem | mem | rfl
        · exact union k (List.mem_append_left _ mem)
        · exact union k (List.mem_append_right _ mem)
        · exact List.mem_append_left _ (List.contains_iff_mem.mp big)
    · have small : ¬ List.contains sleep' key = true := fun small =>
        big (List.contains_iff_mem.mpr (sub key (List.contains_iff_mem.mp small)))
      simp only [big, small, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h ⊢
      refine ⟨hv _ _ next ?_ h.1, explore_mono hv rest sleep sleep' (Kernel.append done [key])
        (Kernel.append done' [key]) sub ?_ h.2⟩
      · intro k mem
        simp only [Kernel.filter_eq, List.mem_filter, Kernel.append_eq] at mem ⊢
        exact ⟨union k mem.1, mem.2⟩
      · intro k mem
        simp only [Kernel.append_eq, List.mem_append, List.mem_singleton] at mem ⊢
        rcases mem with mem | mem | rfl
        · rcases List.mem_append.mp (union k (List.mem_append_left _ mem)) with h | h
          · exact .inl h
          · exact .inr (.inl h)
        · rcases List.mem_append.mp (union k (List.mem_append_right _ mem)) with h | h
          · exact .inl h
          · exact .inr (.inl h)
        · exact .inr (.inr rfl)

/-- `checkSleep` accepts with more steps asleep and more depth whatever it accepts with fewer. -/
theorem checkSleep_mono {accept : Config α → Bool} :
    ∀ (depth depth' : Nat) (sleep sleep' : List Key) (config : Config α), depth ≤ depth' →
      (∀ k ∈ sleep, k ∈ sleep') → checkSleep accept depth sleep config = true →
      checkSleep accept depth' sleep' config = true
  | 0, _, _, _, _, _, _, h => by simp [checkSleep] at h
  | depth + 1, 0, _, _, _, le, _, _ => by omega
  | depth + 1, depth' + 1, sleep, sleep', config, le, sub, h => by
    have ih := fun s s' c (sub : ∀ k ∈ s, k ∈ s') (h : checkSleep accept depth s c = true) =>
      checkSleep_mono depth depth' s s' c (by omega) sub h
    unfold checkSleep at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have h := h.2
    generalize config.taggedSteps = tagged at h ⊢
    cases tagged with
    | nil =>
      generalize config.successors = successors at h ⊢
      cases successors with
      | nil => exact h
      | cons first rest =>
        simp only [Kernel.all_eq, List.all_eq_true] at h ⊢
        exact fun x mem => ih [] [] x.2 (by simp) (h x mem)
    | cons first rest =>
      simp only at h ⊢
      generalize Kernel.find? (·.2.2.2) (first :: rest) = found at h ⊢
      cases found with
      | some step => exact ih _ _ _ sub h
      | none =>
        simp only at h ⊢
        generalize Kernel.find? (·.1.chooser.isSome) (first :: rest) = chooser at h ⊢
        cases chooser with
        | some step =>
          simp only [Kernel.all_eq, List.all_eq_true] at h ⊢
          intro x mem
          have := h x mem
          simp only [Bool.or_eq_true] at this ⊢
          rcases this with other | checked
          · exact .inl other
          · exact .inr (ih _ _ _ sub checked)
        | none =>
          simp only at h ⊢
          exact explore_mono (fun s s' c sub h => ih s' s c sub h) _ sleep' sleep [] [] sub
            (by simpa using sub) h


/-! ### Histories -/

/-- For each process, the process whose first task its computation started
from, the inputs it took in since, the latest first, and their hash. -/
abbrev Hist := List (PID × PID × List Input × UInt64)

/-- The task a first task becomes as it takes in inputs, the latest first. -/
def replayAll (elapsed : PID → Nat → Nat) (root : Task α) (inputs : List Input) : Task α :=
  inputs.foldr (fun input task => task.replay elapsed input) root

/-- Whether a task is in the turns of its loop. -/
private def Task.Looping (task : Task α) : Prop := ∃ remaining body, task.loop = .turns remaining body

/-- The inputs from the turn that started a process's loop, since the process
was spawned: those before its latest later turn, or from its first turn. -/
def anchorOf : List Input → Option (List Input)
  | [] => none
  | .child :: _ => none
  | .turn .. :: rest => some rest
  | inputs@(.start .. :: _) => some inputs
  | _ :: rest => anchorOf rest

/-- A process's inputs after it takes in one more, the latest first: a later
turn of its loop forgets those since its first turn, as it goes on from the
loop's body whatever they were. -/
def pushInput (input : Input) (inputs : List Input) : List Input :=
  match input with
  | .turn .. => input :: (anchorOf inputs).getD inputs
  | _ => input :: inputs

/-- The hash of a process's inputs after it takes in one more, which depends
only on its inputs (`pushInput`). -/
def pushDigest (origin : PID) (digest : UInt64) (input : Input) : UInt64 :=
  match input with
  | .turn .. => mixHash (hash origin) (hash input)
  | _ => mixHash digest (hash input)

/-- Once a process's loop started, its task is in the turns of its loop, and
every later turn goes on from the inputs up to its first turn as from the task. -/
private def Anchored (elapsed : PID → Nat → Nat) (root : Task α) (inputs : List Input) (task : Task α) : Prop :=
  ∀ anchor, anchorOf inputs = some anchor → task.Looping ∧ ∀ remaining argument,
    (replayAll elapsed root anchor).replay elapsed (.turn remaining argument) =
      task.replay elapsed (.turn remaining argument)

/-- A later turn of a task in the turns of its loop goes on from its body. -/
private theorem replay_turn (elapsed : PID → Nat → Nat) {β : Type} {computation : Result β}
    {finish : Except Exception β → Option (Except Exception α)} {wait : Option (Wait × (Term → Result β))}
    {remaining₀ : Nat} {body : Term → Result β} (remaining : Nat) (argument : Term) :
    Task.replay elapsed ⟨computation, finish, wait, .turns remaining₀ body⟩ (.turn remaining argument) =
      ⟨body (.tuple #[.integer remaining, argument]), finish, none, .turns remaining body⟩ := by
  cases computation <;> cases wait <;> rfl

/-- A later turn of a task that is not in the turns of its loop does nothing. -/
private theorem replay_turn_other (elapsed : PID → Nat → Nat) {task : Task α}
    (other : ∀ remaining body, task.loop ≠ .turns remaining body) (remaining : Nat) (argument : Term) :
    task.replay elapsed (.turn remaining argument) = task := by
  rcases task with ⟨computation, finish, wait, loop⟩
  cases loop with
  | turns remaining₀ body => exact absurd rfl (other remaining₀ body)
  | top => cases computation <;> cases wait <;> rfl
  | within => cases computation <;> cases wait <;> rfl

/-- A later turn goes on from the loop's body, whatever turn came before. -/
private theorem replay_turn_turn (elapsed : PID → Nat → Nat) (task : Task α) (remaining remaining' : Nat)
    (argument argument' : Term) :
    (task.replay elapsed (.turn remaining argument)).replay elapsed (.turn remaining' argument') =
      task.replay elapsed (.turn remaining' argument') := by
  rcases task with ⟨computation, finish, wait, loop⟩
  cases loop with
  | turns remaining₀ body => rw [replay_turn, replay_turn, replay_turn]
  | top =>
    rw [replay_turn_other (task := ⟨computation, finish, wait, .top⟩) elapsed (by intro _ _ same; cases same)]
  | within =>
    rw [replay_turn_other (task := ⟨computation, finish, wait, .within _⟩) elapsed (by intro _ _ same; cases same)]

/-- Other inputs than a spawn's keep a task in the turns of its loop, with
the same body and end. -/
private theorem replay_keeps_loop (elapsed : PID → Nat → Nat) {β : Type} {computation : Result β}
    {finish : Except Exception β → Option (Except Exception α)} {wait : Option (Wait × (Term → Result β))}
    {remaining₀ : Nat} {body : Term → Result β} {input : Input} (notChild : input ≠ .child) :
    ∃ computation' wait' remaining',
      Task.replay elapsed ⟨computation, finish, wait, .turns remaining₀ body⟩ input =
        ⟨computation', finish, wait', .turns remaining' body⟩ := by
  cases input
  case child => exact absurd rfl notChild
  all_goals
    cases computation <;> cases wait <;>
      first
        | exact ⟨_, _, _, rfl⟩
        | skip
  all_goals
    rename_i query next
    first
      | (cases query <;> first | exact ⟨_, _, _, rfl⟩ | (rcases remaining₀ with _ | _ <;> exact ⟨_, _, _, rfl⟩))
      | (simp only [Task.replay]; split <;> exact ⟨_, _, _, rfl⟩)

/-- Other inputs than a spawn's keep a task in the turns of its loop, with
the same body to go on from. -/
private theorem replay_looping (elapsed : PID → Nat → Nat) {task : Task α} (looping : task.Looping)
    {input : Input} (notChild : input ≠ .child) :
    (task.replay elapsed input).Looping ∧ ∀ remaining argument,
      (task.replay elapsed input).replay elapsed (.turn remaining argument) =
        task.replay elapsed (.turn remaining argument) := by
  rcases task with ⟨computation, finish, wait, loop⟩
  cases loop with
  | top => obtain ⟨_, _, same⟩ := looping; cases same
  | within => obtain ⟨_, _, same⟩ := looping; cases same
  | turns remaining₀ body =>
  obtain ⟨computation', wait', remaining', replayed⟩ := replay_keeps_loop elapsed
    (computation := computation) (finish := finish) (wait := wait) (remaining₀ := remaining₀) (body := body) notChild
  rw [replayed]
  exact ⟨⟨_, _, rfl⟩, fun _ _ => by rw [replay_turn, replay_turn]⟩

/-- Every task is its first task replaying the inputs its history holds. -/
def Explained (elapsed : PID → Nat → Nat) (roots : List (PID × Task α)) (tasks : List (PID × Task α))
    (hist : Hist) : Prop :=
  ∀ entry ∈ tasks, ∃ origin inputs digest root, hist.lookup entry.1 = some (origin, inputs, digest) ∧
    roots.lookup origin = some root ∧ replayAll elapsed root inputs = entry.2 ∧
    Anchored elapsed root inputs entry.2

/-- A process takes in one more input. -/
def Hist.extend (hist : Hist) (processId : PID) (input : Input) : Hist :=
  match hist.lookup processId with
  | some (origin, inputs, digest) =>
    (processId, origin, pushInput input inputs, pushDigest origin digest input) :: hist.filter (·.1 != processId)
  | none => hist

/-- The histories after a step of a configuration, from its key and event. -/
def Hist.step (hist : Hist) (state : State) (tasks : List (PID × Task α)) (key : Key)
    (event : Event) : Hist :=
  match key with
  | .own processId =>
    match tasks.lookup processId with
    | some task =>
      let extended := hist.extend processId (task.ownInput state processId)
      match event, hist.lookup processId with
      | .spawn _ child, some (origin, inputs, digest) =>
        (child, origin, .child :: inputs, mixHash digest (hash Input.child)) :: extended
      | _, _ => extended
    | none => hist
  | .handle processId =>
    match tasks.lookup processId with
    | some task =>
      match task.handleInput state processId with
      | some input => hist.extend processId input
      | none => hist
    | none => hist
  | .choose processId _ =>
    match event with
    | .request _ _ (some value) => hist.extend processId (.reply value)
    | _ => hist
  | _ => hist

/-- The histories of tasks that are their own first tasks. -/
def Hist.initial (tasks : List (PID × Task α)) : Hist :=
  tasks.map fun entry => (entry.1, entry.1, [], hash entry.1)

/-- The tasks of a configuration. -/
def Config.tasks : Config α → List (PID × Task α)
  | .running _ tasks _ _ => tasks
  | .start .. => []

private theorem lookup_of_mem {β : Type _} {tasks : List (PID × β)} {processId : PID} {value : β}
    (distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1) (mem : (processId, value) ∈ tasks) :
    tasks.lookup processId = some value := by
  induction tasks with
  | nil => simp at mem
  | cons head rest ih =>
    obtain ⟨key, item⟩ := head
    rcases List.mem_cons.mp mem with same | mem'
    · simp only [Prod.mk.injEq] at same; obtain ⟨rfl, rfl⟩ := same; simp
    · have differ : key ≠ processId := (List.rel_of_pairwise_cons distinct mem')
      have rest' := ih (List.pairwise_cons.mp distinct).2 mem'
      have : (processId == key) = false := by simp [Ne.symm differ]
      simp [List.lookup_cons, this, rest']

/-- Tasks that are their own first tasks are explained by empty histories. -/
theorem Explained.initial {elapsed : PID → Nat → Nat} {tasks : List (PID × Task α)}
    (distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1) :
    Explained elapsed tasks tasks (Hist.initial tasks) := by
  intro entry mem
  refine ⟨entry.1, [], hash entry.1, entry.2, ?_, lookup_of_mem distinct mem, rfl, fun _ found => by cases found⟩
  have distinct' : (Hist.initial tasks).Pairwise fun entry entry' => entry.1 ≠ entry'.1 := by
    simp only [Hist.initial, List.pairwise_map]; exact distinct
  exact lookup_of_mem distinct' (List.mem_map.mpr ⟨entry, mem, rfl⟩)

private theorem replayAll_cons (elapsed : PID → Nat → Nat) (root : Task α) (inputs : List Input) (input : Input) :
    replayAll elapsed root (input :: inputs) = (replayAll elapsed root inputs).replay elapsed input := by
  simp [replayAll]

private theorem lookup_extend_self {hist : Hist} {processId origin : PID} {inputs : List Input} {digest : UInt64}
    {input : Input} (found : hist.lookup processId = some (origin, inputs, digest)) :
    (hist.extend processId input).lookup processId =
      some (origin, pushInput input inputs, pushDigest origin digest input) := by
  simp [Hist.extend, found]

/-- Taking in one more input keeps a task explained by its history. -/
private theorem push_explained {elapsed : PID → Nat → Nat} {root task : Task α} {inputs : List Input}
    {input : Input} (replayed : replayAll elapsed root inputs = task) (anchored : Anchored elapsed root inputs task)
    (notChild : input ≠ .child)
    (started : ∀ remaining argument, input = .start remaining argument → (task.replay elapsed input).Looping)
    (turning : ∀ remaining argument, input = .turn remaining argument → task.Looping) :
    replayAll elapsed root (pushInput input inputs) = task.replay elapsed input ∧
      Anchored elapsed root (pushInput input inputs) (task.replay elapsed input) := by
  cases input
  case child => exact absurd rfl notChild
  case turn remaining argument =>
    have looping := turning _ _ rfl
    have looping' := (replay_looping elapsed looping (input := .turn remaining argument) (by intro h; cases h)).1
    cases found : anchorOf inputs with
    | none =>
      simp only [pushInput, found, Option.getD_none]
      refine ⟨by rw [replayAll_cons, replayed], fun anchor same => ?_⟩
      simp only [anchorOf, Option.some.injEq] at same
      subst same
      exact ⟨looping', fun _ _ => by rw [replayed, replay_turn_turn]⟩
    | some anchor =>
      obtain ⟨-, agree⟩ := anchored anchor found
      simp only [pushInput, found, Option.getD_some]
      refine ⟨by rw [replayAll_cons, agree], fun anchor' same => ?_⟩
      simp only [anchorOf, Option.some.injEq] at same
      subst same
      exact ⟨looping', fun _ _ => by rw [agree, replay_turn_turn]⟩
  case start remaining argument =>
    refine ⟨by simp only [pushInput]; rw [replayAll_cons, replayed], fun anchor same => ?_⟩
    simp only [pushInput, anchorOf, Option.some.injEq] at same
    subst same
    exact ⟨started _ _ rfl, fun _ _ => by rw [replayAll_cons, replayed]⟩
  all_goals
    refine ⟨by simp only [pushInput]; rw [replayAll_cons, replayed], fun anchor same => ?_⟩
    simp only [pushInput, anchorOf] at same
    obtain ⟨looping, agree⟩ := anchored anchor same
    obtain ⟨looping', agree'⟩ := replay_looping elapsed looping notChild
    exact ⟨looping', fun _ _ => by rw [agree, agree']⟩

/-- What a process takes in at its own step is no spawn's, starts its loop
only from its first turn, and goes on with it only in its turns. -/
private theorem ownInput_valid (elapsed : PID → Nat → Nat) {state : State} {processId : PID} {task : Task α}
    (idle : task.wait = none) :
    task.ownInput state processId ≠ .child ∧
      (∀ remaining argument, task.ownInput state processId = .start remaining argument →
        (task.replay elapsed (.start remaining argument)).Looping) ∧
      (∀ remaining argument, task.ownInput state processId = .turn remaining argument → task.Looping) := by
  rcases task with ⟨computation, finish, wait, loop⟩
  simp only at idle; subst idle
  cases computation
  case request query next =>
    simp only [Task.ownInput]
    split
    · cases query
      case iterate fuel argument =>
        rcases loop with _ | ⟨_ | remaining, body⟩ | remaining <;>
          simp [Loop.input, Task.replay, Task.Looping]
      all_goals simp [Loop.input]
    all_goals simp
  case receive =>
    simp only [Task.ownInput]
    split <;> simp
  all_goals simp [Task.ownInput]

private theorem lookup_filter_other (hist : Hist) {processId other : PID} (differ : other ≠ processId) :
    (hist.filter (·.1 != processId)).lookup other = hist.lookup other := by
  induction hist with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨key, value⟩ := head
    by_cases same : key = processId
    · subst same
      have : (other == key) = false := by simp [differ]
      simp [List.lookup_cons, this, ih]
    · by_cases hit : other = key
      · subst hit; simp [same]
      · have : (other == key) = false := by simp [hit]
        simp [List.lookup_cons, same, this, ih]

private theorem lookup_extend_other (hist : Hist) {processId other : PID} (input : Input) (differ : other ≠ processId) :
    (hist.extend processId input).lookup other = hist.lookup other := by
  have : (other == processId) = false := by simp [differ]
  unfold Hist.extend; split
  · simp only [List.lookup_cons, this]; exact lookup_filter_other hist differ
  · rfl


/-- A transition keeps the tasks around it, so they stay explained by histories
that keep theirs, and its own tasks are explained by the new histories. -/
private theorem Explained.apply {elapsed : PID → Nat → Nat} {roots : List (PID × Task α)}
    {before after : List (PID × Task α)} {entry : PID × Task α} {transition : Transition α}
    {finished : Option (Except Exception α)} {hist hist' : Hist}
    (explained : Explained elapsed roots (before ++ entry :: after) hist)
    (old : ∀ other ∈ before ++ after, hist'.lookup other.1 = hist.lookup other.1)
    (new : Explained elapsed roots transition.tasks hist') :
    Explained elapsed roots (transition.apply before after finished false).tasks hist' := by
  unfold Transition.apply
  split
  · intro e mem; simp [Config.tasks] at mem
  · intro e mem
    simp only [Config.tasks, Kernel.append_eq, List.mem_append] at mem
    rcases mem with (mem | mem) | mem
    · obtain ⟨o, l, d, r, found, root, replayed⟩ := explained e (by simp [mem])
      exact ⟨o, l, d, r, (old e (by simp [mem])).trans found, root, replayed⟩
    · exact new e mem
    · obtain ⟨o, l, d, r, found, root, replayed⟩ := explained e (by simp [mem])
      exact ⟨o, l, d, r, (old e (by simp [mem])).trans found, root, replayed⟩

/-- The processes around a transition are not the ones it leaves, when the
configuration it leads to has one task for each process. -/
private theorem apart_of_apply {before after : List (PID × Task α)} {transition : Transition α}
    {finished : Option (Except Exception α)}
    (distinct : (transition.apply before after finished false).distinctTasks = true)
    (exhausted : transition.exhausted = false) :
    ∀ other ∈ before ++ after, ∀ entry ∈ transition.tasks, other.1 ≠ entry.1 := by
  intro other mem entry mem'
  unfold Transition.apply at distinct
  simp only [exhausted, Bool.false_eq_true, ite_false] at distinct
  have pairwise := distinct_of_distinctTasks distinct
  simp only [Kernel.append_eq] at pairwise
  rcases List.mem_append.mp mem with mem | mem
  · exact (List.pairwise_append.mp (List.pairwise_append.mp pairwise).1).2.2 other mem entry mem'
  · exact fun same => (List.pairwise_append.mp pairwise).2.2 entry (List.mem_append_right _ mem') other mem same.symm


/-- A process's own step that spawns a process leaves the child a task of its own. -/
private theorem Task.own_spawn {state : State} {processId parent child : PID} {task : Task α}
    {transition : Transition α} (mem : transition ∈ task.own state processId)
    (spawned : transition.event = .spawn parent child) :
    child ≠ processId ∧ ∃ childTask, (child, childTask) ∈ transition.tasks := by
  rcases task with ⟨computation, finish, wait, loop⟩
  cases wait with
  | some w => simp [Task.own] at mem
  | none =>
  cases computation with
  | schedule options body next =>
    simp [Task.own] at mem; subst mem
    simp only [Event.spawn.injEq] at spawned
    obtain ⟨-, rfl⟩ := spawned
    exact ⟨by simp [State.spawnWith], Task.child body loop.child, by simp⟩
  | receive timeout select next =>
    simp only [Task.own] at mem
    split at mem
    · simp at mem; subst mem; simp at spawned
    · split at mem
      · simp at mem
      · split at mem
        · simp at mem
        · simp at mem; subst mem; simp at spawned
  | request query next =>
    simp only [Task.own] at mem
    split at mem <;> simp at mem <;> subst mem <;> simp at spawned
  | error e => cases e <;> simp [Task.own, Task.returned, Task.ended] at mem <;> subst mem <;> simp at spawned
  | _ => simp [Task.own, Task.returned, Task.ended] at mem <;> subst mem <;> simp at spawned

/-- Every tagged step keeps every task explained by the histories it leads to. -/
theorem Explained.step {elapsed : PID → Nat → Nat} {roots : List (PID × Task α)} {state : State}
    {tasks : List (PID × Task α)} {finished : Option (Except Exception α)} {hist : Hist}
    {key : Key} {event : Event} {next : Config α} {forced : Bool}
    (explained : Explained elapsed roots tasks hist) (within : state.elapsed = elapsed)
    (distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1)
    (mem : (key, event, next, forced) ∈ (Config.running state tasks finished false).taggedSteps)
    (distinctNext : next.distinctTasks = true) :
    Explained elapsed roots next.tasks (hist.step state tasks key event) := by
  simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
    Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
    Prod.mk.injEq] at mem
  rcases mem with ((((⟨⟨before, ⟨processId, task⟩, after⟩, split, (own | choose) | handle⟩ |
    ⟨⟨processId, _⟩, -, link | phase⟩) | ⟨⟨processId, task⟩, -, unpark⟩) | ⟨timer, -, rfl, rfl, rfl, -⟩) |
    ⟨update, -, rfl, rfl, rfl, -⟩)
  · obtain ⟨transition, possible, rfl, rfl, rfl, -⟩ := own
    simp only at possible distinctNext ⊢
    have shape := eq_of_mem_splits split
    subst shape
    have found : (before ++ (processId, task) :: after).lookup processId = some task :=
      lookup_of_mem distinct (by simp)
    obtain ⟨origin, inputs, digest, root, history, rooted, replayed, anchored⟩ := explained (processId, task) (by simp)
    have others : ∀ other ∈ before ++ after, other.1 ≠ processId := by
      intro other mem same
      rcases List.mem_append.mp mem with mem | mem
      · exact (List.pairwise_append.mp distinct).2.2 other mem (processId, task) (by simp) same
      · exact (List.pairwise_cons.mp (List.pairwise_append.mp distinct).2.1).1 other mem same.symm
    by_cases exhausted : transition.exhausted = true
    · simp [Transition.apply, exhausted, Config.tasks, Explained]
    have exhausted : transition.exhausted = false := by simpa using exhausted
    have apart := apart_of_apply distinctNext exhausted
    have replay := Task.own_replay possible
    simp only [Hist.step, found]
    apply Explained.apply explained
    · intro other mem
      split
      · rename_i child origin' inputs' digest' spawned history'
        obtain ⟨-, childTask, member⟩ := Task.own_spawn possible spawned
        have : (other.1 == child) = false := by simp [apart other mem _ member]
        simp [List.lookup_cons, this, lookup_extend_other _ _ (others other mem)]
      · exact lookup_extend_other _ _ (others other mem)
    · intro entry member
      rcases replay entry member with ⟨same, replayedEntry⟩ | ⟨differ, spawned, replayedEntry⟩
      · have idle : task.wait = none := by
          rcases task with ⟨_, _, wait, _⟩
          cases wait
          · rfl
          · simp [Task.own] at possible
        obtain ⟨notChild, started, turning⟩ :=
          ownInput_valid elapsed (state := state) (processId := processId) idle
        obtain ⟨replayed', anchored'⟩ := push_explained replayed anchored notChild
          (fun remaining argument same => by rw [same]; exact started remaining argument same) turning
        refine ⟨origin, pushInput (task.ownInput state processId) inputs,
          pushDigest origin digest (task.ownInput state processId), root, ?_, rooted, ?_, ?_⟩
        · rw [same]
          split
          · rename_i child origin' inputs' digest' spawned' history'
            have : (processId == child) = false := by
              simp [Ne.symm (Task.own_spawn possible spawned').1]
            simp only [List.lookup_cons, this]
            exact lookup_extend_self history
          · exact lookup_extend_self history
        · rw [replayed', replayedEntry, within]
        · rw [replayedEntry, within]; exact anchored'
      · refine ⟨origin, .child :: inputs, mixHash digest (hash Input.child), root, ?_, rooted, ?_,
          fun _ found => by cases found⟩
        · rw [spawned, history]; simp
        · rw [replayAll_cons, replayed, replayedEntry, within]
  · obtain ⟨⟨transition, index⟩, possible, rfl, rfl, rfl, -⟩ := choose
    simp only at possible distinctNext ⊢
    have possible : transition ∈ task.choices state processId := by
      have := List.mem_zipIdx_iff_getElem?.mp possible
      exact List.mem_of_getElem? this
    have shape := eq_of_mem_splits split
    subst shape
    obtain ⟨origin, inputs, digest, root, history, rooted, replayed, anchored⟩ := explained (processId, task) (by simp)
    have others : ∀ other ∈ before ++ after, other.1 ≠ processId := by
      intro other mem same
      rcases List.mem_append.mp mem with mem | mem
      · exact (List.pairwise_append.mp distinct).2.2 other mem (processId, task) (by simp) same
      · exact (List.pairwise_cons.mp (List.pairwise_append.mp distinct).2.1).1 other mem same.symm
    obtain ⟨domain, value, event, tasks⟩ := Task.choices_replay possible
    simp only [Hist.step, event]
    apply Explained.apply explained
    · intro other mem; exact lookup_extend_other _ _ (others other mem)
    · intro entry member
      rw [tasks] at member
      simp only [List.mem_singleton] at member
      subst member
      obtain ⟨replayed', anchored'⟩ := push_explained (input := .reply value) replayed anchored
        (by intro h; cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      exact ⟨origin, _, _, root, lookup_extend_self history, rooted, by rw [replayed', within],
        by rw [within]; exact anchored'⟩
  · obtain ⟨transition, possible, rfl, rfl, rfl, -⟩ := handle
    simp only at possible distinctNext ⊢
    have shape := eq_of_mem_splits split
    subst shape
    have found : (before ++ (processId, task) :: after).lookup processId = some task :=
      lookup_of_mem distinct (by simp)
    obtain ⟨origin, inputs, digest, root, history, rooted, replayed, anchored⟩ := explained (processId, task) (by simp)
    have others : ∀ other ∈ before ++ after, other.1 ≠ processId := by
      intro other mem same
      rcases List.mem_append.mp mem with mem | mem
      · exact (List.pairwise_append.mp distinct).2.2 other mem (processId, task) (by simp) same
      · exact (List.pairwise_cons.mp (List.pairwise_append.mp distinct).2.1).1 other mem same.symm
    have replay := Task.handle_replay possible
    simp only [Hist.step, found]
    cases input : task.handleInput state processId with
    | none =>
      apply Explained.apply explained
      · intro other mem; rfl
      · intro entry member
        obtain ⟨same, replayedEntry⟩ := replay entry member
        rw [input] at replayedEntry
        exact ⟨origin, inputs, digest, root, by rw [same]; exact history, rooted, by rw [replayed, replayedEntry]; rfl,
          by rw [replayedEntry]; exact anchored⟩
    | some input' =>
      apply Explained.apply explained
      · intro other mem; exact lookup_extend_other _ _ (others other mem)
      · intro entry member
        obtain ⟨same, replayedEntry⟩ := replay entry member
        rw [input] at replayedEntry
        obtain ⟨value, rfl⟩ := handleInput_reply input
        obtain ⟨replayed', anchored'⟩ := push_explained (input := .reply value) replayed anchored
          (by intro h; cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
        exact ⟨origin, _, _, root, by rw [same]; exact lookup_extend_self history, rooted,
          by rw [replayed', replayedEntry, within]; rfl, by rw [replayedEntry, within]; exact anchored'⟩
  · obtain ⟨target, -, found⟩ := link
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨_, -, rfl, rfl, rfl, -⟩ := found
    exact explained
  · split at phase
    · simp only [List.mem_singleton, Prod.mk.injEq] at phase
      obtain ⟨rfl, rfl, rfl, -⟩ := phase
      exact explained
    · simp at phase
  · split at unpark
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at unpark
      obtain ⟨_, -, rfl, rfl, rfl, -⟩ := unpark
      exact explained
    · cases unpark
  · exact explained
  · exact explained


/-! ### Keys -/

/-- What identifies a configuration among those a check reaches: its records
and, for each process, the inputs its computation took in, with their hash,
computed once. -/
structure MemoKey (α : Type) where
  digest : UInt64
  state : StateKey
  tasks : List (PID × Option (PID × List Input × UInt64))
  finished : Option (Except Exception α)
  exhausted : Bool

/-- Results compared as written, for memoizing configurations. -/
instance instDecidableEqExcept [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok x, .ok y => if h : x = y then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .error x, .error y => if h : x = y then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .ok _, .error _ => isFalse (by intro e; cases e)
  | .error _, .ok _ => isFalse (by intro e; cases e)

/-- Inputs compared by pointer first, as histories a check reaches share their
oldest inputs. -/
def inputsEq : (xs ys : List Input) → {result : Bool // result = decide (xs = ys)}
  | [], [] => ⟨true, by simp⟩
  | [], _ :: _ => ⟨false, by simp⟩
  | _ :: _, [] => ⟨false, by simp⟩
  | x :: xs, y :: ys =>
    ⟨decide (x = y) && withPtrEq xs ys (fun _ => (inputsEq xs ys).1)
        (fun same => by rw [(inputsEq xs ys).2]; simp [same]),
      by simp only [withPtrEq, (inputsEq xs ys).2, List.cons.injEq, Bool.decide_and]⟩

/-- Records compared by pointer first, as configurations a check reaches share
the records of processes that did not step. -/
def recordsEq : (xs ys : List (PID × ProcessState)) → {result : Bool // result = decide (xs = ys)}
  | [], [] => ⟨true, by simp⟩
  | [], _ :: _ => ⟨false, by simp⟩
  | _ :: _, [] => ⟨false, by simp⟩
  | x :: xs, y :: ys =>
    ⟨withPtrEq x y (fun _ => decide (x = y)) (fun same => by simp [same]) &&
        withPtrEq xs ys (fun _ => (recordsEq xs ys).1) (fun same => by rw [(recordsEq xs ys).2]; simp [same]),
      by simp only [withPtrEq, (recordsEq xs ys).2, List.cons.injEq, Bool.decide_and]⟩

/-- The histories of two keys' tasks, compared by their hashes first. -/
def taskEq (a b : PID × Option (PID × List Input × UInt64)) : Bool :=
  decide (a.1 = b.1) &&
    match a.2, b.2 with
    | some (origin, inputs, digest), some (origin', inputs', digest') =>
      decide (digest = digest') && decide (origin = origin') && (inputsEq inputs inputs').1
    | none, none => true
    | _, _ => false

theorem taskEq_eq (a b : PID × Option (PID × List Input × UInt64)) : taskEq a b = decide (a = b) := by
  obtain ⟨p, o⟩ := a; obtain ⟨p', o'⟩ := b
  unfold taskEq
  cases o with
  | none => cases o' <;> simp
  | some entry =>
    cases o' with
    | none => simp
    | some entry' =>
      obtain ⟨origin, inputs, digest⟩ := entry
      obtain ⟨origin', inputs', digest'⟩ := entry'
      simp only [(inputsEq inputs inputs').2]
      by_cases e1 : p = p' <;> by_cases e2 : digest = digest' <;> by_cases e3 : origin = origin' <;>
        by_cases e4 : inputs = inputs' <;> simp [e1, e2, e3, e4]

/-- Lists compared element by element with a comparison that decides equality. -/
def listEqBy (eq : β → β → Bool) : List β → List β → Bool
  | [], [] => true
  | x :: xs, y :: ys => eq x y && listEqBy eq xs ys
  | _, _ => false

theorem listEqBy_eq [DecidableEq β] {eq : β → β → Bool} (decides : ∀ a b, eq a b = decide (a = b)) :
    ∀ xs ys : List β, listEqBy eq xs ys = decide (xs = ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by simp [listEqBy, decides, listEqBy_eq decides xs ys]

/-- Keys compared by their hash first, which tells most apart, then by the parts
they do not share. -/
def MemoKey.same [DecidableEq α] (a b : MemoKey α) : Bool :=
  decide (a.digest = b.digest) && (recordsEq a.state.processes b.state.processes).1 &&
    decide (a.state.timers = b.state.timers) && decide (a.state.persistent = b.state.persistent) &&
    decide (a.state.timerCanceled = b.state.timerCanceled) && decide (a.state.published = b.state.published) &&
    listEqBy taskEq a.tasks b.tasks && decide (a.finished = b.finished) && decide (a.exhausted = b.exhausted)

instance [DecidableEq α] : DecidableEq (MemoKey α) := fun a b =>
  decidable_of_iff (MemoKey.same a b = true) (by
    obtain ⟨d, ⟨p, t, s, c, u⟩, k, f, e⟩ := a
    obtain ⟨d', ⟨p', t', s', c', u'⟩, k', f', e'⟩ := b
    simp only [MemoKey.same, (recordsEq p p').2, listEqBy_eq taskEq_eq, Bool.and_eq_true,
      decide_eq_true_eq, MemoKey.mk.injEq, StateKey.mk.injEq, and_assoc])

instance : Hashable (MemoKey α) := ⟨MemoKey.digest⟩

instance [DecidableEq α] : LawfulHashable (MemoKey α) where
  hash_eq _ _ same := by rw [eq_of_beq same]

/-- The key of a configuration's parts. -/
def MemoKey.of [Hashable α] (state : State) (tasks : List (PID × Task α)) (hist : Hist)
    (finished : Option (Except Exception α)) (exhausted : Bool) : MemoKey α :=
  let state := state.key
  let tasks := tasks.map fun entry => (entry.1, hist.lookup entry.1)
  -- Each history carries its hash, updated as it takes in inputs.
  let recent := tasks.foldl (fun digest entry => mixHash digest <| mixHash (hash entry.1) <|
      match entry.2 with
      | some (_, _, history) => history
      | none => 0) 0
  let digest := mixHash (hash state) <| mixHash recent <| mixHash (hash exhausted) <|
    match finished with
    | none => 0
    | some (.ok value) => mixHash 1 (hash value)
    | some (.error exception) => mixHash 2 (hash exception)
  ⟨digest, state, tasks, finished, exhausted⟩

/-- The key of a configuration, given its histories. -/
def Config.memoKey [Hashable α] (hist : Hist) : Config α → Option (MemoKey α)
  | .running state tasks finished exhausted => some (MemoKey.of state tasks hist finished exhausted)
  | .start .. => none

private theorem tasks_eq_of_key {elapsed : PID → Nat → Nat} {roots : List (PID × Task α)} {hist hist' : Hist} :
    ∀ {tasks tasks' : List (PID × Task α)}, Explained elapsed roots tasks hist →
      Explained elapsed roots tasks' hist' →
      tasks.map (fun entry => (entry.1, hist.lookup entry.1)) =
        tasks'.map (fun entry => (entry.1, hist'.lookup entry.1)) →
      tasks = tasks'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, same => by simp at same
  | _ :: _, [], _, _, same => by simp at same
  | (p, t) :: rest, (p', t') :: rest', explained, explained', same => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at same
    obtain ⟨⟨rfl, lookups⟩, same⟩ := same
    obtain ⟨o, l, d, r, found, rooted, replayed, -⟩ := explained (p, t) (by simp)
    obtain ⟨o', l', d', r', found', rooted', replayed', -⟩ := explained' (p, t') (by simp)
    rw [lookups, found'] at found
    simp only [Option.some.injEq, Prod.mk.injEq] at found
    obtain ⟨rfl, rfl, rfl⟩ := found
    rw [rooted'] at rooted
    simp only [Option.some.injEq] at rooted
    subst rooted
    have tasks := tasks_eq_of_key (fun e mem => explained e (by simp [mem]))
      (fun e mem => explained' e (by simp [mem])) same
    simp only at replayed replayed'
    rw [← replayed, ← replayed', tasks]

/-- Configurations a check reaches with the same key are the same. -/
private theorem Config.eq_of_memoKey [Hashable α] {elapsed : PID → Nat → Nat} {roots : List (PID × Task α)}
    {config config' : Config α} {hist hist' : Hist} {key : MemoKey α}
    (within : config.Within elapsed) (within' : config'.Within elapsed)
    (explained : Explained elapsed roots config.tasks hist) (explained' : Explained elapsed roots config'.tasks hist')
    (found : config.memoKey hist = some key) (found' : config'.memoKey hist' = some key) : config = config' := by
  cases config with
  | start => simp [Config.memoKey] at found
  | running state tasks finished exhausted =>
  cases config' with
  | start => simp [Config.memoKey] at found'
  | running state' tasks' finished' exhausted' =>
  simp only [Config.memoKey, MemoKey.of, Option.some.injEq] at found found'
  subst found
  simp only [MemoKey.mk.injEq] at found'
  obtain ⟨-, stateKey, tasksKey, rfl, rfl⟩ := found'
  have states : state = state' := by
    have elapsed : state.elapsed = state'.elapsed := within.2.1.trans within'.2.1.symm
    simp only [State.key, StateKey.mk.injEq] at stateKey
    obtain ⟨processes, timers, persistent, canceled, published⟩ := stateKey
    exact State.ext processes.symm timers.symm persistent.symm elapsed canceled.symm published.symm
  subst states
  simp only [Config.tasks] at explained explained'
  rw [tasks_eq_of_key explained explained' tasksKey.symm]

/-! ### Checking -/

/-- The configurations checked, by key, with the steps asleep and the height
their check needed. -/
abbrev Visited (α : Type) [DecidableEq α] [Hashable α] := Std.HashMap (MemoKey α) (List Key × Nat)

/-- Visit each item in turn, threading a state, until a visit fails. -/
def allMemo {β σ : Type _} (visit : β → σ → Bool × σ) : List β → σ → Bool × σ
  | [], state => (true, state)
  | item :: rest, state =>
    match visit item state with
    | (true, state) => allMemo visit rest state
    | (false, state) => (false, state)

/-- `explore`, threading a state through the visits. -/
def exploreMemo {σ : Type _} (visit : List Key → Config α → Hist → σ → Bool × σ)
    (stays : Key → Config α → Key → Bool) (histOf : Key → Event → Hist) (sleep : List Key) :
    List Key → List (Key × Event × Config α) → σ → Bool × σ
  | _, [], state => (true, state)
  | done, (key, event, next) :: rest, state =>
    if Kernel.contains sleep key then exploreMemo visit stays histOf sleep done rest state
    else
      match visit (Kernel.filter (stays key next) (Kernel.append sleep done)) next (histOf key event) state with
      | (true, state) => exploreMemo visit stays histOf sleep (Kernel.append done [key]) rest state
      | (false, state) => (false, state)

/-- A visit returning a height, keeping the highest one so far. The pair is
taken apart before the visit, so that the visit holds the only reference to
its state and updates it in place. -/
def higher {σ : Type _} (visit : σ → Bool × Nat × σ) : Nat × σ → Bool × Nat × σ
  | (height, state) =>
    let result := visit state
    (result.1, max height result.2.1, result.2.2)

/-- The first forced step among the steps already computed and those of the
chunks in turn, computing chunks only until one has it; or else all the steps. -/
def firstForced : List (Unit → List (Key × Event × Config α × Bool)) → List (Key × Event × Config α × Bool) →
    (Key × Event × Config α × Bool) ⊕ List (Key × Event × Config α × Bool)
  | [], done => .inr done
  | chunk :: rest, done =>
    let steps := chunk ()
    match Kernel.find? (·.2.2.2) steps with
    | some step => .inl step
    | none => firstForced rest (Kernel.append done steps)

/-- The steps of a configuration, `Config.taggedSteps`, in chunks: each
process's own steps and its handling of a signal, then the others. A copy of
`Config.taggedSteps`, which `Config.taggedChunks_flatten` keeps in step. -/
def Config.taggedChunks : Config α → List (Unit → List (Key × Event × Config α × Bool))
  | .start .. => []
  | .running _ _ _ true => []
  | .running state tasks finished false =>
    Kernel.append
      (Kernel.map (fun (split : List (PID × Task α) × (PID × Task α) × List (PID × Task α)) =>
        let (before, (processId, task), after) := split
        fun (_ : Unit) => (Kernel.append (Task.ownTagged state processId before after finished task)
          (Kernel.map (fun transition => (Key.handle processId, transition.event,
            transition.apply before after finished false,
            match (state.process processId).queue with
            | entry :: _ => task.forcedHead state processId entry
            | [] => false)) (task.handle state processId)) : List (Key × Event × Config α × Bool)))
        (splits tasks))
      [fun (_ : Unit) => Kernel.append (Kernel.append (Kernel.append
        (Kernel.flatMap (fun (processId, _) =>
          Kernel.append
            (Kernel.filterMap (fun target => (state.linkPhase processId target).map fun next =>
              (Key.link processId target, Event.phase processId, .running next.normalize tasks finished false, false))
              (state.exitLinks processId))
            (match state.phase processId with
              | some next => [(Key.phase processId, Event.phase processId, .running next.normalize tasks finished false,
                  state.dropsDown processId)]
              | none => []))
          state.processes)
        (Kernel.filterMap (fun (processId, task) =>
          if task.unparks state processId then
            (state.process processId).parked.map fun _ =>
              (Key.unpark processId, Event.unpark processId,
                .running (state.unpark processId).normalize tasks finished false, false)
          else none)
          tasks))
        (Kernel.map (fun timer =>
          (Key.fire timer.reference, Event.fire timer.reference,
            .running (state.fire timer).normalize tasks finished false, false)) state.firing))
        (Kernel.map (fun update => (Key.commit, Event.commit update.owner,
          .running state.commit.normalize tasks finished false, false)) state.persistent.staged.toList)]

/-- The first forced step of a configuration, computing its steps only up to
the chunk that holds it (`Config.taggedChunks`), or else all its steps
(`Config.forcedOrSteps_eq`). -/
def Config.forcedOrSteps (config : Config α) :
    (Key × Event × Config α × Bool) ⊕ List (Key × Event × Config α × Bool) :=
  firstForced config.taggedChunks []

private theorem firstForced_eq :
    ∀ (chunks : List (Unit → List (Key × Event × Config α × Bool))) (done : List (Key × Event × Config α × Bool)),
      Kernel.find? (·.2.2.2) done = none →
      firstForced chunks done =
        match Kernel.find? (·.2.2.2) (done ++ chunks.flatMap (· ())) with
        | some step => .inl step
        | none => .inr (done ++ chunks.flatMap (· ()))
  | [], done, quiet => by simp only [Kernel.find?_eq] at quiet; simp [firstForced, quiet]
  | chunk :: rest, done, quiet => by
    simp only [firstForced]
    have split : done ++ (chunk :: rest).flatMap (· ()) = (done ++ chunk ()) ++ rest.flatMap (· ()) := by
      simp [List.flatMap_cons, List.append_assoc]
    rw [split]
    generalize found : Kernel.find? (·.2.2.2) (chunk ()) = step
    cases step with
    | some step =>
      simp only [Kernel.find?_eq] at found quiet ⊢
      simp [List.find?_append, quiet, found]
    | none =>
      rw [firstForced_eq rest (Kernel.append done (chunk ())) (by
        simp only [Kernel.find?_eq, Kernel.append_eq] at found quiet ⊢
        simp [List.find?_append, quiet, found]), Kernel.append_eq]

private theorem Config.taggedChunks_flatten (config : Config α) :
    config.taggedChunks.flatMap (· ()) = config.taggedSteps := by
  match config with
  | .start .. => rfl
  | .running _ _ _ true => rfl
  | .running state tasks finished false =>
    simp only [Config.taggedChunks, Config.taggedSteps, Kernel.append_eq, Kernel.map_eq, Kernel.flatMap_eq,
      List.flatMap_append, List.flatMap_map, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc]
    rfl

private theorem Config.forcedOrSteps_eq (config : Config α) :
    config.forcedOrSteps =
      match Kernel.find? (·.2.2.2) config.taggedSteps with
      | some step => .inl step
      | none => .inr config.taggedSteps := by
  rw [Config.forcedOrSteps, firstForced_eq _ [] (by simp [Kernel.find?_eq]), List.nil_append,
    Config.taggedChunks_flatten]

/-- A copy of `Config.commutesAfter` without its `distinctTasks` conjunct, which
`checkCore` checks once for the configuration instead of for every pair of
steps. `Config.staysAfterDistinct_eq` keeps it in step. -/
def Config.commutesAfterDistinct (config : Config α) (key : Key) (next : Config α) (other : Key)
    (next' : Config α) : Bool :=
  !(key.owner.isSome && @BEq.beq _ (@instBEqOption _ Kernel.pidBEq) key.owner other.owner &&
    key.isOwn == other.isOwn) &&
  key.chooser.isNone && other.chooser.isNone &&
  config.spawnsFresh key && config.spawnsFresh other &&
  (config.apart key other ||
    match next.stepOf other, next'.stepOf key with
    | some (_, last), some (_, last') =>
        config.sameView next' key && config.sameView next other && last.sameAfter last'
    | _, _ => false)

/-- A copy of `Config.staysAfter` for configurations whose tasks are distinct,
which `Config.staysAfterDistinct_eq` keeps in step. -/
def Config.staysAfterDistinct (config : Config α) (steps : List (Key × Event × Config α)) (key : Key)
    (next : Config α) (other : Key) : Bool :=
  match Kernel.find? (·.1 == other) steps with
  | some (_, _, next') =>
      config.commutesAfterDistinct key next other next' || config.keepsTasks key next &&
      match next.stepOf other with
      | some (_, last) =>
          config.sameView next other && last.sameAfter next'
      | none => false
  | none => false

private theorem Config.staysAfterDistinct_eq {config : Config α} (distinct : config.distinctTasks = true)
    (steps : List (Key × Event × Config α)) :
    config.staysAfterDistinct steps = config.staysAfter steps := by
  funext key next other
  simp only [Config.staysAfterDistinct, Config.staysAfter, Config.commutesAfterDistinct, Config.commutesAfter,
    distinct, Bool.and_true]
  rfl

/-- `checkSleep` from a configuration a check reached, keeping the
configurations it checked and returning the height it needed: one more than
the highest of the configurations it checked after a step (one when it
checked none). As `checkSleep` accepts with any greater depth
what it accepts with a lesser one, a configuration checked before with fewer
steps asleep and a height within this depth is not checked again. Storing the
height rather than the depth left lets a configuration checked near the end of
a run be reused near its start. -/
def checkCore [DecidableEq α] [Hashable α] (accept : Config α → Bool) :
    Nat → List Key → Config α → Hist → Visited α → Bool × Nat × Visited α
  | 0, _, _, _, visited => (false, 0, visited)
  | _ + 1, _, .start .., _, visited => (false, 0, visited)
  | depth + 1, sleep, .running state tasks finished exhausted, hist, visited =>
    if !(Config.running state tasks finished exhausted).distinctTasks then (false, 0, visited) else
    let key := MemoKey.of state tasks hist finished exhausted
    let hit := match visited[key]? with
      | some (sleep', height) =>
        if decide (height ≤ depth + 1) && sleep'.all (Kernel.contains sleep ·) then some height else none
      | none => none
    match hit with
    | some height => (true, height, visited)
    | none =>
    let histOf := fun key event => hist.step state tasks key event
    -- The height the steps checked needed.
    -- A forced step is taken alone, without computing the steps after it.
    let result : Bool × Nat × Visited α := match (Config.running state tasks finished exhausted).forcedOrSteps with
      | .inl (key, event, next, _) => checkCore accept depth sleep next (histOf key event) visited
      | .inr [] =>
        match (Config.running state tasks finished exhausted).successors with
        | [] => (accept (.running state tasks finished exhausted), 0, visited)
        | _ => (false, 0, visited)
      | .inr tagged =>
          match Kernel.find? (fun (step : Key × Event × Config α × Bool) => step.1.chooser.isSome) tagged with
          | some (key, _, _, _) =>
            allMemo (fun (step : Key × Event × Config α × Bool) acc =>
              if step.1.chooser != key.chooser then (true, acc)
              else higher (checkCore accept depth sleep step.2.2.1 (histOf step.1 step.2.1)) acc) tagged
              (0, visited)
          | none =>
            let steps := Kernel.map (fun (step : Key × Event × Config α × Bool) => (step.1, step.2.1, step.2.2.1)) tagged
            exploreMemo (fun asleep next hist => higher (checkCore accept depth asleep next hist))
              ((Config.running state tasks finished exhausted).staysAfterDistinct steps) histOf sleep [] steps
              (0, visited)
    match result with
    | (true, height, visited) => (true, height + 1, visited.insert key (sleep, height + 1))
    | (false, _, visited) => (false, 0, visited)

/-- Whether every run ends in an accepted configuration, as `checkSleep`
checks it, skipping configurations already checked (`check_of_checkMemo`). -/
public def checkMemo [DecidableEq α] [Hashable α] (accept : Config α → Bool) : Nat → Config α → Bool
  | 0, _ => false
  | depth + 1, .start env computation elapsed =>
    match (Config.start env computation elapsed).successors with
    | [] => accept (.start env computation elapsed)
    | successors => Kernel.all successors fun (_, next) => checkMemo accept depth next
  | depth + 1, .running state tasks finished exhausted =>
    (checkCore accept (depth + 1) [] (.running state tasks finished exhausted) (Hist.initial tasks) {}).1

/-! ### Soundness -/

private theorem allMemo_sound {β σ : Type _} {visit : β → Nat × σ → Bool × Nat × σ} {P : Nat → β → Prop}
    {Q : Nat × σ → Prop} (mono : ∀ {n m : Nat} {item : β}, n ≤ m → P n item → P m item) :
    ∀ {items : List β} {state : Nat × σ},
      (∀ item ∈ items, ∀ state, Q state → (visit item state).1 = true →
        P (visit item state).2.1 item ∧ state.1 ≤ (visit item state).2.1 ∧ Q (visit item state).2) →
      Q state → (allMemo visit items state).1 = true →
      (∀ item ∈ items, P (allMemo visit items state).2.1 item) ∧ state.1 ≤ (allMemo visit items state).2.1 ∧
        Q (allMemo visit items state).2
  | [], _, _, holds, _ => ⟨by simp, Nat.le_refl _, holds⟩
  | item :: rest, state, each, holds, checked => by
    simp only [allMemo] at checked ⊢
    generalize visited : visit item state = result at checked ⊢
    obtain ⟨ok, state'⟩ := result
    cases ok with
    | false => simp at checked
    | true =>
      have first := each item (by simp) state holds (by rw [visited])
      rw [visited] at first
      have rest' := allMemo_sound @mono (items := rest) (fun item mem => each item (by simp [mem])) first.2.2 checked
      exact ⟨fun item mem => by
        rcases List.mem_cons.mp mem with rfl | mem
        · exact mono rest'.2.1 first.1
        · exact rest'.1 item mem, Nat.le_trans first.2.1 rest'.2.1, rest'.2.2⟩

private theorem exploreMemo_sound {σ : Type _} {visit : List Key → Config α → Hist → Nat × σ → Bool × Nat × σ}
    {check : Nat → List Key → Config α → Bool} {stays : Key → Config α → Key → Bool} {histOf : Key → Event → Hist}
    {sleep : List Key} {Q : Nat × σ → Prop}
    (mono : ∀ {n m : Nat} {asleep : List Key} {config : Config α}, n ≤ m → check n asleep config = true →
      check m asleep config = true) :
    ∀ {steps : List (Key × Event × Config α)} {done : List Key} {state : Nat × σ},
      (∀ step ∈ steps, ∀ asleep state, Q state → (visit asleep step.2.2 (histOf step.1 step.2.1) state).1 = true →
        check (visit asleep step.2.2 (histOf step.1 step.2.1) state).2.1 asleep step.2.2 = true ∧
          state.1 ≤ (visit asleep step.2.2 (histOf step.1 step.2.1) state).2.1 ∧
          Q (visit asleep step.2.2 (histOf step.1 step.2.1) state).2) →
      Q state → (exploreMemo visit stays histOf sleep done steps state).1 = true →
      explore (check (exploreMemo visit stays histOf sleep done steps state).2.1) stays sleep done steps = true ∧
        state.1 ≤ (exploreMemo visit stays histOf sleep done steps state).2.1 ∧
        Q (exploreMemo visit stays histOf sleep done steps state).2
  | [], _, _, _, holds, _ => ⟨rfl, Nat.le_refl _, holds⟩
  | (key, event, next) :: rest, done, state, each, holds, checked => by
    simp only [exploreMemo] at checked ⊢
    simp only [explore]
    split
    · rename_i asleep
      simp only [asleep, ite_true] at checked ⊢
      exact exploreMemo_sound @mono (fun step mem => each step (by simp [mem])) holds checked
    · rename_i awake
      simp only [awake, Bool.false_eq_true, ite_false] at checked ⊢
      generalize visited : visit (Kernel.filter (stays key next) (Kernel.append sleep done)) next
        (histOf key event) state = result at checked ⊢
      obtain ⟨ok, state'⟩ := result
      cases ok with
      | false => simp at checked
      | true =>
        have first := each (key, event, next) (by simp) _ state holds (by simp only; rw [visited])
        simp only [visited] at first
        have rest' := exploreMemo_sound @mono (steps := rest) (fun step mem => each step (by simp [mem])) first.2.2
          checked
        refine ⟨?_, Nat.le_trans first.2.1 rest'.2.1, rest'.2.2⟩
        simp only [Bool.and_eq_true]
        exact ⟨mono rest'.2.1 first.1, rest'.1⟩

/-- Every configuration checked, as the visited configurations record it. -/
private def Inv (accept : Config α → Bool) (elapsed : PID → Nat → Nat) (roots : List (PID × Task α))
    [DecidableEq α] [Hashable α] (visited : Visited α) : Prop :=
  ∀ key sleep height, visited[key]? = some (sleep, height) → ∀ (config : Config α) hist,
    config.Within elapsed → config.distinctTasks = true → Explained elapsed roots config.tasks hist →
    config.memoKey hist = some key → checkSleep accept height sleep config = true

private theorem Inv.empty [DecidableEq α] [Hashable α] {accept : Config α → Bool} {elapsed : PID → Nat → Nat}
    {roots : List (PID × Task α)} : Inv accept elapsed roots ({} : Visited α) := by
  intro key sleep height found; simp at found

private theorem Inv.insert [DecidableEq α] [Hashable α] {accept : Config α → Bool} {elapsed : PID → Nat → Nat}
    {roots : List (PID × Task α)} {visited : Visited α} {config : Config α} {hist : Hist} {key : MemoKey α}
    {sleep : List Key} {height : Nat} (inv : Inv accept elapsed roots visited) (within : config.Within elapsed)
    (explained : Explained elapsed roots config.tasks hist) (found : config.memoKey hist = some key)
    (checked : checkSleep accept height sleep config = true) :
    Inv accept elapsed roots (visited.insert key (sleep, height)) := by
  intro key' sleep' height' found' config' hist' within' distinct' explained' found''
  rw [Std.HashMap.getElem?_insert] at found'
  split at found'
  · rename_i same
    have same : key = key' := eq_of_beq same
    subst same
    simp only [Option.some.injEq, Prod.mk.injEq] at found'
    obtain ⟨rfl, rfl⟩ := found'
    rw [← Config.eq_of_memoKey within within' explained explained' found found'']
    exact checked
  · exact inv key' sleep' height' found' config' hist' within' distinct' explained' found''

/-- The steps of a check are steps of the configuration, keeping its records sorted. -/
private theorem Config.within_of_tagged {elapsed : PID → Nat → Nat} {state : State} {tasks : List (PID × Task α)}
    {finished : Option (Except Exception α)} {key : Key} {event : Event} {next : Config α} {forced : Bool}
    (within : (Config.running state tasks finished false).Within elapsed)
    (pairwise : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1)
    (mem : (key, event, next, forced) ∈ (Config.running state tasks finished false).taggedSteps) :
    next.Within elapsed :=
  Config.Within.step within (Config.step_of_stepOf (Config.stepOf_of_tagged pairwise mem))

/-- The two ways of comparing PIDs agree. -/
private theorem bne_pid (a b : Option PID) : @bne _ (@instBEqOption _ Kernel.pidBEq) a b = (a != b) := by
  cases a <;> cases b <;> try rfl
  rename_i x y
  show (!Kernel.pidEq x y) = (!(x == y))
  rw [Kernel.pidEq_eq_stdEq]; rfl

/-- `higher` keeps a check's height within the depth and at least the height so far. -/
private theorem higher_sound {σ : Type _} {f : σ → Bool × Nat × σ} {P : Nat → Prop} {Q : σ → Prop}
    {depth : Nat} {state : Nat × σ}
    (mono : ∀ {n m : Nat}, n ≤ m → P n → P m) (bounded : state.1 ≤ depth)
    (sound : (f state.2).1 = true → (f state.2).2.1 ≤ depth ∧ P (f state.2).2.1 ∧ Q (f state.2).2.2)
    (checked : (higher f state).1 = true) :
    P (higher f state).2.1 ∧ state.1 ≤ (higher f state).2.1 ∧
      ((higher f state).2.1 ≤ depth ∧ Q (higher f state).2.2) := by
  obtain ⟨height, state⟩ := state
  have := sound checked
  exact ⟨mono (Nat.le_max_right _ _) this.2.1, Nat.le_max_left _ _, Nat.max_le.mpr ⟨bounded, this.1⟩, this.2.2⟩

private theorem checkCore_sound [DecidableEq α] [Hashable α] {accept : Config α → Bool}
    {elapsed : PID → Nat → Nat} {roots : List (PID × Task α)} :
    ∀ (depth : Nat) (sleep : List Key) (config : Config α) (hist : Hist) (visited : Visited α),
      Inv accept elapsed roots visited → config.Within elapsed →
      (config.distinctTasks = true → Explained elapsed roots config.tasks hist) →
      (checkCore accept depth sleep config hist visited).1 = true →
      (checkCore accept depth sleep config hist visited).2.1 ≤ depth ∧
        checkSleep accept (checkCore accept depth sleep config hist visited).2.1 sleep config = true ∧
        Inv accept elapsed roots (checkCore accept depth sleep config hist visited).2.2
  | 0, _, _, _, _, _, _, _, checked => by simp [checkCore] at checked
  | _ + 1, _, .start .., _, _, _, _, _, checked => by simp [checkCore] at checked
  | depth + 1, sleep, .running state tasks finished exhausted, hist, visited, inv, within, explains, checked => by
    have ih := fun sleep config hist visited inv within explains checked =>
      checkCore_sound (accept := accept) (elapsed := elapsed) (roots := roots) depth sleep config hist visited
        inv within explains checked
    have mono : ∀ {n m : Nat} {asleep : List Key} {config : Config α}, n ≤ m →
        checkSleep accept n asleep config = true → checkSleep accept m asleep config = true :=
      fun le => checkSleep_mono _ _ _ _ _ le (fun _ mem => mem)
    cases distinct : (Config.running state tasks finished exhausted).distinctTasks
    case false => simp [checkCore, distinct] at checked
    have explained := explains distinct
    have pairwise := distinct_of_distinctTasks distinct
    have keyed : (Config.running state tasks finished exhausted).memoKey hist =
        some (MemoKey.of state tasks hist finished exhausted) := rfl
    simp only [checkCore, distinct, Bool.not_true, Bool.false_eq_true, ite_false] at checked ⊢
    generalize MemoKey.of state tasks hist finished exhausted = key at checked keyed ⊢
    generalize hitDef : (match visited[key]? with
      | some (sleep', height) =>
        if decide (height ≤ depth + 1) && sleep'.all (Kernel.contains sleep ·) then some height else none
      | none => none) = hit at checked ⊢
    cases hit
    case some height =>
      -- Checked before, with fewer steps asleep and a height within this depth.
      simp only at checked ⊢
      split at hitDef
      · rename_i sleep' height' found
        split at hitDef
        · rename_i fits
          simp only [Option.some.injEq] at hitDef
          subst hitDef
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at fits
          have before := inv key sleep' height' found _ hist within distinct explained keyed
          exact ⟨fits.1, checkSleep_mono height' height' sleep' sleep _ (Nat.le_refl _)
            (fun k mem => List.contains_iff_mem.mp (by simpa [Kernel.contains_eq] using fits.2 k mem)) before, inv⟩
        · simp at hitDef
      · simp at hitDef
    simp only at checked ⊢
    split at checked
    case h_2 => simp at checked
    rename_i height v' heq
    simp only
    have tagged_mem : ∀ {tagged : List (Key × Event × Config α × Bool)} {step : Key × Event × Config α × Bool},
        (Config.running state tasks finished exhausted).taggedSteps = tagged → step ∈ tagged →
        exhausted = false ∧ step ∈ (Config.running state tasks finished false).taggedSteps := by
      intro tagged step hT mem
      cases exhausted
      · exact ⟨rfl, hT ▸ mem⟩
      · simp [Config.taggedSteps] at hT; subst hT; simp at mem
    have next_ok : ∀ {key' : Key} {event : Event} {next : Config α} {forced : Bool},
        (key', event, next, forced) ∈ (Config.running state tasks finished false).taggedSteps →
        next.Within elapsed ∧
          (next.distinctTasks = true → Explained elapsed roots next.tasks (hist.step state tasks key' event)) := by
      intro key' event next forced mem
      have within' : (Config.running state tasks finished false).Within elapsed := within
      exact ⟨Config.within_of_tagged within' pairwise mem, fun distinctNext =>
        Explained.step explained within.2.1 pairwise mem distinctNext⟩
    have body : checkSleep accept (height + 1) sleep (.running state tasks finished exhausted) = true ∧
        height ≤ depth ∧ Inv accept elapsed roots v' := by
      unfold checkSleep
      simp only [distinct, Bool.true_and]
      rw [Config.forcedOrSteps_eq] at heq
      generalize hT : (Config.running state tasks finished exhausted).taggedSteps = tagged at heq ⊢
      cases tagged with
      | nil =>
        simp only [Kernel.find?_eq, List.find?_nil] at heq
        generalize (Config.running state tasks finished exhausted).successors = successors at heq ⊢
        cases successors with
        | nil =>
          simp only [Prod.mk.injEq] at heq
          obtain ⟨accepted, rfl, rfl⟩ := heq
          exact ⟨accepted, Nat.zero_le _, inv⟩
        | cons _ _ => simp at heq
      | cons first rest =>
        simp only at heq ⊢
        generalize hF : Kernel.find? (fun (step : Key × Event × Config α × Bool) => step.2.2.2) (first :: rest) =
          found at heq ⊢
        cases found with
        | some step =>
          obtain ⟨key', event, next, forced⟩ := step
          simp only at heq ⊢
          have mem : (key', event, next, forced) ∈ first :: rest :=
            List.mem_of_find?_eq_some (by simpa only [Kernel.find?_eq] using hF)
          obtain ⟨-, mem⟩ := tagged_mem hT mem
          obtain ⟨within', explains'⟩ := next_ok mem
          have := ih sleep next _ visited inv within' explains' (by rw [heq])
          rw [heq] at this
          exact ⟨this.2.1, this.1, this.2.2⟩
        | none =>
          simp only at heq ⊢
          generalize hC : Kernel.find? (fun (step : Key × Event × Config α × Bool) => step.1.chooser.isSome)
            (first :: rest) = chooser at heq ⊢
          cases chooser with
          | some step =>
            obtain ⟨key', event', next', forced'⟩ := step
            simp only at heq ⊢
            have sound := allMemo_sound (Q := fun state => state.1 ≤ depth ∧ Inv accept elapsed roots state.2)
              (P := fun height (step : Key × Event × Config α × Bool) =>
                (step.1.chooser != key'.chooser || checkSleep accept height sleep step.2.2.1) = true)
              (items := first :: rest) (state := (0, visited)) (visit := fun step acc =>
                if (step.1.chooser != key'.chooser) = true then (true, acc)
                else higher (checkCore accept depth sleep step.2.2.1 (hist.step state tasks step.1 step.2.1)) acc)
              (fun le checked => by
                simp only [Bool.or_eq_true] at checked ⊢
                exact checked.imp id (mono le))
              (by
                intro step mem state' holds checked
                obtain ⟨key'', event, next, forced⟩ := step
                by_cases differ : (key''.chooser != key'.chooser) = true
                · simp only [differ, ite_true] at checked ⊢
                  exact ⟨by simp, Nat.le_refl _, holds⟩
                · simp only [differ, Bool.false_eq_true, ite_false, Bool.false_or] at checked ⊢
                  obtain ⟨-, mem⟩ := tagged_mem hT mem
                  obtain ⟨within', explains'⟩ := next_ok mem
                  exact higher_sound (P := fun height => checkSleep accept height sleep next = true)
                    (Q := Inv accept elapsed roots) (fun le => mono le) holds.1
                    (fun checked => ih sleep next _ state'.2 holds.2 within' explains' checked) checked)
              ⟨Nat.zero_le _, inv⟩ (by rw [heq])
            rw [heq] at sound
            refine ⟨?_, sound.2.2⟩
            simp only [Kernel.all_eq, List.all_eq_true]
            intro step mem
            obtain ⟨key'', event, next, forced⟩ := step
            rw [bne_pid]
            exact sound.1 _ mem
          | none =>
            simp only at heq ⊢
            have steps : Kernel.map (fun (step : Key × Event × Config α × Bool) => (step.1, step.2.1, step.2.2.1))
                (first :: rest) = Kernel.map (fun (key, event, next, _) => (key, event, next)) (first :: rest) := rfl
            rw [steps, Config.staysAfterDistinct_eq distinct] at heq
            have sound := exploreMemo_sound (Q := fun state => state.1 ≤ depth ∧ Inv accept elapsed roots state.2)
              (check := checkSleep accept)
              (visit := fun asleep next hist => higher (checkCore accept depth asleep next hist))
              (histOf := fun key event => hist.step state tasks key event)
              (steps := Kernel.map (fun (key, event, next, _) => (key, event, next)) (first :: rest))
              (done := []) (state := (0, visited)) (sleep := sleep)
              (stays := (Config.running state tasks finished exhausted).staysAfter
                (Kernel.map (fun (key, event, next, _) => (key, event, next)) (first :: rest)))
              @mono
              (by
                intro step mem asleep state' holds checked
                obtain ⟨key'', event, next⟩ := step
                simp only [Kernel.map_eq, List.mem_map, Prod.mk.injEq] at mem
                obtain ⟨⟨key₀, event₀, next₀, forced⟩, mem, rfl, rfl, rfl⟩ := mem
                obtain ⟨-, mem⟩ := tagged_mem hT mem
                obtain ⟨within', explains'⟩ := next_ok mem
                exact higher_sound (P := fun height => checkSleep accept height asleep next₀ = true)
                  (Q := Inv accept elapsed roots) (fun le => mono le) holds.1
                  (fun checked => ih asleep next₀ _ state'.2 holds.2 within' explains' checked) checked)
              ⟨Nat.zero_le _, inv⟩ (by rw [heq])
            rw [heq] at sound
            exact ⟨sound.1, sound.2.2⟩
    exact ⟨Nat.succ_le_succ body.2.1, body.1, Inv.insert body.2.2 within explained keyed body.1⟩

private theorem checkSleep_of_checkMemo_within [DecidableEq α] [Hashable α] {accept : Config α → Bool}
    {elapsed : PID → Nat → Nat} :
    ∀ {depth : Nat} {config : Config α}, config.Within elapsed → checkMemo accept depth config = true →
      checkSleep accept depth [] config = true
  | 0, _, _, checked => by simp [checkMemo] at checked
  | depth + 1, .start env computation elapsed', within, checked => by
    unfold checkSleep
    simp only [checkMemo] at checked
    simp only [Config.distinctTasks, Config.taggedSteps, Bool.true_and]
    generalize hS : (Config.start env computation elapsed').successors = successors at checked ⊢
    cases successors with
    | nil => exact checked
    | cons first rest =>
      simp only [Kernel.all_eq, List.all_eq_true] at checked ⊢
      intro step mem
      have step' : Step (Config.start env computation elapsed') step.1 step.2 := by
        show (step.1, step.2) ∈ _; rw [hS]; exact mem
      exact checkSleep_of_checkMemo_within (Config.Within.step within step') (checked step mem)
  | depth + 1, .running state tasks finished exhausted, within, checked => by
    simp only [checkMemo] at checked
    have sound := checkCore_sound (roots := tasks) (depth + 1) [] _ _ _ Inv.empty within
      (fun distinct => Explained.initial (distinct_of_distinctTasks distinct)) checked
    exact checkSleep_mono _ _ _ _ _ sound.1 (fun _ mem => mem) sound.2.1

/-- `checkMemo` accepts only programs `check` accepts. -/
public theorem check_of_checkMemo [DecidableEq α] [Hashable α] {accept : Config α → Bool} {depth : Nat}
    {env : Environment} {computation : Result α} {elapsed : PID → Nat → Nat}
    (checked : checkMemo accept depth (.start env computation elapsed) = true) :
    check accept depth (.start env computation elapsed) = true :=
  checkSleep_of_checkMemo_within (elapsed := elapsed) rfl checked

/-- `checkMemo` for programs returning terms, compiled with Lynx, so that a
check that calls it runs compiled code rather than a copy specialized where it
is called. -/
public def checkMemoTerm (accept : Config Term → Bool) (depth : Nat) (config : Config Term) : Bool :=
  checkMemo accept depth config

/-- `checkMemoTerm` accepts only programs `check` accepts. -/
public theorem check_of_checkMemoTerm {accept : Config Term → Bool} {depth : Nat} {env : Environment}
    {computation : Result Term} {elapsed : PID → Nat → Nat}
    (checked : checkMemoTerm accept depth (.start env computation elapsed) = true) :
    check accept depth (.start env computation elapsed) = true :=
  check_of_checkMemo checked

end Lynx.Concurrent
