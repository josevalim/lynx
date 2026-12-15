module

public import Lynx.Concurrent.Reduction
public import Std.Data.HashMap
import all Lynx.Concurrent.Diamond
import all Lynx.Concurrent.Sleep

/-! Checking runs with memoization. `checkMemo` follows the runs `checkSleep`
follows, but skips a configuration it has already checked with fewer steps
asleep, as configurations that converge by different orders of steps are
common (a `DOWN` handled before or after a `demonitor`, two clients served in
either order). One exploration (`checkWith`) serves compiled code and the
kernel, keeping the configurations it checked in a store: compiled code keeps
them in a hash map (`checkMemo`, which `lynx_concurrent_native` uses), and the kernel,
which cannot hash, where hints computed by compiled code say (`checkGuided`,
which `lynx_concurrent_kernel` uses). Both accept only what `check` accepts
(`check_of_checkMemo`, `check_of_checkGuided`), whatever the hints.

A configuration holds each process's computation as a Lean function, which
cannot be compared. A computation is however determined by what it took in
since its process started (`Input`): the values its requests returned, the
messages it received, the environments it read. So configurations are keyed
by their records and, for each process, the inputs its computation took in,
which `Task.replay` replays from the process's first task. -/

namespace Lynx.Term

mutual
/-- Whether two terms are the same term, as written. -/
@[expose] public def same : Term → Term → Bool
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
@[expose] public def sameList : List Term → List Term → Bool
  | [], [] => Bool.true
  | x :: xs, y :: ys => same x y && sameList xs ys
  | _, _ => Bool.false
@[expose] public def samePairs : List (Term × Term) → List (Term × Term) → Bool
  | [], [] => Bool.true
  | (x, x') :: xs, (y, y') :: ys => same x y && same x' y' && samePairs xs ys
  | _, _ => Bool.false
end

mutual
public theorem eq_of_same (a b : Term) (h : same a b = Bool.true) : a = b := by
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
public theorem eq_of_sameList : (a b : List Term) → sameList a b = Bool.true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [sameList, Bool.and_eq_true] at h
    rw [eq_of_same x y h.1, eq_of_sameList xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [sameList] at h
public theorem eq_of_samePairs : (a b : List (Term × Term)) → samePairs a b = Bool.true → a = b
  | [], [], _ => rfl
  | (x, x') :: xs, (y, y') :: ys, h => by
    simp only [samePairs, Bool.and_eq_true] at h
    rw [eq_of_same x y h.1.1, eq_of_same x' y' h.1.2, eq_of_samePairs xs ys h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [samePairs] at h
end

mutual
public theorem same_refl (a : Term) : same a a = Bool.true := by
  cases a <;> simp only [same, Bool.and_eq_true, beq_self_eq_true, decide_true, and_self, true_and]
  case function e m n r c => rcases c with ⟨c⟩; exact sameList_refl c
  case tuple a => rcases a with ⟨a⟩; exact sameList_refl a
  case map a => exact samePairs_refl a
  case cons x t => exact ⟨same_refl x, same_refl t⟩
public theorem sameList_refl : (a : List Term) → sameList a a = Bool.true
  | [] => rfl
  | x :: xs => by simp only [sameList, Bool.and_eq_true]; exact ⟨same_refl x, sameList_refl xs⟩
public theorem samePairs_refl : (a : List (Term × Term)) → samePairs a a = Bool.true
  | [] => rfl
  | (x, x') :: xs => by
    simp only [samePairs, Bool.and_eq_true]; exact ⟨⟨same_refl x, same_refl x'⟩, samePairs_refl xs⟩
end

/-- Terms compared as written, for memoizing configurations. Not an instance
outside memoization, where terms compare as Erlang does (`1 == 1.0`). -/
@[expose, instance_reducible] public def decEqWritten : DecidableEq Term := fun a b =>
  if h : same a b = Bool.true then isTrue (eq_of_same a b h)
  else isFalse fun e => h (e ▸ same_refl a)

/-- A hash of a term as written, for memoizing configurations. -/
public partial def hashTerm : Term → UInt64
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

/-- Terms hashed as written, for memoizing configurations, which
`decEqWritten` compares. -/
@[expose, instance_reducible] public def hashableWritten : Hashable Term := ⟨hashTerm⟩

end Lynx.Term

attribute [local instance] Lynx.Term.decEqWritten Lynx.Term.hashableWritten

namespace Lynx.Concurrent.Kernel

/-! ### Equality

Configurations compared field by field with Boolean equalities, which the
kernel evaluates without building proofs, unlike derived `DecidableEq`
instances. Each gives the instance its type decides equality with. -/

namespace Same

/-- Options compared by their values. -/
@[expose] public def option (eq : β → β → Bool) : Option β → Option β → Bool
  | none, none => true
  | some a, some b => eq a b
  | _, _ => false

public theorem eq_of_option {eq : β → β → Bool} (h : ∀ a b, eq a b = true → a = b) :
    ∀ (x y : Option β), option eq x y = true → x = y
  | none, none, _ => rfl
  | some a, some b, same => by simp only [option] at same; rw [h a b same]
  | none, some _, same | some _, none, same => by simp [option] at same

public theorem option_refl {eq : β → β → Bool} (h : ∀ a, eq a a = true) : ∀ x : Option β, option eq x x = true
  | none => rfl
  | some a => h a

/-- Pairs compared by their parts. -/
@[expose] public def pair (eq₁ : β → β → Bool) (eq₂ : γ → γ → Bool) (x y : β × γ) : Bool := eq₁ x.1 y.1 && eq₂ x.2 y.2

public theorem eq_of_pair {eq₁ : β → β → Bool} {eq₂ : γ → γ → Bool} (h₁ : ∀ a b, eq₁ a b = true → a = b)
    (h₂ : ∀ a b, eq₂ a b = true → a = b) : ∀ (x y : β × γ), pair eq₁ eq₂ x y = true → x = y
  | (a, b), (c, d), same => by
    simp only [pair, Bool.and_eq_true] at same; rw [h₁ _ _ same.1, h₂ _ _ same.2]

public theorem pair_refl {eq₁ : β → β → Bool} {eq₂ : γ → γ → Bool} (h₁ : ∀ a, eq₁ a a = true)
    (h₂ : ∀ a, eq₂ a a = true) : ∀ x : β × γ, pair eq₁ eq₂ x x = true
  | (a, b) => by simp [pair, h₁ a, h₂ b]

/-- Lists compared element by element. -/
@[expose] public def list (eq : β → β → Bool) : List β → List β → Bool
  | [], [] => true
  | x :: xs, y :: ys => eq x y && list eq xs ys
  | _, _ => false

public theorem eq_of_list {eq : β → β → Bool} (h : ∀ a b, eq a b = true → a = b) :
    ∀ (xs ys : List β), list eq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, same => by
    simp only [list, Bool.and_eq_true] at same; rw [h _ _ same.1, eq_of_list h _ _ same.2]
  | [], _ :: _, same | _ :: _, [], same => by simp [list] at same

public theorem list_refl {eq : β → β → Bool} (h : ∀ a, eq a a = true) : ∀ xs : List β, list eq xs xs = true
  | [] => rfl
  | x :: xs => by simp [list, h x, list_refl h xs]

/-- PIDs and references. -/
public abbrev pid : List Nat → List Nat → Bool := Kernel.pidEq

public theorem eq_of_pid : ∀ a b : List Nat, pid a b = true → a = b := fun a b same => (Kernel.pidEq_iff a b).1 same

public theorem pid_refl : ∀ a : List Nat, pid a a = true := fun a => (Kernel.pidEq_iff a a).2 rfl

/-- Senders. -/
@[expose] public def sender : Sender → Sender → Bool
  | .process a, .process b => pid a b
  | .timer, .timer | .untracked, .untracked => true
  | _, _ => false

public theorem eq_of_sender : ∀ a b : Sender, sender a b = true → a = b
  | .process a, .process b, same => by rw [eq_of_pid a b same]
  | .timer, .timer, _ | .untracked, .untracked, _ => rfl
  | .process _, .timer, same | .process _, .untracked, same | .timer, .process _, same
  | .timer, .untracked, same | .untracked, .process _, same | .untracked, .timer, same => by
    simp [sender] at same

public theorem sender_refl : ∀ a : Sender, sender a a = true
  | .process a => pid_refl a
  | .timer | .untracked => rfl

public theorem eq_of_nat : ∀ a b : Nat, (a == b) = true → a = b := fun _ _ same => by simpa using same
public theorem eq_of_bool : ∀ a b : Bool, (a == b) = true → a = b := fun _ _ same => by simpa using same

@[expose] public def exception : Exception → Exception → Bool
  | .error a, .error b | .throw a, .throw b | .exit a, .exit b => Term.same a b
  | .exhausted, .exhausted => true
  | _, _ => false

public theorem eq_of_exception : ∀ a b : Exception, exception a b = true → a = b
  | .error a, .error b, same | .throw a, .throw b, same | .exit a, .exit b, same => by
    simp only [exception] at same; rw [Term.eq_of_same a b same]
  | .exhausted, .exhausted, _ => rfl
  | .error _, .throw _, same | .error _, .exit _, same | .error _, .exhausted, same
  | .throw _, .error _, same | .throw _, .exit _, same | .throw _, .exhausted, same
  | .exit _, .error _, same | .exit _, .throw _, same | .exit _, .exhausted, same
  | .exhausted, .error _, same | .exhausted, .throw _, same | .exhausted, .exit _, same => by
    simp [exception] at same

@[expose] public def environment (a b : Environment) : Bool :=
  pid a.currentPid b.currentPid && a.refCounter == b.refCounter && Term.samePairs a.pdict b.pdict &&
    option Term.same a.recorded b.recorded

public theorem eq_of_environment : ∀ a b : Environment, environment a b = true → a = b
  | ⟨p, c, d, r⟩, ⟨p', c', d', r'⟩, same => by
    simp only [environment, Bool.and_eq_true] at same
    obtain ⟨⟨⟨hp, hc⟩, hd⟩, hr⟩ := same
    rw [eq_of_pid _ _ hp, eq_of_nat _ _ hc, Term.eq_of_samePairs _ _ hd, eq_of_option Term.eq_of_same _ _ hr]

@[expose] public def wait : Wait → Wait → Bool
  | .flush a, .flush b => Term.same a b
  | .reply a, .reply b => pid a b
  | .exit, .exit => true
  | .choose a, .choose b => Term.sameList a b
  | _, _ => false

public theorem eq_of_wait : ∀ a b : Wait, wait a b = true → a = b := by
  intro a b same
  cases a <;> cases b <;> simp only [wait, Bool.false_eq_true] at same ⊢
  · rw [Term.eq_of_same _ _ same]
  · rw [eq_of_pid _ _ same]
  · rw [Term.eq_of_sameList _ _ same]

@[expose] public def signal : Signal → Signal → Bool
  | .message a, .message b => Term.same a b
  | .aliasMessage a m, .aliasMessage b n => pid a b && Term.same m n
  | .exit r l k, .exit r' l' k' => Term.same r r' && l == l' && k == k'
  | .link, .link => true
  | .unlink a, .unlink b => a == b
  | .unlinkAck a, .unlinkAck b => a == b
  | .monitor a, .monitor b => pid a b
  | .down a r, .down b r' => pid a b && Term.same r r'
  | .isAlive, .isAlive => true
  | .reply a, .reply b => Term.same a b
  | .flush, .flush => true
  | _, _ => false

public theorem eq_of_signal : ∀ a b : Signal, signal a b = true → a = b := by
  intro a b same
  cases a <;> cases b <;> simp only [signal, Bool.false_eq_true, Bool.and_eq_true] at same ⊢
  · rw [Term.eq_of_same _ _ same]
  · rw [eq_of_pid _ _ same.1, Term.eq_of_same _ _ same.2]
  · rw [Term.eq_of_same _ _ same.1.1, eq_of_bool _ _ same.1.2, eq_of_bool _ _ same.2]
  · rw [eq_of_nat _ _ same]
  · rw [eq_of_nat _ _ same]
  · rw [eq_of_pid _ _ same]
  · rw [eq_of_pid _ _ same.1, Term.eq_of_same _ _ same.2]
  · rw [Term.eq_of_same _ _ same]

@[expose] public def entry (a b : Entry) : Bool := pid a.source b.source && signal a.signal b.signal

public theorem eq_of_entry : ∀ a b : Entry, entry a b = true → a = b
  | ⟨s, g⟩, ⟨s', g'⟩, same => by
    simp only [entry, Bool.and_eq_true] at same; rw [eq_of_pid _ _ same.1, eq_of_signal _ _ same.2]

@[expose] public def exiting (a b : Exiting) : Bool :=
  Term.same a.reason b.reason && list pid a.links b.links && list (pair pid pid) a.downs b.downs

public theorem eq_of_exiting : ∀ a b : Exiting, exiting a b = true → a = b
  | ⟨r, l, d⟩, ⟨r', l', d'⟩, same => by
    simp only [exiting, Bool.and_eq_true] at same
    obtain ⟨⟨hr, hl⟩, hd⟩ := same
    rw [Term.eq_of_same _ _ hr, eq_of_list eq_of_pid _ _ hl, eq_of_list (eq_of_pair eq_of_pid eq_of_pid) _ _ hd]

@[expose] public def process (a b : ProcessState) : Bool :=
  list entry a.queue b.queue && list (pair sender Term.same) a.mailbox b.mailbox && Term.samePairs a.pdict b.pdict &&
    option Term.same a.recorded b.recorded && a.refCounter == b.refCounter && a.children == b.children &&
    list (pair pid (option (· == ·))) a.links b.links && list (pair pid pid) a.monitors b.monitors &&
    list (pair pid pid) a.monitoring b.monitoring && list pid a.aliases b.aliases && a.trapExit == b.trapExit &&
    a.cancels == b.cancels && a.unlinks == b.unlinks && option (pair pid pid) a.parked b.parked &&
    list pid a.eagerExits b.eagerExits && option exiting a.exiting b.exiting && option Term.same a.dying b.dying &&
    a.senders == b.senders

public theorem eq_of_process : ∀ a b : ProcessState, process a b = true → a = b
  | ⟨q, m, d, r, c, n, l, mo, mi, al, tr, ca, un, pa, ea, ex, dy, se⟩,
    ⟨q', m', d', r', c', n', l', mo', mi', al', tr', ca', un', pa', ea', ex', dy', se'⟩, same => by
    simp only [process, Bool.and_eq_true] at same
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hq, hm⟩, hd⟩, hr⟩, hc⟩, hn⟩, hl⟩, hmo⟩, hmi⟩, hal⟩, htr⟩, hca⟩, hun⟩, hpa⟩, hea⟩, hex⟩,
      hdy⟩, hse⟩ := same
    rw [eq_of_list eq_of_entry _ _ hq, eq_of_list (eq_of_pair eq_of_sender Term.eq_of_same) _ _ hm,
      Term.eq_of_samePairs _ _ hd,
      eq_of_option Term.eq_of_same _ _ hr, eq_of_nat _ _ hc, eq_of_nat _ _ hn,
      eq_of_list (eq_of_pair eq_of_pid (eq_of_option eq_of_nat)) _ _ hl,
      eq_of_list (eq_of_pair eq_of_pid eq_of_pid) _ _ hmo, eq_of_list (eq_of_pair eq_of_pid eq_of_pid) _ _ hmi,
      eq_of_list eq_of_pid _ _ hal, eq_of_bool _ _ htr, eq_of_nat _ _ hca, eq_of_nat _ _ hun,
      eq_of_option (eq_of_pair eq_of_pid eq_of_pid) _ _ hpa, eq_of_list eq_of_pid _ _ hea,
      eq_of_option eq_of_exiting _ _ hex, eq_of_option Term.eq_of_same _ _ hdy, eq_of_bool _ _ hse]

@[expose] public def timer (a b : Timer) : Bool :=
  pid a.reference b.reference && pid a.destination b.destination && Term.same a.message b.message &&
    a.duration == b.duration

public theorem eq_of_timer : ∀ a b : Timer, timer a b = true → a = b
  | ⟨r, d, m, n⟩, ⟨r', d', m', n'⟩, same => by
    simp only [timer, Bool.and_eq_true] at same
    obtain ⟨⟨⟨hr, hd⟩, hm⟩, hn⟩ := same
    rw [eq_of_pid _ _ hr, eq_of_pid _ _ hd, Term.eq_of_same _ _ hm, eq_of_nat _ _ hn]

@[expose] public def table (a b : Table) : Bool :=
  pid a.reference b.reference && pid a.owner b.owner && a.name == b.name && a.type == b.type &&
    a.access == b.access && Term.sameList a.objects b.objects && option (pair pid (option Term.same)) a.heir b.heir

public theorem eq_of_table : ∀ a b : Table, table a b = true → a = b
  | ⟨r, o, n, t, x, c, h⟩, ⟨r', o', n', t', x', c', h'⟩, same => by
    simp only [table, Bool.and_eq_true, beq_iff_eq] at same
    obtain ⟨⟨⟨⟨⟨⟨hr, ho⟩, rfl⟩, rfl⟩, rfl⟩, hc⟩, hh⟩ := same
    rw [eq_of_pid _ _ hr, eq_of_pid _ _ ho, Term.eq_of_sameList _ _ hc,
      eq_of_option (eq_of_pair eq_of_pid (eq_of_option Term.eq_of_same)) _ _ hh]

@[expose] public def atomics (a b : Atomics) : Bool :=
  pid a.reference b.reference && a.signed == b.signed && a.size == b.size && a.cells == b.cells

public theorem eq_of_atomics : ∀ a b : Atomics, atomics a b = true → a = b
  | ⟨r, s, n, c⟩, ⟨r', s', n', c'⟩, same => by
    simp only [atomics, Bool.and_eq_true, beq_iff_eq] at same
    obtain ⟨⟨⟨hr, rfl⟩, rfl⟩, rfl⟩ := same
    rw [eq_of_pid _ _ hr]

@[expose] public def update (a b : Update) : Bool :=
  pid a.owner b.owner && Term.same a.key b.key && option Term.same a.value b.value

public theorem eq_of_update : ∀ a b : Update, update a b = true → a = b
  | ⟨o, k, v⟩, ⟨o', k', v'⟩, same => by
    simp only [update, Bool.and_eq_true] at same
    obtain ⟨⟨ho, hk⟩, hv⟩ := same
    rw [eq_of_pid _ _ ho, Term.eq_of_same _ _ hk, eq_of_option Term.eq_of_same _ _ hv]

@[expose] public def persistent (a b : PersistentTerms) : Bool :=
  Term.samePairs a.table b.table && option update a.staged b.staged

public theorem eq_of_persistent : ∀ a b : PersistentTerms, persistent a b = true → a = b
  | ⟨t, s⟩, ⟨t', s'⟩, same => by
    simp only [persistent, Bool.and_eq_true] at same
    rw [Term.eq_of_samePairs _ _ same.1, eq_of_option eq_of_update _ _ same.2]

public theorem exception_refl : ∀ a : Exception, exception a a = true
  | .error a | .throw a | .exit a => Term.same_refl a
  | .exhausted => rfl

public theorem environment_refl (a : Environment) : environment a a = true := by
  simp [environment, pid_refl, Term.samePairs_refl, option_refl Term.same_refl]

public theorem wait_refl : ∀ a : Wait, wait a a = true
  | .flush a => Term.same_refl a
  | .reply a => pid_refl a
  | .exit => rfl
  | .choose a => Term.sameList_refl a

public theorem signal_refl : ∀ a : Signal, signal a a = true := by
  intro a; cases a <;> simp [signal, pid_refl, Term.same_refl]

public theorem entry_refl (a : Entry) : entry a a = true := by simp [entry, pid_refl, signal_refl]

public theorem exiting_refl (a : Exiting) : exiting a a = true := by
  simp [exiting, Term.same_refl, list_refl pid_refl, list_refl (pair_refl pid_refl pid_refl)]

public theorem process_refl (a : ProcessState) : process a a = true := by
  simp [process, list_refl entry_refl, list_refl (pair_refl sender_refl Term.same_refl),
    Term.samePairs_refl,
    option_refl Term.same_refl,
    list_refl (pair_refl pid_refl (option_refl (fun n : Nat => beq_self_eq_true n))),
    list_refl (pair_refl pid_refl pid_refl), list_refl pid_refl, option_refl (pair_refl pid_refl pid_refl),
    option_refl exiting_refl]

public theorem timer_refl (a : Timer) : timer a a = true := by simp [timer, pid_refl, Term.same_refl]

public theorem atomics_refl (a : Atomics) : atomics a a = true := by simp [atomics, pid_refl]

public theorem table_refl (a : Table) : table a a = true := by
  simp [table, pid_refl, Term.sameList_refl, option_refl (pair_refl pid_refl (option_refl Term.same_refl))]

public theorem update_refl (a : Update) : update a a = true := by
  simp [update, pid_refl, Term.same_refl, option_refl Term.same_refl]

public theorem persistent_refl (a : PersistentTerms) : persistent a a = true := by
  simp [persistent, Term.samePairs_refl, option_refl update_refl]

/-- The instance deciding equality with a Boolean equality. -/
@[expose, reducible] public def decEqOf (eq : β → β → Bool) (sound : ∀ a b, eq a b = true → a = b) (refl : ∀ a, eq a a = true) :
    DecidableEq β := fun a b =>
  if h : eq a b = true then isTrue (sound a b h) else isFalse fun e => h (e ▸ refl a)

end Same

public instance : DecidableEq Exception := Same.decEqOf Same.exception Same.eq_of_exception Same.exception_refl
public instance : DecidableEq Environment := Same.decEqOf Same.environment Same.eq_of_environment Same.environment_refl
public instance : DecidableEq Wait := Same.decEqOf Same.wait Same.eq_of_wait Same.wait_refl
public instance : DecidableEq Signal := Same.decEqOf Same.signal Same.eq_of_signal Same.signal_refl
public instance : DecidableEq Entry := Same.decEqOf Same.entry Same.eq_of_entry Same.entry_refl
public instance : DecidableEq Exiting := Same.decEqOf Same.exiting Same.eq_of_exiting Same.exiting_refl
public instance : DecidableEq ProcessState := Same.decEqOf Same.process Same.eq_of_process Same.process_refl
public instance : DecidableEq Timer := Same.decEqOf Same.timer Same.eq_of_timer Same.timer_refl
public instance : DecidableEq Atomics := Same.decEqOf Same.atomics Same.eq_of_atomics Same.atomics_refl
public instance : DecidableEq Table := Same.decEqOf Same.table Same.eq_of_table Same.table_refl
public instance : DecidableEq Update := Same.decEqOf Same.update Same.eq_of_update Same.update_refl
public instance : DecidableEq PersistentTerms := Same.decEqOf Same.persistent Same.eq_of_persistent Same.persistent_refl

public section

deriving instance Hashable for Exception
deriving instance Hashable for Environment
deriving instance Hashable for Wait
deriving instance Hashable for Sender
deriving instance Hashable for Signal
deriving instance Hashable for Entry
deriving instance Hashable for Exiting
deriving instance Hashable for ProcessState
deriving instance Hashable for Timer
deriving instance Hashable for Atomics
deriving instance Hashable for TableType
deriving instance Hashable for TableAccess
deriving instance Hashable for Table
deriving instance Hashable for Update
deriving instance Hashable for PersistentTerms

end

/-- The records, timers, persistent terms and published states of a runtime:
everything but the time elapsed, which no step changes. -/
public structure StateKey where
  processes : List (PID × ProcessState)
  timers : List Timer
  persistent : PersistentTerms
  atomics : List Atomics
  tables : List Table
  timerCanceled : Bool
  published : List (PID × Term)
deriving Hashable

namespace Same

@[expose] public def stateKey (a b : StateKey) : Bool :=
  list (pair pid process) a.processes b.processes && list timer a.timers b.timers &&
    persistent a.persistent b.persistent && list atomics a.atomics b.atomics && list table a.tables b.tables &&
    a.timerCanceled == b.timerCanceled &&
    list (pair pid Term.same) a.published b.published

public theorem eq_of_stateKey : ∀ a b : StateKey, stateKey a b = true → a = b
  | ⟨p, t, s, a, e, c, u⟩, ⟨p', t', s', a', e', c', u'⟩, same => by
    simp only [stateKey, Bool.and_eq_true] at same
    obtain ⟨⟨⟨⟨⟨⟨hp, ht⟩, hs⟩, ha⟩, he⟩, hc⟩, hu⟩ := same
    rw [eq_of_list (eq_of_pair eq_of_pid eq_of_process) _ _ hp, eq_of_list eq_of_timer _ _ ht,
      eq_of_persistent _ _ hs, eq_of_list eq_of_atomics _ _ ha, eq_of_list eq_of_table _ _ he, eq_of_bool _ _ hc, eq_of_list (eq_of_pair eq_of_pid Term.eq_of_same) _ _ hu]

public theorem stateKey_refl (a : StateKey) : stateKey a a = true := by
  simp [stateKey, list_refl (pair_refl pid_refl process_refl), list_refl timer_refl, persistent_refl,
    list_refl atomics_refl, list_refl table_refl,
    list_refl (pair_refl pid_refl Term.same_refl)]

end Same

public instance : DecidableEq StateKey := Same.decEqOf Same.stateKey Same.eq_of_stateKey Same.stateKey_refl

/-- A state without the time elapsed. -/
@[expose] public def State.key (state : State) : StateKey :=
  ⟨state.processes, state.timers, state.persistent, state.atomics, state.tables, state.timerCanceled,
    state.published⟩

/-- The state of a key, with the time elapsed. -/
def StateKey.state (key : StateKey) (elapsed : PID → Nat → Nat) : State :=
  { processes := key.processes, timers := key.timers, persistent := key.persistent, atomics := key.atomics,
    tables := key.tables,
    timerCanceled := key.timerCanceled, published := key.published, elapsed }

/-- What a process's computation takes in at a step. -/
public inductive Input where
  | env (view : Environment)
  | next
  | spawn (child : PID)
  | receive (view : Environment) (sender : Sender) (message : Term)
  | timeout
  | reply (value : Term)
  /-- A monitor request returning its reference, taken with the send to its
  target right after (`State.fusedSend`). -/
  | fused (value : Term)
  | wait (wait : Wait)
  /-- A request answered by continuing with a computation, which is waiting for
  the persistent term update the process staged, then replying (`staged`), or
  exhausting, as no other request is answered so (`State.request_continue`). -/
  | continued (staged : Bool)
  | child
  /-- The first turn of a process's loop, which starts it (`Loop.top`). -/
  | start (remaining : Nat) (argument : Term)
  /-- A later turn of a process's loop, which goes on from its body whatever
  happened since the turn before. -/
  | turn (remaining : Nat) (argument : Term)
  /-- A loop iterating with no turns left, which leaves the process waiting
  forever (`Loop.idle`), whatever happened since the turn before. -/
  | idle (argument : Term)
  /-- The reply to canceling a timer yet to fire, the milliseconds left, kept
  as what it is computed from, as the time elapsed is unknown to the kernel:
  the process, how many timers it canceled before, and the timer's duration. -/
  | canceled (processId : PID) (count duration : Nat)
deriving Hashable

namespace Same

@[expose] public def input : Input → Input → Bool
  | .env a, .env b => environment a b
  | .next, .next | .timeout, .timeout | .child, .child => true
  | .spawn a, .spawn b => pid a b
  | .receive a p m, .receive b q n => environment a b && sender p q && Term.same m n
  | .reply a, .reply b | .fused a, .fused b => Term.same a b
  | .wait a, .wait b => wait a b
  | .continued a, .continued b => a == b
  | .start n a, .start m b | .turn n a, .turn m b => n == m && Term.same a b
  | .idle a, .idle b => Term.same a b
  | .canceled p c d, .canceled q c' d' => pid p q && c == c' && d == d'
  | _, _ => false

public theorem eq_of_input : ∀ a b : Input, input a b = true → a = b := by
  intro a b same
  cases a <;> cases b <;> simp only [input, Bool.false_eq_true, Bool.and_eq_true] at same ⊢
  · rw [eq_of_environment _ _ same]
  · rw [eq_of_pid _ _ same]
  · rw [eq_of_environment _ _ same.1.1, eq_of_sender _ _ same.1.2, Term.eq_of_same _ _ same.2]
  · rw [Term.eq_of_same _ _ same]
  · rw [Term.eq_of_same _ _ same]
  · rw [eq_of_wait _ _ same]
  · rw [eq_of_bool _ _ same]
  · rw [eq_of_nat _ _ same.1, Term.eq_of_same _ _ same.2]
  · rw [eq_of_nat _ _ same.1, Term.eq_of_same _ _ same.2]
  · rw [Term.eq_of_same _ _ same]
  · rw [eq_of_pid _ _ same.1.1, eq_of_nat _ _ same.1.2, eq_of_nat _ _ same.2]

public theorem input_refl : ∀ a : Input, input a a = true := by
  intro a
  cases a <;> simp [input, environment_refl, pid_refl, sender_refl, Term.same_refl, wait_refl]

end Same

public instance : DecidableEq Input := Same.decEqOf Same.input Same.eq_of_input Same.input_refl

/-! ### Keys, hints and stores

What identifies a configuration a check reaches, how a check keeps those it
checked, and the hints compiled code gives the kernel. -/

/-- What identifies a configuration among those a check reaches: its records
and, for each process, the inputs its computation took in, with their hash,
computed once. -/
public structure MemoKey (α : Type) where
  digest : UInt64
  state : StateKey
  tasks : List (PID × Option (PID × List Input × UInt64))
  finished : Option (Except Exception α)
  exhausted : Bool

/-- Results compared as written, for memoizing configurations. -/
public instance instDecidableEqExcept [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .ok x, .ok y => if h : x = y then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .error x, .error y => if h : x = y then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .ok _, .error _ => isFalse (by intro e; cases e)
  | .error _, .ok _ => isFalse (by intro e; cases e)

/-- Inputs compared by pointer first, as histories a check reaches share their
oldest inputs. -/
@[expose] public def inputsEq : (xs ys : List Input) → {result : Bool // result = decide (xs = ys)}
  | [], [] => ⟨true, by simp⟩
  | [], _ :: _ => ⟨false, by simp⟩
  | _ :: _, [] => ⟨false, by simp⟩
  | x :: xs, y :: ys =>
    ⟨decide (x = y) && withPtrEq xs ys (fun _ => (inputsEq xs ys).1)
        (fun same => by rw [(inputsEq xs ys).2]; simp [same]),
      by simp only [withPtrEq, (inputsEq xs ys).2, List.cons.injEq, Bool.decide_and]⟩

/-- Records compared by pointer first, as configurations a check reaches share
the records of processes that did not step. -/
@[expose] public def recordsEq : (xs ys : List (PID × ProcessState)) → {result : Bool // result = decide (xs = ys)}
  | [], [] => ⟨true, by simp⟩
  | [], _ :: _ => ⟨false, by simp⟩
  | _ :: _, [] => ⟨false, by simp⟩
  | x :: xs, y :: ys =>
    ⟨withPtrEq x y (fun _ => decide (x = y)) (fun same => by simp [same]) &&
        withPtrEq xs ys (fun _ => (recordsEq xs ys).1) (fun same => by rw [(recordsEq xs ys).2]; simp [same]),
      by simp only [withPtrEq, (recordsEq xs ys).2, List.cons.injEq, Bool.decide_and]⟩

instance : Hashable (MemoKey α) := ⟨MemoKey.digest⟩

/-- What a key says of its configuration (`MemoKey.content`). -/
abbrev MemoContent (α : Type) :=
  StateKey × List (PID × Option (PID × List Input)) × Option (Except Exception α) × Bool

/-- What a key says of its configuration: its parts, without the hashes, which
the kernel cannot compute. -/
def MemoKey.content (key : MemoKey α) : MemoContent α :=
  (key.state, key.tasks.map (fun task => (task.1, task.2.map fun history => (history.1, history.2.1))),
    key.finished, key.exhausted)

/-- Whether two keys' tasks have the same histories, without their hashes. -/
@[expose] public def taskContentEq (a b : PID × Option (PID × List Input × UInt64)) : Bool :=
  decide (a.1 = b.1) &&
    match a.2, b.2 with
    | some (origin, inputs, _), some (origin', inputs', _) => decide (origin = origin') && (inputsEq inputs inputs').1
    | none, none => true
    | _, _ => false

/-- Keys compared by their contents, without their hashes, so that the kernel
can compare them. -/
@[expose] public def MemoKey.sameContent [DecidableEq α] (a b : MemoKey α) : Bool :=
  (recordsEq a.state.processes b.state.processes).1 &&
    decide (a.state.timers = b.state.timers) && decide (a.state.persistent = b.state.persistent) &&
    decide (a.state.atomics = b.state.atomics) && decide (a.state.tables = b.state.tables) && decide (a.state.timerCanceled = b.state.timerCanceled) && decide (a.state.published = b.state.published) &&
    Same.list taskContentEq a.tasks b.tasks && decide (a.finished = b.finished) && decide (a.exhausted = b.exhausted)

/-- Keys compared by their hash first, which tells most apart, then by what
they say of their configurations: equivalent keys are those of the same
configuration (`Config.eq_of_content`). -/
instance [DecidableEq α] : BEq (MemoKey α) := ⟨fun a b => a.digest == b.digest && a.sameContent b⟩

/-- What a check in the kernel does with a configuration it reaches, as a
check in compiled code found: check it, check it and save it at `id` for
later ones to skip, or skip it as checked at `id`. Hints form a tree, as the
configurations a check reaches do: each configuration checked has the hints of
the configurations it checks after it, in order, and those without one are
checked. A configuration is skipped only when it is the one saved, so hints
never make a check accept more. -/
public inductive MemoHint where
  | explore (children : List MemoHint)
  | save (id : Nat) (children : List MemoHint)
  | hit (id : Nat)

public instance : Inhabited MemoHint := ⟨.explore []⟩

/-- The hints of the configurations a configuration checks after it. -/
@[expose] public def MemoHint.children : MemoHint → List MemoHint
  | .explore children | .save _ children => children
  | .hit _ => []

/-- The hint of the next configuration checked, of those left. -/
@[expose] public def MemoHint.next (hints : List MemoHint) : MemoHint := hints.headD (.explore [])

/-- Hints as numbers, in preorder, which code that does not know `MemoHint`
can read: `0, n` to explore with `n` hints after, `1, id, n` to save at `id`
with `n` hints after, and `2, id` to skip as saved at `id`. -/
partial def MemoHint.codes : MemoHint → Array Nat → Array Nat
  | .explore children, codes => children.foldl (fun codes child => child.codes codes) (codes.push 0 |>.push children.length)
  | .save id children, codes =>
    children.foldl (fun codes child => child.codes codes) (codes.push 1 |>.push id |>.push children.length)
  | .hit id, codes => codes.push 2 |>.push id

/-- How a check keeps the configurations it checked, by key, with the steps
asleep and the height their check needed. `lookup` finds an entry that `fits`,
where the configuration's hint says, or else gives a ticket to `record` the
key's entry with once checked, and `reset` forgets every entry. Compiled code
keeps them in a hash map, ignoring hints (`Memo.native`), and the kernel where
hints computed by compiled code say (`Memo.guided`), as it cannot hash. -/
public structure Store (α : Type) (σ : Type) where
  lookup : MemoHint → MemoKey α → (List Key × Nat → Bool) → σ → Option (List Key × Nat) × Option Nat × σ
  record : Option Nat → MemoKey α → List Key × Nat → σ → σ
  reset : σ → σ

/-- A store whose entries, as `Valid holds` says, are those `holds` accepts:
`holds` depends only on what keys say of their configurations. -/
structure Store.Lawful (store : Store α σ) (Valid : (MemoContent α → List Key × Nat → Prop) → σ → Prop) :
    Prop where
  lookup_some : ∀ {holds hint key fits s entry ticket s'}, Valid holds s →
    store.lookup hint key fits s = (some entry, ticket, s') →
      holds key.content entry ∧ fits entry = true ∧ Valid holds s'
  lookup_none : ∀ {holds hint key fits s ticket s'}, Valid holds s →
    store.lookup hint key fits s = (none, ticket, s') → Valid holds s'
  record : ∀ {holds ticket key entry s}, Valid holds s → holds key.content entry →
    Valid holds (store.record ticket key entry s)
  reset : ∀ holds s, Valid holds (store.reset s)

/-- What a check in compiled code did with a configuration it reached:
start checking it as the `node`th one it checked, finish checking the last one
it started, skip it as checked as the `node`th, or skip it where the kernel
cannot (`Memo.native`). -/
inductive Visit where
  | miss (node : Nat)
  | done
  | hit (node : Nat)
  | unhinted

namespace Memo

/-- A store in compiled code: a hash map, and, when `tracing`, what the check
did with each configuration it reached, to give the kernel hints. -/
structure Native (α : Type) [DecidableEq α] [Hashable α] where
  tracing : Bool := false
  visited : Std.HashMap (MemoKey α) (List Key × Nat × Nat) := {}
  nodes : Nat := 0
  trace : Array Visit := #[]

/-- Hints without the trailing ones that only check, as missing hints check. -/
def trimmed (hints : List MemoHint) : List MemoHint :=
  (hints.reverse.dropWhile fun | .explore [] => true | _ => false).reverse

/-- The hints of a check's trace, from the configuration at `index`, and the
index after them: configurations skipped later are saved, at the ids `ids`
gives them. -/
partial def hintsAt (ids : Std.HashMap Nat Nat) (trace : Array Visit) (index : Nat) : MemoHint × Nat :=
  match trace[index]? with
  | some (.miss node) =>
    let (children, index) := childrenAt ids trace (index + 1) #[]
    let children := trimmed children.toList
    -- The configuration's check finishes after those it checks.
    let index := match trace[index]? with
      | some .done => index + 1
      | _ => index
    (match ids[node]? with
      | some id => .save id children
      | none => .explore children, index)
  | some (.hit node) => (.hit (ids.getD node 0), index + 1)
  | some .unhinted => (.explore [], index + 1)
  | _ => (.explore [], index)
where
  /-- The hints of the configurations checked from `index` until the check
  that started them finishes. -/
  childrenAt (ids : Std.HashMap Nat Nat) (trace : Array Visit) (index : Nat) (done : Array MemoHint) :
      Array MemoHint × Nat :=
    match trace[index]? with
    | some (.miss _) | some (.hit _) | some .unhinted =>
      let (hint, index) := hintsAt ids trace index
      childrenAt ids trace index (done.push hint)
    | _ => (done, index)

/-- The hints of a check's trace: configurations skipped later are saved, at
ids in the order they are first skipped. -/
def hintsOf (trace : Array Visit) : MemoHint :=
  let ids := trace.foldl (init := (∅ : Std.HashMap Nat Nat)) fun ids visit => match visit with
    | .hit node => if ids.contains node then ids else ids.insert node ids.size
    | _ => ids
  (hintsAt ids trace 0).1

/-- Values at natural numbers, in a tree by their binary digits, which the
kernel reaches without comparing anything. -/
public inductive Slots (β : Type) where
  | empty
  | node (value : Option β) (odd even : Slots β)

end Memo

/-! ### Replaying inputs -/

/-- A process waiting forever: about to wait, or waiting, for a choice from no
values, as a loop out of turns does (`Loop.idle`). Unlike `Task.idle`, it also
holds before the process starts waiting. -/
inductive Task.WaitsForever : Task α → Prop
  | mk {β : Type} {finish : Except Exception β → Option (Except Exception α)} {loop : Loop β}
      {next : Term → Result β} {wait : Option (Wait × (Term → Result β))}
      (waits : wait = none ∨ wait = some (.choose [], next)) :
      Task.WaitsForever ⟨.request (.choose []) next, finish, wait, loop⟩

/-- Whether a loop takes another turn as it iterates: it has not started, or
has turns left. -/
def Loop.Turning : Loop β → Prop
  | .top _ => True
  | .turns (_ + 1) .. => True
  | _ => False

/-- Whether a loop iterates by turns: it has not started, or is in its turns,
with or without turns left. -/
def Loop.Iterating : Loop β → Prop
  | .top _ => True
  | .turns .. => True
  | _ => False

theorem Loop.Turning.iterating {loop : Loop β} (turning : loop.Turning) : loop.Iterating := by
  rcases loop with _ | ⟨_ | _, _⟩ | _ <;> simp_all [Loop.Turning, Loop.Iterating]

/-- Whether an input is one a process takes in as it is: a process iterating a
loop by turns takes in its first turn, its next one, or its loop's end
(`Loop.input`), not a reply or a canceled timer's. -/
def Task.Continues : Task α → Input → Prop
  | ⟨.request (.iterate _ _) _, _, none, loop⟩, input =>
      loop.Iterating → (∀ value, input ≠ .reply value) ∧ ∀ processId count duration, input ≠ .canceled processId count duration
  | _, _ => True

/-- A process about to spawn another. -/
inductive Task.Spawning : Task α → Prop
  | mk {β : Type} {options : SpawnOptions} {child : Result Term} {next : PID → Result β}
      {finish : Except Exception β → Option (Except Exception α)} {loop : Loop β} :
      Task.Spawning ⟨.schedule options child next, finish, none, loop⟩

/-- What a process staging a persistent term update replies once it is visible. -/
@[expose] public def _root_.Lynx.Request.stagedReply : Request → Term
  | .persistentErase _ => .atom "true"
  | _ => .atom "ok"

/-- A request is answered by continuing only to wait for the persistent term
update the process staged, then reply, or to exhaust. -/
theorem State.request_continue {β : Type} {state state' : State} {processId : PID} {next : Term → Result β}
    {query : Request} {computation : Result β} (answered : state.request processId next query = .continue computation state') :
    computation = .error .exhausted ∨ computation = .request .persistentAwait fun _ => next query.stagedReply := by
  cases query <;> unfold State.request at answered <;> (repeat' split at answered) <;>
    (try simp_all [State.stage, Exception.exhaustedBy, Request.stagedReply]) <;>
    (split at answered <;> (try simp_all)) <;> (split at answered <;> simp_all)

/-- The task a task becomes as it takes in an input. -/
@[expose] public def Task.replay (elapsed : PID → Nat → Nat) (task : Task α) : Input → Task α
  | .env view => match task with
    | ⟨.get next, finish, none, loop⟩ => ⟨pastWrite (next view), finish, none, loop⟩
    | task => task
  | .next => match task with
    | ⟨.set _ next, finish, none, loop⟩ => ⟨next, finish, none, loop⟩
    | ⟨.send _ _ next, finish, none, loop⟩ => ⟨next, finish, none, loop⟩
    | task => task
  | .spawn child => match task with
    | ⟨.schedule _ _ next, finish, none, loop⟩ => ⟨next child, finish, none, loop⟩
    | task => task
  | .child => match task with
    | ⟨.schedule _ child _, _, none, loop⟩ => Task.child child loop.child
    | task => task
  | .receive view sender message => match task with
    | ⟨.receive _ select next, finish, none, loop⟩ => ⟨next (select view sender message), finish, none, loop⟩
    | task => task
  | .timeout => match task with
    | ⟨.receive _ _ next, finish, none, loop⟩ => ⟨next none, finish, none, loop⟩
    | task => task
  | .reply value => match task with
    | ⟨.request query next, finish, none, loop⟩ =>
      ⟨(loop.continue query next value).1, finish, none, (loop.continue query next value).2⟩
    | ⟨_, finish, some (_, next), loop⟩ => ⟨next value, finish, none, loop⟩
    | task => task
  | .fused value => match task with
    | ⟨.request query next, finish, none, loop⟩ => match query with
      | .monitor .. => ⟨pastSend (next value), finish, none, loop⟩
      | _ => ⟨.request query next, finish, none, loop⟩
    | task => task
  | .canceled processId count duration => match task with
    | ⟨.request query next, finish, none, loop⟩ =>
      let value := .integer ((duration : Int) - (elapsed processId count : Int))
      ⟨(loop.continue query next value).1, finish, none, (loop.continue query next value).2⟩
    | task => task
  | .wait wait => match task with
    | ⟨.request query next, finish, none, loop⟩ => ⟨.request query next, finish, some (wait, next), loop⟩
    | task => task
  | .continued staged => match task with
    | ⟨.request query next, finish, none, loop⟩ => match staged with
      | true => ⟨.request .persistentAwait fun _ => next query.stagedReply, finish, none, loop⟩
      | false => ⟨.error .exhausted, finish, none, loop⟩
    | task => task
  | .start remaining argument => match task with
    | ⟨.request query next, finish, none, .top _⟩ => match query with
      | .iterate _ _ => ⟨next argument, finish, none, .turns remaining next argument⟩
      | _ => task
    | task => task
  | .turn remaining argument => match task with
    | ⟨_, finish, _, .turns _ body _⟩ => ⟨body argument, finish, none, .turns remaining body argument⟩
    | task => task
  | .idle argument => match task with
    | ⟨_, finish, _, .turns _ body _⟩ => ⟨Loop.idle, finish, none, .turns 0 body argument⟩
    | task => task

theorem selectMessage_select {select : Sender → Term → Option β} :
    ∀ {mailbox : List Mail} {message : Mail} {value : β} {rest : List Mail},
      selectMessage select mailbox = some (message, value, rest) → select message.1 message.2 = some value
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
@[expose] public def Loop.input (loop : Loop β) (query : Request) (value : Term) : Input :=
  match query, loop with
  | .iterate fuel argument, .top chosen => .start (chosen.getD fuel) argument
  | .iterate _ argument, .turns (remaining + 1) .. => .turn remaining argument
  | .iterate _ argument, .turns 0 .. => .idle argument
  | _, _ => .reply value

/-- What a process takes in at its own step. -/
@[expose] public def Task.ownInput (state : State) (processId : PID) : Task α → Input
  | ⟨computation, _, _, loop⟩ =>
    match computation with
    | .get _ => .env (state.view processId)
    | .schedule options _ _ => .spawn (state.spawnWith processId options).1
    | .receive _ select _ =>
        match selectMessage (select (state.view processId)) (state.process processId).mailbox with
        | some (message, _, _) => .receive (state.view processId) message.1 message.2
        | none => .timeout
    | .request query next =>
        match state.request processId next query with
        | .reply value _ =>
          match query with
          | .cancelTimer reference =>
            match Kernel.find? (fun timer => @BEq.beq _ Kernel.pidBEq timer.reference reference) state.timers with
            | some timer => .canceled processId (state.process processId).cancels timer.duration
            | none => loop.input query value
          | _ =>
            if (state.fusedSend processId query (loop.continue query next value).1).isSome then .fused value
            else loop.input query value
        | .wait wait _ => .wait wait
        | .continue computation _ =>
          .continued (match computation with
            | .error _ => false
            | _ => true)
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
    left; exact ⟨rfl, by simp [Task.ownInput, Task.replay, State.read_snd_eq]⟩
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
      repeat' split at mem
      all_goals first
        | simp at mem; done
        | (simp at mem; subst mem; simp at member; subst member
           left; refine ⟨rfl, ?_⟩
           simp [Task.ownInput, none, Task.replay])
  | request query next =>
    simp only [Task.own] at mem
    split at mem
    · rename_i value state' answer
      split at mem
      · rename_i alias target message rest fused
        simp at mem; subst mem; simp at member; subst member
        left; refine ⟨rfl, ?_⟩
        obtain ⟨rfl, sent, -, -⟩ := State.fusedSend_eq_some fused
        simp only [Loop.continue] at sent fused
        simp only [Task.ownInput, answer, Loop.continue, fused, Option.isSome_some, ↓reduceIte, Task.replay]
        rw [sent]; rfl
      rename_i unfused
      simp at mem; subst mem; simp at member; subst member
      left; refine ⟨rfl, ?_⟩
      simp only [Task.ownInput, answer]
      cases query
      case monitor target alias =>
        simp only [unfused, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rfl
      case iterate fuel argument =>
        simp only [State.request, Answer.reply.injEq] at answer
        obtain ⟨rfl, -⟩ := answer
        rcases loop with _ | ⟨_ | remaining, body⟩ | remaining
        · rfl
        · rfl
        · rfl
        · rcases remaining with _ | _ | remaining <;> rfl
      case cancelTimer reference =>
        simp only
        split
        · rename_i timer found
          simp only [State.request, found, Answer.reply.injEq] at answer
          obtain ⟨rfl, -⟩ := answer
          rfl
        · rfl
      all_goals rfl
    · rename_i computation state' answer
      simp at mem; subst mem; simp at member; subst member
      left; refine ⟨rfl, ?_⟩
      rcases State.request_continue answer with rfl | rfl <;> simp [Task.ownInput, answer, Task.replay]
    · rename_i wait state' answer
      simp at mem; subst mem; simp at member; subst member
      left; exact ⟨rfl, by simp [Task.ownInput, answer, Task.replay]⟩
    · simp at mem

/-- What a process takes in as it handles its oldest signal: the value it
resumes with, if any. -/
@[expose] public def Task.handleInput (state : State) (processId : PID) (task : Task α) : Option Input :=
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
public abbrev Hist := List (PID × PID × List Input × UInt64)

/-- The task a first task becomes as it takes in inputs, the latest first. -/
@[expose] public def replayAll (elapsed : PID → Nat → Nat) (root : Task α) (inputs : List Input) : Task α :=
  inputs.foldr (fun input task => task.replay elapsed input) root

/-- Whether a task is in the turns of its loop. -/
def Task.Looping (task : Task α) : Prop := ∃ remaining body argument, task.loop = .turns remaining body argument

/-- The inputs from the turn that started a process's loop, since the process
was spawned: those before its latest later turn, or from its first turn. -/
@[expose] public def anchorOf : List Input → Option (List Input)
  | [] => none
  | .child :: _ => none
  | .turn .. :: rest | .idle .. :: rest => some rest
  | inputs@(.start .. :: _) => some inputs
  | _ :: rest => anchorOf rest

/-- A process's inputs after it takes in one more, the latest first: a later
turn of its loop forgets those since its first turn, as it goes on from the
loop's body whatever they were. -/
@[expose] public def pushInput (input : Input) (inputs : List Input) : List Input :=
  match input with
  | .turn .. | .idle .. => input :: (anchorOf inputs).getD inputs
  | _ => input :: inputs

/-- The hash of a process's inputs after it takes in one more, which depends
only on its inputs (`pushInput`). -/
@[expose] public def pushDigest (origin : PID) (digest : UInt64) (input : Input) : UInt64 :=
  match input with
  | .turn .. | .idle .. => mixHash (hash origin) (hash input)
  | _ => mixHash digest (hash input)

/-- Whether a process takes in each input as it is (`Task.Continues`), waits
for a choice from no values exactly when its inputs leave it waiting forever,
taking in nothing else after, and starts as a child only of a process about to
spawn it. -/
def Settles (elapsed : PID → Nat → Nat) (root : Task α) : List Input → Prop
  | [] => True
  | input :: inputs => Settles elapsed root inputs ∧
      ((replayAll elapsed root inputs).WaitsForever → input = .wait (.choose [])) ∧
      (replayAll elapsed root inputs).Continues input ∧
      (input = .wait (.choose []) → (replayAll elapsed root inputs).WaitsForever) ∧
      (input = .child → (replayAll elapsed root inputs).Spawning)

/-- Once a process's loop started, its task is in the turns of its loop, and
every later turn goes on from the inputs up to its first turn as from the task.
Each input is taken in as it is, and a process waiting forever takes in nothing
but waiting (`Settles`). -/
def Anchored (elapsed : PID → Nat → Nat) (root : Task α) (inputs : List Input) (task : Task α) : Prop :=
  Settles elapsed root inputs ∧
  ∀ anchor, anchorOf inputs = some anchor → task.Looping ∧ ∀ remaining argument,
    (replayAll elapsed root anchor).replay elapsed (.turn remaining argument) =
      task.replay elapsed (.turn remaining argument)

/-- A later turn of a task in the turns of its loop goes on from its body. -/
private theorem replay_turn (elapsed : PID → Nat → Nat) {β : Type} {computation : Result β}
    {finish : Except Exception β → Option (Except Exception α)} {wait : Option (Wait × (Term → Result β))}
    {remaining₀ : Nat} {body : Term → Result β} {argument₀ : Term} (remaining : Nat) (argument : Term) :
    Task.replay elapsed ⟨computation, finish, wait, .turns remaining₀ body argument₀⟩ (.turn remaining argument) =
      ⟨body argument, finish, none, .turns remaining body argument⟩ := by
  cases computation <;> cases wait <;> rfl

/-- A later turn of a task that is not in the turns of its loop does nothing. -/
private theorem replay_turn_other (elapsed : PID → Nat → Nat) {task : Task α}
    (other : ∀ remaining body argument, task.loop ≠ .turns remaining body argument) (remaining : Nat)
    (argument : Term) : task.replay elapsed (.turn remaining argument) = task := by
  rcases task with ⟨computation, finish, wait, loop⟩
  cases loop with
  | turns remaining₀ body argument₀ => exact absurd rfl (other remaining₀ body argument₀)
  | top => cases computation <;> cases wait <;> rfl
  | within => cases computation <;> cases wait <;> rfl

/-- A later turn goes on from the loop's body, whatever turn came before. -/
private theorem replay_turn_turn (elapsed : PID → Nat → Nat) (task : Task α) (remaining remaining' : Nat)
    (argument argument' : Term) :
    (task.replay elapsed (.turn remaining argument)).replay elapsed (.turn remaining' argument') =
      task.replay elapsed (.turn remaining' argument') := by
  rcases task with ⟨computation, finish, wait, loop⟩
  cases loop with
  | turns remaining₀ body argument₀ => rw [replay_turn, replay_turn, replay_turn]
  | top =>
    rw [replay_turn_other (task := ⟨computation, finish, wait, .top _⟩) elapsed (by intro _ _ _ same; cases same)]
  | within =>
    rw [replay_turn_other (task := ⟨computation, finish, wait, .within _⟩) elapsed (by intro _ _ _ same; cases same)]

/-- Other inputs than a spawn's keep a task in the turns of its loop, with
the same body and end. -/
private theorem replay_keeps_loop (elapsed : PID → Nat → Nat) {β : Type} {computation : Result β}
    {finish : Except Exception β → Option (Except Exception α)} {wait : Option (Wait × (Term → Result β))}
    {remaining₀ : Nat} {body : Term → Result β} {argument₀ : Term} {input : Input} (notChild : input ≠ .child) :
    ∃ computation' wait' remaining' argument',
      Task.replay elapsed ⟨computation, finish, wait, .turns remaining₀ body argument₀⟩ input =
        ⟨computation', finish, wait', .turns remaining' body argument'⟩ := by
  cases input
  case child => exact absurd rfl notChild
  case continued staged =>
    cases staged <;> cases computation <;> cases wait <;> exact ⟨_, _, _, _, rfl⟩
  all_goals
    cases computation <;> cases wait <;>
      first
        | exact ⟨_, _, _, _, rfl⟩
        | skip
  all_goals
    rename_i query next
    first
      | (cases query <;> first | exact ⟨_, _, _, _, rfl⟩ | (rcases remaining₀ with _ | _ <;> exact ⟨_, _, _, _, rfl⟩))
      | (simp only [Task.replay]; first | exact ⟨_, _, _, _, rfl⟩ | (split <;> exact ⟨_, _, _, _, rfl⟩))

/-- Other inputs than a spawn's keep a task in the turns of its loop, with
the same body to go on from. -/
private theorem replay_looping (elapsed : PID → Nat → Nat) {task : Task α} (looping : task.Looping)
    {input : Input} (notChild : input ≠ .child) :
    (task.replay elapsed input).Looping ∧ ∀ remaining argument,
      (task.replay elapsed input).replay elapsed (.turn remaining argument) =
        task.replay elapsed (.turn remaining argument) := by
  rcases task with ⟨computation, finish, wait, loop⟩
  cases loop with
  | top => obtain ⟨_, _, _, same⟩ := looping; cases same
  | within => obtain ⟨_, _, _, same⟩ := looping; cases same
  | turns remaining₀ body argument₀ =>
  obtain ⟨computation', wait', remaining', argument', replayed⟩ := replay_keeps_loop elapsed
    (computation := computation) (finish := finish) (wait := wait) (remaining₀ := remaining₀) (body := body)
    (argument₀ := argument₀) notChild
  rw [replayed]
  exact ⟨⟨_, _, _, rfl⟩, fun _ _ => by rw [replay_turn, replay_turn]⟩

/-- Every task is its first task replaying the inputs its history holds. -/
def Explained (elapsed : PID → Nat → Nat) (roots : List (PID × Task α)) (tasks : List (PID × Task α))
    (hist : Hist) : Prop :=
  ∀ entry ∈ tasks, ∃ origin inputs digest root, hist.lookup entry.1 = some (origin, inputs, digest) ∧
    roots.lookup origin = some root ∧ replayAll elapsed root inputs = entry.2 ∧
    Anchored elapsed root inputs entry.2

/-- A process takes in one more input. -/
@[expose] public def Hist.extend (hist : Hist) (processId : PID) (input : Input) : Hist :=
  match hist.lookup processId with
  | some (origin, inputs, digest) =>
    (processId, origin, pushInput input inputs, pushDigest origin digest input) :: hist.filter (·.1 != processId)
  | none => hist

/-- The histories after a step of a configuration, from its key: what the
process took in, the child it spawned, or the value it chose, which its task
and the state give, whatever the step's event. A child the history of its
parent, its origin and inputs, has `fresh` start from itself, with no inputs,
as a first task does, and its parent takes in the spawn without the child's
pid, which it then ignores (`Templates`). -/
@[expose] public def Hist.step (hist : Hist) (state : State) (tasks : List (PID × Task α)) (key : Key)
    (_event : Event) (fresh : PID → List Input → PID → Bool := fun _ _ _ => false) : Hist :=
  match key with
  | .own processId =>
    match tasks.lookup processId with
    | some task =>
      let input := task.ownInput state processId
      let extended := hist.extend processId input
      match input, hist.lookup processId with
      | .spawn child, some (origin, inputs, digest) =>
        if fresh origin inputs child then (child, child, [], hash child) :: hist.extend processId (.spawn [0])
        else (child, origin, .child :: inputs, mixHash digest (hash Input.child)) :: extended
      | _, _ => extended
    | none => hist
  | .handle processId =>
    match tasks.lookup processId with
    | some task =>
      match task.handleInput state processId with
      | some input => hist.extend processId input
      | none => hist
    | none => hist
  | .choose processId index =>
    match tasks.lookup processId with
    | some task =>
      match task.wait with
      | some (.choose domain, _) =>
        match domain[index]? with
        | some value => hist.extend processId (.reply value)
        | none => hist
      | _ => hist
    | none => hist
  | _ => hist

/-- The histories of tasks that are their own first tasks. -/
@[expose] public def Hist.initial (tasks : List (PID × Task α)) : Hist :=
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
  refine ⟨entry.1, [], hash entry.1, entry.2, ?_, lookup_of_mem distinct mem, rfl, trivial,
    fun _ found => by cases found⟩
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

/-- A process waiting forever goes on waiting as it starts to wait. -/
private theorem Task.WaitsForever.replay_wait (elapsed : PID → Nat → Nat) {task : Task α} (idle : task.WaitsForever) :
    (task.replay elapsed (.wait (.choose []))).WaitsForever := by
  obtain @⟨β, finish, loop, next, wait, waits⟩ := idle
  rcases waits with rfl | rfl
  · exact .mk (.inr rfl)
  · exact .mk (.inr rfl)

/-- Inputs after a process waits forever leave it waiting forever. -/
private theorem Settles.idle_append {elapsed : PID → Nat → Nat} {root : Task α} {suffix : List Input}
    (idle : (replayAll elapsed root suffix).WaitsForever) :
    ∀ {earlier : List Input}, Settles elapsed root (earlier ++ suffix) → (replayAll elapsed root (earlier ++ suffix)).WaitsForever
  | [], _ => idle
  | input :: rest, ⟨settles, waits, _, _, _⟩ => by
    have idle' := Settles.idle_append idle settles
    rw [List.cons_append, replayAll_cons, waits idle']
    exact idle'.replay_wait elapsed

/-- The older inputs of settled inputs settle. -/
private theorem Settles.of_append {elapsed : PID → Nat → Nat} {root : Task α} {suffix : List Input} :
    ∀ {earlier : List Input}, Settles elapsed root (earlier ++ suffix) → Settles elapsed root suffix
  | [], settles => settles
  | _ :: _, ⟨settles, _, _, _, _⟩ => Settles.of_append settles

/-- The inputs a process's loop is anchored at are its oldest. -/
private theorem anchorOf_suffix : ∀ {inputs anchor : List Input}, anchorOf inputs = some anchor →
    ∃ earlier, inputs = earlier ++ anchor
  | [], _, found => by simp [anchorOf] at found
  | .child :: _, _, found => by simp [anchorOf] at found
  | .turn .. :: rest, _, found | .idle .. :: rest, _, found => by
    simp only [anchorOf, Option.some.injEq] at found; subst found; exact ⟨[_], rfl⟩
  | .start .. :: _, _, found => by
    simp only [anchorOf, Option.some.injEq] at found; subst found; exact ⟨[], rfl⟩
  | .env _ :: rest, _, found | .next :: rest, _, found | .spawn _ :: rest, _, found
  | .receive .. :: rest, _, found | .timeout :: rest, _, found | .reply _ :: rest, _, found
  | .wait _ :: rest, _, found | .continued _ :: rest, _, found | .canceled .. :: rest, _, found
  | .fused _ :: rest, _, found => by
    simp only [anchorOf] at found
    obtain ⟨earlier, rfl⟩ := anchorOf_suffix found
    exact ⟨_ :: earlier, rfl⟩

/-- A process waiting forever steps only to start waiting. -/
private theorem Task.WaitsForever.own {state : State} {processId : PID} {task : Task α} (idle : task.WaitsForever)
    {transition : Transition α} (mem : transition ∈ task.own state processId) :
    transition.event = .request processId (.choose []) none ∧ task.ownInput state processId = .wait (.choose []) := by
  obtain @⟨β, finish, loop, next, wait, waits⟩ := idle
  rcases waits with rfl | rfl
  · simp only [Task.own, State.request, List.mem_singleton] at mem
    subst mem
    exact ⟨rfl, rfl⟩
  · simp [Task.own] at mem

/-- A process waiting forever has no value to choose. -/
private theorem Task.WaitsForever.choices {state : State} {processId : PID} {task : Task α} (idle : task.WaitsForever) :
    task.choices state processId = [] := by
  obtain @⟨β, finish, loop, next, wait, waits⟩ := idle
  rcases waits with rfl | rfl <;> rfl

/-- A process waiting forever resumes with no signal. -/
private theorem Task.WaitsForever.handleInput {state : State} {processId : PID} {task : Task α} (idle : task.WaitsForever) :
    task.handleInput state processId = none := by
  obtain @⟨β, finish, loop, next, wait, waits⟩ := idle
  simp only [Task.handleInput]
  split
  · rfl
  · rename_i entry rest _
    rcases waits with rfl | rfl
    · split <;> simp_all
    · obtain ⟨source, signal⟩ := entry
      cases signal <;> simp [State.handle]

/-- Any input but a reply is taken in as it is. -/
private theorem Task.continues_of {task : Task α} {input : Input} (notReply : ∀ value, input ≠ .reply value)
    (notCanceled : ∀ processId count duration, input ≠ .canceled processId count duration) :
    task.Continues input := by
  rcases task with ⟨computation, finish, wait, loop⟩
  cases computation <;> try trivial
  rename_i query next
  cases query <;> try trivial
  cases wait
  · exact fun _ => ⟨notReply, notCanceled⟩
  · trivial

/-- A process waiting takes in anything as it is. -/
private theorem Task.continues_waiting {task : Task α} (waiting : task.wait ≠ none) (input : Input) :
    task.Continues input := by
  rcases task with ⟨computation, finish, wait, loop⟩
  cases wait
  · simp at waiting
  · cases computation <;> try trivial
    rename_i query next
    cases query <;> trivial

/-- What a process takes in at its own step it takes in as it is. -/
private theorem Task.continues_ownInput (state : State) (processId : PID) (task : Task α) :
    task.Continues (task.ownInput state processId) := by
  rcases task with ⟨computation, finish, wait, loop⟩
  cases computation <;> try trivial
  rename_i query next
  cases query <;> try trivial
  cases wait
  · intro iterating
    simp only [Task.ownInput, State.request, Loop.input, State.fusedSend]
    rcases loop with _ | ⟨_ | _, _⟩ | _ <;> simp_all [Loop.Iterating]
  · trivial

/-- A process in the turns of its loop, waiting forever with its turn's end
and body. -/
def Task.idleOf : Task α → Task α
  | ⟨_, finish, _, .turns _ body argument⟩ => ⟨Loop.idle, finish, none, .turns 0 body argument⟩
  | task => task

/-- A turn with none left goes on as a turn does, but waits forever. -/
private theorem replay_idle_eq (elapsed : PID → Nat → Nat) (task : Task α) (argument : Term) :
    task.replay elapsed (.idle argument) = (task.replay elapsed (.turn 0 argument)).idleOf := by
  rcases task with ⟨computation, finish, wait, loop⟩
  cases loop <;> cases computation <;> cases wait <;> rfl

/-- A turn with none left keeps a process in the turns of its loop, and later
turns go on from its body. -/
private theorem replay_idle_looping (elapsed : PID → Nat → Nat) {task : Task α} (looping : task.Looping)
    (argument : Term) : (task.replay elapsed (.idle argument)).Looping ∧ ∀ remaining argument',
      (task.replay elapsed (.idle argument)).replay elapsed (.turn remaining argument') =
        task.replay elapsed (.turn remaining argument') := by
  rcases task with ⟨computation, finish, wait, loop⟩
  cases loop with
  | turns remaining₀ body argument₀ =>
    exact ⟨by cases computation <;> cases wait <;> exact ⟨0, body, argument, rfl⟩,
      fun _ _ => by cases computation <;> cases wait <;> rfl⟩
  | top => obtain ⟨_, _, _, same⟩ := looping; cases same
  | within => obtain ⟨_, _, _, same⟩ := looping; cases same

/-- Only a choice is answered by waiting for one. -/
private theorem State.request_wait_choose {β : Type} {state state' : State} {processId : PID}
    {next : Term → Result β} {query : Request} {domain : List Term}
    (answered : state.request processId next query = .wait (.choose domain) state') : query = .choose domain := by
  cases query <;> unfold State.request at answered <;> (repeat' split at answered) <;>
    (try simp_all [State.stage]) <;> (split at answered <;> (try simp_all)) <;> (split at answered <;> simp_all)

/-- A process takes in waiting for a choice from no values at its own step only
when it waits forever. -/
private theorem Task.waitsForever_of_ownInput {state : State} {processId : PID} {task : Task α}
    (idle : task.wait = none) (same : task.ownInput state processId = .wait (.choose [])) : task.WaitsForever := by
  rcases task with ⟨computation, finish, wait, loop⟩
  simp only at idle
  subst idle
  cases computation <;> simp only [Task.ownInput] at same
  case request query next =>
    split at same
    · split at same <;> (try split at same) <;> simp [Loop.input] at same <;> split at same <;> cases same
    · rename_i answered
      cases same
      cases State.request_wait_choose answered
      exact .mk (.inl rfl)
    · cases same
    · cases same
  all_goals (try split at same) <;> simp_all

/-- Taking in one more input keeps a task explained by its history. -/
private theorem push_explained {elapsed : PID → Nat → Nat} {root task : Task α} {inputs : List Input}
    {input : Input} (replayed : replayAll elapsed root inputs = task) (anchored : Anchored elapsed root inputs task)
    (notChild : input ≠ .child)
    (started : ∀ remaining argument, input = .start remaining argument → (task.replay elapsed input).Looping)
    (turning : ∀ remaining argument, input = .turn remaining argument → task.Looping)
    (idling : ∀ argument, input = .idle argument → task.Looping)
    (waiting : task.WaitsForever → input = .wait (.choose [])) (continues : task.Continues input)
    (forever : input = .wait (.choose []) → task.WaitsForever) :
    replayAll elapsed root (pushInput input inputs) = task.replay elapsed input ∧
      Anchored elapsed root (pushInput input inputs) (task.replay elapsed input) := by
  obtain ⟨settles, anchored⟩ := anchored
  suffices pushed : replayAll elapsed root (pushInput input inputs) = task.replay elapsed input ∧
      (∀ anchor, anchorOf (pushInput input inputs) = some anchor → (task.replay elapsed input).Looping ∧
        ∀ remaining argument, (replayAll elapsed root anchor).replay elapsed (.turn remaining argument) =
          (task.replay elapsed input).replay elapsed (.turn remaining argument)) by
    refine ⟨pushed.1, ?_, pushed.2⟩
    have anchoring : (task.WaitsForever → False) → (∀ value, input ≠ .reply value) →
        (∀ processId count duration, input ≠ .canceled processId count duration) →
        Settles elapsed root (input :: (anchorOf inputs).getD inputs) := by
      intro notIdle notReply notCanceled
      have suffixSettles : ∀ suffix, (∃ earlier, inputs = earlier ++ suffix) → Settles elapsed root suffix ∧
          ¬ (replayAll elapsed root suffix).WaitsForever := by
        rintro suffix ⟨earlier, rfl⟩
        exact ⟨settles.of_append, fun idle => notIdle (replayed ▸ Settles.idle_append idle settles)⟩
      cases found : anchorOf inputs with
      | none =>
        simp only [Option.getD_none]
        exact ⟨settles, fun idle => absurd (replayed ▸ idle) notIdle, Task.continues_of notReply notCanceled,
          fun same => absurd (replayed ▸ forever same) notIdle, fun same => absurd same notChild⟩
      | some anchor =>
        simp only [Option.getD_some]
        obtain ⟨anchorSettles, anchorNotIdle⟩ := suffixSettles anchor (anchorOf_suffix found)
        exact ⟨anchorSettles, fun idle => absurd idle anchorNotIdle, Task.continues_of notReply notCanceled,
          fun same => absurd (forever same) notIdle, fun same => absurd same notChild⟩
    cases input
    case idle argument =>
      exact anchoring (fun idle => by cases waiting idle) (fun _ h => by cases h) (fun _ _ _ h => by cases h)
    case turn remaining argument =>
      exact anchoring (fun idle => by cases waiting idle) (fun _ h => by cases h) (fun _ _ _ h => by cases h)
    all_goals exact ⟨settles, by rw [replayed]; exact waiting, by rw [replayed]; exact continues,
      by rw [replayed]; exact forever, fun same => absurd same notChild⟩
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
  case idle argument =>
    obtain ⟨looping', idleTurn⟩ := replay_idle_looping elapsed (idling _ rfl) argument
    cases found : anchorOf inputs with
    | none =>
      simp only [pushInput, found, Option.getD_none]
      refine ⟨by rw [replayAll_cons, replayed], fun anchor same => ?_⟩
      simp only [anchorOf, Option.some.injEq] at same
      subst same
      exact ⟨looping', fun _ _ => by rw [replayed, idleTurn]⟩
    | some anchor =>
      obtain ⟨-, agree⟩ := anchored anchor found
      simp only [pushInput, found, Option.getD_some]
      refine ⟨by rw [replayAll_cons, replay_idle_eq, replay_idle_eq, agree],
        fun anchor' same => ?_⟩
      simp only [anchorOf, Option.some.injEq] at same
      subst same
      exact ⟨looping', fun _ _ => by rw [agree, idleTurn]⟩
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
      (∀ remaining argument, task.ownInput state processId = .turn remaining argument → task.Looping) ∧
      (∀ argument, task.ownInput state processId = .idle argument → task.Looping) := by
  rcases task with ⟨computation, finish, wait, loop⟩
  simp only at idle; subst idle
  cases computation
  case request query next =>
    simp only [Task.ownInput]
    split
    · cases query
      case iterate fuel argument =>
        rcases loop with _ | ⟨_ | remaining, body⟩ | remaining <;>
          simp [Loop.input, Task.replay, Task.Looping, State.fusedSend]
      case cancelTimer reference =>
        simp only
        split <;> simp [Loop.input]
      all_goals (split <;> (try split) <;> simp_all [Loop.input])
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

/-- A process's choice at an index is the value of its domain there. -/
private theorem Task.choices_index {state : State} {processId : PID} {task : Task α} {transition : Transition α}
    {index : Nat} (mem : (transition, index) ∈ (task.choices state processId).zipIdx) :
    ∃ domain next value, task.wait = some (.choose domain, next) ∧ domain[index]? = some value ∧
      transition.tasks = [(processId, task.replay state.elapsed (.reply value))] := by
  rcases task with ⟨computation, finish, wait, loop⟩
  rcases wait with _ | ⟨_ | _ | _ | domain, next⟩
  all_goals try (simp [Task.choices] at mem)
  have found := List.mem_zipIdx_iff_getElem?.mp mem
  simp only [List.getElem?_map, Option.map_eq_some_iff] at found
  obtain ⟨value, inDomain, rfl⟩ := found
  exact ⟨domain, next, value, rfl, inDomain, by simp [Task.replay]⟩

/-- A process's own step spawns a process exactly when it takes in the child. -/
private theorem Task.ownInput_spawn {state : State} {processId child : PID} {task : Task α}
    {transition : Transition α} (mem : transition ∈ task.own state processId) :
    task.ownInput state processId = .spawn child ↔ transition.event = .spawn processId child := by
  rcases task with ⟨computation, finish, wait, loop⟩
  cases wait with
  | some w => simp [Task.own] at mem
  | none =>
  cases computation with
  | schedule options body next =>
    simp [Task.own] at mem; subst mem
    simp [Task.ownInput, eq_comm]
  | receive timeout select next =>
    simp only [Task.own] at mem
    split at mem
    · simp at mem; subst mem; simp [Task.ownInput, *]
    · repeat' split at mem
      all_goals first
        | simp at mem; done
        | (simp at mem; subst mem; simp [Task.ownInput, *])
  | request query next =>
    have never : Task.ownInput state processId ⟨.request query next, finish, none, loop⟩ ≠ .spawn child := by
      simp only [Task.ownInput]
      repeat' split
      all_goals simp only [Loop.input, ne_eq, reduceCtorEq, not_false_eq_true]
      all_goals (repeat' split) <;> simp
    have event : transition.event ≠ .spawn processId child := by
      simp only [Task.own] at mem
      repeat' split at mem
      all_goals first
        | (simp at mem; done)
        | (simp at mem; subst mem; simp)
    exact iff_of_false never event
  | error e => cases e <;> simp [Task.own, Task.returned, Task.ended] at mem <;> subst mem <;> simp [Task.ownInput]
  | _ => simp [Task.own, Task.returned, Task.ended] at mem <;> subst mem <;> simp [Task.ownInput]

/-- A process's own step that spawns a process is that of a process about to. -/
private theorem Task.own_spawning {state : State} {processId parent child : PID} {task : Task α}
    {transition : Transition α} (mem : transition ∈ task.own state processId)
    (spawned : transition.event = .spawn parent child) : task.Spawning := by
  rcases task with ⟨computation, finish, wait, loop⟩
  cases wait with
  | some w => simp [Task.own] at mem
  | none =>
  cases computation with
  | schedule options body next => exact .mk
  | receive timeout select next =>
    simp only [Task.own] at mem
    split at mem
    · simp at mem; subst mem; simp at spawned
    · repeat' split at mem
      all_goals first
        | simp at mem; done
        | (simp at mem; subst mem; simp at spawned)
  | request query next =>
    simp only [Task.own] at mem
    repeat' split at mem
    all_goals first
      | (simp at mem; done)
      | (simp at mem; subst mem; simp at spawned)
  | error e => cases e <;> simp [Task.own, Task.returned, Task.ended] at mem <;> subst mem <;> simp at spawned
  | _ => simp [Task.own, Task.returned, Task.ended] at mem <;> subst mem <;> simp at spawned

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
    · repeat' split at mem
      all_goals first
        | simp at mem; done
        | (simp at mem; subst mem; simp at spawned)
  | request query next =>
    simp only [Task.own] at mem
    repeat' split at mem
    all_goals first
      | (simp at mem; done)
      | (simp at mem; subst mem; simp at spawned)
  | error e => cases e <;> simp [Task.own, Task.returned, Task.ended] at mem <;> subst mem <;> simp at spawned
  | _ => simp [Task.own, Task.returned, Task.ended] at mem <;> subst mem <;> simp at spawned

/-- Children whose histories start from themselves (`Hist.step`) start as the
roots that stand for them: replaying any history of a process about to spawn
such a child, and the child's start, gives its root, and the process goes on
alike whatever pid the child gets. -/
def Templates (elapsed : PID → Nat → Nat) (roots : List (PID × Task α)) (fresh : PID → List Input → PID → Bool) :
    Prop :=
  ∀ origin root inputs child, roots.lookup origin = some root → Settles elapsed root inputs →
    (replayAll elapsed root inputs).Spawning → fresh origin inputs child = true →
    roots.lookup child = some (replayAll elapsed root (.child :: inputs)) ∧
      ∀ pid, (replayAll elapsed root inputs).replay elapsed (.spawn pid) =
        (replayAll elapsed root inputs).replay elapsed (.spawn [0])

theorem Templates.none (elapsed : PID → Nat → Nat) (roots : List (PID × Task α)) :
    Templates elapsed roots (fun _ _ _ => false) := fun _ _ _ _ _ _ _ fresh => by cases fresh

/-- Every tagged step keeps every task explained by the histories it leads to. -/
theorem Explained.step {elapsed : PID → Nat → Nat} {roots : List (PID × Task α)} {state : State}
    {tasks : List (PID × Task α)} {finished : Option (Except Exception α)} {hist : Hist}
    {key : Key} {event : Event} {next : Config α} {forced : Bool} {fresh : PID → List Input → PID → Bool}
    (explained : Explained elapsed roots tasks hist) (within : state.elapsed = elapsed)
    (templates : Templates elapsed roots fresh)
    (distinct : tasks.Pairwise fun entry entry' => entry.1 ≠ entry'.1)
    (mem : (key, event, next, forced) ∈ (Config.running state tasks finished false).taggedSteps)
    (distinctNext : next.distinctTasks = true) :
    Explained elapsed roots next.tasks (hist.step state tasks key event fresh) := by
  simp only [Config.taggedSteps, Kernel.append_eq, Kernel.flatMap_eq, Kernel.map_eq, Kernel.filterMap_eq,
    Kernel.zipIdx_eq, Task.ownTagged_eq, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap,
    Prod.mk.injEq] at mem
  rcases mem with ((((⟨⟨before, ⟨processId, task⟩, after⟩, split, (own | choose) | handle⟩ |
    ⟨⟨processId, _⟩, -, (link | phase) | release⟩) | ⟨⟨processId, task⟩, -, unpark⟩) |
    ⟨timer, -, rfl, rfl, rfl, -⟩) |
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
        obtain ⟨-, childTask, member⟩ := Task.own_spawn possible ((Task.ownInput_spawn possible).mp spawned)
        have : (other.1 == child) = false := by simp [apart other mem _ member]
        split <;> simp [List.lookup_cons, this, lookup_extend_other _ _ (others other mem)]
      · exact lookup_extend_other _ _ (others other mem)
    · intro entry member
      rcases replay entry member with ⟨same, replayedEntry⟩ | ⟨differ, spawned, replayedEntry⟩
      · have idle : task.wait = none := by
          rcases task with ⟨_, _, wait, _⟩
          cases wait
          · rfl
          · simp [Task.own] at possible
        by_cases spawnFresh : ∃ child, task.ownInput state processId = .spawn child ∧ fresh origin inputs child = true
        · -- The process spawns a child that starts fresh: it takes in the spawn without the pid.
          obtain ⟨child, spawnedC, isFresh⟩ := spawnFresh
          have spawning : (replayAll elapsed root inputs).Spawning := by
            rw [replayed]; exact Task.own_spawning possible ((Task.ownInput_spawn possible).mp spawnedC)
          obtain ⟨-, ignoring⟩ := templates origin root inputs child rooted anchored.1 spawning isFresh
          have notForever : ¬ task.WaitsForever := fun forever => by
            have := (forever.own possible).2
            rw [spawnedC] at this
            cases this
          obtain ⟨replayed', anchored'⟩ := push_explained (input := .spawn [0]) replayed anchored
            (fun same => by cases same) (fun _ _ same => by cases same) (fun _ _ same => by cases same)
            (fun _ same => by cases same) (fun forever => absurd forever notForever)
            (Task.continues_of (fun _ same => by cases same) (fun _ _ _ same => by cases same))
            (fun same => by cases same)
          have sameTask : task.replay elapsed (.spawn [0]) = task.replay elapsed (.spawn child) := by
            have := (ignoring child).symm
            rwa [replayed] at this
          refine ⟨origin, pushInput (.spawn [0]) inputs, pushDigest origin digest (.spawn [0]), root, ?_, rooted, ?_, ?_⟩
          · rw [same]
            have differ : (processId == child) = false := by
              simp [Ne.symm (Task.own_spawn possible ((Task.ownInput_spawn possible).mp spawnedC)).1]
            rw [spawnedC, history]
            simp only [isFresh, ↓reduceIte, List.lookup_cons, differ]
            exact lookup_extend_self history
          · rw [replayed', sameTask, replayedEntry, within, spawnedC]
          · rw [replayedEntry, within, spawnedC, ← sameTask]; exact anchored'
        obtain ⟨notChild, started, turning, idling⟩ :=
          ownInput_valid elapsed (state := state) (processId := processId) idle
        obtain ⟨replayed', anchored'⟩ := push_explained replayed anchored notChild
          (fun remaining argument same => by rw [same]; exact started remaining argument same) turning idling
          (fun idle => (idle.own possible).2) (Task.continues_ownInput state processId task)
          (Task.waitsForever_of_ownInput idle)
        refine ⟨origin, pushInput (task.ownInput state processId) inputs,
          pushDigest origin digest (task.ownInput state processId), root, ?_, rooted, ?_, ?_⟩
        · rw [same]
          split
          · rename_i child origin' inputs' digest' spawned' history'
            have : (processId == child) = false := by
              simp [Ne.symm (Task.own_spawn possible ((Task.ownInput_spawn possible).mp spawned')).1]
            split
            · rename_i isFresh
              rw [history] at history'
              simp only [Option.some.injEq, Prod.mk.injEq] at history'
              obtain ⟨rfl, rfl, rfl⟩ := history'
              exact absurd ⟨child, spawned', isFresh⟩ spawnFresh
            · simp only [List.lookup_cons, this]
              exact lookup_extend_self history
          · exact lookup_extend_self history
        · rw [replayed', replayedEntry, within]
        · rw [replayedEntry, within]; exact anchored'
      · by_cases isFresh : fresh origin inputs entry.1 = true
        · have spawning : (replayAll elapsed root inputs).Spawning := by
            rw [replayed]; exact Task.own_spawning possible spawned
          have template := (templates origin root inputs entry.1 rooted anchored.1 spawning isFresh).1
          refine ⟨entry.1, [], hash entry.1, _, ?_, template, ?_, ⟨trivial, fun _ found => by cases found⟩⟩
          · rw [(Task.ownInput_spawn possible).mpr spawned, history]; simp [isFresh]
          · show replayAll elapsed _ [] = _
            rw [replayAll_cons, replayed, replayedEntry, within]
            rfl
        refine ⟨origin, .child :: inputs, mixHash digest (hash Input.child), root, ?_, rooted, ?_,
          ⟨anchored.1, fun idle => ?_, Task.continues_of (fun _ h => by cases h) (fun _ _ _ h => by cases h),
            fun same => (by cases same), fun _ => by rw [replayed]; exact Task.own_spawning possible spawned⟩,
          fun _ found => by cases found⟩
        · rw [(Task.ownInput_spawn possible).mpr spawned, history]; simp [isFresh]
        · rw [replayAll_cons, replayed, replayedEntry, within]
        · rw [replayed] at idle
          have := (idle.own possible).1
          rw [spawned] at this
          cases this
  · obtain ⟨⟨transition, index⟩, possible, rfl, rfl, rfl, -⟩ := choose
    simp only at possible distinctNext ⊢
    obtain ⟨domain, next, value, waiting, valued, tasks⟩ := Task.choices_index possible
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
    have found : (before ++ (processId, task) :: after).lookup processId = some task :=
      lookup_of_mem distinct (by simp)
    simp only [Hist.step, found, waiting, valued]
    apply Explained.apply explained
    · intro other mem; exact lookup_extend_other _ _ (others other mem)
    · intro entry member
      rw [tasks] at member
      simp only [List.mem_singleton] at member
      subst member
      obtain ⟨replayed', anchored'⟩ := push_explained (input := .reply value) replayed anchored
        (by intro h; cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)
        (fun idle => by rw [idle.choices] at possible; cases possible)
        (Task.continues_waiting (by
          rcases task with ⟨_, _, _ | _, _⟩
          · simp [Task.choices] at possible
          · simp) _) (fun same => by cases same)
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
          (by intro h; cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ h => by cases h)
          (fun idle => by rw [idle.handleInput] at input; cases input)
          (Task.continues_waiting (by
            rcases task with ⟨_, _, _ | _, _⟩
            · simp [Task.handleInput] at input; split at input <;> simp_all
            · simp) _) (fun same => by cases same)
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
  · obtain ⟨reference, -, found⟩ := release
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at found
    obtain ⟨_, -, rfl, rfl, rfl, -⟩ := found
    exact explained
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at unpark
    obtain ⟨_, -, rfl, rfl, rfl, -⟩ := unpark
    exact explained
  · exact explained
  · exact explained

/-! ### Keys -/

private theorem taskContent_eq {a b : PID × Option (PID × List Input × UInt64)} (same : taskContentEq a b = true) :
    (a.1, a.2.map fun history => (history.1, history.2.1)) = (b.1, b.2.map fun history => (history.1, history.2.1)) := by
  obtain ⟨p, o⟩ := a; obtain ⟨p', o'⟩ := b
  unfold taskContentEq at same
  cases o with
  | none => cases o' <;> simp_all
  | some entry =>
    cases o' with
    | none => simp at same
    | some entry' =>
      obtain ⟨origin, inputs, _⟩ := entry
      obtain ⟨origin', inputs', _⟩ := entry'
      simp only [(inputsEq inputs inputs').2, Bool.and_eq_true, decide_eq_true_eq] at same
      obtain ⟨rfl, rfl, rfl⟩ := same
      rfl

private theorem tasksContent_eq : ∀ {a b : List (PID × Option (PID × List Input × UInt64))},
    Same.list taskContentEq a b = true →
      a.map (fun task => (task.1, task.2.map fun history => (history.1, history.2.1))) =
        b.map (fun task => (task.1, task.2.map fun history => (history.1, history.2.1)))
  | [], [], _ => rfl
  | [], _ :: _, same | _ :: _, [], same => by simp [Same.list] at same
  | x :: xs, y :: ys, same => by
    simp only [Same.list, Bool.and_eq_true] at same
    simp only [List.map_cons, taskContent_eq same.1, tasksContent_eq same.2]

private theorem taskContentEq_of_eq {a b : PID × Option (PID × List Input × UInt64)}
    (same : (a.1, a.2.map fun history => (history.1, history.2.1)) =
      (b.1, b.2.map fun history => (history.1, history.2.1))) : taskContentEq a b = true := by
  obtain ⟨p, o⟩ := a; obtain ⟨p', o'⟩ := b
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, histories⟩ := same
  unfold taskContentEq
  cases o with
  | none => cases o' <;> simp_all
  | some entry =>
    cases o' with
    | none => simp at histories
    | some entry' =>
      obtain ⟨origin, inputs, _⟩ := entry
      obtain ⟨origin', inputs', _⟩ := entry'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at histories
      obtain ⟨rfl, rfl⟩ := histories
      simp [(inputsEq inputs inputs).2]

private theorem tasksContentEq_of_eq : ∀ {a b : List (PID × Option (PID × List Input × UInt64))},
    a.map (fun task => (task.1, task.2.map fun history => (history.1, history.2.1))) =
        b.map (fun task => (task.1, task.2.map fun history => (history.1, history.2.1))) →
      Same.list taskContentEq a b = true
  | [], [], _ => rfl
  | [], _ :: _, same | _ :: _, [], same => by simp at same
  | x :: xs, y :: ys, same => by
    simp only [List.map_cons, List.cons.injEq] at same
    simp only [Same.list, taskContentEq_of_eq same.1, tasksContentEq_of_eq same.2, Bool.and_self]

theorem MemoKey.content_eq_of_sameContent [DecidableEq α] {a b : MemoKey α} (same : a.sameContent b = true) :
    a.content = b.content := by
  obtain ⟨d, ⟨p, t, s, a, x, c, u⟩, k, f, e⟩ := a
  obtain ⟨d', ⟨p', t', s', a', x', c', u'⟩, k', f', e'⟩ := b
  simp only [MemoKey.sameContent, (recordsEq p p').2, Bool.and_eq_true, decide_eq_true_eq] at same
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, tasks⟩, rfl⟩, rfl⟩ := same
  simp only [MemoKey.content, tasksContent_eq tasks]

theorem MemoKey.sameContent_of_content_eq [DecidableEq α] {a b : MemoKey α} (same : a.content = b.content) :
    a.sameContent b = true := by
  obtain ⟨d, ⟨p, t, s, a, x, c, u⟩, k, f, e⟩ := a
  obtain ⟨d', ⟨p', t', s', a', x', c', u'⟩, k', f', e'⟩ := b
  simp only [MemoKey.content, Prod.mk.injEq, StateKey.mk.injEq] at same
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, tasks, rfl, rfl⟩ := same
  simp [MemoKey.sameContent, (recordsEq p p).2, tasksContentEq_of_eq tasks]

private theorem MemoKey.beq_iff [DecidableEq α] {a b : MemoKey α} :
    (a == b) = true ↔ a.digest = b.digest ∧ a.content = b.content := by
  show (a.digest == b.digest && a.sameContent b) = true ↔ _
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact and_congr Iff.rfl ⟨MemoKey.content_eq_of_sameContent, MemoKey.sameContent_of_content_eq⟩

instance [DecidableEq α] : EquivBEq (MemoKey α) where
  rfl := MemoKey.beq_iff.2 ⟨rfl, rfl⟩
  symm same := by
    obtain ⟨d, c⟩ := MemoKey.beq_iff.1 same
    exact MemoKey.beq_iff.2 ⟨d.symm, c.symm⟩
  trans same same' := by
    obtain ⟨d, c⟩ := MemoKey.beq_iff.1 same
    obtain ⟨d', c'⟩ := MemoKey.beq_iff.1 same'
    exact MemoKey.beq_iff.2 ⟨d.trans d', c.trans c'⟩

instance [DecidableEq α] : LawfulHashable (MemoKey α) where
  hash_eq _ _ same := (MemoKey.beq_iff.1 same).1

/-- The key of a configuration's parts. -/
@[expose] public def MemoKey.of [Hashable α] (state : State) (tasks : List (PID × Task α)) (hist : Hist)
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

private theorem tasks_eq_of_content {elapsed : PID → Nat → Nat} {roots : List (PID × Task α)} {hist hist' : Hist} :
    ∀ {tasks tasks' : List (PID × Task α)}, Explained elapsed roots tasks hist →
      Explained elapsed roots tasks' hist' →
      tasks.map (fun entry => (entry.1, (hist.lookup entry.1).map fun history => (history.1, history.2.1))) =
        tasks'.map (fun entry => (entry.1, (hist'.lookup entry.1).map fun history => (history.1, history.2.1))) →
      tasks = tasks'
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, same => by simp at same
  | _ :: _, [], _, _, same => by simp at same
  | (p, t) :: rest, (p', t') :: rest', explained, explained', same => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at same
    obtain ⟨⟨rfl, lookups⟩, same⟩ := same
    obtain ⟨o, l, d, r, found, rooted, replayed, -⟩ := explained (p, t) (by simp)
    obtain ⟨o', l', d', r', found', rooted', replayed', -⟩ := explained' (p, t') (by simp)
    rw [found, found'] at lookups
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at lookups
    obtain ⟨rfl, rfl⟩ := lookups
    rw [rooted'] at rooted
    simp only [Option.some.injEq] at rooted
    subst rooted
    have tasks := tasks_eq_of_content (fun e mem => explained e (by simp [mem]))
      (fun e mem => explained' e (by simp [mem])) same
    simp only at replayed replayed'
    rw [← replayed, ← replayed', tasks]

/-- Configurations a check reaches whose keys say the same of them are the same. -/
private theorem Config.eq_of_content [Hashable α] {elapsed : PID → Nat → Nat} {roots : List (PID × Task α)}
    {config config' : Config α} {hist hist' : Hist} {key key' : MemoKey α}
    (within : config.Within elapsed) (within' : config'.Within elapsed)
    (explained : Explained elapsed roots config.tasks hist) (explained' : Explained elapsed roots config'.tasks hist')
    (found : config.memoKey hist = some key) (found' : config'.memoKey hist' = some key')
    (same : key.content = key'.content) : config = config' := by
  cases config with
  | start => simp [Config.memoKey] at found
  | running state tasks finished exhausted =>
  cases config' with
  | start => simp [Config.memoKey] at found'
  | running state' tasks' finished' exhausted' =>
  simp only [Config.memoKey, MemoKey.of, Option.some.injEq] at found found'
  subst found found'
  simp only [MemoKey.content, Prod.mk.injEq, List.map_map] at same
  obtain ⟨stateKey, tasksKey, rfl, rfl⟩ := same
  have states : state = state' := by
    have elapsed : state.elapsed = state'.elapsed := within.2.1.trans within'.2.1.symm
    simp only [State.key, StateKey.mk.injEq] at stateKey
    obtain ⟨processes, timers, persistent, atomics, tables, canceled, published⟩ := stateKey
    exact State.ext processes timers persistent atomics tables elapsed canceled published
  subst states
  simp only [Config.tasks] at explained explained'
  rw [tasks_eq_of_content explained explained' tasksKey]

/-! ### Checking -/

namespace Memo

/-- Note what the check did, when tracing. -/
def Native.note [DecidableEq α] [Hashable α] (s : Native α) (visit : Visit) : Native α :=
  if s.tracing then { s with trace := s.trace.push visit } else s

@[simp] theorem Native.note_visited [DecidableEq α] [Hashable α] (s : Native α) (visit : Visit) :
    (s.note visit).visited = s.visited := by
  unfold Native.note; split <;> rfl

/-- A configuration checked as the next node. -/
def Native.miss [DecidableEq α] [Hashable α] (s : Native α) : Option (List Key × Nat) × Option Nat × Native α :=
  (none, some s.nodes, { s with nodes := s.nodes + 1 }.note (.miss s.nodes))

/-- Configurations checked, in a hash map. The kernel is told to skip a
configuration only while no process canceled a timer yet to fire: the reply
depends on the time elapsed, which a kernel proof leaves unknown, so a
configuration holding it cannot be compared there. -/
def native [DecidableEq α] [Hashable α] : Store α (Native α) where
  lookup _ key fits s := match s.visited[key]? with
    | some (sleep, height, node) =>
      if fits (sleep, height) then
        (some (sleep, height), none, s.note (if key.state.timerCanceled then .unhinted else .hit node))
      else s.miss
    | none => s.miss
  record ticket key entry s := match ticket with
    | some node => { s with visited := s.visited.insert key (entry.1, entry.2, node) }.note .done
    | none => s
  reset s := { s with visited := {} }

/-- The value at a number. -/
@[expose] public def Slots.get : Slots β → Nat → Option β
  | .empty, _ => none
  | .node value odd even, index =>
    if index = 0 then value
    else if index % 2 = 1 then odd.get (index / 2) else even.get (index / 2 - 1)

/-- Sets the value at a number, descending at most `fuel` nodes. -/
@[expose] public def Slots.setWithin (value : β) : Nat → Slots β → Nat → Slots β
  | 0, slots, _ => slots
  | fuel + 1, slots, index =>
    let (here, odd, even) := match slots with
      | .empty => (none, Slots.empty, Slots.empty)
      | .node here odd even => (here, odd, even)
    if index = 0 then .node (some value) odd even
    else if index % 2 = 1 then .node here (setWithin value fuel odd (index / 2)) even
    else .node here odd (setWithin value fuel even (index / 2 - 1))

/-- Sets the value at a number. -/
@[expose] public def Slots.set (slots : Slots β) (index : Nat) (value : β) : Slots β := Slots.setWithin value (index + 1) slots index

theorem Slots.get_setWithin {value found : β} : ∀ {fuel : Nat} {slots : Slots β} {index other : Nat},
    index < fuel → (Slots.setWithin value fuel slots index).get other = some found →
      found = value ∨ slots.get other = some found
  | 0, _, _, _, lt, _ => absurd lt (Nat.not_lt_zero _)
  | fuel + 1, slots, index, other, lt, got => by
    have parts : ∃ here odd even, (match slots with
        | .empty => (none, Slots.empty, Slots.empty)
        | .node here odd even => (here, odd, even)) = (here, odd, even) ∧
        ∀ n, slots.get n = (Slots.node here odd even).get n := by
      cases slots with
      | empty => exact ⟨none, .empty, .empty, rfl, fun n => by
          simp only [Slots.get]; split <;> (try split) <;> rfl⟩
      | node here odd even => exact ⟨here, odd, even, rfl, fun _ => rfl⟩
    obtain ⟨here, odd, even, split, same⟩ := parts
    simp only [Slots.setWithin, split] at got
    rw [same]
    by_cases i0 : index = 0
    · simp only [i0, ↓reduceIte, Slots.get] at got ⊢
      by_cases o0 : other = 0
      · subst o0; simp only [↓reduceIte, Option.some.injEq] at got; exact .inl got.symm
      · simp only [o0, ↓reduceIte] at got ⊢; exact .inr got
    · by_cases i1 : index % 2 = 1
      · simp only [i0, i1, ↓reduceIte, Slots.get] at got ⊢
        by_cases o0 : other = 0
        · subst o0; simp only [↓reduceIte] at got ⊢; exact .inr got
        · by_cases o1 : other % 2 = 1
          · simp only [o0, o1, ↓reduceIte] at got ⊢
            exact Slots.get_setWithin (by omega) got
          · simp only [o0, o1, ↓reduceIte] at got ⊢; exact .inr got
      · simp only [i0, i1, ↓reduceIte, Slots.get] at got ⊢
        by_cases o0 : other = 0
        · subst o0; simp only [↓reduceIte] at got ⊢; exact .inr got
        · by_cases o1 : other % 2 = 1
          · simp only [o0, o1, ↓reduceIte] at got ⊢; exact .inr got
          · simp only [o0, o1, ↓reduceIte] at got ⊢
            exact Slots.get_setWithin (by omega) got

theorem Slots.get_set {slots : Slots β} {index other : Nat} {value found : β}
    (got : (slots.set index value).get other = some found) : found = value ∨ slots.get other = some found :=
  Slots.get_setWithin (Nat.lt_succ_self index) got

/-- A store in the kernel: the configurations saved, by id. -/
public abbrev Guided (α : Type) := Slots (MemoKey α × List Key × Nat)

/-- Configurations checked, where hints say. A configuration only checked
leaves the store untouched, and one is skipped only when it says the same as
the one saved, compared without hashing. -/
@[expose] public def guided [DecidableEq α] : Store α (Guided α) where
  lookup hint key fits s := match hint with
    | .explore _ => (none, none, s)
    | .save id _ => (none, some id, s)
    | .hit id => match s.get id with
      | some (key', sleep, height) =>
        if key.sameContent key' && fits (sleep, height) then (some (sleep, height), none, s) else (none, none, s)
      | none => (none, none, s)
  record ticket key entry s := match ticket with
    | some id => s.set id (key, entry.1, entry.2)
    | none => s
  reset _ := .empty

theorem native_lawful [DecidableEq α] [Hashable α] :
    (native (α := α)).Lawful fun holds s => ∀ (key : MemoKey α) sleep height node,
      s.visited[key]? = some (sleep, height, node) → holds key.content (sleep, height) where
  lookup_some {holds hint key fits s entry ticket s'} valid looked := by
    simp only [native, Native.miss] at looked
    split at looked
    · rename_i sleep height node found
      split at looked
      · rename_i fits'
        simp only [Prod.mk.injEq, Option.some.injEq] at looked
        obtain ⟨rfl, -, rfl⟩ := looked
        exact ⟨valid key sleep height node found, fits', by simpa using valid⟩
      · simp at looked
    · simp at looked
  lookup_none {holds hint key fits s ticket s'} valid looked := by
    simp only [native, Native.miss] at looked
    split at looked
    · split at looked
      · simp at looked
      · simp only [Prod.mk.injEq] at looked; obtain ⟨-, -, rfl⟩ := looked; simpa using valid
    · simp only [Prod.mk.injEq] at looked; obtain ⟨-, -, rfl⟩ := looked; simpa using valid
  record {holds ticket key entry s} valid holds' := by
    cases ticket with
    | none => exact valid
    | some node =>
      intro key' sleep height node' found
      simp only [native, Native.note_visited] at found
      rw [Std.HashMap.getElem?_insert] at found
      split at found
      · rename_i same
        simp only [Option.some.injEq, Prod.mk.injEq] at found
        obtain ⟨rfl, rfl, -⟩ := found
        rw [← (MemoKey.beq_iff.1 same).2]
        exact holds'
      · exact valid key' sleep height node' found
  reset holds s := by
    intro key sleep height node found
    simp only [native, Std.HashMap.getElem?_empty, reduceCtorEq] at found

theorem guided_lawful [DecidableEq α] :
    (guided (α := α)).Lawful fun holds s => ∀ id (key : MemoKey α) sleep height,
      s.get id = some (key, sleep, height) → holds key.content (sleep, height) where
  lookup_some {holds hint key fits s entry ticket s'} valid looked := by
    cases hint with
    | explore => simp [guided] at looked
    | save id => simp [guided] at looked
    | hit id =>
      simp only [guided] at looked
      cases found : s.get id with
      | none => simp [found] at looked
      | some saved =>
        obtain ⟨key', sleep, height⟩ := saved
        simp only [found] at looked
        split at looked
        · rename_i same
          simp only [Bool.and_eq_true] at same
          simp only [Prod.mk.injEq, Option.some.injEq] at looked
          obtain ⟨rfl, -, rfl⟩ := looked
          refine ⟨?_, same.2, valid⟩
          rw [MemoKey.content_eq_of_sameContent same.1]
          exact valid id key' sleep height found
        · simp at looked
  lookup_none {holds hint key fits s ticket s'} valid looked := by
    simp only [guided] at looked
    split at looked <;> (try split at looked) <;> (try split at looked) <;>
      simp only [Prod.mk.injEq, reduceCtorEq, false_and] at looked <;>
      (obtain ⟨-, -, rfl⟩ := looked) <;> exact valid
  record {holds ticket key entry s} valid holds' := by
    cases ticket with
    | none => exact valid
    | some slot =>
      intro id key' sleep height found
      simp only [guided] at found
      rcases Slots.get_set found with same | found
      · simp only [Prod.mk.injEq] at same
        obtain ⟨rfl, rfl, rfl⟩ := same
        exact holds'
      · exact valid id key' sleep height found
  reset holds s := by
    intro id key sleep height found
    simp only [guided, Slots.get, reduceCtorEq] at found

end Memo

/-- Visit each item in turn, threading a state, until a visit fails. -/
@[expose] public def allMemo {β σ : Type _} (visit : β → σ → Bool × σ) : List β → σ → Bool × σ
  | [], state => (true, state)
  | item :: rest, state =>
    match visit item state with
    | (true, state) => allMemo visit rest state
    | (false, state) => (false, state)

/-- `explore`, threading a state through the visits. -/
@[expose] public def exploreMemo {σ : Type _} (visit : List Key → Config α → Hist → σ → Bool × σ)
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
@[expose] public def higher {σ : Type _} (visit : σ → Bool × Nat × σ) : Nat × σ → Bool × Nat × σ
  | (height, state) =>
    let result := visit state
    (result.1, max height result.2.1, result.2.2)

/-- The first forced step among the steps already computed and those of the
chunks in turn, computing chunks only until one has it; or else all the steps. -/
@[expose] public def firstForced : List (Unit → List (Key × Event × Config α × Bool)) → List (Key × Event × Config α × Bool) →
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
@[expose] public def Config.taggedChunks : Config α → List (Unit → List (Key × Event × Config α × Bool))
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
            (Kernel.append
              (Kernel.filterMap (fun target => (state.linkPhase processId target).map fun next =>
                (Key.link processId target, Event.phase processId, .running next.normalize tasks finished false, false))
                (state.exitLinks processId))
              (match state.phase processId with
                | some next => [(Key.phase processId, Event.phase processId, .running next.normalize tasks finished false,
                    state.dropsDown processId)]
                | none => []))
            (Kernel.filterMap (fun reference => (state.releasePhase processId reference).map fun next =>
              (Key.release processId reference, Event.phase processId, .running next.normalize tasks finished false,
                false))
              (state.releases processId)))
          state.processes)
        (Kernel.filterMap (fun (processId, _) =>
          (state.process processId).parked.map fun _ =>
            (Key.unpark processId, Event.unpark processId,
              .running (state.unpark processId).normalize tasks finished false, false))
          tasks))
        (Kernel.map (fun timer =>
          (Key.fire timer.reference, Event.fire timer.reference,
            .running (state.fire timer).normalize tasks finished false, false)) state.firing))
        (Kernel.map (fun update => (Key.commit, Event.commit update.owner,
          .running state.commit.normalize tasks finished false, false)) state.persistent.staged.toList)]

/-- The first forced step of a configuration, computing its steps only up to
the chunk that holds it (`Config.taggedChunks`), or else all its steps
(`Config.forcedOrSteps_eq`). -/
@[expose] public def Config.forcedOrSteps (config : Config α) :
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
@[expose] public def Config.commutesAfterDistinct (config : Config α) (key : Key) (next : Config α) (other : Key)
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
@[expose] public def Config.staysAfterDistinct (config : Config α) (steps : List (Key × Event × Config α)) (key : Key)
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

/-- Whether a configuration checked before with steps asleep and a height can
be skipped now, with steps asleep and a depth: with fewer asleep, and a height
within the depth. -/
@[expose] public def fits (depth : Nat) (sleep : List Key) (entry : List Key × Nat) : Bool :=
  decide (entry.2 ≤ depth) && Kernel.all entry.1 (Kernel.contains sleep ·)

/-- A check of the next configuration with the next of the hints left,
threading the hints left alongside the store. -/
@[expose] public def withHint (check : MemoHint → σ → Bool × Nat × σ) : List MemoHint × σ → Bool × Nat × (List MemoHint × σ)
  | (hints, visited) =>
    let result := check (MemoHint.next hints) visited
    (result.1, result.2.1, (hints.drop 1, result.2.2))

/-- `checkSleep` from a configuration a check reached, as its hint says,
keeping the configurations it checked in a store and returning the height it
needed: one more than the highest of the configurations it checked after a
step (one when it checked none). As `checkSleep` accepts with any greater depth
what it accepts with a lesser one, a configuration checked before with fewer
steps asleep and a height within this depth is not checked again. Storing the
height rather than the depth left lets a configuration checked near the end of
a run be reused near its start. -/
@[expose] public def checkCore [DecidableEq α] [Hashable α] (store : Store α σ) (accept : Config α → Bool) :
    Nat → List Key → Config α → Hist → MemoHint → σ → Bool × Nat × σ
  | 0, _, _, _, _, visited => (false, 0, visited)
  | _ + 1, _, .start .., _, _, visited => (false, 0, visited)
  | depth + 1, sleep, .running state tasks finished exhausted, hist, hint, visited =>
    if !(Config.running state tasks finished exhausted).distinctTasks then (false, 0, visited) else
    let key := MemoKey.of state tasks hist finished exhausted
    match store.lookup hint key (fits (depth + 1) sleep) visited with
    | (some entry, _, visited) => (true, entry.2, visited)
    | (none, ticket, visited) =>
    let histOf := fun key event => hist.step state tasks key event
    -- The height the steps checked needed.
    -- A forced step is taken alone, without computing the steps after it.
    let result : Bool × Nat × σ := match (Config.running state tasks finished exhausted).forcedOrSteps with
      | .inl (key, event, next, _) =>
        checkCore store accept depth sleep next (histOf key event) (MemoHint.next hint.children) visited
      | .inr [] =>
        match (Config.running state tasks finished exhausted).successors with
        | [] => (accept (.running state tasks finished exhausted), 0, visited)
        | _ => (false, 0, visited)
      | .inr tagged =>
          let result := match Kernel.find? (fun (step : Key × Event × Config α × Bool) => step.1.chooser.isSome) tagged with
          | some (key, _, _, _) =>
            allMemo (fun (step : Key × Event × Config α × Bool) acc =>
              if step.1.chooser != key.chooser then (true, acc)
              else higher (withHint (checkCore store accept depth sleep step.2.2.1 (histOf step.1 step.2.1))) acc)
              tagged (0, hint.children, visited)
          | none =>
            let steps := Kernel.map (fun (step : Key × Event × Config α × Bool) => (step.1, step.2.1, step.2.2.1)) tagged
            exploreMemo (fun asleep next hist => higher (withHint (checkCore store accept depth asleep next hist)))
              ((Config.running state tasks finished exhausted).staysAfterDistinct steps) histOf sleep [] steps
              (0, hint.children, visited)
          (result.1, result.2.1, result.2.2.2)
    match result with
    | (true, height, visited) => (true, height + 1, store.record ticket key (sleep, height + 1) visited)
    | (false, _, visited) => (false, 0, visited)

/-- `checkSleep` from the start of a run, keeping the configurations checked
in a store, forgotten for each running configuration it starts from, as their
histories start there. -/
@[expose] public def checkWith [DecidableEq α] [Hashable α] (store : Store α σ) (accept : Config α → Bool) :
    Nat → Config α → MemoHint → σ → Bool × σ
  | 0, _, _, visited => (false, visited)
  | depth + 1, .start env computation elapsed turns, hint, visited =>
    match (Config.start env computation elapsed turns).successors with
    | [] => (accept (.start env computation elapsed turns), visited)
    | successors => allMemo (fun (step : Event × Config α) visited => checkWith store accept depth step.2 hint visited)
        successors visited
  | depth + 1, .running state tasks finished exhausted, hint, visited =>
    let result := checkCore store accept (depth + 1) [] (.running state tasks finished exhausted)
      (Hist.initial tasks) hint (store.reset visited)
    (result.1, result.2.2)

/-- Whether every run ends in an accepted configuration, as `checkSleep`
checks it, skipping configurations already checked (`check_of_checkMemo`). -/
public def checkMemo [DecidableEq α] [Hashable α] (accept : Config α → Bool) (depth : Nat) (config : Config α) :
    Bool :=
  (checkWith Memo.native accept depth config (.explore []) {}).1

/-- The hints for the kernel to check what `checkMemo` checks, skipping the
same configurations (`checkGuided`). -/
public def memoHints [DecidableEq α] [Hashable α] (accept : Config α → Bool) (depth : Nat) (config : Config α) :
    MemoHint :=
  Memo.hintsOf (checkWith Memo.native accept depth config (.explore []) { tracing := true }).2.trace

/-- `checkMemo` for the kernel, which cannot hash: it skips a configuration
where the hints say, when it is the one saved (`check_of_checkGuided`). Wrong
hints never make it accept what `check` rejects, but may make it check more,
or compare configurations the kernel cannot evaluate. -/
@[expose] public def checkGuided [DecidableEq α] [Hashable α] (accept : Config α → Bool) (depth : Nat) (hints : MemoHint)
    (config : Config α) : Bool :=
  (checkWith Memo.guided accept depth config hints .empty).1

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

/-- What an entry of a store says: every configuration a check reaches whose
key says the same was checked, with its steps asleep and height. -/
private def Holds (accept : Config α → Bool) (elapsed : PID → Nat → Nat) (roots : List (PID × Task α))
    [Hashable α] (content : MemoContent α) (entry : List Key × Nat) : Prop :=
  ∀ (config : Config α) hist key, config.Within elapsed → config.distinctTasks = true →
    Explained elapsed roots config.tasks hist → config.memoKey hist = some key → key.content = content →
    checkSleep accept entry.2 entry.1 config = true

private theorem holds_of_checked [Hashable α] {accept : Config α → Bool} {elapsed : PID → Nat → Nat}
    {roots : List (PID × Task α)} {config : Config α} {hist : Hist} {key : MemoKey α}
    {sleep : List Key} {height : Nat} (within : config.Within elapsed)
    (explained : Explained elapsed roots config.tasks hist) (found : config.memoKey hist = some key)
    (checked : checkSleep accept height sleep config = true) :
    Holds accept elapsed roots key.content (sleep, height) := by
  intro config' hist' key' within' _ explained' found' same
  rw [← Config.eq_of_content within within' explained explained' found found' same.symm]
  exact checked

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

private theorem checkCore_sound [DecidableEq α] [Hashable α] {store : Store α σ}
    {Valid : (MemoContent α → List Key × Nat → Prop) → σ → Prop} (lawful : store.Lawful Valid)
    {accept : Config α → Bool} {elapsed : PID → Nat → Nat} {roots : List (PID × Task α)} :
    ∀ (depth : Nat) (sleep : List Key) (config : Config α) (hist : Hist) (hint : MemoHint) (visited : σ),
      Valid (Holds accept elapsed roots) visited → config.Within elapsed →
      (config.distinctTasks = true → Explained elapsed roots config.tasks hist) →
      (checkCore store accept depth sleep config hist hint visited).1 = true →
      (checkCore store accept depth sleep config hist hint visited).2.1 ≤ depth ∧
        checkSleep accept (checkCore store accept depth sleep config hist hint visited).2.1 sleep config = true ∧
        Valid (Holds accept elapsed roots) (checkCore store accept depth sleep config hist hint visited).2.2
  | 0, _, _, _, _, _, _, _, _, checked => by simp [checkCore] at checked
  | _ + 1, _, .start .., _, _, _, _, _, _, checked => by simp [checkCore] at checked
  | depth + 1, sleep, .running state tasks finished exhausted, hist, hint, visited, inv, within, explains,
      checked => by
    have ih := fun sleep config hist hint visited inv within explains checked =>
      checkCore_sound lawful (accept := accept) (elapsed := elapsed) (roots := roots) depth sleep config hist hint
        visited inv within explains checked
    -- A check of the next configuration with the next hint keeps what `ih` gives.
    have hinted : ∀ (asleep : List Key) (next : Config α) (hist' : Hist) (n : Nat) (hints : List MemoHint) (s : σ),
        next.Within elapsed → (next.distinctTasks = true → Explained elapsed roots next.tasks hist') →
        n ≤ depth ∧ Valid (Holds accept elapsed roots) s →
        (higher (withHint (checkCore store accept depth asleep next hist')) (n, hints, s)).1 = true →
        checkSleep accept (higher (withHint (checkCore store accept depth asleep next hist')) (n, hints, s)).2.1
            asleep next = true ∧
          n ≤ (higher (withHint (checkCore store accept depth asleep next hist')) (n, hints, s)).2.1 ∧
          ((higher (withHint (checkCore store accept depth asleep next hist')) (n, hints, s)).2.1 ≤ depth ∧
            Valid (Holds accept elapsed roots) (higher (withHint (checkCore store accept depth asleep next hist'))
              (n, hints, s)).2.2.2) := by
      intro asleep next hist' n hints s within' explains' holds checked
      exact higher_sound (P := fun height => checkSleep accept height asleep next = true)
        (Q := fun (s : List MemoHint × σ) => Valid (Holds accept elapsed roots) s.2)
        (state := (n, hints, s)) (fun le => checkSleep_mono _ _ _ _ _ le (fun _ mem => mem)) holds.1
        (fun checked => by
          simp only [withHint] at checked ⊢
          exact ih asleep next hist' _ s holds.2 within' explains' checked) checked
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
    generalize found : store.lookup hint key (fits (depth + 1) sleep) visited = looked at checked ⊢
    obtain ⟨hit, ticket, visited'⟩ := looked
    cases hit
    case some entry =>
      -- Checked before, with fewer steps asleep and a height within this depth.
      obtain ⟨holds, fitted, valid⟩ := lawful.lookup_some inv found
      obtain ⟨sleep', height'⟩ := entry
      simp only [fits, Kernel.all_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at fitted
      have before := holds _ hist key within distinct explained keyed rfl
      exact ⟨fitted.1, checkSleep_mono height' height' sleep' sleep _ (Nat.le_refl _)
        (fun k mem => List.contains_iff_mem.mp (by simpa [Kernel.contains_eq] using fitted.2 k mem)) before, valid⟩
    have inv := lawful.lookup_none inv found
    clear found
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
        Explained.step explained within.2.1 (Templates.none _ _) pairwise mem distinctNext⟩
    have body : checkSleep accept (height + 1) sleep (.running state tasks finished exhausted) = true ∧
        height ≤ depth ∧ Valid (Holds accept elapsed roots) v' := by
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
          have := ih sleep next _ _ visited' inv within' explains' (by rw [heq])
          rw [heq] at this
          exact ⟨this.2.1, this.1, this.2.2⟩
        | none =>
          simp only at heq ⊢
          generalize hC : Kernel.find? (fun (step : Key × Event × Config α × Bool) => step.1.chooser.isSome)
            (first :: rest) = chooser at heq ⊢
          cases chooser with
          | some step =>
            obtain ⟨key', event', next', forced'⟩ := step
            simp only [Prod.mk.injEq] at heq ⊢
            obtain ⟨accepted, rfl, rfl⟩ := heq
            have sound := allMemo_sound
              (Q := fun state => state.1 ≤ depth ∧ Valid (Holds accept elapsed roots) state.2.2)
              (P := fun height (step : Key × Event × Config α × Bool) =>
                (step.1.chooser != key'.chooser || checkSleep accept height sleep step.2.2.1) = true)
              (items := first :: rest) (state := (0, hint.children, visited')) (visit := fun step acc =>
                if (step.1.chooser != key'.chooser) = true then (true, acc)
                else higher (withHint (checkCore store accept depth sleep step.2.2.1
                  (hist.step state tasks step.1 step.2.1))) acc)
              (fun le checked => by
                simp only [Bool.or_eq_true] at checked ⊢
                exact checked.imp id (mono le))
              (by
                intro step mem state' holds checked
                obtain ⟨key'', event, next, forced⟩ := step
                obtain ⟨n, hints, s⟩ := state'
                by_cases differ : (key''.chooser != key'.chooser) = true
                · simp only [differ, ite_true] at checked ⊢
                  exact ⟨by simp, Nat.le_refl _, holds⟩
                · simp only [differ, Bool.false_eq_true, ite_false, Bool.false_or] at checked ⊢
                  obtain ⟨-, mem⟩ := tagged_mem hT mem
                  obtain ⟨within', explains'⟩ := next_ok mem
                  have := hinted sleep next _ n hints s within' explains' holds checked
                  exact ⟨this.1, this.2.1, this.2.2⟩)
              ⟨Nat.zero_le _, inv⟩ accepted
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
            simp only [Prod.mk.injEq] at heq
            obtain ⟨accepted, rfl, rfl⟩ := heq
            have sound := exploreMemo_sound
              (Q := fun state => state.1 ≤ depth ∧ Valid (Holds accept elapsed roots) state.2.2)
              (check := checkSleep accept)
              (visit := fun asleep next hist => higher (withHint (checkCore store accept depth asleep next hist)))
              (histOf := fun key event => hist.step state tasks key event)
              (steps := Kernel.map (fun (key, event, next, _) => (key, event, next)) (first :: rest))
              (done := []) (state := (0, hint.children, visited')) (sleep := sleep)
              (stays := (Config.running state tasks finished exhausted).staysAfter
                (Kernel.map (fun (key, event, next, _) => (key, event, next)) (first :: rest)))
              @mono
              (by
                intro step mem asleep state' holds checked
                obtain ⟨key'', event, next⟩ := step
                obtain ⟨n, hints, s⟩ := state'
                simp only [Kernel.map_eq, List.mem_map, Prod.mk.injEq] at mem
                obtain ⟨⟨key₀, event₀, next₀, forced⟩, mem, rfl, rfl, rfl⟩ := mem
                obtain ⟨-, mem⟩ := tagged_mem hT mem
                obtain ⟨within', explains'⟩ := next_ok mem
                have := hinted asleep next₀ _ n hints s within' explains' holds checked
                exact ⟨this.1, this.2.1, this.2.2⟩)
              ⟨Nat.zero_le _, inv⟩ accepted
            exact ⟨sound.1, sound.2.2⟩
    exact ⟨Nat.succ_le_succ body.2.1, body.1,
      lawful.record body.2.2 (holds_of_checked within explained keyed body.1)⟩

/-- Every item a visit of all accepted, the visit accepts. -/
private theorem allMemo_all {β σ : Type _} {visit : β → σ → Bool × σ} {P : β → Prop}
    (each : ∀ item s, (visit item s).1 = true → P item) :
    ∀ {items : List β} {s : σ}, (allMemo visit items s).1 = true → ∀ item ∈ items, P item
  | [], _, _, _, mem => by simp at mem
  | item :: rest, s, checked, item', mem => by
    simp only [allMemo] at checked
    generalize visited : visit item s = result at checked
    obtain ⟨ok, s'⟩ := result
    cases ok with
    | false => simp at checked
    | true =>
      rcases List.mem_cons.mp mem with rfl | mem
      · exact each item' s (by rw [visited])
      · exact allMemo_all each checked item' mem

private theorem checkWith_sound [DecidableEq α] [Hashable α] {store : Store α σ}
    {Valid : (MemoContent α → List Key × Nat → Prop) → σ → Prop} (lawful : store.Lawful Valid)
    {accept : Config α → Bool} {elapsed : PID → Nat → Nat} :
    ∀ {depth : Nat} {config : Config α} {hint : MemoHint} {visited : σ}, config.Within elapsed →
      (checkWith store accept depth config hint visited).1 = true → checkSleep accept depth [] config = true
  | 0, _, _, _, _, checked => by simp [checkWith] at checked
  | depth + 1, .start env computation elapsed' turns, hint, visited, within, checked => by
    unfold checkSleep
    simp only [checkWith] at checked
    simp only [Config.distinctTasks, Config.taggedSteps, Bool.true_and]
    generalize hS : (Config.start env computation elapsed' turns).successors = successors at checked ⊢
    cases successors with
    | nil => exact checked
    | cons first rest =>
      simp only [Kernel.all_eq, List.all_eq_true]
      intro step mem
      have step' : Step (Config.start env computation elapsed' turns) step.1 step.2 := by
        show (step.1, step.2) ∈ _; rw [hS]; exact mem
      exact allMemo_all (P := fun step => Step (Config.start env computation elapsed' turns) step.1 step.2 →
          checkSleep accept depth [] step.2 = true)
        (fun step s checked step' => checkWith_sound lawful (Config.Within.step within step') checked)
        checked step mem step'
  | depth + 1, .running state tasks finished exhausted, hint, visited, within, checked => by
    simp only [checkWith] at checked
    have sound := checkCore_sound lawful (roots := tasks) (depth + 1) [] _ _ _ _ (lawful.reset _ visited) within
      (fun distinct => Explained.initial (distinct_of_distinctTasks distinct)) checked
    exact checkSleep_mono _ _ _ _ _ sound.1 (fun _ mem => mem) sound.2.1

/-- `checkMemo` accepts only programs `check` accepts. -/
public theorem check_of_checkMemo [DecidableEq α] [Hashable α] {accept : Config α → Bool} {depth : Nat}
    {env : Environment} {computation : Result α} {elapsed : PID → Nat → Nat} {turns : Option Nat}
    (checked : checkMemo accept depth (.start env computation elapsed turns) = true) :
    check accept depth (.start env computation elapsed turns) = true :=
  checkWith_sound Memo.native_lawful (elapsed := elapsed) rfl checked

/-- `checkGuided` accepts only programs `check` accepts, whatever the hints. -/
public theorem check_of_checkGuided [DecidableEq α] [Hashable α] {accept : Config α → Bool} {depth : Nat}
    {hints : MemoHint} {env : Environment} {computation : Result α} {elapsed : PID → Nat → Nat} {turns : Option Nat}
    (checked : checkGuided accept depth hints (.start env computation elapsed turns) = true) :
    check accept depth (.start env computation elapsed turns) = true :=
  checkWith_sound Memo.guided_lawful (elapsed := elapsed) rfl checked

/-- `checkMemo` for programs returning terms, compiled with Lynx, so that a
check that calls it runs compiled code rather than a copy specialized where it
is called. -/
public def checkMemoTerm (accept : Config Term → Bool) (depth : Nat) (config : Config Term) : Bool :=
  checkMemo accept depth config

/-- `checkMemoTerm` accepts only programs `check` accepts. -/
public theorem check_of_checkMemoTerm {accept : Config Term → Bool} {depth : Nat} {env : Environment}
    {computation : Result Term} {elapsed : PID → Nat → Nat} {turns : Option Nat}
    (checked : checkMemoTerm accept depth (.start env computation elapsed turns) = true) :
    check accept depth (.start env computation elapsed turns) = true :=
  check_of_checkMemo checked

/-- `memoHints` for programs returning terms, compiled with Lynx. -/
public def memoHintsTerm (accept : Config Term → Bool) (depth : Nat) (config : Config Term) : MemoHint :=
  memoHints accept depth config

/-- Whether `checkMemoTerm` accepts, and `memoHintsTerm` as numbers
(`MemoHint.codes`), from one run. -/
public def memoHintCodesTerm (accept : Config Term → Bool) (depth : Nat) (config : Config Term) :
    Bool × List Nat :=
  let (checked, memo) := checkWith Memo.native accept depth config (.explore []) { tracing := true }
  (checked, ((Memo.hintsOf memo.trace).codes #[]).toList)

/-- `checkGuided` for programs returning terms. -/
@[expose] public def checkGuidedTerm (accept : Config Term → Bool) (depth : Nat) (hints : MemoHint)
    (config : Config Term) : Bool :=
  checkGuided accept depth hints config

/-- `checkGuidedTerm` accepts only programs `check` accepts, whatever the hints. -/
public theorem check_of_checkGuidedTerm {accept : Config Term → Bool} {depth : Nat} {hints : MemoHint}
    {env : Environment} {computation : Result Term} {elapsed : PID → Nat → Nat} {turns : Option Nat}
    (checked : checkGuidedTerm accept depth hints (.start env computation elapsed turns) = true) :
    check accept depth (.start env computation elapsed turns) = true :=
  check_of_checkGuided checked

end Lynx.Concurrent.Kernel
