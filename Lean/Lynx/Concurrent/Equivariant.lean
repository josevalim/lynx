module

public import Lynx.Concurrent.Rename
public import Lynx.Term.Marked

/-! Equivariance of programs: computations that, run on renamed pids and
references, take the renamed steps. Laws over any number of turns merge
configurations that differ by such a renaming (`Lynx.Concurrent.Kernel.Renaming`), so
the programs they run must be equivariant. Translated functions are proven so
by `lynx_injected_equivariant`, which the runner injects and which walks each one with the lemmas here:
how binds, guards, handlers and the translation's fall-through combine related
computations, and, under each function's name (`f.equivariant`), the built-ins
the code calls. A built-in that orders, hashes or enumerates pids or references
has no such lemma: code reaching it is proven only through its marked variant,
which exhausts on them (`Lynx.Term.Marked`).

Effectful computations are related by `Rel` (`ResultRenamed` with renamed
values), pure ones by `XRel`, the renamed result. -/

public section

namespace Lynx.Concurrent.Equivariant

open Lynx.Concurrent.Kernel

open Lynx

/-- Values a renaming applies to: terms, exceptions, and pairs of them, as
translated code binds. -/
class Renames (α : Type) where
  rename : Renaming → α → α

@[reducible] instance : Renames Term := ⟨fun ρ term => term.rename ρ⟩
@[reducible] instance : Renames Exception := ⟨fun ρ exception => ρ.exception exception⟩
@[reducible] instance {α β : Type} [Renames α] [Renames β] : Renames (α × β) :=
  ⟨fun ρ pair => (Renames.rename ρ pair.1, Renames.rename ρ pair.2)⟩
@[reducible] instance {α : Type} [Renames α] : Renames (Option α) := ⟨fun ρ option => option.map (Renames.rename ρ)⟩
@[reducible] instance {α β : Type} [Renames α] [Renames β] : Renames (Sum α β) :=
  ⟨fun ρ sum => sum.map (Renames.rename ρ) (Renames.rename ρ)⟩
@[reducible] instance : Renames Unit := ⟨fun _ value => value⟩
@[reducible] instance : Renames (List Term) := ⟨fun ρ terms => Term.renameList ρ terms⟩
@[reducible] instance : Renames (List (Term × Term)) := ⟨fun ρ entries => Term.renameEntries ρ entries⟩
@[reducible] instance : Renames ReceiveTimeout := ⟨fun _ timeout => timeout⟩
@[reducible] instance : Renames Empty := ⟨fun _ empty => empty⟩
@[reducible] instance : Renames Sender := ⟨fun ρ sender => ρ.sender sender⟩
-- Values holding no names, which renaming keeps.
@[reducible] instance : Renames Bool := ⟨fun _ value => value⟩
@[reducible] instance : Renames Nat := ⟨fun _ value => value⟩
@[reducible] instance : Renames Int := ⟨fun _ value => value⟩
@[reducible] instance : Renames UInt8 := ⟨fun _ value => value⟩
@[reducible] instance : Renames ByteArray := ⟨fun _ value => value⟩
@[reducible] instance : Renames (List UInt8) := ⟨fun _ value => value⟩
@[reducible] instance : Renames Char := ⟨fun _ value => value⟩
@[reducible] instance : Renames (List Char) := ⟨fun _ value => value⟩
@[reducible] instance : Renames (List (List UInt8)) := ⟨fun _ value => value⟩
@[reducible] instance : Renames Term.FiniteFloat := ⟨fun _ value => value⟩
@[reducible] instance : Renames TableType := ⟨fun _ value => value⟩
@[reducible] instance : Renames TableAccess := ⟨fun _ value => value⟩
@[reducible] instance : Renames (Option TableAccess) := ⟨fun _ value => value⟩
@[reducible] instance : Renames (Nat × Int × Option (Int × Int)) := ⟨fun _ value => value⟩
@[reducible] instance : Renames (List (Nat × Int × Option (Int × Int))) := ⟨fun _ value => value⟩

variable {ρ : Renaming} {owner : PID} {α β : Type} [Renames α] [Renames β]

@[simp] theorem rename_term (term : Term) : Renames.rename ρ term = term.rename ρ := rfl

@[simp] theorem rename_terms (terms : List Term) : Renames.rename ρ terms = Term.renameList ρ terms := rfl

@[simp] theorem rename_exception (exception : Exception) : Renames.rename ρ exception = ρ.exception exception := rfl

@[simp] theorem rename_sender (sender : Sender) : Renames.rename ρ sender = ρ.sender sender := rfl

@[simp] theorem rename_pair (pair : α × β) :
    Renames.rename ρ pair = (Renames.rename ρ pair.1, Renames.rename ρ pair.2) := rfl

@[simp] theorem rename_pair_fun :
    (Renames.rename ρ : α × β → α × β) = fun pair => (Renames.rename ρ pair.1, Renames.rename ρ pair.2) := rfl

@[simp] theorem rename_term_fun : (Renames.rename ρ : Term → Term) = Term.rename ρ := rfl

@[simp] theorem rename_terms_fun : (Renames.rename ρ : List Term → List Term) = Term.renameList ρ := rfl

@[simp] theorem rename_entries (entries : List (Term × Term)) :
    Renames.rename ρ entries = Term.renameEntries ρ entries := rfl

@[simp] theorem rename_entries_fun :
    (Renames.rename ρ : List (Term × Term) → List (Term × Term)) = Term.renameEntries ρ := rfl

-- Values holding no names are kept.
@[simp] theorem rename_bool (value : Bool) : Renames.rename ρ value = value := rfl
@[simp] theorem rename_bool_fun : (Renames.rename ρ : Bool → Bool) = id := rfl
@[simp] theorem rename_nat (value : Nat) : Renames.rename ρ value = value := rfl
@[simp] theorem rename_nat_fun : (Renames.rename ρ : Nat → Nat) = id := rfl
@[simp] theorem rename_int (value : Int) : Renames.rename ρ value = value := rfl
@[simp] theorem rename_int_fun : (Renames.rename ρ : Int → Int) = id := rfl
@[simp] theorem rename_uint8 (value : UInt8) : Renames.rename ρ value = value := rfl
@[simp] theorem rename_uint8_fun : (Renames.rename ρ : UInt8 → UInt8) = id := rfl
@[simp] theorem rename_byteArray (value : ByteArray) : Renames.rename ρ value = value := rfl
@[simp] theorem rename_byteArray_fun : (Renames.rename ρ : ByteArray → ByteArray) = id := rfl
@[simp] theorem rename_bytes (value : List UInt8) : Renames.rename ρ value = value := rfl
@[simp] theorem rename_bytes_fun : (Renames.rename ρ : List UInt8 → List UInt8) = id := rfl
@[simp] theorem rename_byteLists (value : List (List UInt8)) : Renames.rename ρ value = value := rfl
@[simp] theorem rename_byteLists_fun : (Renames.rename ρ : List (List UInt8) → List (List UInt8)) = id := rfl
@[simp] theorem rename_finiteFloat (value : Term.FiniteFloat) : Renames.rename ρ value = value := rfl
@[simp] theorem rename_finiteFloat_fun : (Renames.rename ρ : Term.FiniteFloat → Term.FiniteFloat) = id := rfl

@[simp] theorem rename_option (option : Option α) : Renames.rename ρ option = option.map (Renames.rename ρ) := rfl

/-- Effectful computations related by a renaming: from renamed inputs, they
take the renamed steps, and return renamed values. -/
abbrev Rel (ρ : Renaming) (owner : PID) (r r' : Result α) : Prop :=
  ResultRenamed ρ owner (fun value value' => value' = Renames.rename ρ value) r r'

/-- A pure result, renamed. -/
@[expose] def rex (ρ : Renaming) : Except Exception α → Except Exception α
  | .ok value => .ok (Renames.rename ρ value)
  | .error exception => .error (ρ.exception exception)

@[reducible] instance : Renames (Except Exception α) := ⟨rex⟩

@[simp] theorem toOption_rex (x : Except Exception α) :
    (rex ρ x).toOption = x.toOption.map (Renames.rename ρ) := by
  cases x <;> rfl

/-- Pure computations related by a renaming: the second is the renamed first. -/
abbrev XRel (ρ : Renaming) (x x' : Except Exception α) : Prop := x' = rex ρ x

/-- Related computations are admissible, so a function defined by
`partial_fixpoint` is proven equivariant by relating its fixed point on the
arguments to its fixed point on their renamings (`Lynx.Order.fix_rel`). -/
theorem admissible_xrel (ρ : Renaming) :
    Lean.Order.admissible (fun q : Except Exception α ×' Except Exception α => XRel ρ q.1 q.2) :=
  Lynx.Except.admissible_graph (rex ρ) rfl fun x renamed => by
    cases x with
    | ok value => simp [rex] at renamed
    | error exception => cases exception <;> simp_all [rex, Renaming.exception]

/-- Values related by a renaming, as computed. -/
abbrev TRel (ρ : Renaming) (v v' : α) : Prop := v' = Renames.rename ρ v

/-- Terms, renamed as an array. -/
abbrev renameArray (ρ : Renaming) (terms : Array Term) : Array Term := ⟨Term.renameList ρ terms.toList⟩

@[simp] theorem renameArray_size (terms : Array Term) : (renameArray ρ terms).size = terms.size := by
  simp [renameArray, Term.renameList_eq]

/-! ### Choices on related conditions -/

/-- Branches related under conditions renaming keeps, for any relation of
their results. -/
theorem dite_rel {γ γ' : Sort _} {related : γ → γ' → Prop} {c c' : Prop} {inst : Decidable c} {inst' : Decidable c'}
    (same : c' = c) {t : c → γ} {e : ¬c → γ} {t' : c' → γ'} {e' : ¬c' → γ'}
    (ts : ∀ h h', related (t h) (t' h')) (es : ∀ h h', related (e h) (e' h')) :
    related (@dite _ c inst t e) (@dite _ c' inst' t' e') := by
  subst same
  by_cases h : c'
  · simp only [dite_eq_left_of_eq_true (eq_true h)]; exact ts h h
  · simp only [dite_eq_right_of_eq_false (eq_false h)]; exact es h h

theorem ite_rel {γ γ' : Sort _} {related : γ → γ' → Prop} {c c' : Prop} {inst : Decidable c} {inst' : Decidable c'}
    (same : c' = c) {t e : γ} {t' e' : γ'} (ts : c → related t t') (es : ¬c → related e e') :
    related (@ite _ c inst t e) (@ite _ c' inst' t' e') := by
  subst same
  by_cases h : c'
  · simp only [ite_eq_left_of_eq_true _ _ (eq_true h)]; exact ts h
  · simp only [ite_eq_right_of_eq_false _ _ (eq_false h)]; exact es h

/-! ### Effectful computations -/

theorem rel_pure {v v' : α} (same : v' = Renames.rename ρ v) : Rel ρ owner (pure v) (pure v') := .ok same

theorem rel_ok {v v' : α} (same : v' = Renames.rename ρ v) : Rel ρ owner (.ok v) (.ok v') := .ok same

theorem rel_error {e e' : Exception} (same : e' = ρ.exception e) : Rel ρ owner (.error e : Result α) (.error e') :=
  same ▸ .error e

theorem rel_send {target target' : PID} {message message' : Term} {k k' : Result α}
    (targets : target' = ρ.name target) (messages : message' = message.rename ρ) (next : Rel ρ owner k k') :
    Rel ρ owner (.send target message k) (.send target' message' k') := by
  subst targets messages; exact .send target message next

/-- A renamed request, by an equation that `lynx_injected_equivariant` proves, as
for `rel_send`. -/
theorem rel_request {query query' : Request} (queries : query' = ρ.request query)
    {k k' : Term → Result α} (next : ∀ v, Rel ρ owner (k v) (k' (v.rename ρ))) :
    Rel ρ owner (.request query k) (.request query' k') := by
  subst queries; exact .request next

/-- A receive whose selector picks renamed values from renamed messages, in
the renamed process. -/
theorem rel_receive {γ : Type} [Renames γ] {timeout : ReceiveTimeout}
    {select select' : Environment → Sender → Term → Option γ} {next next' : Option γ → Result α}
    (selects : ∀ env sender message, ρ.EnvFits owner env →
      select' (ρ.envOf owner env) (ρ.sender sender) (message.rename ρ) = Renames.rename ρ (select env sender message))
    (nexts : ∀ found, Rel ρ owner (next found) (next' (Renames.rename ρ found))) :
    Rel ρ owner (.receive timeout select next) (.receive timeout select' next') := by
  refine .receive timeout (fun value value' => value' = Renames.rename ρ value)
    (fun env sender message fits => ?_) ?_
  · rw [selects env sender message fits]
    cases select env sender message with
    | none => exact .none
    | some value => exact .some rfl
  · intro found found' related
    cases related with
    | none => exact nexts none
    | some same => subst same; exact nexts (some _)

theorem rel_get {k k' : Environment → Result α}
    (next : ∀ env, ρ.EnvFits owner env → Rel ρ owner (k env) (k' (ρ.envOf owner env))) :
    Rel ρ owner (.get k) (.get k') := .get next

theorem rel_bind_get {k k' : Environment → Result α}
    (next : ∀ env, ρ.EnvFits owner env → Rel ρ owner (k env) (k' (ρ.envOf owner env))) :
    Rel ρ owner (get >>= k) (get >>= k') := .get next

theorem rel_schedule {options : SpawnOptions} {child child' : Result Term} {k k' : PID → Result α}
    (children : ∀ pid, Rel ρ pid child child') (next : ∀ pid, Rel ρ owner (k pid) (k' (ρ.name pid))) :
    Rel ρ owner (.schedule options child k) (.schedule options child' k') := .schedule options children next

theorem rel_ofExcept {x x' : Except Exception α} (same : XRel ρ x x') :
    Rel ρ owner (Result.ofExcept x) (Result.ofExcept x') := by
  subst same
  cases x with
  | ok value => exact .ok rfl
  | error exception => exact .error exception

theorem rel_bind {c c' : Result α} (first : Rel ρ owner c c') {k k' : α → Result β}
    (rest : ∀ v, Rel ρ owner (k v) (k' (Renames.rename ρ v))) : Rel ρ owner (c >>= k) (c' >>= k') :=
  ResultRenamed.bind first fun _ _ same => same ▸ rest _

theorem rel_bind' {c c' : Result α} (first : Rel ρ owner c c') {k k' : α → Result β}
    (rest : ∀ v, Rel ρ owner (k v) (k' (Renames.rename ρ v))) : Rel ρ owner (c.bind k) (c'.bind k') :=
  rel_bind first rest

theorem rel_handle {γ γ' : Type} {related : γ → γ' → Prop} {c : Result γ} {c' : Result γ'}
    (computes : ResultRenamed ρ owner related c c') {handler : Exception → Result γ}
    {handler' : Exception → Result γ'}
    (handles : ∀ e, e ≠ .exhausted → ResultRenamed ρ owner related (handler e) (handler' (ρ.exception e))) :
    ResultRenamed ρ owner related (c.handle handler) (c'.handle handler') := by
  induction computes with
  | ok values => exact .ok values
  | error exception =>
    cases exception with
    | exhausted => exact .error .exhausted
    | _ => exact handles _ (by simp)
  | get _ ih => exact .get fun env fits => ih env fits handles
  | set env _ ih => exact .set env (ih handles)
  | schedule options child _ _ ih => exact .schedule options child fun processId => ih processId handles
  | send target message _ ih => exact .send target message (ih handles)
  | receive timeout matched selects _ ih =>
    exact .receive timeout matched selects fun found found' rel => ih found found' rel handles
  | request _ ih => exact .request fun value => ih value handles

theorem rel_tryWith {c c' : Result α} (computes : Rel ρ owner c c') {k k' : α → Result β}
    (nexts : ∀ v, Rel ρ owner (k v) (k' (Renames.rename ρ v))) {h h' : Exception → Result β}
    (handles : ∀ e, Rel ρ owner (h e) (h' (ρ.exception e))) :
    Rel ρ owner (c.tryWith k h) (c'.tryWith k' h') := by
  unfold Result.tryWith
  refine ResultRenamed.bind (related := ExceptRenamed ρ (fun value value' => value' = Renames.rename ρ value))
    ?_ ?_
  · exact rel_handle (ResultRenamed.bind computes fun _ _ same => .ok (.ok same)) fun _ _ => .ok (.error _)
  · intro r r' rel
    cases rel with
    | ok same => exact same ▸ nexts _
    | error e => exact handles e

theorem rel_guard {c c' : Result Term} (computes : Rel ρ owner c c') {b n b' n' : Unit → Result α}
    (bodies : Rel ρ owner (b ()) (b' ())) (nexts : Rel ρ owner (n ()) (n' ())) :
    Rel ρ owner (c.guard b n) (c'.guard b' n') := by
  unfold Result.guard
  refine rel_tryWith computes (fun v => ?_) fun _ => nexts
  cases v with
  | atom name => simp only [Renames.rename, Term.rename_atom]; split <;> assumption
  | _ => simpa [Renames.rename] using nexts

/-- The translation's fall-through combinator: the body gets the code to fall
through to, which is related to its renamed self. -/
theorem rel_fallthrough {body body' : (Unit → Result α) → Result α} {next next' : Unit → Result α}
    (bodies : ∀ n n', Rel ρ owner (n ()) (n' ()) → Rel ρ owner (body n) (body' n'))
    (nexts : Rel ρ owner (next ()) (next' ())) : Rel ρ owner (body next) (body' next') :=
  bodies _ _ nexts

theorem rel_dite {c c' : Prop} {inst : Decidable c} {inst' : Decidable c'} (same : c' = c)
    {t : c → Result α} {e : ¬c → Result α} {t' : c' → Result α} {e' : ¬c' → Result α}
    (ts : ∀ h h', Rel ρ owner (t h) (t' h')) (es : ∀ h h', Rel ρ owner (e h) (e' h')) :
    Rel ρ owner (@dite _ c inst t e) (@dite _ c' inst' t' e') :=
  dite_rel (γ := Result α) (γ' := Result α) (related := fun a b => Rel ρ owner a b) same ts es

theorem rel_ite {c c' : Prop} {inst : Decidable c} {inst' : Decidable c'} (same : c' = c)
    {t e t' e' : Result α} (ts : c → Rel ρ owner t t') (es : ¬c → Rel ρ owner e e') :
    Rel ρ owner (@ite _ c inst t e) (@ite _ c' inst' t' e') :=
  ite_rel (γ := Result α) (γ' := Result α) (related := fun a b => Rel ρ owner a b) same ts es

/-! ### Pure computations -/

theorem x_pure {v v' : α} (same : v' = Renames.rename ρ v) : XRel ρ (pure v) (pure v') := by subst same; rfl

theorem x_ok {v v' : α} (same : v' = Renames.rename ρ v) : XRel ρ (.ok v) (.ok v') := by subst same; rfl

theorem x_error {e e' : Exception} (same : e' = ρ.exception e) : XRel ρ (.error e : Except Exception α) (.error e') := by
  subst same; rfl

theorem x_throw {e e' : Exception} (same : e' = ρ.exception e) :
    XRel ρ (throw e : Except Exception α) (throw e') := by
  subst same; rfl

theorem x_throw' {e e' : Exception} (same : e' = ρ.exception e) :
    XRel ρ (MonadExceptOf.throw e : Except Exception α) (MonadExceptOf.throw e') := by
  subst same; rfl

theorem x_bind {c c' : Except Exception α} (first : XRel ρ c c') {k k' : α → Except Exception β}
    (rest : ∀ v, XRel ρ (k v) (k' (Renames.rename ρ v))) : XRel ρ (c >>= k) (c' >>= k') := by
  unfold XRel at first; subst first
  cases c with
  | ok v => exact rest v
  | error e => rfl

theorem x_bind' {c c' : Except Exception α} (first : XRel ρ c c') {k k' : α → Except Exception β}
    (rest : ∀ v, XRel ρ (k v) (k' (Renames.rename ρ v))) : XRel ρ (c.bind k) (c'.bind k') := x_bind first rest

/-- A choice of functions, applied: matches whose motive takes the recursive
reference, as well-founded recursion compiles them, choose functions of it. -/
theorem dite_apply {c : Prop} [Decidable c] {α : Sort u} {β : α → Sort v}
    (t : c → (a : α) → β a) (e : ¬c → (a : α) → β a) (a : α) :
    (dite c t e) a = dite c (fun h => t h a) (fun h => e h a) := by
  split <;> rfl

/-- `dite_apply` for `ite`. -/
theorem ite_apply {c : Prop} [Decidable c] {α : Sort u} {β : α → Sort v}
    (t e : (a : α) → β a) (a : α) : (ite c t e) a = ite c (t a) (e a) := by
  split <;> rfl

/-- A bind that passes its equation on, as preprocessing for well-founded
recursion makes binds (`Lynx.Except.bind_wf`). -/
theorem x_bindWith {c c' : Except Exception α} (first : XRel ρ c c')
    {k : (v : α) → c = .ok v → Except Exception β} {k' : (v : α) → c' = .ok v → Except Exception β}
    (rest : ∀ v h h', XRel ρ (k v h) (k' (Renames.rename ρ v) h')) :
    XRel ρ (Lynx.Except.bindWith c k) (Lynx.Except.bindWith c' k') := by
  unfold XRel at first; subst first
  cases c with
  | ok v => exact rest v rfl rfl
  | error e => rfl

/-- Whether a computation exhausts, which renaming keeps, as guards
preprocessed for well-founded recursion branch on (`Lynx.Except.guard_wf`). -/
theorem isExhausted_xrel {c c' : Except Exception α} (first : XRel ρ c c') :
    (Lynx.Except.isExhausted c' = true) = (Lynx.Except.isExhausted c = true) := by
  unfold XRel at first; subst first
  cases c with
  | ok v => rfl
  | error e => cases e <;> rfl

/-- Whether a guard passes, which renaming keeps. -/
theorem guardPassed_xrel {c c' : Except Exception Term} (first : XRel ρ c c') :
    (Lynx.Except.guardPassed c' = true) = (Lynx.Except.guardPassed c = true) := by
  unfold XRel at first; subst first
  cases c with
  | ok v => cases v <;> simp [rex, Renames.rename, Lynx.Except.guardPassed]
  | error e => rfl

theorem x_tryWith {c c' : Except Exception α} (first : XRel ρ c c') {k k' : α → Except Exception β}
    (nexts : ∀ v, XRel ρ (k v) (k' (Renames.rename ρ v))) {h h' : Exception → Except Exception β}
    (handles : ∀ e, XRel ρ (h e) (h' (ρ.exception e))) :
    XRel ρ (Lynx.Except.tryWith c k h) (Lynx.Except.tryWith c' k' h') := by
  unfold XRel at first; subst first
  cases c with
  | ok v => exact nexts v
  | error e =>
    cases e with
    | exhausted => rfl
    | _ => exact handles _

theorem x_guard {c c' : Except Exception Term} (first : XRel ρ c c') {b n b' n' : Unit → Except Exception α}
    (bodies : XRel ρ (b ()) (b' ())) (nexts : XRel ρ (n ()) (n' ())) :
    XRel ρ (Lynx.Except.guard c b n) (Lynx.Except.guard c' b' n') := by
  unfold Lynx.Except.guard
  refine x_tryWith first (fun v => ?_) fun _ => nexts
  cases v with
  | atom name => simp only [Renames.rename, Term.rename_atom]; split <;> assumption
  | _ => simpa [Renames.rename] using nexts

theorem x_fallthrough {body body' : (Unit → Except Exception α) → Except Exception α}
    {next next' : Unit → Except Exception α}
    (bodies : ∀ n n', XRel ρ (n ()) (n' ()) → XRel ρ (body n) (body' n'))
    (nexts : XRel ρ (next ()) (next' ())) : XRel ρ (body next) (body' next') :=
  bodies _ _ nexts

theorem x_dite {c c' : Prop} {inst : Decidable c} {inst' : Decidable c'} (same : c' = c)
    {t : c → Except Exception α} {e : ¬c → Except Exception α} {t' : c' → Except Exception α}
    {e' : ¬c' → Except Exception α}
    (ts : ∀ h h', XRel ρ (t h) (t' h')) (es : ∀ h h', XRel ρ (e h) (e' h')) :
    XRel ρ (@dite _ c inst t e) (@dite _ c' inst' t' e') :=
  dite_rel (γ := Except Exception α) (γ' := Except Exception α) (related := fun a b => XRel ρ a b) same ts es

theorem x_ite {c c' : Prop} {inst : Decidable c} {inst' : Decidable c'} (same : c' = c)
    {t e t' e' : Except Exception α} (ts : c → XRel ρ t t') (es : ¬c → XRel ρ e e') :
    XRel ρ (@ite _ c inst t e) (@ite _ c' inst' t' e') :=
  ite_rel (γ := Except Exception α) (γ' := Except Exception α) (related := fun a b => XRel ρ a b) same ts es

/-- A choice on a value renaming leaves alone, as the result of float arithmetic. -/
theorem x_option_elim {γ : Type} {o : Option γ} {e e' : Except Exception α} {f f' : γ → Except Exception α}
    (nones : XRel ρ e e') (somes : ∀ a, XRel ρ (f a) (f' a)) : XRel ρ (o.elim e f) (o.elim e' f') := by
  cases o with
  | none => exact nones
  | some a => exact somes a

/-! ### Computed values -/

theorem t_option_bind {c c' : Option α} (first : TRel ρ c c') {k k' : α → Option β}
    (rest : ∀ v, TRel ρ (k v) (k' (Renames.rename ρ v))) : TRel ρ (c >>= k) (c' >>= k') := by
  unfold TRel at first; subst first
  cases c with
  | none => rfl
  | some v => exact rest v

theorem t_option_bind' {c c' : Option α} (first : TRel ρ c c') {k k' : α → Option β}
    (rest : ∀ v, TRel ρ (k v) (k' (Renames.rename ρ v))) : TRel ρ (c.bind k) (c'.bind k') :=
  t_option_bind first rest

theorem t_some {v v' : α} (same : TRel ρ v v') : TRel ρ (some v) (some v') := by
  unfold TRel at same; subst same; rfl

theorem t_option_pure {v v' : α} (same : TRel ρ v v') : TRel ρ (pure v : Option α) (pure v') := by
  unfold TRel at same; subst same; rfl

theorem t_dite {c c' : Prop} {inst : Decidable c} {inst' : Decidable c'} (same : c' = c)
    {t : c → α} {e : ¬c → α} {t' : c' → α} {e' : ¬c' → α}
    (ts : ∀ h h', TRel ρ (t h) (t' h')) (es : ∀ h h', TRel ρ (e h) (e' h')) :
    TRel ρ (@dite _ c inst t e) (@dite _ c' inst' t' e') :=
  dite_rel (γ := α) (γ' := α) (related := fun a b => TRel ρ a b) same ts es

theorem t_ite {c c' : Prop} {inst : Decidable c} {inst' : Decidable c'} (same : c' = c)
    {t e t' e' : α} (ts : c → TRel ρ t t') (es : ¬c → TRel ρ e e') :
    TRel ρ (@ite _ c inst t e) (@ite _ c' inst' t' e') :=
  ite_rel (γ := α) (γ' := α) (related := fun a b => TRel ρ a b) same ts es

private theorem toExceptRead_related {β β' : Type} {related : β → β' → Prop} {c : Result β} {c' : Result β'}
    (relates : ResultRenamed ρ owner related c c') {env : Environment} (fits : ρ.EnvFits owner env)
    (readOnly : c.IsReadOnly) (readOnly' : c'.IsReadOnly) :
    ExceptRenamed ρ related (c.toExceptRead env readOnly) (c'.toExceptRead (ρ.envOf owner env) readOnly') := by
  induction relates generalizing env with
  | ok same => exact .ok same
  | error exception => exact .error exception
  | get _ ih => exact ih env fits fits (readOnly env) (readOnly' _)
  | _ => exact absurd readOnly id

/-- A read-only computation's result, as a receive's guard reads it in the
renamed process. -/
theorem _root_.Lynx.Result.toExceptRead.equivariant {c c' : Result α} (related : Rel ρ owner c c')
    {env : Environment} (fits : ρ.EnvFits owner env) (readOnly : c.IsReadOnly) (readOnly' : c'.IsReadOnly) :
    c'.toExceptRead (ρ.envOf owner env) readOnly' = rex ρ (c.toExceptRead env readOnly) := by
  have relates := toExceptRead_related related fits readOnly readOnly'
  generalize c.toExceptRead env readOnly = x at relates
  generalize c'.toExceptRead (ρ.envOf owner env) readOnly' = x' at relates
  cases relates with
  | ok same => subst same; rfl
  | error exception => rfl

/-! ### Exceptions -/

theorem classTerm_rename (exception : Exception) :
    (ρ.exception exception).classTerm = exception.classTerm.rename ρ := by
  cases exception <;> rfl

theorem withReason_rename (exception : Exception) (reason : Term) :
    (ρ.exception exception).withReason (reason.rename ρ) = ρ.exception (exception.withReason reason) := by
  cases exception <;> rfl

theorem reason_rename (exception : Exception) :
    (ρ.exception exception).reason = exception.reason.rename ρ := by
  cases exception <;> rfl

/-! ### Terms without names -/

open Lynx.Term.Marked in
mutual
/-- Renaming leaves a term without pids or references as it is. -/
theorem rename_of_unnamed : ∀ {term : Term}, hasPidOrRef term = false → term.rename ρ = term
  | .reference ..,  h | .pid _, h => by simp [hasPidOrRef] at h
  | .function _ _ _ _ ⟨captures⟩, h => by
    simp only [hasPidOrRef] at h
    simp [Term.rename_function, renameList_of_unnamed h]
  | .tuple ⟨elements⟩, h => by
    simp only [hasPidOrRef] at h
    simp [Term.rename_tuple, renameList_of_unnamed h]
  | .map entries, h => by
    simp only [hasPidOrRef] at h
    simp [Term.rename_map, renameEntries_of_unnamed h]
  | .cons head tail, h => by
    simp only [hasPidOrRef, Bool.or_eq_false_iff] at h
    simp [Term.rename_cons, rename_of_unnamed h.1, rename_of_unnamed h.2]
  | .integer _, _ | .float _, _ | .atom _, _ | .nil, _ | .bitstring .., _ => by simp

theorem renameList_of_unnamed : ∀ {terms : List Term}, hasPidOrRefList terms = false → Term.renameList ρ terms = terms
  | [], _ => rfl
  | term :: rest, h => by
    simp only [hasPidOrRefList, Bool.or_eq_false_iff] at h
    simp [rename_of_unnamed h.1, renameList_of_unnamed h.2]

theorem renameEntries_of_unnamed : ∀ {entries : List (Term × Term)},
    hasPidOrRefEntries entries = false → Term.renameEntries ρ entries = entries
  | [], _ => rfl
  | (key, value) :: rest, h => by
    simp only [hasPidOrRefEntries, Bool.or_eq_false_iff] at h
    simp [rename_of_unnamed h.1.1, rename_of_unnamed h.1.2, renameEntries_of_unnamed h.2]
end

open Lynx.Term.Marked in
mutual
/-- Renaming keeps whether a term holds pids or references. -/
theorem hasPidOrRef_rename : ∀ term : Term, hasPidOrRef (term.rename ρ) = hasPidOrRef term
  | .reference .. | .pid _ => by simp [hasPidOrRef]
  | .function _ _ _ _ ⟨captures⟩ => by simp [hasPidOrRef, hasPidOrRefList_rename captures]
  | .tuple ⟨elements⟩ => by simp [hasPidOrRef, hasPidOrRefList_rename elements]
  | .map entries => by simp [hasPidOrRef, hasPidOrRefEntries_rename entries]
  | .cons head tail => by simp [hasPidOrRef, hasPidOrRef_rename head, hasPidOrRef_rename tail]
  | .integer _ | .float _ | .atom _ | .nil | .bitstring .. => by simp [hasPidOrRef]

theorem hasPidOrRefList_rename : ∀ terms : List Term,
    hasPidOrRefList (Term.renameList ρ terms) = hasPidOrRefList terms
  | [] => rfl
  | term :: rest => by simp [hasPidOrRefList, hasPidOrRef_rename term, hasPidOrRefList_rename rest]

theorem hasPidOrRefEntries_rename : ∀ entries : List (Term × Term),
    hasPidOrRefEntries (Term.renameEntries ρ entries) = hasPidOrRefEntries entries
  | [] => rfl
  | (key, value) :: rest => by
    simp [hasPidOrRefEntries, hasPidOrRef_rename key, hasPidOrRef_rename value, hasPidOrRefEntries_rename rest]
end

/-- Built-ins on terms without names: when the arguments hold none, they are
their own renamings, and the result too when the built-in creates no names. -/
theorem unobserved_rel {terms terms' : List Term} (same : terms' = terms.map (Term.rename ρ))
    {next next' : Unit → Except Exception Term}
    (clean : terms.any Term.Marked.hasPidOrRef = false → XRel ρ (next ()) (next' ())) :
    XRel ρ (Term.Marked.unobserved terms next) (Term.Marked.unobserved terms' next') := by
  subst same
  have any : (terms.map (Term.rename ρ)).any Term.Marked.hasPidOrRef = terms.any Term.Marked.hasPidOrRef := by
    simp only [List.any_map, Function.comp_def, hasPidOrRef_rename]
  cases h : terms.any Term.Marked.hasPidOrRef with
  | true =>
    rw [Term.Marked.unobserved_of_any h, Term.Marked.unobserved_of_any (any.trans h)]
    rfl
  | false =>
    rw [Term.Marked.unobserved_of_not h, Term.Marked.unobserved_of_not (any.trans h)]
    exact clean h

/-! ### Maps and lists

Renaming keeps what lookups find, as keys are compared for equality only. The
tactic rewrites renamed conditions and values with these lemmas
(`Lynx.Equivariance.lemmas`). -/

theorem find?_renameEntries (key : Term) (entries : List (Term × Term)) :
    (Term.renameEntries ρ entries).find? (fun entry => Term.equalExact (Term.fuel (key.rename ρ) entry.1) (key.rename ρ) entry.1) =
      (entries.find? fun entry => Term.equalExact (Term.fuel key entry.1) key entry.1).map
        (fun entry => (entry.1.rename ρ, entry.2.rename ρ)) := by
  simp only [Term.renameEntries_eq, List.find?_map, Function.comp_def, Term.fuel_rename, Term.equalExact_rename]

theorem filter_renameEntries (key : Term) (entries : List (Term × Term)) :
    (Term.renameEntries ρ entries).filter (fun entry => !Term.equalExact (Term.fuel (key.rename ρ) entry.1) (key.rename ρ) entry.1) =
      Term.renameEntries ρ (entries.filter fun entry => !Term.equalExact (Term.fuel key entry.1) key entry.1) := by
  simp only [Term.renameEntries_eq, List.filter_map, Function.comp_def, Term.fuel_rename, Term.equalExact_rename]

theorem mapLookup_rename (entries : List (Term × Term)) (key : Term) :
    Term.mapLookup (Term.renameEntries ρ entries) (key.rename ρ) = (Term.mapLookup entries key).map (Term.rename ρ) := by
  simp only [Term.mapLookup, find?_renameEntries, Option.map_map, Function.comp_def]

@[simp] theorem getElem?_renameList (terms : List Term) (index : Nat) :
    (Term.renameList ρ terms)[index]? = terms[index]?.map (Term.rename ρ) := by
  simp [Term.renameList_eq]

@[simp] theorem getElem?_renameArray (terms : Array Term) (index : Nat) :
    (renameArray ρ terms)[index]? = terms[index]?.map (Term.rename ρ) := by
  simp [renameArray, Term.renameList_eq]

@[simp] theorem map_ite_none {α β : Type} (f : α → β) (condition : Prop) [Decidable condition] (value : Option α) :
    (if condition then value else none).map f = if condition then value.map f else none := by
  split <;> rfl

/-- The renamed environment's own pid. -/
theorem envOf_currentPid (owner : PID) (env : Environment) :
    (ρ.envOf owner env).currentPid = ρ.name env.currentPid := rfl

/-- Choosing from renamed values. -/
theorem request_choose (domain : List Term) :
    ρ.request (.choose domain) = .choose (Term.renameList ρ domain) := by
  simp [Renaming.request, Term.renameList_eq]

/-- A binding a lookup finds, by an exactly equal key. -/
theorem mapLookup_some {entries : List (Term × Term)} {key value : Term}
    (found : Term.mapLookup entries key = some value) :
    ∃ entry ∈ entries, Term.compareExact (Term.fuel key entry.1) key entry.1 = .eq ∧ entry.2 = value := by
  simp only [Term.mapLookup, Option.map_eq_some_iff] at found
  obtain ⟨entry, hit, rfl⟩ := found
  have equal := List.find?_some hit
  exact ⟨entry, List.mem_of_find?_eq_some hit, (Term.equalExact_iff _ _ _).mp equal, rfl⟩

/-- Whether every enumerated binding satisfies a predicate comparing keys for
exact equality only: whether every binding lookups find does. -/
theorem all_mapEntries_iff {entries : List (Term × Term)} {p : Term × Term → Bool}
    (respects : ∀ a b value, Term.compareExact (Term.fuel a b) a b = .eq → p (a, value) = p (b, value)) :
    (Term.mapEntries entries).all p = true ↔
      ∀ entry ∈ entries, Term.mapLookup entries entry.1 = some entry.2 → p entry = true := by
  simp only [List.all_eq_true]
  constructor
  · intro all ⟨key, value⟩ _ found
    rw [← Term.mapLookup_mapEntries] at found
    obtain ⟨⟨key', value'⟩, member, same, rfl⟩ := mapLookup_some found
    rw [respects key key' value' same]
    exact all _ member
  · intro all entry member
    exact all entry (Term.mem_of_mem_mapEntries member) (Term.mapLookup_of_mem_mapEntries member)

/-- Predicates over a map's bindings that compare keys for exact equality, and
read the renamed bindings as the originals, hold of all of them alike. -/
theorem all_mapEntries_rename (entries : List (Term × Term)) {p p' : Term × Term → Bool}
    (respects : ∀ a b value, Term.compareExact (Term.fuel a b) a b = .eq → p (a, value) = p (b, value))
    (respects' : ∀ a b value, Term.compareExact (Term.fuel a b) a b = .eq → p' (a, value) = p' (b, value))
    (renamed : ∀ key value, p' (key.rename ρ, value.rename ρ) = p (key, value)) :
    (Term.mapEntries (Term.renameEntries ρ entries)).all p' = (Term.mapEntries entries).all p := by
  apply Bool.eq_iff_iff.mpr
  rw [all_mapEntries_iff respects', all_mapEntries_iff respects]
  have lookup := fun key => mapLookup_rename (ρ := ρ) entries key
  rw [Term.renameEntries_eq] at lookup ⊢
  simp only [List.forall_mem_map, lookup, Option.map_eq_some_iff, Term.rename_inj, exists_eq_right, renamed]

/-- Looking up an atom, which renaming keeps. -/
theorem mapLookup_rename_atom (entries : List (Term × Term)) (key : String) :
    Term.mapLookup (Term.renameEntries ρ entries) (.atom key) =
      (Term.mapLookup entries (.atom key)).map (Term.rename ρ) := by
  simpa using mapLookup_rename (ρ := ρ) entries (.atom key)

theorem mapPut_rename (key value : Term) : ∀ entries : List (Term × Term),
    Term.mapPut (key.rename ρ) (value.rename ρ) (Term.renameEntries ρ entries) =
      Term.renameEntries ρ (Term.mapPut key value entries)
  | [] => rfl
  | (key', value') :: rest => by
    simp only [Term.renameEntries_cons, Term.mapPut, Term.fuel_rename, Term.equalExact_rename]
    split <;> simp [mapPut_rename key value rest]

theorem mapPutAll_rename : ∀ (entries pairs : List (Term × Term)),
    Term.mapPutAll (Term.renameEntries ρ entries) (Term.renameEntries ρ pairs) =
      Term.renameEntries ρ (Term.mapPutAll entries pairs)
  | entries, [] => rfl
  | entries, (key, value) :: rest => by
    simp only [Term.mapPutAll, Term.renameEntries_cons, List.foldl_cons]
    rw [mapPut_rename]
    exact mapPutAll_rename _ rest

theorem renameEntries_reverse (entries : List (Term × Term)) :
    (Term.renameEntries ρ entries).reverse = Term.renameEntries ρ entries.reverse := by
  simp [Term.renameEntries_eq, List.map_reverse]

/-- Looking up renamed keys finds the renamed values. -/
private theorem mapM_rename {lookup lookup' : Term → Option Term}
    (renamed : ∀ key, lookup' (key.rename ρ) = (lookup key).map (Term.rename ρ)) :
    ∀ keys : List Term, (Term.renameList ρ keys).mapM lookup' = (keys.mapM lookup).map (Term.renameList ρ)
  | [] => rfl
  | key :: rest => by
    simp only [Term.renameList_cons, List.mapM_cons, renamed key, mapM_rename renamed rest]
    cases lookup key <;> cases rest.mapM lookup <;> rfl

theorem getMapKeys_rename (keys : List Term) (input : Term) :
    Term.getMapKeys (Term.renameList ρ keys) (input.rename ρ) = Term.renameList ρ (Term.getMapKeys keys input) := by
  cases input with
  | map entries =>
    simp only [Term.getMapKeys, Term.rename_map]
    rw [mapM_rename (lookup := fun key => (entries.find? fun entry =>
        Term.equalExact (Term.fuel key entry.1) key entry.1).map Prod.snd)
      (fun key => by simp only [find?_renameEntries, Option.map_map]; rfl)]
    cases keys.mapM (fun key => (entries.find? fun entry => Term.equalExact (Term.fuel key entry.1) key entry.1).map
      Prod.snd) <;> rfl
  | tuple elements => rcases elements with ⟨⟩; simp [Term.getMapKeys, Term.rename_tuple]
  | function _ _ _ _ captures => rcases captures with ⟨⟩; simp [Term.getMapKeys, Term.rename_function]
  | _ => simp [Term.getMapKeys]

theorem isMember_rename (value : Term) : ∀ terms : List Term,
    Term.isMember (value.rename ρ) (Term.renameList ρ terms) = Term.isMember value terms
  | [] => rfl
  | candidate :: rest => by
    simp only [Term.renameList_cons, Term.isMember, Term.fuel_rename, Term.equalExact_rename, isMember_rename value rest]

/-- Copies of a term, renamed, are copies of the renamed term. -/
@[simp] theorem renameList_replicate (n : Nat) (term : Term) :
    Term.renameList ρ (List.replicate n term) = List.replicate n (term.rename ρ) := by
  simp [Term.renameList_eq]

/-- Setting an element and renaming commute. -/
@[simp] theorem renameList_set (terms : List Term) (index : Nat) (term : Term) :
    Term.renameList ρ (terms.set index term) = (Term.renameList ρ terms).set index (term.rename ρ) := by
  simp [Term.renameList_eq, List.map_set]

/-- Erasing an element and renaming commute. -/
@[simp] theorem renameList_eraseIdx (terms : List Term) (index : Nat) :
    Term.renameList ρ (terms.eraseIdx index) = (Term.renameList ρ terms).eraseIdx index := by
  induction terms generalizing index with
  | nil => rfl
  | cons head tail ih => cases index <;> simp [Term.renameList_cons, ih]

@[simp] theorem length_renameList (terms : List Term) : (Term.renameList ρ terms).length = terms.length := by
  simp [Term.renameList_eq]

theorem list_rename (terms : List Term) : Term.list (Term.renameList ρ terms) = (Term.list terms).rename ρ := by
  rw [Term.renameList_eq, ρ.list_map_rename]

theorem properList?_rename : ∀ term : Term,
    Term.properList? (term.rename ρ) = (Term.properList? term).map (Term.renameList ρ)
  | .nil => rfl
  | .cons head tail => by simp [Term.properList?, properList?_rename tail, Option.map_map, Function.comp_def]
  | .tuple ⟨_⟩ => by simp [Term.properList?]
  | .function _ _ _ _ ⟨_⟩ => by simp [Term.properList?]
  | .map _ => by simp [Term.properList?]
  | .reference .. | .pid _ | .integer _ | .float _ | .atom _ | .bitstring .. => by simp [Term.properList?]

/-! ### Helpers translated code calls, by name -/

theorem _root_.Lynx.Term.getMapKeys.equivariant (ρ : Renaming) (keys : List Term) (input : Term) :
    Term.getMapKeys (Term.renameList ρ keys) (input.rename ρ) = Term.renameList ρ (Term.getMapKeys keys input) :=
  getMapKeys_rename keys input

theorem _root_.Lynx.Term.list.equivariant (ρ : Renaming) (terms : List Term) :
    Term.list (Term.renameList ρ terms) = (Term.list terms).rename ρ :=
  list_rename terms

theorem _root_.Lynx.Term.isMember.equivariant (ρ : Renaming) (value : Term) (terms : List Term) :
    Term.isMember (value.rename ρ) (Term.renameList ρ terms) = (Term.isMember value terms).rename ρ := by
  rw [isMember_rename]
  induction terms with
  | nil => rfl
  | cons candidate rest ih =>
    simp only [Term.isMember]
    split
    · rfl
    · exact ih

theorem _root_.Lynx.Term.mapPutAll.equivariant (ρ : Renaming) (entries pairs : List (Term × Term)) :
    Term.mapPutAll (Term.renameEntries ρ entries) (Term.renameEntries ρ pairs) =
      Term.renameEntries ρ (Term.mapPutAll entries pairs) :=
  mapPutAll_rename entries pairs

theorem _root_.Lynx.Term.mapPut.equivariant (ρ : Renaming) (key value : Term) (entries : List (Term × Term)) :
    Term.mapPut (key.rename ρ) (value.rename ρ) (Term.renameEntries ρ entries) =
      Term.renameEntries ρ (Term.mapPut key value entries) :=
  mapPut_rename key value entries

/-- A cut off function does not return, under any renaming. -/
theorem _root_.Lynx.Except.cutoff.equivariant (ρ : Renaming) (function : String) :
    XRel ρ (Lynx.Except.cutoff function : Except Exception Term) (Lynx.Except.cutoff function) := rfl

/-! ### Options of process built-ins

Options are read by their atoms and shapes, which renaming keeps. -/

theorem demonitorOptions_rename : ∀ options : List Term,
    Term.demonitorOptions (Term.renameList ρ options) = Term.demonitorOptions options
  | [] => rfl
  | head :: rest => by
    have ih := demonitorOptions_rename rest
    cases head with
    | atom name =>
      simp only [Term.renameList_cons, Term.rename_atom]
      by_cases flush : name = "flush"
      · subst flush; simp [Term.demonitorOptions, ih]
      · by_cases info : name = "info"
        · subst info; simp [Term.demonitorOptions, ih]
        · simp [Term.demonitorOptions, flush, info]
    | tuple elements => rcases elements with ⟨⟩; simp [Term.demonitorOptions]
    | function _ _ _ _ captures => rcases captures with ⟨⟩; simp [Term.demonitorOptions]
    | _ => simp [Term.demonitorOptions]

theorem cancelOptions_rename : ∀ (async info : Bool) (options : List Term),
    Term.cancelOptions async info (Term.renameList ρ options) = Term.cancelOptions async info options
  | _, _, [] => rfl
  | async, info, head :: rest => by
    have ih := fun async info => cancelOptions_rename async info rest
    cases head with
    | tuple elements =>
      obtain ⟨list⟩ := elements
      match list with
      | [] => simp [Term.cancelOptions]
      | [_] => simp [Term.cancelOptions]
      | _ :: _ :: _ :: _ => simp [Term.cancelOptions]
      | [key, value] =>
        simp only [Term.renameList_cons, Term.rename_tuple, Term.renameList_nil]
        cases key <;> cases value <;> simp [Term.cancelOptions]
        rename_i key value
        by_cases async : key = "async"
        · subst async
          by_cases yes : value = "true"
          · subst yes; simp [Term.cancelOptions, ih]
          · by_cases no : value = "false"
            · subst no; simp [Term.cancelOptions, ih]
            · simp [Term.cancelOptions, yes, no]
        · by_cases info : key = "info"
          · subst info
            by_cases yes : value = "true"
            · subst yes; simp [Term.cancelOptions, ih]
            · by_cases no : value = "false"
              · subst no; simp [Term.cancelOptions, ih]
              · simp [Term.cancelOptions, yes, no]
          · simp [Term.cancelOptions, async, info]
    | function _ _ _ _ captures => rcases captures with ⟨⟩; simp [Term.cancelOptions]
    | _ => simp [Term.cancelOptions]

theorem timerAbsolute_rename : ∀ (absolute : Bool) (options : List Term),
    Term.timerAbsolute absolute (Term.renameList ρ options) = Term.timerAbsolute absolute options
  | _, [] => rfl
  | absolute, head :: rest => by
    have ih := fun absolute => timerAbsolute_rename absolute rest
    cases head with
    | tuple elements =>
      obtain ⟨list⟩ := elements
      match list with
      | [] => simp [Term.timerAbsolute]
      | [_] => simp [Term.timerAbsolute]
      | _ :: _ :: _ :: _ => simp [Term.timerAbsolute]
      | [key, value] =>
        simp only [Term.renameList_cons, Term.rename_tuple, Term.renameList_nil]
        cases key <;> cases value <;> simp [Term.timerAbsolute]
        rename_i key value
        by_cases abs : key = "abs"
        · subst abs
          by_cases yes : value = "true"
          · subst yes; simp [Term.timerAbsolute, ih]
          · by_cases no : value = "false"
            · subst no; simp [Term.timerAbsolute, ih]
            · simp [Term.timerAbsolute, yes, no]
        · simp [Term.timerAbsolute, abs]
    | function _ _ _ _ captures => rcases captures with ⟨⟩; simp [Term.timerAbsolute]
    | _ => simp [Term.timerAbsolute]

theorem sendOptions_rename : ∀ options : List Term,
    Term.sendOptions (Term.renameList ρ options) = Term.sendOptions options
  | [] => rfl
  | head :: rest => by
    have ih := sendOptions_rename rest
    cases head with
    | atom name =>
      simp only [Term.renameList_cons, Term.rename_atom]
      by_cases a : name = "noconnect"
      · subst a; simp [Term.sendOptions, ih]
      · by_cases b : name = "nosuspend"
        · subst b; simp [Term.sendOptions, ih]
        · by_cases c : name = "priority"
          · subst c; simp [Term.sendOptions, ih]
          · simp [Term.sendOptions, a, b, c]
    | tuple elements => rcases elements with ⟨⟩; simp [Term.sendOptions]
    | function _ _ _ _ captures => rcases captures with ⟨⟩; simp [Term.sendOptions]
    | _ => simp [Term.sendOptions]

/-! ### Dispatchers -/

/-- A dispatcher whose calls are equivariant: function values renamed with
their captures, and renamed arguments, give renamed results, and the dispatchers
it calls further with are equivariant too. -/
inductive _root_.Lynx.Dispatcher.Equivariant (ρ : Renaming) : Dispatcher → Prop
  | intro {dispatcher : Dispatcher}
      (pure : ∀ function arguments,
        XRel ρ (dispatcher.pure function arguments)
          (dispatcher.pure (function.rename ρ) (renameArray ρ arguments)))
      (call : ∀ owner function arguments,
        Rel ρ owner (dispatcher.call function arguments)
          (dispatcher.call (function.rename ρ) (renameArray ρ arguments)))
      (resolve : ∀ module name arity,
        dispatcher.resolve (module.rename ρ) (name.rename ρ) arity =
          (dispatcher.resolve module name arity).map (Term.rename ρ))
      (inner : ∀ next, dispatcher.inner = some next → Lynx.Dispatcher.Equivariant ρ next) :
      Lynx.Dispatcher.Equivariant ρ dispatcher

theorem _root_.Lynx.Dispatcher.Equivariant.inner_of {dispatcher next : Dispatcher}
    (equivariant : dispatcher.Equivariant ρ) (inner : dispatcher.inner = some next) : next.Equivariant ρ := by
  cases equivariant with
  | intro _ _ _ inners => exact inners next inner

theorem _root_.Lynx.Dispatcher.call.equivariant {dispatcher : Dispatcher} (equivariant : dispatcher.Equivariant ρ)
    (owner : PID) (function : Term) (arguments : Array Term) :
    Rel ρ owner (dispatcher.call function arguments)
      (dispatcher.call (function.rename ρ) (renameArray ρ arguments)) := by
  cases equivariant with
  | intro _ call _ _ => exact call owner function arguments

theorem _root_.Lynx.Dispatcher.pure.equivariant {dispatcher : Dispatcher} (equivariant : dispatcher.Equivariant ρ)
    (function : Term) (arguments : Array Term) :
    XRel ρ (dispatcher.pure function arguments) (dispatcher.pure (function.rename ρ) (renameArray ρ arguments)) := by
  cases equivariant with
  | intro pure _ _ _ => exact pure function arguments

theorem _root_.Lynx.Dispatcher.resolve.equivariant {dispatcher : Dispatcher} (equivariant : dispatcher.Equivariant ρ)
    (module name : Term) (arity : Nat) :
    dispatcher.resolve (module.rename ρ) (name.rename ρ) arity = (dispatcher.resolve module name arity).map (Term.rename ρ) := by
  cases equivariant with
  | intro _ _ resolve _ => exact resolve module name arity

/-- A term renames to an atom only if it is that atom. -/
theorem rename_eq_atom (term : Term) (name : String) : term.rename ρ = .atom name ↔ term = .atom name := by
  constructor
  · intro same
    rw [← Term.rename_atom ρ name] at same
    exact Term.rename_injective ρ same
  · intro same; subst same; rfl

/-- A term renames to an integer only if it is that integer. -/
theorem rename_eq_integer (term : Term) (n : Int) : term.rename ρ = .integer n ↔ term = .integer n := by
  constructor
  · intro same
    rw [← Term.rename_integer ρ n] at same
    exact Term.rename_injective ρ same
  · intro same; subst same; rfl

/-- What holds of an option's value, if it has one. Reducing it on a record's
field shows whether a callback is given, and what holds of it. -/
@[expose] def Holds {α : Type u} (option : Option α) (property : α → Prop) : Prop :=
  match option with
  | none => True
  | some value => property value

theorem forall_of_holds {α : Type u} {option : Option α} {property : α → Prop} (holds : Holds option property) :
    ∀ value, option = some value → property value := by
  intro value same; subst same; exact holds

/-- What holds of each value of a list. Reducing it on a record's field shows
the values it gives, and what holds of each. -/
@[expose] def HoldsAll {α : Type u} (values : List α) (property : α → Prop) : Prop :=
  match values with
  | [] => True
  | value :: rest => property value ∧ HoldsAll rest property

theorem forall_mem_of_holdsAll {α : Type u} {values : List α} {property : α → Prop}
    (holds : HoldsAll values property) : ∀ value ∈ values, property value := by
  induction values with
  | nil => intro _ inside; cases inside
  | cons first rest ih =>
    intro value inside
    rcases List.mem_cons.mp inside with rfl | later
    · exact holds.1
    · exact ih holds.2 value later

theorem foldr_cons_rename : ∀ terms : List Term,
    (terms.foldr Term.cons Term.nil).rename ρ = (Term.renameList ρ terms).foldr Term.cons Term.nil
  | [] => rfl
  | term :: rest => by simp [Term.rename_cons, foldr_cons_rename rest]

/-- A table entry related to its renamings: from renamed captured values and
arguments, and with dispatchers related to their renamings, it gives renamed
results. -/
@[expose] def _root_.Lynx.Term.FunEntry.Equivariant (ρ : Renaming) : Term.FunEntry → Prop
  | .pure body => ∀ captures arguments,
      XRel ρ (body captures arguments) (body (renameArray ρ captures) (renameArray ρ arguments))
  | .apply body => ∀ dispatcher : Dispatcher, dispatcher.Equivariant ρ → ∀ captures arguments,
      XRel ρ (body dispatcher captures arguments) (body dispatcher (renameArray ρ captures) (renameArray ρ arguments))
  | .effectful body => ∀ dispatcher : Dispatcher, dispatcher.Equivariant ρ → ∀ owner captures arguments,
      Rel ρ owner (body dispatcher captures arguments)
        (body dispatcher (renameArray ρ captures) (renameArray ρ arguments))

/-- Each entry of a table related to its renamings, entry by entry, so that a
proof follows the table as it unfolds. -/
@[expose] def _root_.Lynx.Term.FunTable.Equivariant (ρ : Renaming) : Term.FunTable → Prop
  | [] => True
  | def_ :: rest => def_.entry.Equivariant ρ ∧ Lynx.Term.FunTable.Equivariant ρ rest

theorem _root_.Lynx.Term.FunTable.Equivariant.mem {table : Term.FunTable} (entries : table.Equivariant ρ) :
    ∀ def_ ∈ table, def_.entry.Equivariant ρ := by
  induction table with
  | nil => intro _ mem; cases mem
  | cons head rest ih =>
    intro def_ mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact entries.1
    · exact ih entries.2 def_ mem

/-- Function values renamed find the same entry, with their captured values
renamed, and fail with the failure renamed. -/
theorem lookup_rename (table : Term.FunTable) (function : Term) (arguments : Array Term) :
    Dispatcher.lookup table (function.rename ρ) (renameArray ρ arguments) =
      match Dispatcher.lookup table function arguments with
      | .ok (entry, captures) => .ok (entry, renameArray ρ captures)
      | .error exception => .error (ρ.exception exception) := by
  cases function with
  | function external module name arity captures =>
    simp only [Term.rename_function, Dispatcher.lookup, renameArray_size]
    split
    · cases Dispatcher.find table module name arity <;>
        simp [Dispatcher.badfun, Renaming.exception, Term.rename_tuple, Term.rename_function]
    · simp [Dispatcher.badarity, Renaming.exception, Term.rename_tuple, Term.rename_function]
      rw [← Array.foldr_toList, foldr_cons_rename]
  | _ => simp [Dispatcher.lookup, Dispatcher.badfun, Renaming.exception, Term.rename_tuple]

/-- The entry a function value finds is one of the table's. -/
theorem entry_of_lookup {table : Term.FunTable} {function : Term} {arguments : Array Term} {entry : Term.FunEntry}
    {captures : Array Term} (found : Dispatcher.lookup table function arguments = .ok (entry, captures)) :
    ∃ def_ ∈ table, def_.entry = entry := by
  unfold Dispatcher.lookup at found
  split at found
  · split at found
    · split at found
      · rename_i found'
        simp only [Except.ok.injEq, Prod.mk.injEq] at found
        obtain ⟨rfl, -⟩ := found
        simp only [Dispatcher.find, Option.map_eq_some_iff] at found'
        obtain ⟨def_, mem, rfl⟩ := found'
        exact ⟨def_, List.mem_of_find?_eq_some mem, rfl⟩
      · cases found
    · cases found
  · cases found

theorem step_equivariant {table : Term.FunTable} (entries : ∀ def_ ∈ table, def_.entry.Equivariant ρ)
    {inner : Option Dispatcher} (inners : ∀ next, inner = some next → next.Equivariant ρ) {histories : Bool} :
    (Dispatcher.step table inner histories).Equivariant ρ := by
  refine .intro (fun function arguments => ?_) (fun owner function arguments => ?_)
    (fun module name arity => ?_) inners
  · simp only [Dispatcher.step, lookup_rename]
    cases found : Dispatcher.lookup table function arguments with
    | error exception => rfl
    | ok result =>
      obtain ⟨entry, captures⟩ := result
      obtain ⟨def_, mem, same⟩ := entry_of_lookup found
      have equivariant := entries def_ mem
      rw [same] at equivariant
      cases entry with
      | pure body => exact equivariant captures arguments
      | apply body =>
        cases inner with
        | none => rfl
        | some inner => exact equivariant inner (inners inner rfl) captures arguments
      | effectful body => rfl
  · simp only [Dispatcher.step, lookup_rename]
    cases found : Dispatcher.lookup table function arguments with
    | error exception => exact .error exception
    | ok result =>
      obtain ⟨entry, captures⟩ := result
      obtain ⟨def_, mem, same⟩ := entry_of_lookup found
      have equivariant := entries def_ mem
      rw [same] at equivariant
      cases entry with
      | pure body => exact rel_ofExcept (equivariant captures arguments)
      | apply body =>
        cases inner with
        | none => exact .error _
        | some inner => exact rel_ofExcept (equivariant inner (inners inner rfl) captures arguments)
      | effectful body =>
        cases inner with
        | none => exact .error _
        | some inner => exact equivariant inner (inners inner rfl) owner captures arguments
  · simp only [Dispatcher.step]
    cases module <;> cases name <;> simp [Dispatcher.named, Term.rename, Term.mapNames]
    split <;> simp [Term.mapNamesList]

theorem _root_.Lynx.Dispatcher.ofTable_equivariant {table : Term.FunTable}
    (entries : table.Equivariant ρ) {histories : Bool} :
    ∀ depth, (Dispatcher.ofTable table depth histories).Equivariant ρ
  | 0 => step_equivariant entries.mem fun _ found => by cases found
  | depth + 1 => step_equivariant entries.mem fun _ found => by
    cases found; exact Dispatcher.ofTable_equivariant entries depth

end Lynx.Concurrent.Equivariant
