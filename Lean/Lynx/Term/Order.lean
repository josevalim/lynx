module

public import Lynx.Term.DataTypes
public import Lynx.Term.Except
public import Init.Internal.Order.Basic
import all Init.Internal.Order.Basic

@[expose] public section

namespace Lynx.Order
open Lean.Order

/-- Public pointwise interface for the function order used by fixed points. -/
theorem rel_pi {ι : Sort u} {β : ι → Sort v} [∀ i, PartialOrder (β i)]
    (left right : ∀ i, β i) :
    PartialOrder.rel left right ↔ ∀ i, PartialOrder.rel (left i) (right i) := Iff.rfl

/-- Public componentwise interface for mutually recursive fixed points. -/
theorem rel_pprod {α : Sort u} {β : Sort v} [PartialOrder α] [PartialOrder β]
    (left right : α ×' β) : PartialOrder.rel left right ↔
      PartialOrder.rel left.1 right.1 ∧ PartialOrder.rel left.2 right.2 := Iff.rfl

private theorem csup_congr {α : Sort u} [CCPO α] {c c' : α → Prop} (same : c = c')
    (hc : chain c) (hc' : chain c') : CCPO.csup hc = CCPO.csup hc' := by
  subst same; rfl

/-- Two least fixed points are related when their functionals preserve an
admissible relation. -/
theorem fix_rel {α : Sort u} [CCPO α] {F G : α → α} (hF : monotone F) (hG : monotone G)
    (R : α → α → Prop) (admissible_R : admissible (fun q : α ×' α => R q.1 q.2))
    (step : ∀ a b, R a b → R (F a) (G b)) : R (fix F hF) (fix G hG) := by
  let H := fun q : α ×' α => (⟨F q.1, G q.2⟩ : α ×' α)
  have hH : monotone H := fun _ _ below => ⟨hF _ _ below.1, hG _ _ below.2⟩
  have related := fix_induct hH (fun q => R q.1 q.2) admissible_R fun q => step q.1 q.2
  have below_le : ∀ p : α ×' α, admissible (· ⊑ p) := fun _ c hc h => csup_le hc h
  have below_le' : ∀ p : α, admissible (· ⊑ p) := fun _ c hc h => csup_le hc h
  have unfold := fix_eq hH
  suffices fix H hH = ⟨fix F hF, fix G hG⟩ by rw [this] at related; exact related
  apply PartialOrder.rel_antisymm
  · apply fix_induct hH _ (below_le _)
    intro q below
    refine PartialOrder.rel_trans (hH _ _ below) ?_
    exact PartialOrder.rel_of_eq (show (⟨F (fix F hF), G (fix G hG)⟩ : α ×' α) = _ by rw [← fix_eq hF, ← fix_eq hG])
  · constructor
    · show fix F hF ⊑ (fix H hH).1
      apply fix_induct hF _ (below_le' _)
      intro a below
      refine PartialOrder.rel_trans (hF _ _ below) (PartialOrder.rel_of_eq ?_)
      exact (congrArg PProd.fst unfold).symm
    · show fix G hG ⊑ (fix H hH).2
      apply fix_induct hG _ (below_le' _)
      intro a below
      refine PartialOrder.rel_trans (hG _ _ below) (PartialOrder.rel_of_eq ?_)
      exact (congrArg PProd.snd unfold).symm

/-- Two functions defined by well-founded recursion, each equal to its
functional applied to itself, are related at an argument and its image under
`rn` when their functionals relate their results from recursive calls so related.
The recursive calls on the original side decrease, by its relation, and the
proofs the renamed side carries for its own are not needed. -/
theorem wfFix_rel {α : Sort u} {β : Sort v} {r r' : α → α → Prop} (wf : WellFounded r)
    (F : ∀ x, (∀ y, r y x → β) → β) (G : ∀ x, (∀ y, r' y x → β) → β)
    (left right : α → β) (unfoldLeft : ∀ x, left x = F x fun y _ => left y)
    (unfoldRight : ∀ x, right x = G x fun y _ => right y) (rn : α → α) (R : β → β → Prop)
    (step : ∀ x (f : ∀ y, r y x → β) (g : ∀ y, r' y (rn x) → β),
      (∀ y (decreasing : r y x) (decreasing' : r' (rn y) (rn x)), R (f y decreasing) (g (rn y) decreasing')) →
        R (F x f) (G (rn x) g)) :
    ∀ x, R (left x) (right (rn x)) := by
  intro x
  induction x using wf.induction with
  | _ x ih =>
    rw [unfoldLeft, unfoldRight]
    exact step x _ _ fun y decreasing _ => ih y decreasing

/-- `wfFix_rel` for `WellFounded.fix`. -/
theorem wellFoundedFix_rel {α : Sort u} {β : Sort v} {r r' : α → α → Prop} (wf : WellFounded r)
    (wf' : WellFounded r') (F : ∀ x, (∀ y, r y x → β) → β) (G : ∀ x, (∀ y, r' y x → β) → β)
    (rn : α → α) (R : β → β → Prop)
    (step : ∀ x (f : ∀ y, r y x → β) (g : ∀ y, r' y (rn x) → β),
      (∀ y (decreasing : r y x) (decreasing' : r' (rn y) (rn x)), R (f y decreasing) (g (rn y) decreasing')) →
        R (F x f) (G (rn x) g)) :
    ∀ x, R (wf.fix (C := fun _ => β) F x) (wf'.fix (C := fun _ => β) G (rn x)) :=
  wfFix_rel wf F G _ _ (wf.fix_eq F) (wf'.fix_eq G) rn R step

/-- `wfFix_rel` for `WellFounded.Nat.fix`, which recursion on a measure in `Nat` uses. -/
theorem natFix_rel {α : Sort u} {β : Sort v} (h h' : α → Nat)
    (F : ∀ x, (∀ y, InvImage (· < ·) h y x → β) → β) (G : ∀ x, (∀ y, InvImage (· < ·) h' y x → β) → β)
    (rn : α → α) (R : β → β → Prop)
    (step : ∀ x (f : ∀ y, InvImage (· < ·) h y x → β) (g : ∀ y, InvImage (· < ·) h' y (rn x) → β),
      (∀ y (decreasing : InvImage (· < ·) h y x) (decreasing' : InvImage (· < ·) h' (rn y) (rn x)),
        R (f y decreasing) (g (rn y) decreasing')) →
        R (F x f) (G (rn x) g)) :
    ∀ x, R (WellFounded.Nat.fix (motive := fun _ => β) h F x)
      (WellFounded.Nat.fix (motive := fun _ => β) h' G (rn x)) :=
  wfFix_rel (InvImage.wf h Nat.lt_wfRel.wf) F G _ _ (WellFounded.Nat.fix_eq h F)
    (WellFounded.Nat.fix_eq h' G) rn R step

/-- A relation between functions that holds of their values at each argument
and its image under `r` is admissible when the relation on values is. -/
theorem admissible_pair_pi {X : Sort u} {β : Sort v} [CCPO β] (r : X → X) (Q : β → β → Prop)
    (admissible_Q : admissible (fun q : β ×' β => Q q.1 q.2)) :
    admissible (fun q : (X → β) ×' (X → β) => ∀ x, Q (q.1 x) (q.2 (r x))) := by
  intro c hc h x
  rw [← prod_csup_eq]
  dsimp only [prod_csup]
  rw [← fun_csup_eq, ← fun_csup_eq]
  unfold fun_csup
  let d : β ×' β → Prop := fun p => ∃ q, c q ∧ p = ⟨q.1 x, q.2 (r x)⟩
  have hd : chain d := by
    rintro _ _ ⟨q, hq, rfl⟩ ⟨q', hq', rfl⟩
    rcases hc q q' hq hq' with below | below
    · exact .inl ⟨below.1 x, below.2 (r x)⟩
    · exact .inr ⟨below.1 x, below.2 (r x)⟩
  have related := admissible_Q d hd (by rintro _ ⟨q, hq, rfl⟩; exact h q hq x)
  rw [← prod_csup_eq] at related
  dsimp only [prod_csup] at related
  have fst : PProd.chain.fst d = fun y => ∃ f, PProd.chain.fst c f ∧ f x = y := by
    funext y
    apply propext
    constructor
    · rintro ⟨a, q, hq, same⟩
      cases same
      exact ⟨q.1, ⟨q.2, hq⟩, rfl⟩
    · rintro ⟨g, ⟨a, hq⟩, rfl⟩
      exact ⟨a (r x), ⟨g, a⟩, hq, rfl⟩
  have snd : PProd.chain.snd d = fun y => ∃ f, PProd.chain.snd c f ∧ f (r x) = y := by
    funext y
    apply propext
    constructor
    · rintro ⟨a, q, hq, same⟩
      cases same
      exact ⟨q.2, ⟨q.1, hq⟩, rfl⟩
    · rintro ⟨g, ⟨a, hq⟩, rfl⟩
      exact ⟨a x, ⟨a, g⟩, hq, rfl⟩
  rwa [csup_congr fst _ (chain_apply (PProd.chain.chain_fst hc) x),
    csup_congr snd _ (chain_apply (PProd.chain.chain_snd hc) (r x))] at related

end Lynx.Order

namespace Lynx.Result
open Lean.Order

/-- Partial computations approximate a result by not returning, or return it
exactly. An explicit bottom makes recursive calls under a bind usable in fixed points. -/
noncomputable instance resultCCPO : CCPO (Result α) :=
  inferInstanceAs (CCPO (FlatOrder (Result.error .exhausted : Result α)))

/-- Postconditions on successful returns hold vacuously at the bottom. -/
theorem admissible_success (post : α → Prop) :
    admissible (fun computation : Result α => ∀ value, computation = .ok value → post value) := by
  apply admissible_flatOrder
  change ∀ value, (Result.error .exhausted : Result α) = .ok value → post value
  simp

theorem bind_mono_left {left right : Result α} (next : α → Result β)
    (below : PartialOrder.rel left right) :
    PartialOrder.rel (left >>= next) (right >>= next) := by
  change FlatOrder.rel left right at below
  cases below with
  | bot => exact FlatOrder.rel.bot
  | refl => exact FlatOrder.rel.refl

theorem bind_mono_pure (computation : Result α) (pure : IsPure computation)
    {left right : α → Result β} (below : ∀ value, PartialOrder.rel (left value) (right value)) :
    PartialOrder.rel (computation >>= left) (computation >>= right) := by
  cases computation <;> simp [IsPure] at pure
  · exact below _
  · exact PartialOrder.rel_refl

theorem tryWith_mono_pure (computation : Result α) (pure : IsPure computation)
    {left right : α → Result β} {leftError rightError : Exception → Result β}
    (below : ∀ value, PartialOrder.rel (left value) (right value))
    (errors : ∀ exception, PartialOrder.rel (leftError exception) (rightError exception)) :
    PartialOrder.rel (tryWith computation left leftError) (tryWith computation right rightError) := by
  cases computation <;> simp [IsPure] at pure
  · simpa using below _
  · rename_i exception
    cases exception
    case exhausted => exact PartialOrder.rel_refl
    all_goals simpa using errors _

theorem bind_eq_ok (computation : Result α) (next : α → Result β) (value : β) :
    (computation >>= next) = .ok value ↔
      ∃ input, computation = .ok input ∧ next input = .ok value := by
  cases computation <;> simp

end Lynx.Result

namespace Lynx.Except
open Lean.Order

/-! Pure computations approximate a result by not returning, or return it
exactly. Handlers propagate `exhausted`, so every combinator is monotone and
`partial_fixpoint` proves monotonicity of translated bodies itself. -/

instance instPartialOrder : PartialOrder (Except Exception α) :=
  inferInstanceAs (PartialOrder (FlatOrder (.error .exhausted : Except Exception α)))

noncomputable instance instCCPO : CCPO (Except Exception α) :=
  inferInstanceAs (CCPO (FlatOrder (.error .exhausted : Except Exception α)))

instance : MonoBind (Except Exception) where
  bind_mono_left below := by
    change FlatOrder.rel _ _ at below
    cases below
    · exact FlatOrder.rel.bot
    · exact FlatOrder.rel.refl
  bind_mono_right := by
    intro _ _ computation _ _ below
    cases computation
    · exact FlatOrder.rel.refl
    · exact below _

/-- Fixed-point induction can establish any property that holds when the
computation does not return. -/
theorem admissible_of_bottom (property : Except Exception α → Prop)
    (bottom : property (.error .exhausted)) : admissible property :=
  admissible_flatOrder (b := (.error .exhausted : Except Exception α)) property bottom

/-- Postconditions on successful returns hold vacuously at the bottom. -/
theorem admissible_success (post : α → Prop) :
    admissible (fun computation : Except Exception α =>
      ∀ value, computation = .ok value → post value) :=
  admissible_of_bottom _ (by simp)

/-! Postconditions on every successful return of a function, for its fixed-point
induction principle. The motive of `f.fixpoint_induct` for a translated function
`f` of `n` arguments has the shape of `admissible_returnsN`:

    apply f.fixpoint_induct (motive := fun f => ∀ a₁ … aₙ v, f a₁ … aₙ = .ok v → post a₁ … aₙ v)
    · exact Lynx.Except.admissible_returnsN _
-/

theorem admissible_returns1 (post : α₁ → β → Prop) :
    admissible (fun f : α₁ → Except Exception β =>
      ∀ a₁ v, f a₁ = .ok v → post a₁ v) :=
  admissible_pi_apply (fun a₁ (g : Except Exception β) => ∀ v, g = .ok v → post a₁ v)
    fun a₁ => admissible_success (post a₁)

theorem admissible_returns2 (post : α₁ → α₂ → β → Prop) :
    admissible (fun f : α₁ → α₂ → Except Exception β =>
      ∀ a₁ a₂ v, f a₁ a₂ = .ok v → post a₁ a₂ v) :=
  admissible_pi_apply
    (fun a₁ (g : α₂ → Except Exception β) => ∀ a₂ v, g a₂ = .ok v → post a₁ a₂ v)
    fun a₁ => admissible_returns1 (post a₁)

theorem admissible_returns3 (post : α₁ → α₂ → α₃ → β → Prop) :
    admissible (fun f : α₁ → α₂ → α₃ → Except Exception β =>
      ∀ a₁ a₂ a₃ v, f a₁ a₂ a₃ = .ok v → post a₁ a₂ a₃ v) :=
  admissible_pi_apply
    (fun a₁ (g : α₂ → α₃ → Except Exception β) => ∀ a₂ a₃ v, g a₂ a₃ = .ok v → post a₁ a₂ a₃ v)
    fun a₁ => admissible_returns2 (post a₁)

theorem admissible_returns4 (post : α₁ → α₂ → α₃ → α₄ → β → Prop) :
    admissible (fun f : α₁ → α₂ → α₃ → α₄ → Except Exception β =>
      ∀ a₁ a₂ a₃ a₄ v, f a₁ a₂ a₃ a₄ = .ok v → post a₁ a₂ a₃ a₄ v) :=
  admissible_pi_apply
    (fun a₁ (g : α₂ → α₃ → α₄ → Except Exception β) =>
      ∀ a₂ a₃ a₄ v, g a₂ a₃ a₄ = .ok v → post a₁ a₂ a₃ a₄ v)
    fun a₁ => admissible_returns3 (post a₁)

theorem admissible_returns5 (post : α₁ → α₂ → α₃ → α₄ → α₅ → β → Prop) :
    admissible (fun f : α₁ → α₂ → α₃ → α₄ → α₅ → Except Exception β =>
      ∀ a₁ a₂ a₃ a₄ a₅ v, f a₁ a₂ a₃ a₄ a₅ = .ok v → post a₁ a₂ a₃ a₄ a₅ v) :=
  admissible_pi_apply
    (fun a₁ (g : α₂ → α₃ → α₄ → α₅ → Except Exception β) =>
      ∀ a₂ a₃ a₄ a₅ v, g a₂ a₃ a₄ a₅ = .ok v → post a₁ a₂ a₃ a₄ a₅ v)
    fun a₁ => admissible_returns4 (post a₁)

theorem admissible_returns6 (post : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → β → Prop) :
    admissible (fun f : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → Except Exception β =>
      ∀ a₁ a₂ a₃ a₄ a₅ a₆ v, f a₁ a₂ a₃ a₄ a₅ a₆ = .ok v → post a₁ a₂ a₃ a₄ a₅ a₆ v) :=
  admissible_pi_apply
    (fun a₁ (g : α₂ → α₃ → α₄ → α₅ → α₆ → Except Exception β) =>
      ∀ a₂ a₃ a₄ a₅ a₆ v, g a₂ a₃ a₄ a₅ a₆ = .ok v → post a₁ a₂ a₃ a₄ a₅ a₆ v)
    fun a₁ => admissible_returns5 (post a₁)

-- Deeper function types need a larger instance search for their order.
set_option synthInstance.maxSize 2048 in
theorem admissible_returns7 (post : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → β → Prop) :
    admissible (fun f : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → Except Exception β =>
      ∀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ v, f a₁ a₂ a₃ a₄ a₅ a₆ a₇ = .ok v → post a₁ a₂ a₃ a₄ a₅ a₆ a₇ v) :=
  admissible_pi_apply
    (fun a₁ (g : α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → Except Exception β) =>
      ∀ a₂ a₃ a₄ a₅ a₆ a₇ v, g a₂ a₃ a₄ a₅ a₆ a₇ = .ok v → post a₁ a₂ a₃ a₄ a₅ a₆ a₇ v)
    fun a₁ => admissible_returns6 (post a₁)

set_option synthInstance.maxSize 2048 in
theorem admissible_returns8 (post : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → α₈ → β → Prop) :
    admissible (fun f : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → α₈ → Except Exception β =>
      ∀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ v,
        f a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ = .ok v → post a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ v) :=
  admissible_pi_apply
    (fun a₁ (g : α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → α₈ → Except Exception β) =>
      ∀ a₂ a₃ a₄ a₅ a₆ a₇ a₈ v, g a₂ a₃ a₄ a₅ a₆ a₇ a₈ = .ok v → post a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ v)
    fun a₁ => admissible_returns7 (post a₁)

/-- A computation below another either does not return or equals it. -/
private theorem rel_cases {left right : Except Exception α} (below : left ⊑ right) :
    left = .error .exhausted ∨ left = right := by
  change FlatOrder.rel _ _ at below
  cases below
  · exact .inl rfl
  · exact .inr rfl

private theorem bot_rel (computation : Except Exception α) :
    (.error .exhausted : Except Exception α) ⊑ computation := FlatOrder.rel.bot

/-- The graph of a map that keeps exactly the computations that do not return,
as renaming does, is admissible. -/
theorem admissible_graph (r : Except Exception α → Except Exception β)
    (bottom : r (.error .exhausted) = .error .exhausted)
    (reflects : ∀ x, r x = .error .exhausted → x = .error .exhausted) :
    admissible (fun q : Except Exception α ×' Except Exception β => q.2 = r q.1) := by
  intro c hc h
  rw [← prod_csup_eq]
  dsimp only [prod_csup]
  by_cases returns : ∃ a b, c ⟨a, b⟩ ∧ a ≠ .error .exhausted
  · obtain ⟨a, b, hab, ne⟩ := returns
    have same : b = r a := h _ hab
    rcases rel_cases (le_csup (PProd.chain.chain_fst hc) ⟨b, hab⟩) with bot | first
    · exact absurd bot ne
    rcases rel_cases (le_csup (PProd.chain.chain_snd hc) ⟨a, hab⟩) with bot | second
    · exact absurd (reflects a (same ▸ bot)) ne
    rw [← first, ← second, same]
  · have first : CCPO.csup (PProd.chain.chain_fst hc) = .error .exhausted := by
      apply PartialOrder.rel_antisymm _ FlatOrder.rel.bot
      apply csup_le
      rintro a ⟨b, hab⟩
      rw [Classical.not_not.mp fun ne => returns ⟨a, b, hab, ne⟩]
      exact FlatOrder.rel.bot
    rw [first, bottom]
    apply PartialOrder.rel_antisymm _ FlatOrder.rel.bot
    apply csup_le
    rintro b ⟨a, hab⟩
    rw [show b = r a from h _ hab, Classical.not_not.mp fun ne => returns ⟨a, b, hab, ne⟩, bottom]
    exact FlatOrder.rel.bot

@[partial_fixpoint_monotone] theorem monotone_tryWith [PartialOrder γ]
    (computation : γ → Except Exception α) (next : γ → α → Except Exception β)
    (handler : γ → Exception → Except Exception β)
    (computationMono : monotone computation) (nextMono : monotone next)
    (handlerMono : monotone handler) :
    monotone fun x => tryWith (computation x) (next x) (handler x) := by
  intro x y below
  dsimp only
  rcases rel_cases (computationMono x y below) with bottom | same
  · rw [bottom]; exact bot_rel _
  · rw [← same]
    cases computation x with
    | ok value => exact nextMono x y below value
    | error exception =>
      cases exception
      case exhausted => exact PartialOrder.rel_refl
      all_goals exact handlerMono x y below _

@[partial_fixpoint_monotone] theorem monotone_guard [PartialOrder γ]
    (computation : γ → Except Exception Term) (body next : γ → Unit → Except Exception α)
    (computationMono : monotone computation) (bodyMono : monotone body)
    (nextMono : monotone next) :
    monotone fun x => guard (computation x) (body x) (next x) := by
  apply monotone_tryWith _ _ _ computationMono
  · intro x y below value
    dsimp only
    split
    · exact bodyMono x y below ()
    · exact nextMono x y below ()
  · intro x y below _
    exact nextMono x y below ()

@[partial_fixpoint_monotone] theorem monotone_orElse [PartialOrder γ]
    (left right : γ → Except Exception Term) (badbool : Bool) (leftMono : monotone left)
    (rightMono : monotone right) :
    monotone fun x => orElse (left x) (right x) badbool := by
  apply monotone_bind (Except Exception) _ _ leftMono
  intro x y below value
  dsimp only
  split
  · exact PartialOrder.rel_refl
  · exact rightMono x y below
  · exact PartialOrder.rel_refl

@[partial_fixpoint_monotone] theorem monotone_andAlso [PartialOrder γ]
    (left right : γ → Except Exception Term) (badbool : Bool) (leftMono : monotone left)
    (rightMono : monotone right) :
    monotone fun x => andAlso (left x) (right x) badbool := by
  apply monotone_bind (Except Exception) _ _ leftMono
  intro x y below value
  dsimp only
  split
  · exact rightMono x y below
  · exact PartialOrder.rel_refl
  · exact PartialOrder.rel_refl

end Lynx.Except
