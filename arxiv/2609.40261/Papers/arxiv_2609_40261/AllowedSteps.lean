module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Teplinsky, "Linear-fractional
   rotational interval exchange transformations", arXiv:2609.40261,
   https://arxiv.org/abs/2609.40261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_40261.Prerequisites.Dynamics.Interval.Rearrangement.Induction
public import Papers.arxiv_2609_40261.CommutingCollection

import Mathlib.Tactic.Linarith

/-!
# Prohibited, Ruining-Positiveness, and Allowed Steps and Inverse Linear Lifts

This module formalizes prohibited, ruining-positiveness, and allowed elementary induction steps
relative to stationary beginning labels, their behavior under scheme duality, and the inverse linear
endpoint lift along `Dynamics.invApplyIRStep` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_40261.IsProhibitedStep`,
  `Papers.arxiv_2609_40261.isProhibitedStep_dual_iff`,
  `Papers.arxiv_2609_40261.IsRuiningPositivityStep`,
  `Papers.arxiv_2609_40261.not_isRuiningPositivityStep_dual`,
  `Papers.arxiv_2609_40261.IsAllowedIRStep`
* `Papers.arxiv_2609_40261.invStepLinearEndpoints`,
  `Papers.arxiv_2609_40261.ireLength_invStepLinearEndpoints`,
  `Papers.arxiv_2609_40261.IsPositiveIRE.invStepLinearEndpoints`,
  `Papers.arxiv_2609_40261.isApplicableIRStep_invStepLinearEndpoints`

## Source correspondence

* `arXiv:2609.40261`, `LF_eng.tex`: Subsection 3.2
  (`\label{subsect:prohibited}`, line 351), Subsection 5.1 (lines 972--974), and Subsection 5.2
  (lines 982--991).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_40261

open Dynamics

/-! ### 1. Prohibited, ruining-positiveness, and allowed elementary induction steps -/

section AllowedSteps
variable {𝒜 : Type*}

/-- An elementary induction step `s` is *prohibited* for stationary set `stat` if it would move a
stationary beginning coordinate (`re`/`lb`: `s.α ∈ stat`; `le`: `s.α ∈ stat ∨ s.β ∈ stat`). -/
@[expose] def IsProhibitedStep (stat : Set 𝒜) (s : IRElemStep 𝒜) : Prop :=
  match s.kind with
  | .rb => False | .re | .lb => s.α ∈ stat | .le => s.α ∈ stat ∨ s.β ∈ stat

theorem isProhibitedStep_def (stat : Set 𝒜) (s : IRElemStep 𝒜) :
    IsProhibitedStep stat s = match s.kind with
      | .rb => False | .re | .lb => s.α ∈ stat | .le => s.α ∈ stat ∨ s.β ∈ stat := rfl
@[simp] theorem isProhibitedStep_rb (stat : Set 𝒜) {α β : 𝒜} (h : α ≠ β) :
    ¬ IsProhibitedStep stat ⟨.rb, α, β, h⟩ := not_false
@[simp] theorem isProhibitedStep_re (stat : Set 𝒜) {α β : 𝒜} (h : α ≠ β) :
    IsProhibitedStep stat ⟨.re, α, β, h⟩ ↔ α ∈ stat := Iff.rfl
@[simp] theorem isProhibitedStep_lb (stat : Set 𝒜) {α β : 𝒜} (h : α ≠ β) :
    IsProhibitedStep stat ⟨.lb, α, β, h⟩ ↔ α ∈ stat := Iff.rfl
@[simp] theorem isProhibitedStep_le (stat : Set 𝒜) {α β : 𝒜} (h : α ≠ β) :
    IsProhibitedStep stat ⟨.le, α, β, h⟩ ↔ α ∈ stat ∨ β ∈ stat := Iff.rfl

/-- Decidability of `IsProhibitedStep stat s` when membership in `stat` is decidable. -/
instance instDecidableIsProhibitedStep (stat : Set 𝒜) [DecidablePred (· ∈ stat)]
    (s : IRElemStep 𝒜) : Decidable (IsProhibitedStep stat s) := by
  cases hk : s.kind <;> simp only [IsProhibitedStep, hk] <;> exact inferInstance

/-- Prohibitedness of an elementary induction step is invariant under step duality `s.dual`. -/
@[simp] theorem isProhibitedStep_dual_iff (stat : Set 𝒜) (s : IRElemStep 𝒜) :
    IsProhibitedStep stat s.dual ↔ IsProhibitedStep stat s := by
  rcases s with ⟨k, α, β, h⟩; cases k <;> simp [or_comm]

/-- An elementary induction step `s` *ruins positiveness* on scheme `σ` if `applyIRStep s σ` is not
a positive IRE scheme. -/
@[expose] def IsRuiningPositivityStep (σ : IRScheme 𝒜) (s : IRElemStep 𝒜) : Prop :=
  ¬ IsPositiveIRScheme (applyIRStep s σ)

theorem isRuiningPositivityStep_def (σ : IRScheme 𝒜) (s : IRElemStep 𝒜) :
    IsRuiningPositivityStep σ s = ¬ IsPositiveIRScheme (applyIRStep s σ) := rfl
theorem isRuiningPositivityStep_iff (σ : IRScheme 𝒜) (s : IRElemStep 𝒜) :
    IsRuiningPositivityStep σ s ↔ ¬ IsPositiveIRScheme (applyIRStep s σ) := Iff.rfl

/-- Classical decidability of `IsRuiningPositivityStep σ s`. -/
noncomputable instance instDecidableIsRuiningPositivityStep (σ : IRScheme 𝒜) (s : IRElemStep 𝒜) :
    Decidable (IsRuiningPositivityStep σ s) := Classical.propDecidable _

/-- Whenever `dualIRScheme σ` is positive, the dual step `s.dual` never ruins positiveness on
`dualIRScheme (applyIRStep s σ)`. -/
theorem not_isRuiningPositivityStep_dual {σ : IRScheme 𝒜} {s : IRElemStep 𝒜}
    (hpos : IsPositiveIRScheme (dualIRScheme σ)) :
    ¬ IsRuiningPositivityStep (dualIRScheme (applyIRStep s σ)) s.dual := by
  rw [isRuiningPositivityStep_iff, not_not, applyIRStep_dual_dualIRScheme_applyIRStep]; exact hpos

/-- An elementary induction step `s` is *allowed* for `(σ, stat)` if `s` is defined on `σ`, not
prohibited for `stat`, and does not ruin positiveness of `σ`. -/
@[expose] def IsAllowedIRStep (σ : IRScheme 𝒜) (stat : Set 𝒜) (s : IRElemStep 𝒜) : Prop :=
  IsDefinedIRStep s σ ∧ ¬ IsProhibitedStep stat s ∧ ¬ IsRuiningPositivityStep σ s

theorem isAllowedIRStep_def (σ : IRScheme 𝒜) (stat : Set 𝒜) (s : IRElemStep 𝒜) :
    IsAllowedIRStep σ stat s =
      (IsDefinedIRStep s σ ∧ ¬ IsProhibitedStep stat s ∧ ¬ IsRuiningPositivityStep σ s) := rfl
theorem isAllowedIRStep_iff (σ : IRScheme 𝒜) (stat : Set 𝒜) (s : IRElemStep 𝒜) :
    IsAllowedIRStep σ stat s ↔
      IsDefinedIRStep s σ ∧ ¬ IsProhibitedStep stat s ∧ ¬ IsRuiningPositivityStep σ s := Iff.rfl

/-- Classical decidability of `IsAllowedIRStep σ stat s`. -/
noncomputable instance instDecidableIsAllowedIRStep (σ : IRScheme 𝒜) (stat : Set 𝒜)
    (s : IRElemStep 𝒜) : Decidable (IsAllowedIRStep σ stat s) := Classical.propDecidable _

theorem IsAllowedIRStep.defined {σ : IRScheme 𝒜} {stat : Set 𝒜} {s : IRElemStep 𝒜}
    (h : IsAllowedIRStep σ stat s) : IsDefinedIRStep s σ := h.1
theorem IsAllowedIRStep.not_prohibited {σ : IRScheme 𝒜} {stat : Set 𝒜} {s : IRElemStep 𝒜}
    (h : IsAllowedIRStep σ stat s) : ¬ IsProhibitedStep stat s := h.2.1
theorem IsAllowedIRStep.not_ruining {σ : IRScheme 𝒜} {stat : Set 𝒜} {s : IRElemStep 𝒜}
    (h : IsAllowedIRStep σ stat s) : ¬ IsRuiningPositivityStep σ s := h.2.2
theorem IsAllowedIRStep.isPositiveIRScheme_apply {σ : IRScheme 𝒜} {stat : Set 𝒜} {s : IRElemStep 𝒜}
    (h : IsAllowedIRStep σ stat s) : IsPositiveIRScheme (applyIRStep s σ) := not_not.mp h.2.2

end AllowedSteps

/-! ### 2. Inverse linear endpoint lift along inverse induction steps -/

section InvLinearLift
variable {𝒜 : Type*}

private lemma classical_ite_eq {X : Type*} (p : Prop) [Decidable p] (a b : X) :
    @ite X p (Classical.propDecidable p) a b = if p then a else b := by congr

/-- Source label of an elementary induction step. -/
@[expose] def stepSrc (s : IRElemStep 𝒜) : IRLabel 𝒜 :=
  match s.kind with | .rb | .re => (s.α, .b) | .lb | .le => (s.β, .e)
theorem stepSrc_def (s : IRElemStep 𝒜) :
    stepSrc s = match s.kind with | .rb | .re => (s.α, .b) | .lb | .le => (s.β, .e) := rfl
@[simp] theorem stepSrc_rb {α β : 𝒜} (h : α ≠ β) : stepSrc ⟨.rb, α, β, h⟩ = (α, .b) := rfl
@[simp] theorem stepSrc_re {α β : 𝒜} (h : α ≠ β) : stepSrc ⟨.re, α, β, h⟩ = (α, .b) := rfl
@[simp] theorem stepSrc_lb {α β : 𝒜} (h : α ≠ β) : stepSrc ⟨.lb, α, β, h⟩ = (β, .e) := rfl
@[simp] theorem stepSrc_le {α β : 𝒜} (h : α ≠ β) : stepSrc ⟨.le, α, β, h⟩ = (β, .e) := rfl
/-- Target label of an elementary induction step. -/
@[expose] def stepTgt (s : IRElemStep 𝒜) : IRLabel 𝒜 :=
  match s.kind with | .rb => (s.β, .e) | .re => (s.β, .b) | .lb => (s.α, .e) | .le => (s.α, .b)
theorem stepTgt_def (s : IRElemStep 𝒜) :
    stepTgt s = match s.kind with
      | .rb => (s.β, .e) | .re => (s.β, .b) | .lb => (s.α, .e) | .le => (s.α, .b) := rfl
@[simp] theorem stepTgt_rb {α β : 𝒜} (h : α ≠ β) : stepTgt ⟨.rb, α, β, h⟩ = (β, .e) := rfl
@[simp] theorem stepTgt_re {α β : 𝒜} (h : α ≠ β) : stepTgt ⟨.re, α, β, h⟩ = (β, .b) := rfl
@[simp] theorem stepTgt_lb {α β : 𝒜} (h : α ≠ β) : stepTgt ⟨.lb, α, β, h⟩ = (α, .e) := rfl
@[simp] theorem stepTgt_le {α β : 𝒜} (h : α ≠ β) : stepTgt ⟨.le, α, β, h⟩ = (α, .b) := rfl
/-- Source image label of an elementary induction step. -/
@[expose] def stepSrcImg (s : IRElemStep 𝒜) : IRLabel 𝒜 :=
  match s.kind with | .rb | .re => (s.β, .e) | .lb | .le => (s.α, .b)
/-- Target image label of an elementary induction step. -/
@[expose] def stepTgtImg (s : IRElemStep 𝒜) : IRLabel 𝒜 :=
  match s.kind with | .rb => (s.α, .e) | .re => (s.α, .b) | .lb => (s.β, .e) | .le => (s.β, .b)

/-- Evaluation of a two-coordinate update composed with `invApplyIRStep`. -/
theorem invApplyIRStep_eval {Y : Type*} (s : IRElemStep 𝒜) {τ : IRScheme 𝒜}
    (htgt : IsTargetIRStep s τ) (f g : IRLabel 𝒜 → Y) (val : Y)
    (hg : ∀ x, g x = @ite _ (x = stepTgtImg s) (Classical.propDecidable _) (f (stepSrcImg s))
      (@ite _ (x = stepSrcImg s) (Classical.propDecidable _) val (f x))) :
    g (invApplyIRStep s τ (stepSrc s)) = val ∧
      g (invApplyIRStep s τ (stepTgt s)) = f (τ (stepSrc s)) ∧
      ∀ x, x ≠ stepSrc s → x ≠ stepTgt s → g (invApplyIRStep s τ x) = f (τ x) := by
  classical
  have h_st : stepSrc s ≠ stepTgt s := by
    rcases s with ⟨k, α, β, hne⟩; cases k <;> simp [stepSrc, stepTgt, hne, hne.symm]
  have h_id : stepSrcImg s ≠ stepTgtImg s := by
    rcases s with ⟨k, α, β, hne⟩; cases k <;> simp [stepSrcImg, stepTgtImg, hne, hne.symm]
  have ht : τ (stepTgt s) = stepTgtImg s := by
    rcases s with ⟨k, α, β, hne⟩; cases k <;> simpa [stepTgt, stepTgtImg] using htgt
  have hτ' (x : IRLabel 𝒜) : invApplyIRStep s τ x =
      Equiv.swap (stepSrcImg s) (stepTgtImg s) (τ (Equiv.swap (stepSrc s) (stepTgt s) x)) := by
    rcases s with ⟨k, α, β, hne⟩; cases k <;>
      simp [invApplyIRStep_eq_applyIRStep, applyIRStep_rb_eq_swap_mul_swap,
        applyIRStep_re_eq_swap_mul_swap, applyIRStep_lb_eq_swap_mul_swap,
        applyIRStep_le_eq_swap_mul_swap, stepSrc, stepTgt, stepSrcImg, stepTgtImg]
  have hg' (x : IRLabel 𝒜) : g x = if x = stepTgtImg s then f (stepSrcImg s) else
      if x = stepSrcImg s then val else f x := by rw [hg, classical_ite_eq, classical_ite_eq]
  have hne_tgt (y : IRLabel 𝒜) (hy : y ≠ stepTgt s) :
      g (Equiv.swap (stepSrcImg s) (stepTgtImg s) (τ y)) = f (τ y) := by
    have hz : τ y ≠ stepTgtImg s := fun hc ↦ hy (τ.injective (hc.trans ht.symm))
    by_cases hzs : τ y = stepSrcImg s
    · rw [hzs, Equiv.swap_apply_left, hg', ite_eq_left rfl]
    · rw [Equiv.swap_apply_of_ne_of_ne hzs hz, hg', ite_eq_right hz, ite_eq_right hzs]
  refine ⟨?_, ?_, fun x hx1 hx2 ↦ ?_⟩
  · rw [hτ', Equiv.swap_apply_left, ht, Equiv.swap_apply_right, hg', ite_eq_right h_id,
      ite_eq_left rfl]
  · rw [hτ', Equiv.swap_apply_right]; exact hne_tgt _ h_st
  · rw [hτ', Equiv.swap_apply_of_ne_of_ne hx1 hx2]; exact hne_tgt _ hx2

/-- Inverse linear endpoint lift $(\sigma, u) = \Pi^{-1}(\sigma', u')$ updating two endpoint
coordinates so that interval lengths add positively along `invApplyIRStep s σ'`. -/
noncomputable def invStepLinearEndpoints (s : IRElemStep 𝒜) (σ' : IRScheme 𝒜)
    (u' : IRLabel 𝒜 → ℝ) (l : IRLabel 𝒜) : ℝ :=
  let p : ∀ P : Prop, Decidable P := Classical.propDecidable
  match s.kind with
  | .rb => @ite _ (l = (s.α, .e)) (p _) (u' (s.β, .e))
      (@ite _ (l = (s.β, .e)) (p _) (u' (σ' (s.α, .b)) + ireLength σ' u' s.β) (u' l))
  | .re => @ite _ (l = (s.α, .b)) (p _) (u' (s.β, .e))
      (@ite _ (l = (s.β, .e)) (p _) (u' (s.β, .e) + ireLength σ' u' s.α) (u' l))
  | .lb => @ite _ (l = (s.β, .e)) (p _) (u' (s.α, .b))
      (@ite _ (l = (s.α, .b)) (p _) (u' (s.α, .b) - ireLength σ' u' s.β) (u' l))
  | .le => @ite _ (l = (s.β, .b)) (p _) (u' (s.α, .b))
      (@ite _ (l = (s.α, .b)) (p _) (u' (σ' (s.β, .e)) - ireLength σ' u' s.α) (u' l))

theorem invStepLinearEndpoints_def (s : IRElemStep 𝒜) (σ' : IRScheme 𝒜)
    (u' : IRLabel 𝒜 → ℝ) (l : IRLabel 𝒜) :
    invStepLinearEndpoints s σ' u' l =
      let p : ∀ P : Prop, Decidable P := Classical.propDecidable
      match s.kind with
      | .rb => @ite _ (l = (s.α, .e)) (p _) (u' (s.β, .e))
          (@ite _ (l = (s.β, .e)) (p _) (u' (σ' (s.α, .b)) + ireLength σ' u' s.β) (u' l))
      | .re => @ite _ (l = (s.α, .b)) (p _) (u' (s.β, .e))
          (@ite _ (l = (s.β, .e)) (p _) (u' (s.β, .e) + ireLength σ' u' s.α) (u' l))
      | .lb => @ite _ (l = (s.β, .e)) (p _) (u' (s.α, .b))
          (@ite _ (l = (s.α, .b)) (p _) (u' (s.α, .b) - ireLength σ' u' s.β) (u' l))
      | .le => @ite _ (l = (s.β, .b)) (p _) (u' (s.α, .b))
          (@ite _ (l = (s.α, .b)) (p _) (u' (σ' (s.β, .e)) - ireLength σ' u' s.α) (u' l)) := by rfl

theorem invStepLinearEndpoints_rb {α β : 𝒜} (h : α ≠ β) (σ' : IRScheme 𝒜)
    (u' : IRLabel 𝒜 → ℝ) (l : IRLabel 𝒜) :
    invStepLinearEndpoints ⟨.rb, α, β, h⟩ σ' u' l =
      @ite _ (l = (α, .e)) (Classical.propDecidable _) (u' (β, .e))
        (@ite _ (l = (β, .e)) (Classical.propDecidable _)
          (u' (σ' (α, .b)) + ireLength σ' u' β) (u' l)) := by rfl

theorem invStepLinearEndpoints_re {α β : 𝒜} (h : α ≠ β) (σ' : IRScheme 𝒜)
    (u' : IRLabel 𝒜 → ℝ) (l : IRLabel 𝒜) :
    invStepLinearEndpoints ⟨.re, α, β, h⟩ σ' u' l =
      @ite _ (l = (α, .b)) (Classical.propDecidable _) (u' (β, .e))
        (@ite _ (l = (β, .e)) (Classical.propDecidable _)
          (u' (β, .e) + ireLength σ' u' α) (u' l)) := by rfl

theorem invStepLinearEndpoints_lb {α β : 𝒜} (h : α ≠ β) (σ' : IRScheme 𝒜)
    (u' : IRLabel 𝒜 → ℝ) (l : IRLabel 𝒜) :
    invStepLinearEndpoints ⟨.lb, α, β, h⟩ σ' u' l =
      @ite _ (l = (β, .e)) (Classical.propDecidable _) (u' (α, .b))
        (@ite _ (l = (α, .b)) (Classical.propDecidable _)
          (u' (α, .b) - ireLength σ' u' β) (u' l)) := by rfl

theorem invStepLinearEndpoints_le {α β : 𝒜} (h : α ≠ β) (σ' : IRScheme 𝒜)
    (u' : IRLabel 𝒜 → ℝ) (l : IRLabel 𝒜) :
    invStepLinearEndpoints ⟨.le, α, β, h⟩ σ' u' l =
      @ite _ (l = (β, .b)) (Classical.propDecidable _) (u' (α, .b))
        (@ite _ (l = (α, .b)) (Classical.propDecidable _)
          (u' (σ' (β, .e)) - ireLength σ' u' α) (u' l)) := by rfl

private lemma invStepLinearEndpoints_allowed_and_length {s : IRElemStep 𝒜} {σ' : IRScheme 𝒜}
    {u' : IRLabel 𝒜 → ℝ} (htgt : IsTargetIRStep s σ') (hu' : IsAllowedIREndpoints σ' u') :
    let σ := invApplyIRStep s σ'
    let u := invStepLinearEndpoints s σ' u'
    IsAllowedIREndpoints σ u ∧ ∀ ξ : 𝒜, ireLength σ u ξ =
      match s.kind with
      | .rb | .lb => @ite _ (ξ = s.α) (Classical.propDecidable _)
          (ireLength σ' u' s.α + ireLength σ' u' s.β) (ireLength σ' u' ξ)
      | .re | .le => @ite _ (ξ = s.β) (Classical.propDecidable _)
          (ireLength σ' u' s.β + ireLength σ' u' s.α) (ireLength σ' u' ξ) := by
  classical
  suffices h : ∀ ξ : 𝒜,
      let σ := invApplyIRStep s σ'; let u := invStepLinearEndpoints s σ' u'
      let v := match s.kind with
        | .rb | .lb => if ξ = s.α then ireLength σ' u' s.α + ireLength σ' u' s.β
            else ireLength σ' u' ξ
        | .re | .le => if ξ = s.β then ireLength σ' u' s.β + ireLength σ' u' s.α
            else ireLength σ' u' ξ
      (u (σ (ξ, .b)) - u (ξ, .b) = v) ∧ (u (ξ, .e) - u (σ (ξ, .e)) = v) by
    refine ⟨fun ξ ↦ (h ξ).1.trans (h ξ).2.symm, fun ξ ↦ (h ξ).1.trans ?_⟩
    rcases s with ⟨k, _, _, _⟩; cases k <;> exact (classical_ite_eq _ _ _).symm
  have hlen_b (ξ : 𝒜) : u' (σ' (ξ, .b)) - u' (ξ, .b) = ireLength σ' u' ξ := rfl
  have hlen_e (ξ : 𝒜) : u' (ξ, .e) - u' (σ' (ξ, .e)) = ireLength σ' u' ξ := (hu' ξ).symm
  intro ξ; rcases s with ⟨k, α, β, hne⟩; dsimp only; cases k with
  | rb =>
    set u := invStepLinearEndpoints ⟨.rb, α, β, hne⟩ σ' u'
    obtain ⟨hs, ht, ho⟩ := invApplyIRStep_eval ⟨.rb, α, β, hne⟩ htgt u' u
      (u' (σ' (α, .b)) + ireLength σ' u' β) (fun _ ↦ rfl)
    dsimp only [stepSrc, stepTgt] at hs ht; rw [isTargetIRStep_rb] at htgt
    have hu (l) : u l = if l = (α, .e) then u' (β, .e) else
        if l = (β, .e) then u' (σ' (α, .b)) + ireLength σ' u' β else u' l := by
      dsimp [u, invStepLinearEndpoints]; rw [classical_ite_eq, classical_ite_eq]
    refine ⟨?_, ?_⟩
    · by_cases hξ : ξ = α
      · subst ξ; rw [hs, hu]; simp [ireLength_def]; ring
      · rw [ho (ξ, .b) (by simp [stepSrc, hξ]) (by simp [stepTgt]), hu]; simp [hξ, ireLength_def]
    · by_cases hξβ : ξ = β
      · subst ξ; rw [ht, hu]; simp [hne.symm]
      · rw [ho (ξ, .e) (by simp [stepSrc]) (by simp [stepTgt, hξβ]), hu]
        by_cases hξα : ξ = α
        · subst ξ; simp only [↓reduceIte]; have hb := hlen_e β; rw [htgt] at hb
          linarith [hlen_e α]
        · simp [hξα, hξβ, hlen_e ξ]
  | re =>
    set u := invStepLinearEndpoints ⟨.re, α, β, hne⟩ σ' u'
    obtain ⟨hs, ht, ho⟩ := invApplyIRStep_eval ⟨.re, α, β, hne⟩ htgt u' u
      (u' (β, .e) + ireLength σ' u' α) (fun _ ↦ rfl)
    dsimp only [stepSrc, stepTgt] at hs ht; rw [isTargetIRStep_re] at htgt
    have hu (l) : u l = if l = (α, .b) then u' (β, .e) else
        if l = (β, .e) then u' (β, .e) + ireLength σ' u' α else u' l := by
      dsimp [u, invStepLinearEndpoints]; rw [classical_ite_eq, classical_ite_eq]
    refine ⟨?_, ?_⟩
    · by_cases hξα : ξ = α
      · subst ξ; rw [hs, hu]; simp [hne]
      · by_cases hξβ : ξ = β
        · subst ξ; rw [ht, hu]
          simp only [Prod.mk.injEq, hne.symm, false_and, ↓reduceIte, reduceCtorEq, and_false]
          have hb := hlen_b β; rw [htgt] at hb; linarith [hlen_b α]
        · rw [ho (ξ, .b) (by simp [stepSrc, hξα]) (by simp [stepTgt, hξβ]), hu]
          simp [hξα, hξβ, ireLength_def]
    · rw [ho (ξ, .e) (by simp [stepSrc]) (by simp [stepTgt]), hu]
      by_cases hξβ : ξ = β
      · subst ξ; simp only [Prod.mk.injEq, reduceCtorEq, and_false, ↓reduceIte]; linarith [hlen_e β]
      · simp [hξβ, hlen_e ξ]
  | lb =>
    set u := invStepLinearEndpoints ⟨.lb, α, β, hne⟩ σ' u'
    obtain ⟨hs, ht, ho⟩ := invApplyIRStep_eval ⟨.lb, α, β, hne⟩ htgt u' u
      (u' (α, .b) - ireLength σ' u' β) (fun _ ↦ rfl)
    dsimp only [stepSrc, stepTgt] at hs ht; rw [isTargetIRStep_lb] at htgt
    have hu (l) : u l = if l = (β, .e) then u' (α, .b) else
        if l = (α, .b) then u' (α, .b) - ireLength σ' u' β else u' l := by
      dsimp [u, invStepLinearEndpoints]; rw [classical_ite_eq, classical_ite_eq]
    refine ⟨?_, ?_⟩
    · rw [ho (ξ, .b) (by simp [stepSrc]) (by simp [stepTgt]), hu]
      by_cases hξα : ξ = α
      · subst ξ; simp only [Prod.mk.injEq, reduceCtorEq, and_false, ↓reduceIte]; linarith [hlen_b α]
      · simp [hξα, ireLength_def]
    · by_cases hξβ : ξ = β
      · subst ξ; rw [hs, hu]; simp [hne.symm]
      · by_cases hξα : ξ = α
        · subst ξ; rw [ht, hu]
          simp only [Prod.mk.injEq, hne, false_and, ↓reduceIte, reduceCtorEq, and_false]
          have ha := hlen_e α; rw [htgt] at ha; linarith [hlen_e β]
        · rw [ho (ξ, .e) (by simp [stepSrc, hξβ]) (by simp [stepTgt, hξα]), hu]
          simp [hξβ, hξα, hlen_e ξ]
  | le =>
    set u := invStepLinearEndpoints ⟨.le, α, β, hne⟩ σ' u'
    obtain ⟨hs, ht, ho⟩ := invApplyIRStep_eval ⟨.le, α, β, hne⟩ htgt u' u
      (u' (σ' (β, .e)) - ireLength σ' u' α) (fun _ ↦ rfl)
    dsimp only [stepSrc, stepTgt] at hs ht; rw [isTargetIRStep_le] at htgt
    have hu (l) : u l = if l = (β, .b) then u' (α, .b) else
        if l = (α, .b) then u' (σ' (β, .e)) - ireLength σ' u' α else u' l := by
      dsimp [u, invStepLinearEndpoints]; rw [classical_ite_eq, classical_ite_eq]
    refine ⟨?_, ?_⟩
    · by_cases hξα : ξ = α
      · subst ξ; rw [ht, hu]; simp [hne]
      · rw [ho (ξ, .b) (by simp [stepSrc]) (by simp [stepTgt, hξα]), hu]
        by_cases hξβ : ξ = β
        · subst ξ; simp only [↓reduceIte]; have ha := hlen_b α; rw [htgt] at ha
          linarith [hlen_b β]
        · simp [hξβ, hξα, ireLength_def]
    · by_cases hξβ : ξ = β
      · subst ξ; rw [hs, hu]
        simp only [Prod.mk.injEq, reduceCtorEq, and_false, ↓reduceIte]; linarith [hlen_e β]
      · rw [ho (ξ, .e) (by simp [stepSrc, hξβ]) (by simp [stepTgt]), hu]; simp [hξβ, hlen_e ξ]

/-- Interval length formula for `invStepLinearEndpoints s σ' u'` on `invApplyIRStep s σ'`. -/
theorem ireLength_invStepLinearEndpoints {s : IRElemStep 𝒜} {σ' : IRScheme 𝒜}
    {u' : IRLabel 𝒜 → ℝ} (htgt : IsTargetIRStep s σ') (hu' : IsAllowedIREndpoints σ' u')
    (ξ : 𝒜) :
    ireLength (invApplyIRStep s σ') (invStepLinearEndpoints s σ' u') ξ =
      match s.kind with
      | .rb | .lb => @ite _ (ξ = s.α) (Classical.propDecidable _)
          (ireLength σ' u' s.α + ireLength σ' u' s.β) (ireLength σ' u' ξ)
      | .re | .le => @ite _ (ξ = s.β) (Classical.propDecidable _)
          (ireLength σ' u' s.β + ireLength σ' u' s.α) (ireLength σ' u' ξ) :=
  (invStepLinearEndpoints_allowed_and_length htgt hu').2 ξ

/-- Lifting a positive IRE `(σ', u')` with `IsTargetIRStep s σ'` via `invStepLinearEndpoints`
yields a positive IRE on `invApplyIRStep s σ'`. -/
theorem IsPositiveIRE.invStepLinearEndpoints {s : IRElemStep 𝒜} {σ' : IRScheme 𝒜}
    {u' : IRLabel 𝒜 → ℝ} (htgt : IsTargetIRStep s σ') (hu' : IsPositiveIRE σ' u') :
    IsPositiveIRE (invApplyIRStep s σ')
      (Papers.arxiv_2609_40261.invStepLinearEndpoints s σ' u') := by
  obtain ⟨hall, hlen⟩ := invStepLinearEndpoints_allowed_and_length htgt hu'.1
  refine ⟨hall, fun ξ ↦ ?_⟩; rw [hlen ξ]; rcases s with ⟨k, α, β, _⟩
  cases k
  · by_cases h : ξ = α <;> [simp [h, add_pos (hu'.2 α) (hu'.2 β)]; simp [h, hu'.2 ξ]]
  · by_cases h : ξ = β <;> [simp [h, add_pos (hu'.2 β) (hu'.2 α)]; simp [h, hu'.2 ξ]]
  · by_cases h : ξ = α <;> [simp [h, add_pos (hu'.2 α) (hu'.2 β)]; simp [h, hu'.2 ξ]]
  · by_cases h : ξ = β <;> [simp [h, add_pos (hu'.2 β) (hu'.2 α)]; simp [h, hu'.2 ξ]]

/-- The forward step `s` is automatically applicable to the inverse lifted positive IRE
`(invApplyIRStep s σ', invStepLinearEndpoints s σ' u')`. -/
theorem isApplicableIRStep_invStepLinearEndpoints {s : IRElemStep 𝒜} {σ' : IRScheme 𝒜}
    {u' : IRLabel 𝒜 → ℝ} (htgt : IsTargetIRStep s σ') (hu' : IsPositiveIRE σ' u') :
    IsApplicableIRStep s (invApplyIRStep s σ') (invStepLinearEndpoints s σ' u') := by
  rw [isApplicableIRStep_iff_ireLength_lt (IsPositiveIRE.invStepLinearEndpoints htgt hu').1]
  refine ⟨isDefinedIRStep_invApplyIRStep htgt, ?_⟩
  rcases s with ⟨k, α, β, hne⟩
  cases k <;> simp [ireLength_invStepLinearEndpoints htgt hu'.1, hne, hne.symm, hu'.2 α, hu'.2 β]

end InvLinearLift

end Papers.arxiv_2609_40261

end
