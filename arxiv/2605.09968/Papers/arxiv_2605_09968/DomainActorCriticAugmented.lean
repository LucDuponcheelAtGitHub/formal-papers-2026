module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debashis Guha, "Consolidation-Expansion
   Operator Mechanics:A Unified Framework for Adaptive Learning", arXiv:2605.09968 (v2),
   https://arxiv.org/abs/2605.09968v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09968.DomainActorCriticBaseline

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consolidation-Expansion Operator Mechanics: Augmented Actor-Critic and Jacobian Nondegeneracy

This module formalizes the augmented consolidation operator `Q`, implicit-function policy Jacobian
`J_ψ`, feature-coverage and policy-identifiability conditions, and structural Jacobian
nondegeneracy from Section 4.9 of Debashis Guha's preprint *"Consolidation-Expansion Operator
Mechanics: A Unified Framework for Adaptive Learning"* (`arXiv:2605.09968v2`), inside
`namespace Papers.arxiv_2605_09968`.

## Main declarations

1. **Augmented consolidation and regularity**:
   - `rlAugmentedQ`, `rlAugmentedQ_zero`, `fderiv_tdFixedPoint_eq`, `hasFDerivAt_rlAugmentedQ`,
     `fderiv_rlAugmentedQ`, `rlAugmentedQ_contDiffOn`, `exists_hessian_bound_of_contDiffOn`, and
     `rlAugmentedQ_lipschitz`.
2. **Augmented commutator Jacobian and structural nondegeneracy**:
   - `commutatorJacobian_rlAugmentedQ` and `expectedCommutatorJacobian_rlAugmentedQ`.
   - `RLFeatureCoverage`, `rlFeatureCoverage_iff`, `RLPolicyIdentifiable`,
     `rlPolicyIdentifiable_iff`, `rlPolicyIdentifiable_iff_of_posDef`, `finrank_range_smul_eq`,
     `rl_rankOne_integrable`, `rl_expansion_aestronglyMeasurable`, `rl_commutator_bounds`, and
     `rl_augmented_nondeg_jacobian`.

## Source correspondence

- `opmech_foundations.tex` (`arXiv:2605.09968v2`):
  - Section 4.9 (`sec:theory_domains`, *Reinforcement Learning: Linear Actor-Critic*,
    lines 2031--2108): augmented consolidation `Q` (`rlAugmentedQ`, `fderiv_rlAugmentedQ`),
    implicit-function TD policy Jacobian `J_ψ` (`fderiv_tdFixedPoint_eq`), block commutator
    Jacobian (`commutatorJacobian_rlAugmentedQ`, `expectedCommutatorJacobian_rlAugmentedQ`),
    conditions `(C1)` and `(C2)` (`RLFeatureCoverage`, `RLPolicyIdentifiable`,
    `rlPolicyIdentifiable_iff_of_posDef`), and the linear-algebraic nondegeneracy part of Theorem
    `prop:rl_nondeg` (`rl_commutator_bounds`, `rl_augmented_nondeg_jacobian`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2605_09968

/-! ### Augmented Consolidation, Conditions `(C1)`--`(C2)`, and `prop:rl_nondeg` -/

section AugmentedActorCritic

/-- Augmented actor-critic consolidation operator
`Q(w, ψ) = ((1 - β') • w + β' • wTilde ψ, ψ + β • H(w + wStar, ψ + ψStar))`. -/
@[expose] def rlAugmentedQ {d dπ : ℕ} (β' β : ℝ)
    (wStar : EuclideanSpace ℝ (Fin d)) (ψStar : EuclideanSpace ℝ (Fin dπ))
    (wTilde : EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin dπ))
    (θ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ))) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ)) :=
  WithLp.toLp 2 ((1 - β') • θ.fst + β' • wTilde θ.snd, θ.snd + β • H (θ.fst + wStar, θ.snd + ψStar))

/-- Definitional unfolding of `rlAugmentedQ`. -/
theorem rlAugmentedQ_def {d dπ : ℕ} (β' β : ℝ)
    (wStar : EuclideanSpace ℝ (Fin d)) (ψStar : EuclideanSpace ℝ (Fin dπ))
    (wTilde : EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin dπ))
    (θ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ))) :
    rlAugmentedQ β' β wStar ψStar wTilde H θ =
      WithLp.toLp 2
        ((1 - β') • θ.fst + β' • wTilde θ.snd, θ.snd + β • H (θ.fst + wStar, θ.snd + ψStar)) := by
  rw [rlAugmentedQ]

/-- Pointwise evaluation of `rlAugmentedQ`. -/
@[simp, grind =]
theorem rlAugmentedQ_apply {d dπ : ℕ} (β' β : ℝ)
    (wStar : EuclideanSpace ℝ (Fin d)) (ψStar : EuclideanSpace ℝ (Fin dπ))
    (wTilde : EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin dπ))
    (θ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ))) :
    rlAugmentedQ β' β wStar ψStar wTilde H θ =
      WithLp.toLp 2
        ((1 - β') • θ.fst + β' • wTilde θ.snd, θ.snd + β • H (θ.fst + wStar, θ.snd + ψStar)) := by
  rw [rlAugmentedQ]

/-- Fixed-point preservation `Q(0, 0) = (0, 0)` from `wTilde 0 = 0` and `H(wStar, ψStar) = 0`. -/
theorem rlAugmentedQ_zero {d dπ : ℕ} (β' β : ℝ)
    (wStar : EuclideanSpace ℝ (Fin d)) (ψStar : EuclideanSpace ℝ (Fin dπ))
    (wTilde : EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin dπ))
    (hwTilde : wTilde 0 = 0) (hH : H (wStar, ψStar) = 0) :
    rlAugmentedQ β' β wStar ψStar wTilde H 0 = 0 := by
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp [hwTilde, hH]

/-- Implicit-function Jacobian formula for the TD fixed-point map `wStarTD` solving
`M(ψ)(wStarTD ψ) = b(ψ)`:
`J_ψ = M(ψStar)⁻¹ ∘L (∂_ψ b(ψStar) - (∂_ψ M(ψStar) ·) (wStarTD ψStar))`. -/
theorem fderiv_tdFixedPoint_eq {E_w E_ψ : Type*}
    [NormedAddCommGroup E_w] [NormedSpace ℝ E_w]
    [NormedAddCommGroup E_ψ] [NormedSpace ℝ E_ψ]
    {M_of : E_ψ → E_w →L[ℝ] E_w} {b_of : E_ψ → E_w} {wStarTD : E_ψ → E_w}
    {ψStar : E_ψ} {M_inv : E_w →L[ℝ] E_w}
    (h_eq : ∀ᶠ ψ in 𝓝 ψStar, M_of ψ (wStarTD ψ) = b_of ψ)
    (hM_diff : DifferentiableAt ℝ M_of ψStar)
    (hb_diff : DifferentiableAt ℝ b_of ψStar)
    (hw_diff : DifferentiableAt ℝ wStarTD ψStar)
    (hM_inv : M_inv.comp (M_of ψStar) = 1) :
    fderiv ℝ wStarTD ψStar =
      M_inv.comp (fderiv ℝ b_of ψStar -
        (ContinuousLinearMap.apply ℝ E_w (wStarTD ψStar)).comp (fderiv ℝ M_of ψStar)) := by
  have hprod : HasFDerivAt (fun ψ ↦ (M_of ψ) (wStarTD ψ))
      ((M_of ψStar).comp (fderiv ℝ wStarTD ψStar) +
        (fderiv ℝ M_of ψStar).flip (wStarTD ψStar)) ψStar :=
    hM_diff.hasFDerivAt.clm_apply hw_diff.hasFDerivAt
  have heq_deriv :
      (M_of ψStar).comp (fderiv ℝ wStarTD ψStar) + (fderiv ℝ M_of ψStar).flip (wStarTD ψStar) =
      fderiv ℝ b_of ψStar :=
    HasFDerivAt.unique hprod (hb_diff.hasFDerivAt.congr_of_eventuallyEq h_eq)
  have hmul : M_inv.comp ((M_of ψStar).comp (fderiv ℝ wStarTD ψStar)) =
      M_inv.comp (fderiv ℝ b_of ψStar - (fderiv ℝ M_of ψStar).flip (wStarTD ψStar)) := by
    rw [← eq_sub_iff_add_eq.mpr heq_deriv]
  rw [← ContinuousLinearMap.comp_assoc, hM_inv, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_comp] at hmul
  rw [hmul]
  congr 1

/-- Exact Fréchet derivative of `rlAugmentedQ` at a general point `θ₀ = (w₀, ψ₀)`:
`blockOp ((1 - β') • 1) (β' • J_ψ) (β • H_w) (1 + β • H_ψ)`. -/
theorem hasFDerivAt_rlAugmentedQ {d dπ : ℕ} (β' β : ℝ)
    (wStar : EuclideanSpace ℝ (Fin d)) (ψStar : EuclideanSpace ℝ (Fin dπ))
    (wTilde : EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin dπ))
    (w₀ : EuclideanSpace ℝ (Fin d)) (ψ₀ : EuclideanSpace ℝ (Fin dπ))
    (hwTilde : DifferentiableAt ℝ wTilde ψ₀)
    (hH : DifferentiableAt ℝ H (w₀ + wStar, ψ₀ + ψStar)) :
    HasFDerivAt (rlAugmentedQ β' β wStar ψStar wTilde H)
      (ContinuousLinearMap.blockOp ((1 - β') • 1) (β' • fderiv ℝ wTilde ψ₀)
        (β • ((fderiv ℝ H (w₀ + wStar, ψ₀ + ψStar)).comp (ContinuousLinearMap.inl ℝ _ _)))
        (1 + β • ((fderiv ℝ H (w₀ + wStar, ψ₀ + ψStar)).comp (ContinuousLinearMap.inr ℝ _ _))))
      (WithLp.toLp 2 (w₀, ψ₀)) := by
  have h_shift := hasFDerivAt_H_shift hH
  have h_wTilde : HasFDerivAt
      (fun θ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ)) ↦ wTilde θ.snd)
      ((fderiv ℝ wTilde ψ₀).comp (WithLp.sndL 2 ℝ _ _)) (WithLp.toLp 2 (w₀, ψ₀)) :=
    hwTilde.hasFDerivAt.comp (WithLp.toLp 2 (w₀, ψ₀)) (WithLp.sndL 2 ℝ _ _).hasFDerivAt
  have h_fst := ((WithLp.fstL 2 ℝ _ _).hasFDerivAt.const_smul (1 - β')).add
    (h_wTilde.const_smul β')
  have h_snd := (WithLp.sndL 2 ℝ _ _).hasFDerivAt.add (h_shift.const_smul β)
  have h_prod := (WithLp.inlL 2 ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin dπ))).hasFDerivAt.comp (WithLp.toLp 2 (w₀, ψ₀)) h_fst |>.add
    ((WithLp.inrL 2 ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin dπ))).hasFDerivAt.comp (WithLp.toLp 2 (w₀, ψ₀)) h_snd)
  have hfun : (fun θ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ)) ↦
      WithLp.inlL 2 ℝ _ _ ((1 - β') • θ.fst + β' • wTilde θ.snd) +
        WithLp.inrL 2 ℝ _ _ (θ.snd + β • H (θ.fst + wStar, θ.snd + ψStar))) =
      rlAugmentedQ β' β wStar ψStar wTilde H := by
    ext x
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp [rlAugmentedQ_apply]
  have hderiv : (WithLp.inlL 2 ℝ _ _).comp ((1 - β') • WithLp.fstL 2 ℝ _ _ +
        β' • ((fderiv ℝ wTilde ψ₀).comp (WithLp.sndL 2 ℝ _ _))) +
      (WithLp.inrL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _ + β •
        (((fderiv ℝ H (w₀ + wStar, ψ₀ + ψStar)).comp (ContinuousLinearMap.inl ℝ _ _)).comp
            (WithLp.fstL 2 ℝ _ _) +
          ((fderiv ℝ H (w₀ + wStar, ψ₀ + ψStar)).comp (ContinuousLinearMap.inr ℝ _ _)).comp
            (WithLp.sndL 2 ℝ _ _))) =
      ContinuousLinearMap.blockOp ((1 - β') • 1) (β' • fderiv ℝ wTilde ψ₀)
        (β • ((fderiv ℝ H (w₀ + wStar, ψ₀ + ψStar)).comp (ContinuousLinearMap.inl ℝ _ _)))
        (1 + β • ((fderiv ℝ H (w₀ + wStar, ψ₀ + ψStar)).comp (ContinuousLinearMap.inr ℝ _ _))) := by
    ext x
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · simp [ContinuousLinearMap.blockOp_apply]
    · simp [ContinuousLinearMap.blockOp_apply]; abel
  have h_prod' : HasFDerivAt
      (fun θ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ)) ↦
        WithLp.inlL 2 ℝ _ _ ((1 - β') • θ.fst + β' • wTilde θ.snd) +
          WithLp.inrL 2 ℝ _ _ (θ.snd + β • H (θ.fst + wStar, θ.snd + ψStar)))
      ((WithLp.inlL 2 ℝ _ _).comp ((1 - β') • WithLp.fstL 2 ℝ _ _ +
          β' • ((fderiv ℝ wTilde ψ₀).comp (WithLp.sndL 2 ℝ _ _))) +
        (WithLp.inrL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _ + β •
          (((fderiv ℝ H (w₀ + wStar, ψ₀ + ψStar)).comp (ContinuousLinearMap.inl ℝ _ _)).comp
              (WithLp.fstL 2 ℝ _ _) +
            ((fderiv ℝ H (w₀ + wStar, ψ₀ + ψStar)).comp (ContinuousLinearMap.inr ℝ _ _)).comp
              (WithLp.sndL 2 ℝ _ _))))
      (WithLp.toLp 2 (w₀, ψ₀)) := h_prod
  rwa [hfun, hderiv] at h_prod'

/-- `fderiv ℝ Q (w₀, ψ₀) = blockOp ((1 - β') • 1) (β' • J_ψ) (β • H_w) (1 + β • H_ψ)`. -/
theorem fderiv_rlAugmentedQ {d dπ : ℕ} (β' β : ℝ)
    (wStar : EuclideanSpace ℝ (Fin d)) (ψStar : EuclideanSpace ℝ (Fin dπ))
    (wTilde : EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin dπ))
    (w₀ : EuclideanSpace ℝ (Fin d)) (ψ₀ : EuclideanSpace ℝ (Fin dπ))
    (hwTilde : DifferentiableAt ℝ wTilde ψ₀)
    (hH : DifferentiableAt ℝ H (w₀ + wStar, ψ₀ + ψStar)) :
    fderiv ℝ (rlAugmentedQ β' β wStar ψStar wTilde H) (WithLp.toLp 2 (w₀, ψ₀)) =
      ContinuousLinearMap.blockOp ((1 - β') • 1) (β' • fderiv ℝ wTilde ψ₀)
        (β • ((fderiv ℝ H (w₀ + wStar, ψ₀ + ψStar)).comp (ContinuousLinearMap.inl ℝ _ _)))
        (1 + β • ((fderiv ℝ H (w₀ + wStar, ψ₀ + ψStar)).comp (ContinuousLinearMap.inr ℝ _ _))) :=
  (hasFDerivAt_rlAugmentedQ β' β wStar ψStar wTilde H w₀ ψ₀ hwTilde hH).fderiv

/-- `ContDiffOn ℝ 2` regularity of `rlAugmentedQ` on `Metric.ball (w₀, ψ₀) δ` inherited from `C²`
regularity of `wTilde` and `H`. -/
theorem rlAugmentedQ_contDiffOn {d dπ : ℕ} {β' β δ : ℝ}
    {wStar : EuclideanSpace ℝ (Fin d)} {ψStar : EuclideanSpace ℝ (Fin dπ)}
    {wTilde : EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin d)}
    {H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin dπ)}
    {w₀ : EuclideanSpace ℝ (Fin d)} {ψ₀ : EuclideanSpace ℝ (Fin dπ)}
    (hwTilde : ContDiffOn ℝ 2 wTilde (Metric.ball ψ₀ δ))
    (hH : ContDiffOn ℝ 2 H (Metric.ball (w₀ + wStar, ψ₀ + ψStar) δ)) :
    ContDiffOn ℝ 2 (rlAugmentedQ β' β wStar ψStar wTilde H)
      (Metric.ball (WithLp.toLp 2 (w₀, ψ₀)) δ) := by
  let E₁ := EuclideanSpace ℝ (Fin d)
  let E₂ := EuclideanSpace ℝ (Fin dπ)
  let X := WithLp 2 (E₁ × E₂)
  let θ₀ : X := WithLp.toLp 2 (w₀, ψ₀)
  let fstC : X →L[ℝ] E₁ := WithLp.fstL 2 ℝ E₁ E₂
  let sndC : X →L[ℝ] E₂ := WithLp.sndL 2 ℝ E₁ E₂
  let shift : X → E₁ × E₂ := fun θ ↦ (θ.fst + wStar, θ.snd + ψStar)
  have hmap_snd : Set.MapsTo sndC (Metric.ball θ₀ δ) (Metric.ball ψ₀ δ) := by
    intro θ hθ
    rw [Metric.mem_ball, dist_eq_norm] at hθ ⊢
    exact (WithLp.norm_snd_le E₁ (θ - θ₀)).trans_lt hθ
  have hmap_shift : Set.MapsTo shift (Metric.ball θ₀ δ)
      (Metric.ball (w₀ + wStar, ψ₀ + ψStar) δ) := by
    intro θ hθ
    rw [Metric.mem_ball, dist_eq_norm] at hθ ⊢
    have hsub : shift θ - (w₀ + wStar, ψ₀ + ψStar) = ((θ - θ₀).fst, (θ - θ₀).snd) := by
      refine Prod.ext ?_ ?_
      · exact WithLp.ofLp_injective 2 (by ext i; simp [shift, θ₀]; rfl)
      · exact WithLp.ofLp_injective 2 (by ext i; simp [shift, θ₀]; rfl)
    rw [hsub, Prod.norm_def]
    exact max_lt ((WithLp.norm_fst_le E₁ (θ - θ₀)).trans_lt hθ)
      ((WithLp.norm_snd_le E₁ (θ - θ₀)).trans_lt hθ)
  have hwTilde_comp := hwTilde.comp sndC.contDiff.contDiffOn hmap_snd
  have hshift_eq : shift =
      fun θ : X ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂ θ) + (wStar, ψStar) := rfl
  have hshift_cd : ContDiffOn ℝ 2 shift (Metric.ball θ₀ δ) := by
    rw [hshift_eq]
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).toContinuousLinearMap.contDiff.add
      contDiff_const).contDiffOn
  have hH_comp := hH.comp hshift_cd hmap_shift
  have h1 := (fstC.contDiff.contDiffOn.const_smul (1 - β')).add (hwTilde_comp.const_smul β')
  have h2 := sndC.contDiff.contDiffOn.add (hH_comp.const_smul β)
  have hQ_eq : rlAugmentedQ β' β wStar ψStar wTilde H =
      fun θ : X ↦ WithLp.inlL 2 ℝ E₁ E₂ ((1 - β') • θ.fst + β' • wTilde θ.snd) +
        WithLp.inrL 2 ℝ E₁ E₂ (θ.snd + β • H (θ.fst + wStar, θ.snd + ψStar)) := by
    ext θ
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp [rlAugmentedQ_apply]
  rw [hQ_eq]
  exact ((WithLp.inlL 2 ℝ E₁ E₂).contDiff.contDiffOn.comp h1 (Set.mapsTo_univ _ _)).add
    ((WithLp.inrL 2 ℝ E₁ E₂).contDiff.contDiffOn.comp h2 (Set.mapsTo_univ _ _))

/-- Second-derivative uniform bound on `Metric.ball θ₀ (δ / 2)` from `ContDiffOn ℝ 2 Q
(Metric.ball θ₀ δ)` in finite dimension. -/
theorem exists_hessian_bound_of_contDiffOn {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {Q : X → X} {θ₀ : X} {δ : ℝ} (hδ : 0 < δ)
    (hQ_c2 : ContDiffOn ℝ 2 Q (Metric.ball θ₀ δ)) :
    ∃ MQ : ℝ, ∀ z ∈ Metric.ball θ₀ (δ / 2), ‖fderiv ℝ (fderiv ℝ Q) z‖ ≤ MQ := by
  have hcont : ContinuousOn (fun z ↦ ‖fderiv ℝ (fderiv ℝ Q) z‖) (Metric.ball θ₀ δ) :=
    ((hQ_c2.fderiv_of_isOpen Metric.isOpen_ball (m := 1)
      (by norm_num)).continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by norm_num)).norm
  obtain ⟨z₀, _, hz₀⟩ := (isCompact_closedBall θ₀ (δ / 2)).exists_isMaxOn
    ⟨θ₀, Metric.mem_closedBall_self (half_pos hδ).le⟩
    (hcont.mono (Metric.closedBall_subset_ball (half_lt_self hδ)))
  exact ⟨‖fderiv ℝ (fderiv ℝ Q) z₀‖, fun z hz ↦ hz₀ (Metric.ball_subset_closedBall hz)⟩

/-- Global Lipschitz bound for `rlAugmentedQ` from global Lipschitz bounds on `wTilde` and `H`. -/
theorem rlAugmentedQ_lipschitz {d dπ : ℕ} {β' β Kw KH : ℝ} (hKw : 0 ≤ Kw) (hKH : 0 ≤ KH)
    {wStar : EuclideanSpace ℝ (Fin d)} {ψStar : EuclideanSpace ℝ (Fin dπ)}
    {wTilde : EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin d)}
    {H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin dπ)}
    (hwTilde : ∀ ψ₁ ψ₂, ‖wTilde ψ₁ - wTilde ψ₂‖ ≤ Kw * ‖ψ₁ - ψ₂‖)
    (hH : ∀ p₁ p₂, ‖H p₁ - H p₂‖ ≤ KH * ‖p₁ - p₂‖)
    (θ₁ θ₂ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ))) :
    ‖rlAugmentedQ β' β wStar ψStar wTilde H θ₁ -
        rlAugmentedQ β' β wStar ψStar wTilde H θ₂‖ ≤
      (|1 - β'| + |β'| * Kw + 1 + |β| * KH) * ‖θ₁ - θ₂‖ := by
  have hfst : ‖(rlAugmentedQ β' β wStar ψStar wTilde H θ₁ -
      rlAugmentedQ β' β wStar ψStar wTilde H θ₂).fst‖ ≤
      (|1 - β'| + |β'| * Kw) * ‖θ₁ - θ₂‖ := by
    have heq : (rlAugmentedQ β' β wStar ψStar wTilde H θ₁ -
        rlAugmentedQ β' β wStar ψStar wTilde H θ₂).fst =
        (1 - β') • (θ₁.fst - θ₂.fst) + β' • (wTilde θ₁.snd - wTilde θ₂.snd) := by
      simp [smul_sub]; abel
    rw [heq]
    calc
      ‖(1 - β') • (θ₁.fst - θ₂.fst) + β' • (wTilde θ₁.snd - wTilde θ₂.snd)‖
        ≤ ‖(1 - β') • (θ₁.fst - θ₂.fst)‖ + ‖β' • (wTilde θ₁.snd - wTilde θ₂.snd)‖ :=
          norm_add_le _ _
      _ = |1 - β'| * ‖(θ₁ - θ₂).fst‖ + |β'| * ‖wTilde θ₁.snd - wTilde θ₂.snd‖ := by
          simp [norm_smul, Real.norm_eq_abs]
      _ ≤ |1 - β'| * ‖θ₁ - θ₂‖ + |β'| * (Kw * ‖(θ₁ - θ₂).snd‖) := by
          gcongr
          · exact WithLp.norm_fst_le _ _
          · exact hwTilde _ _
      _ ≤ |1 - β'| * ‖θ₁ - θ₂‖ + |β'| * (Kw * ‖θ₁ - θ₂‖) := by
          gcongr; exact WithLp.norm_snd_le _ _
      _ = (|1 - β'| + |β'| * Kw) * ‖θ₁ - θ₂‖ := by ring
  have hsnd : ‖(rlAugmentedQ β' β wStar ψStar wTilde H θ₁ -
      rlAugmentedQ β' β wStar ψStar wTilde H θ₂).snd‖ ≤
      (1 + |β| * KH) * ‖θ₁ - θ₂‖ := by
    have heq : (rlAugmentedQ β' β wStar ψStar wTilde H θ₁ -
        rlAugmentedQ β' β wStar ψStar wTilde H θ₂).snd =
        (θ₁.snd - θ₂.snd) +
          β • (H (θ₁.fst + wStar, θ₁.snd + ψStar) - H (θ₂.fst + wStar, θ₂.snd + ψStar)) := by
      simp [smul_sub]; abel
    rw [heq]
    have hp : ‖(θ₁.fst + wStar, θ₁.snd + ψStar) - (θ₂.fst + wStar, θ₂.snd + ψStar)‖ ≤
        ‖θ₁ - θ₂‖ := by
      have hsub : (θ₁.fst + wStar, θ₁.snd + ψStar) - (θ₂.fst + wStar, θ₂.snd + ψStar) =
          ((θ₁ - θ₂).fst, (θ₁ - θ₂).snd) := by ext <;> simp
      rw [hsub, Prod.norm_def]
      exact max_le (WithLp.norm_fst_le _ _) (WithLp.norm_snd_le _ _)
    calc
      ‖(θ₁.snd - θ₂.snd) +
          β • (H (θ₁.fst + wStar, θ₁.snd + ψStar) - H (θ₂.fst + wStar, θ₂.snd + ψStar))‖
        ≤ ‖(θ₁ - θ₂).snd‖ + ‖β • (H (θ₁.fst + wStar, θ₁.snd + ψStar) -
            H (θ₂.fst + wStar, θ₂.snd + ψStar))‖ := norm_add_le _ _
      _ = ‖(θ₁ - θ₂).snd‖ + |β| * ‖H (θ₁.fst + wStar, θ₁.snd + ψStar) -
            H (θ₂.fst + wStar, θ₂.snd + ψStar)‖ := by
          simp [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖θ₁ - θ₂‖ + |β| * (KH * ‖θ₁ - θ₂‖) := by
          gcongr
          · exact WithLp.norm_snd_le _ _
          · exact (hH _ _).trans (mul_le_mul_of_nonneg_left hp hKH)
      _ = (1 + |β| * KH) * ‖θ₁ - θ₂‖ := by ring
  exact (norm_withLp_le_add _).trans <|
    (add_le_add hfst hsnd).trans_eq (by ring)

/-- Pointwise commutator Jacobian for augmented consolidation `Q` and expansion `P_e` at
`(w₀, ψ₀)`:
`[[0, -(α * β') • (R_e ∘ J_ψ)], [(α * β) • (H_w ∘ R_e), 0]]`. -/
theorem commutatorJacobian_rlAugmentedQ {E : Type*} {d dπ : ℕ}
    (α β' β γRL : ℝ) (r : E → ℝ) (φ φ' : E → EuclideanSpace ℝ (Fin d))
    (wStar : EuclideanSpace ℝ (Fin d)) (ψStar : EuclideanSpace ℝ (Fin dπ))
    (wTilde : EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin dπ))
    (w₀ : EuclideanSpace ℝ (Fin d)) (ψ₀ : EuclideanSpace ℝ (Fin dπ))
    (hwTilde : DifferentiableAt ℝ wTilde ψ₀)
    (hH : DifferentiableAt ℝ H (w₀ + wStar, ψ₀ + ψStar)) (e : E) :
    commutatorJacobian (fderiv ℝ (rlAugmentedQ β' β wStar ψStar wTilde H) (WithLp.toLp 2 (w₀, ψ₀)))
        (fderiv ℝ (rlExpansion (dπ := dπ) α r γRL φ φ' wStar e) (WithLp.toLp 2 (w₀, ψ₀))) =
      ContinuousLinearMap.blockOp 0
        (-(α * β') • ((InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e)).comp
          (fderiv ℝ wTilde ψ₀)))
        ((α * β) • (((fderiv ℝ H (w₀ + wStar, ψ₀ + ψStar)).comp
            (ContinuousLinearMap.inl ℝ _ _)).comp
          (InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e)))) 0 := by
  set Jψ := fderiv ℝ wTilde ψ₀
  set Hw := (fderiv ℝ H (w₀ + wStar, ψ₀ + ψStar)).comp (ContinuousLinearMap.inl ℝ
    (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin dπ)))
  set Hψ := (fderiv ℝ H (w₀ + wStar, ψ₀ + ψStar)).comp (ContinuousLinearMap.inr ℝ
    (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin dπ)))
  set Re := InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e)
  rw [commutatorJacobian_def, fderiv_rlAugmentedQ β' β wStar ψStar wTilde H w₀ ψ₀ hwTilde hH,
    fderiv_rlExpansion α r γRL φ φ' wStar e _, rlExpansionJacobian_def]
  change ContinuousLinearMap.blockOp ((1 - β') • 1) (β' • Jψ) (β • Hw) (1 + β • Hψ) ∘L
      ContinuousLinearMap.blockOp (1 + α • Re) 0 0 1 -
      ContinuousLinearMap.blockOp (1 + α • Re) 0 0 1 ∘L
      ContinuousLinearMap.blockOp ((1 - β') • 1) (β' • Jψ) (β • Hw) (1 + β • Hψ) =
    ContinuousLinearMap.blockOp 0 (-(α * β') • (Re.comp Jψ)) ((α * β) • (Hw.comp Re)) 0
  rw [ContinuousLinearMap.blockOp_comp_blockOp, ContinuousLinearMap.blockOp_comp_blockOp,
    ← ContinuousLinearMap.blockOp_sub, ContinuousLinearMap.blockOp_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (refine ContinuousLinearMap.ext fun x ↦ ?_
     simp only [sub_apply, add_apply,
       ContinuousLinearMap.comp_apply, smul_apply,
       one_apply_eq_self, zero_apply,
       map_zero, map_add, map_smul]
     module)

/-- Expected commutator Jacobian `barΣ` for augmented consolidation `Q` at `(w₀, ψ₀)`:
`barΣ = [[0, (α * β') • (M ∘ J_ψ)], [-(α * β) • (H_w ∘ M), 0]]`. -/
theorem expectedCommutatorJacobian_rlAugmentedQ {E : Type*} [MeasurableSpace E]
    (μE : Measure E) {d dπ : ℕ}
    (α β' β γRL : ℝ) (r : E → ℝ) (φ φ' : E → EuclideanSpace ℝ (Fin d))
    (wStar : EuclideanSpace ℝ (Fin d)) (ψStar : EuclideanSpace ℝ (Fin dπ))
    (wTilde : EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin dπ))
    (w₀ : EuclideanSpace ℝ (Fin d)) (ψ₀ : EuclideanSpace ℝ (Fin dπ))
    (hwTilde : DifferentiableAt ℝ wTilde ψ₀)
    (hH : DifferentiableAt ℝ H (w₀ + wStar, ψ₀ + ψStar))
    (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hR_int : Integrable (fun e ↦ InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e)) μE)
    (hM_eq : ∫ e, InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e) ∂μE = -M)
    (h_int : ∀ x, Integrable (fun e ↦ commutatorJacobian
      (fderiv ℝ (rlAugmentedQ β' β wStar ψStar wTilde H) (WithLp.toLp 2 (w₀, ψ₀)))
      (fderiv ℝ (rlExpansion (dπ := dπ) α r γRL φ φ' wStar e) (WithLp.toLp 2 (w₀, ψ₀))) x) μE)
    (h_bound : ∃ C : ℝ, ∀ x,
      ‖∫ e, commutatorJacobian
        (fderiv ℝ (rlAugmentedQ β' β wStar ψStar wTilde H) (WithLp.toLp 2 (w₀, ψ₀)))
        (fderiv ℝ (rlExpansion (dπ := dπ) α r γRL φ φ' wStar e) (WithLp.toLp 2 (w₀, ψ₀))) x ∂μE‖ ≤
        C * ‖x‖) :
    expectedCommutatorJacobian (rlAugmentedQ β' β wStar ψStar wTilde H)
        (rlExpansion α r γRL φ φ' wStar) (WithLp.toLp 2 (w₀, ψ₀)) μE h_int h_bound =
      ContinuousLinearMap.blockOp 0
        ((α * β') • (M.comp (fderiv ℝ wTilde ψ₀)))
        (-(α * β) • (((fderiv ℝ H (w₀ + wStar, ψ₀ + ψStar)).comp
            (ContinuousLinearMap.inl ℝ _ _)).comp M)) 0 := by
  set Jψ := fderiv ℝ wTilde ψ₀
  set Hw := (fderiv ℝ H (w₀ + wStar, ψ₀ + ψStar)).comp (ContinuousLinearMap.inl ℝ
    (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin dπ)))
  let inlC := WithLp.inlL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin dπ))
  let inrC := WithLp.inrL 2 ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin dπ))
  ext x
  rw [expectedCommutatorJacobian_apply]
  have h1 : (fun e ↦ commutatorJacobian
      (fderiv ℝ (rlAugmentedQ β' β wStar ψStar wTilde H) (WithLp.toLp 2 (w₀, ψ₀)))
      (fderiv ℝ (rlExpansion (dπ := dπ) α r γRL φ φ' wStar e) (WithLp.toLp 2 (w₀, ψ₀))) x) =
      fun e ↦ inlC (-(α * β') • (InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e))
          (Jψ x.snd)) +
        inrC ((α * β) • Hw ((InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e)) x.fst)) := by
    ext e
    rw [commutatorJacobian_rlAugmentedQ α β' β γRL r φ φ' wStar ψStar wTilde H w₀ ψ₀
      hwTilde hH e]
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp [inlC, inrC, Jψ, Hw]
  rw [h1]
  have hint_R1 : Integrable
      (fun e ↦ (InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e)) x.fst) μE :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) x.fst).integrable_comp hR_int
  have hint_R2 : Integrable
      (fun e ↦ (InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e)) (Jψ x.snd)) μE :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (Jψ x.snd)).integrable_comp hR_int
  have hint_fst : Integrable
      (fun e ↦ -(α * β') • (InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e)) (Jψ x.snd))
      μE :=
    hint_R2.smul (-(α * β'))
  have hint_snd : Integrable
      (fun e ↦ (α * β) • Hw ((InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e)) x.fst)) μE :=
    (Hw.integrable_comp hint_R1).smul (α * β)
  rw [integral_add (inlC.integrable_comp hint_fst) (inrC.integrable_comp hint_snd),
    inlC.integral_comp_comm hint_fst, inrC.integral_comp_comm hint_snd,
    integral_smul, integral_smul, Hw.integral_comp_comm hint_R1,
    ← ContinuousLinearMap.integral_apply hR_int (Jψ x.snd),
    ← ContinuousLinearMap.integral_apply hR_int x.fst, hM_eq]
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp only [inlC, inrC, WithLp.inlL_apply, WithLp.inrL_apply, WithLp.ofLp_add, Prod.fst_add,
      WithLp.ofLp_toLp, add_zero, ContinuousLinearMap.blockOp_apply, zero_apply, zero_add,
      smul_apply, neg_apply, ContinuousLinearMap.comp_apply, smul_neg, Jψ]
    rw [neg_smul, neg_neg]
  · simp only [inlC, inrC, WithLp.inlL_apply, WithLp.inrL_apply, WithLp.ofLp_add, WithLp.ofLp_neg,
      Prod.snd_add, Prod.snd_neg, WithLp.ofLp_toLp, zero_add, ContinuousLinearMap.blockOp_apply,
      zero_apply, add_zero, smul_apply, neg_apply, ContinuousLinearMap.comp_apply, map_neg,
      smul_neg, neg_zero, Hw]
    rw [neg_smul]

/-- Feature-coverage condition: the composite operator `H_w ∘L M` has maximal rank
`min (finrank ℝ E₂) (finrank ℝ E₁)`. -/
def RLFeatureCoverage {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (H_w : E₁ →L[ℝ] E₂) (M : E₁ →L[ℝ] E₁) : Prop :=
  Module.finrank ℝ (LinearMap.range (H_w.comp M).toLinearMap) =
    min (Module.finrank ℝ E₂) (Module.finrank ℝ E₁)

/-- Definitional characterization of `RLFeatureCoverage`. -/
theorem rlFeatureCoverage_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (H_w : E₁ →L[ℝ] E₂) (M : E₁ →L[ℝ] E₁) :
    RLFeatureCoverage H_w M ↔
      Module.finrank ℝ (LinearMap.range (H_w.comp M).toLinearMap) =
        min (Module.finrank ℝ E₂) (Module.finrank ℝ E₁) := by
  rw [RLFeatureCoverage]

/-- Policy-identifiability condition: the composite operator `M ∘L J_ψ` has maximal rank
`min (finrank ℝ E₁) (finrank ℝ E₂)`. -/
def RLPolicyIdentifiable {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (M : E₁ →L[ℝ] E₁) (J_ψ : E₂ →L[ℝ] E₁) : Prop :=
  Module.finrank ℝ (LinearMap.range (M.comp J_ψ).toLinearMap) =
    min (Module.finrank ℝ E₁) (Module.finrank ℝ E₂)

/-- Definitional characterization of `RLPolicyIdentifiable`. -/
theorem rlPolicyIdentifiable_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    (M : E₁ →L[ℝ] E₁) (J_ψ : E₂ →L[ℝ] E₁) :
    RLPolicyIdentifiable M J_ψ ↔
      Module.finrank ℝ (LinearMap.range (M.comp J_ψ).toLinearMap) =
        min (Module.finrank ℝ E₁) (Module.finrank ℝ E₂) := by
  rw [RLPolicyIdentifiable]

/-- When `M` is positive definite on a finite-dimensional real inner product space,
`RLPolicyIdentifiable M J_ψ` is equivalent to `J_ψ` having rank
`min (finrank ℝ E₁) (finrank ℝ E₂)`. -/
theorem rlPolicyIdentifiable_iff_of_posDef {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {M : E₁ →L[ℝ] E₁} (hM_pd : ∀ x : E₁, x ≠ 0 → 0 < ⟪x, M x⟫_ℝ) (J_ψ : E₂ →L[ℝ] E₁) :
    RLPolicyIdentifiable M J_ψ ↔
      Module.finrank ℝ (LinearMap.range J_ψ.toLinearMap) =
        min (Module.finrank ℝ E₁) (Module.finrank ℝ E₂) := by
  rw [rlPolicyIdentifiable_iff, (finrank_range_comp_eq_of_posDef hM_pd J_ψ).2]

/-- Nonzero scalar multiplication preserves the range of a continuous linear map. -/
theorem finrank_range_smul_eq {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {c : ℝ} (hc : c ≠ 0) (A : E₁ →L[ℝ] E₂) :
    LinearMap.range (c • A).toLinearMap = LinearMap.range A.toLinearMap := by
  ext y
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, smul_apply]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨c • x, by rwa [map_smul]⟩,
    fun ⟨x, hx⟩ ↦ ⟨c⁻¹ • x, by rw [map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, hx]⟩⟩

/-- Bochner integrability of the rank-one TD outer-product field `φ_e ⊗ Δ_eᵀ`. -/
theorem rl_rankOne_integrable {E : Type*} [MeasurableSpace E] (μE : Measure E) [IsFiniteMeasure μE]
    {d : ℕ} {γRL Kφ : ℝ} {φ φ' : E → EuclideanSpace ℝ (Fin d)}
    (hφ_meas : AEStronglyMeasurable φ μE) (hφ'_meas : AEStronglyMeasurable φ' μE)
    (hφ_bound : ∀ e, ‖φ e‖ * ‖tdDelta γRL φ φ' e‖ ≤ Kφ) :
    Integrable (fun e ↦ InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e)) μE := by
  have hΔ_meas : AEStronglyMeasurable (fun e ↦ tdDelta γRL φ φ' e) μE :=
    (hφ'_meas.const_smul γRL).sub hφ_meas
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hdecomp : (fun e ↦ InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e)) =
      fun e ↦ ∑ i : Fin d, ∑ j : Fin d,
        (φ e i * tdDelta γRL φ φ' e j) • InnerProductSpace.rankOne ℝ (b i) (b j) := by
    refine funext fun e ↦ ContinuousLinearMap.ext fun x ↦ ?_
    simp only [sum_apply, smul_apply, InnerProductSpace.rankOne_apply]
    have hφ_eq : φ e = ∑ i : Fin d, φ e i • b i := by
      have hr := b.sum_repr (φ e)
      refine hr.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [b.repr_apply_apply, EuclideanSpace.basisFun_inner (Fin d) ℝ (φ e) i]
    have hΔ_eq : tdDelta γRL φ φ' e = ∑ j : Fin d, tdDelta γRL φ φ' e j • b j := by
      have hr := b.sum_repr (tdDelta γRL φ φ' e)
      refine hr.symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [b.repr_apply_apply, EuclideanSpace.basisFun_inner (Fin d) ℝ (tdDelta γRL φ φ' e) j]
    conv_lhs => rw [hφ_eq, hΔ_eq, sum_inner, Finset.sum_smul]
    simp_rw [inner_smul_left, RCLike.conj_to_real, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, smul_smul]; congr 1; ring
  have hR_meas : AEStronglyMeasurable
      (fun e ↦ InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e)) μE := by
    rw [hdecomp]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
    have hi : AEStronglyMeasurable (fun e ↦ φ e i) μE :=
      (EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hφ_meas
    have hj : AEStronglyMeasurable (fun e ↦ tdDelta γRL φ φ' e j) μE :=
      (EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable hΔ_meas
    exact (hi.mul hj).smul aestronglyMeasurable_const
  exact Integrable.of_bound hR_meas Kφ (Eventually.of_forall fun e ↦ by
    rw [InnerProductSpace.norm_rankOne]
    exact hφ_bound e)

/-- Strong measurability of `rlExpansion` in the sample variable `e`. -/
theorem rl_expansion_aestronglyMeasurable {E : Type*} [MeasurableSpace E] (μE : Measure E)
    {d dπ : ℕ} {α γRL : ℝ} {r : E → ℝ} {φ φ' : E → EuclideanSpace ℝ (Fin d)}
    {wStar : EuclideanSpace ℝ (Fin d)}
    (hφ_meas : AEStronglyMeasurable φ μE) (hφ'_meas : AEStronglyMeasurable φ' μE)
    (hr_meas : AEStronglyMeasurable r μE) :
    ∀ y : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ)),
      AEStronglyMeasurable (fun e ↦ rlExpansion α r γRL φ φ' wStar e y) μE := by
  intro y
  have hΔ_meas : AEStronglyMeasurable (fun e ↦ tdDelta γRL φ φ' e) μE :=
    (hφ'_meas.const_smul γRL).sub hφ_meas
  have h_inner : AEStronglyMeasurable (fun e ↦ ⟪tdDelta γRL φ φ' e, y.fst + wStar⟫_ℝ) μE :=
    (continuous_id.inner continuous_const).comp_aestronglyMeasurable hΔ_meas
  have h_smul : AEStronglyMeasurable
      (fun e ↦ α • (tdError r γRL φ φ' (y.fst + wStar) e • φ e)) μE :=
    ((hr_meas.add h_inner).smul hφ_meas).const_smul α
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin dπ))).symm.continuous.comp_aestronglyMeasurable
    ((aestronglyMeasurable_const.add h_smul).prodMk aestronglyMeasurable_const)

/-- Nonzero singular-value and rank bounds for the off-diagonal blocks `L` and `U`. -/
theorem rl_commutator_bounds {d dπ : ℕ} (hd : 0 < d) (hdπ : 0 < dπ)
    {α β' β : ℝ} (hα : 0 < α) (hβ' : 0 < β') (hβ : 0 < β)
    {Hw : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin dπ)}
    {M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {Jψ : EuclideanSpace ℝ (Fin dπ) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hC1 : RLFeatureCoverage Hw M) (hC2 : RLPolicyIdentifiable M Jψ) :
    let L := -(α * β) • (Hw.comp M)
    let U := (α * β') • (M.comp Jψ)
    let μ₀ := min (α * β * (Hw.comp M).smallestNonzeroSingularValue)
      (α * β' * (M.comp Jψ).smallestNonzeroSingularValue)
    L ≠ 0 ∧ U ≠ 0 ∧ 0 < μ₀ ∧
      L.smallestNonzeroSingularValue = α * β * (Hw.comp M).smallestNonzeroSingularValue ∧
      U.smallestNonzeroSingularValue = α * β' * (M.comp Jψ).smallestNonzeroSingularValue ∧
      Module.finrank ℝ (LinearMap.range L.toLinearMap) = min dπ d ∧
      Module.finrank ℝ (LinearMap.range U.toLinearMap) = min d dπ := by
  intro L U μ₀
  have hrkL : Module.finrank ℝ (LinearMap.range L.toLinearMap) = min dπ d := by
    dsimp only [L]
    rw [finrank_range_smul_eq (by nlinarith : -(α * β) ≠ 0)]
    simpa [RLFeatureCoverage, finrank_euclideanSpace_fin] using hC1
  have hrkU : Module.finrank ℝ (LinearMap.range U.toLinearMap) = min d dπ := by
    dsimp only [U]
    rw [finrank_range_smul_eq (by positivity : α * β' ≠ 0)]
    simpa [RLPolicyIdentifiable, finrank_euclideanSpace_fin] using hC2
  have hL_ne : L ≠ 0 := by
    intro h0
    rw [h0, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot] at hrkL
    omega
  have hU_ne : U ≠ 0 := by
    intro h0
    rw [h0, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot] at hrkU
    omega
  have hHwM_ne : Hw.comp M ≠ 0 := fun h0 ↦ hL_ne (by simp [L, h0])
  have hMJ_ne : M.comp Jψ ≠ 0 := fun h0 ↦ hU_ne (by simp [U, h0])
  have hsv_L : L.smallestNonzeroSingularValue =
      α * β * (Hw.comp M).smallestNonzeroSingularValue := by
    dsimp only [L]
    rw [ContinuousLinearMap.smallestNonzeroSingularValue_smul,
      Real.norm_of_nonpos (by nlinarith), neg_neg]
  have hsv_U : U.smallestNonzeroSingularValue =
      α * β' * (M.comp Jψ).smallestNonzeroSingularValue := by
    dsimp only [U]
    rw [ContinuousLinearMap.smallestNonzeroSingularValue_smul, Real.norm_of_nonneg (by positivity)]
  have h1 := (ContinuousLinearMap.smallestNonzeroSingularValue_pos_iff (Hw.comp M)).mpr hHwM_ne
  have h2 := (ContinuousLinearMap.smallestNonzeroSingularValue_pos_iff (M.comp Jψ)).mpr hMJ_ne
  exact ⟨hL_ne, hU_ne, lt_min (by positivity) (by positivity), hsv_L, hsv_U, hrkL, hrkU⟩

/-- Structural nondegeneracy of the expected commutator Jacobian `barSigma` for augmented
actor-critic consolidation: under `0 < d`, `0 < dπ`, `0 < α`, `0 < β'`, `0 < β`,
`RLFeatureCoverage`, and `RLPolicyIdentifiable`, `barSigma` is injective on the identifiable
subspace `V = range(Lᵀ) × range(Uᵀ)` of dimension `2 * min d dπ` (so `V = ⊤` when `d = dπ`), with
positive smallest nonzero singular value
`μ₀ = min (α * β * (H_w ∘L M).smallestNonzeroSingularValue)
  (α * β' * (M ∘L J_ψ).smallestNonzeroSingularValue)` and coercivity `μ₀ * ‖x‖ ≤ ‖barSigma x‖` on
`V`. -/
theorem rl_augmented_nondeg_jacobian {E : Type*} [MeasurableSpace E]
    (μE : Measure E) {d dπ : ℕ} (hd : 0 < d) (hdπ : 0 < dπ)
    {α β' β γRL : ℝ} (hα : 0 < α) (hβ' : 0 < β') (hβ : 0 < β)
    (r : E → ℝ) (φ φ' : E → EuclideanSpace ℝ (Fin d))
    (wStar : EuclideanSpace ℝ (Fin d)) (ψStar : EuclideanSpace ℝ (Fin dπ))
    (wTilde : EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin dπ))
    (hwTilde : DifferentiableAt ℝ wTilde 0) (hH : DifferentiableAt ℝ H (wStar, ψStar))
    (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hR_int : Integrable (fun e ↦ InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e)) μE)
    (hM_eq : ∫ e, InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e) ∂μE = -M)
    (hC1 : RLFeatureCoverage
      ((fderiv ℝ H (wStar, ψStar)).comp (ContinuousLinearMap.inl ℝ _ _)) M)
    (hC2 : RLPolicyIdentifiable M (fderiv ℝ wTilde 0))
    (h_int : ∀ x, Integrable (fun e ↦ commutatorJacobian
      (fderiv ℝ (rlAugmentedQ β' β wStar ψStar wTilde H) 0)
      (fderiv ℝ (rlExpansion (dπ := dπ) α r γRL φ φ' wStar e) 0) x) μE)
    (h_bound : ∃ C : ℝ, ∀ x,
      ‖∫ e, commutatorJacobian
        (fderiv ℝ (rlAugmentedQ β' β wStar ψStar wTilde H) 0)
        (fderiv ℝ (rlExpansion (dπ := dπ) α r γRL φ φ' wStar e) 0) x ∂μE‖ ≤ C * ‖x‖) :
    let Hw := (fderiv ℝ H (wStar, ψStar)).comp (ContinuousLinearMap.inl ℝ _ _)
    let Jψ := fderiv ℝ wTilde 0
    let L := -(α * β) • (Hw.comp M)
    let U := (α * β') • (M.comp Jψ)
    let V := identifiableSubspace L U
    let barSigma := expectedCommutatorJacobian (rlAugmentedQ β' β wStar ψStar wTilde H)
      (rlExpansion α r γRL φ φ' wStar) 0 μE h_int h_bound
    let μ₀ := min (α * β * (Hw.comp M).smallestNonzeroSingularValue)
      (α * β' * (M.comp Jψ).smallestNonzeroSingularValue)
    0 < μ₀ ∧
      Function.Injective (barSigma.comp V.subtypeL) ∧
      (barSigma.comp V.subtypeL).smallestNonzeroSingularValue = μ₀ ∧
      barSigma.smallestNonzeroSingularValue = μ₀ ∧
      (∀ x ∈ V, μ₀ * ‖x‖ ≤ ‖barSigma x‖) ∧
      Module.finrank ℝ V = 2 * min d dπ ∧
      (d = dπ → V = ⊤) := by
  intro Hw Jψ L U V barSigma μ₀
  have hbar : barSigma = ContinuousLinearMap.blockOp 0 U L 0 := by
    have hbar_eq := expectedCommutatorJacobian_rlAugmentedQ μE α β' β γRL r φ φ' wStar ψStar
      wTilde H 0 0 hwTilde (by simpa [zero_add] using hH) M hR_int hM_eq h_int h_bound
    refine hbar_eq.trans ?_
    simp only [zero_add, Hw, Jψ, L, U]
  obtain ⟨hL_ne, hU_ne, hμ₀_pos, hsv_L, hsv_U, hrkL, hrkU⟩ :=
    rl_commutator_bounds hd hdπ hα hβ' hβ hC1 hC2
  have hμ₀_eq : min L.smallestNonzeroSingularValue U.smallestNonzeroSingularValue = μ₀ := by
    rw [hsv_L, hsv_U]
  refine ⟨hμ₀_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbar]; exact injective_blockOp_offDiag_subtypeL L U
  · rw [hbar, smallestNonzeroSingularValue_blockOp_offDiag_subtypeL hL_ne hU_ne, hμ₀_eq]
  · rw [hbar, smallestNonzeroSingularValue_blockOp_offDiag hL_ne hU_ne, hμ₀_eq]
  · intro x hx; rw [hbar, ← hμ₀_eq]; exact blockOp_offDiag_coercive_on_identifiableSubspace L U x hx
  · rw [finrank_identifiableSubspace, hrkL, hrkU, min_comm dπ d]; omega
  · intro hdd; subst hdd
    have hdimV : Module.finrank ℝ V =
        Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) := by
      rw [finrank_identifiableSubspace, hrkL, hrkU, min_self]
      have heq : Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) =
          Module.finrank ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
        LinearEquiv.finrank_eq
          (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      rw [heq, Module.finrank_prod, finrank_euclideanSpace_fin]
    exact Submodule.eq_top_of_finrank_eq hdimV

end AugmentedActorCritic

end Papers.arxiv_2605_09968
