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

public import Papers.arxiv_2605_09968.DomainActorCriticAugmented

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consolidation-Expansion Operator Mechanics: Actor-Critic Order-Gap Sensitivity and Witness

This module formalizes local order-gap sensitivity on the identifiable actor-critic subspace,
its global square-dimension specialization, the noisy effective-equilibrium bound, and an explicit
`2 × 2` joint witness from Section 4.9 of Debashis Guha's preprint *"Consolidation-Expansion
Operator Mechanics: A Unified Framework for Adaptive Learning"* (`arXiv:2605.09968v2`), inside
`namespace Papers.arxiv_2605_09968`.

## Main declarations

1. **Noiseless and square-dimension order-gap sensitivity**:
   - `rl_local_orderGap_sensitivity_subspace` and `rl_local_orderGap_sensitivity_square`.
2. **Noisy effective-equilibrium order-gap sensitivity**:
   - `rl_noisy_orderGap_sensitivity_subspace`.
3. **Concrete joint witness**:
   - `rl_nondegenerate_witness`.

## Source correspondence

- `opmech_foundations.tex` (`arXiv:2605.09968v2`):
  - Section 4.9 (`sec:theory_domains`, *Reinforcement Learning: Linear Actor-Critic*,
    lines 2090--2108), Theorem `prop:rl_nondeg` and shared-dimension specialization:
    `rl_local_orderGap_sensitivity_subspace`, `rl_local_orderGap_sensitivity_square`,
    `rl_nondegenerate_witness`.
  - Section 4.9 (*Effective equilibrium and Jacobian reference point*, lines 1695--1716) together
    with Section 4.3 (`sec:effective_equilibrium`, Proposition `prop:noisy_nondeg`):
    `rl_noisy_orderGap_sensitivity_subspace`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2605_09968

section ActorCriticSensitivity

/-- Local order-gap sensitivity on the identifiable actor-critic subspace `V` for augmented
consolidation `rlAugmentedQ` and TD expansion `rlExpansion`: under `RLFeatureCoverage`,
`RLPolicyIdentifiable`, `0 < d`, `0 < dπ`, `0 < α`, `0 < β'`, `0 < β`, noiseless TD fixed point,
global Lipschitz bounds, and local `C²` regularity of `wTilde` and `H`, there exists `rad > 0`
such that `(μ₀ / 2) * ‖θ‖ ≤ ∫ e, orderGap Q P θ e ∂μE` for all `θ ∈ V` with `‖θ‖ ≤ rad`. -/
theorem rl_local_orderGap_sensitivity_subspace {E : Type*} [MeasurableSpace E]
    (μE : Measure E) [IsProbabilityMeasure μE]
    {d dπ : ℕ} (hd : 0 < d) (hdπ : 0 < dπ)
    {α β' β γRL δ Kw KH Kφ : ℝ}
    (hα : 0 < α) (hβ' : 0 < β') (hβ : 0 < β) (hδ : 0 < δ)
    (hKw : 0 ≤ Kw) (hKH : 0 ≤ KH) (hKφ : 0 ≤ Kφ)
    (r : E → ℝ) (φ φ' : E → EuclideanSpace ℝ (Fin d))
    (wStar : EuclideanSpace ℝ (Fin d)) (ψStar : EuclideanSpace ℝ (Fin dπ))
    (wTilde : EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin dπ))
    (hwTilde_zero : wTilde 0 = 0) (hH_zero : H (wStar, ψStar) = 0)
    (hTD_zero : ∀ᵐ e ∂μE, tdError r γRL φ φ' wStar e = 0)
    (hwTilde_lip : ∀ ψ₁ ψ₂, ‖wTilde ψ₁ - wTilde ψ₂‖ ≤ Kw * ‖ψ₁ - ψ₂‖)
    (hH_lip : ∀ p₁ p₂, ‖H p₁ - H p₂‖ ≤ KH * ‖p₁ - p₂‖)
    (hwTilde_c2 : ContDiffOn ℝ 2 wTilde (Metric.ball 0 δ))
    (hH_c2 : ContDiffOn ℝ 2 H (Metric.ball (wStar, ψStar) δ))
    (hφ_meas : AEStronglyMeasurable φ μE)
    (hφ'_meas : AEStronglyMeasurable φ' μE)
    (hr_meas : AEStronglyMeasurable r μE)
    (hφ_bound : ∀ e, ‖φ e‖ * ‖tdDelta γRL φ φ' e‖ ≤ Kφ)
    (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hM_eq : ∫ e, InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e) ∂μE = -M)
    (hC1 : RLFeatureCoverage
      ((fderiv ℝ H (wStar, ψStar)).comp (ContinuousLinearMap.inl ℝ _ _)) M)
    (hC2 : RLPolicyIdentifiable M (fderiv ℝ wTilde 0)) :
    let Hw := (fderiv ℝ H (wStar, ψStar)).comp (ContinuousLinearMap.inl ℝ _ _)
    let Jψ := fderiv ℝ wTilde 0
    let L := -(α * β) • (Hw.comp M)
    let U := (α * β') • (M.comp Jψ)
    let V := identifiableSubspace L U
    let μ₀ := min (α * β * (Hw.comp M).smallestNonzeroSingularValue)
      (α * β' * (M.comp Jψ).smallestNonzeroSingularValue)
    let Q := rlAugmentedQ β' β wStar ψStar wTilde H
    let P := rlExpansion (dπ := dπ) α r γRL φ φ' wStar
    ∃ rad > 0, ∀ θ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ)),
      θ ∈ V → ‖θ‖ ≤ rad → (μ₀ / 2) * ‖θ‖ ≤ ∫ e, orderGap Q P θ e ∂μE := by
  intro Hw Jψ L U V μ₀ Q P
  have hwTilde_diff : DifferentiableAt ℝ wTilde 0 :=
    (hwTilde_c2.differentiableOn (by norm_num) 0 (Metric.mem_ball_self hδ)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  have hH_diff : DifferentiableAt ℝ H (wStar, ψStar) :=
    (hH_c2.differentiableOn (by norm_num) _ (Metric.mem_ball_self hδ)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  have hR_int := rl_rankOne_integrable μE hφ_meas hφ'_meas hφ_bound
  have hP_meas := rl_expansion_aestronglyMeasurable (dπ := dπ) (α := α) (r := r) (γRL := γRL)
    (wStar := wStar) μE hφ_meas hφ'_meas hr_meas
  have hQ_c2 : ContDiffOn ℝ 2 Q (Metric.ball 0 δ) := by
    dsimp only [Q]
    have h0 : WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin d)), (0 : EuclideanSpace ℝ (Fin dπ))) =
        0 := rfl
    rw [← h0]
    exact rlAugmentedQ_contDiffOn (β' := β') (β := β) hwTilde_c2 (by simpa using hH_c2)
  have hQ_c2_half : ContDiffOn ℝ 2 Q (Metric.ball 0 (δ / 2)) :=
    hQ_c2.mono (Metric.ball_subset_ball (half_le_self hδ.le))
  obtain ⟨MQ, hQ_hess⟩ := exists_hessian_bound_of_contDiffOn hδ hQ_c2
  have hQ_fix : Q 0 = 0 := rlAugmentedQ_zero β' β wStar ψStar wTilde H hwTilde_zero hH_zero
  have hP_fix : ∀ᵐ e ∂μE, P e 0 = 0 :=
    hTD_zero.mono fun _ he ↦ rlExpansion_zero_of_tdError_eq_zero dπ α r γRL φ φ' wStar he
  set ρ : ℝ := |1 - β'| + |β'| * Kw + 1 + |β| * KH
  set L_P : ℝ := 1 + |α| * Kφ
  have hQ_lip : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖ :=
    rlAugmentedQ_lipschitz hKw hKH hwTilde_lip hH_lip
  have hP_lip : ∀ e θ₁ θ₂, ‖P e θ₁ - P e θ₂‖ ≤ L_P * ‖θ₁ - θ₂‖ :=
    rlExpansion_lipschitz α r γRL φ φ' wStar hKφ hφ_bound
  have hP_c2 : ∀ᵐ e ∂μE, ContDiffOn ℝ 2 (P e) (Metric.ball 0 (δ / 2)) :=
    Eventually.of_forall fun e ↦
      (rlExpansion_contDiff_and_hessian_zero α r γRL φ φ' wStar e).1.contDiffOn
  have hP_hess : ∀ᵐ e ∂μE, ∀ z ∈ Metric.ball 0 (δ / 2), ‖fderiv ℝ (fderiv ℝ (P e)) z‖ ≤ (0 : ℝ) :=
    Eventually.of_forall fun e z _ ↦ by
      rw [(rlExpansion_contDiff_and_hessian_zero α r γRL φ φ' wStar e).2 z, norm_zero]
  have hP_diff := ae_differentiableAt_of_ae_contDiffOn (half_pos hδ) hP_c2
  have h_int := integrable_commutatorJacobian_apply (by positivity) (by positivity)
    hQ_lip hP_lip hP_diff hP_meas
  have h_bound := exists_norm_integral_commutatorJacobian_le (by positivity) (by positivity)
    hQ_lip hP_lip hP_diff hP_meas
  obtain ⟨hμ₀_pos, _, _, _, hcoerc, _, _⟩ := rl_augmented_nondeg_jacobian μE hd hdπ hα hβ' hβ
    r φ φ' wStar ψStar wTilde H hwTilde_diff hH_diff M hR_int hM_eq hC1 hC2 h_int h_bound
  obtain ⟨rad, hrad, hsens⟩ := local_orderGap_sensitivity_subspace μE Q P 0 hQ_fix hP_fix
    (by positivity) (by positivity) hQ_lip hP_lip (half_pos hδ) hQ_c2_half hQ_hess
    (integrable_const (0 : ℝ)) hP_c2 hP_hess hP_meas V hμ₀_pos hcoerc
  refine ⟨rad, hrad, fun θ hθV hθr ↦ ?_⟩
  simpa only [sub_zero] using hsens θ (by simpa only [sub_zero] using hθV)
    (by simpa only [sub_zero] using hθr)

/-- Square-dimension global specialization (`d = dπ`) of `rl_local_orderGap_sensitivity_subspace`:
the identifiable subspace is the entire state space `⊤`, so the order-gap lower bound holds on a
full ball around `0`. -/
theorem rl_local_orderGap_sensitivity_square {E : Type*} [MeasurableSpace E]
    (μE : Measure E) [IsProbabilityMeasure μE]
    {d : ℕ} (hd : 0 < d)
    {α β' β γRL δ Kw KH Kφ : ℝ}
    (hα : 0 < α) (hβ' : 0 < β') (hβ : 0 < β) (hδ : 0 < δ)
    (hKw : 0 ≤ Kw) (hKH : 0 ≤ KH) (hKφ : 0 ≤ Kφ)
    (r : E → ℝ) (φ φ' : E → EuclideanSpace ℝ (Fin d))
    (wStar ψStar : EuclideanSpace ℝ (Fin d))
    (wTilde : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hwTilde_zero : wTilde 0 = 0) (hH_zero : H (wStar, ψStar) = 0)
    (hTD_zero : ∀ᵐ e ∂μE, tdError r γRL φ φ' wStar e = 0)
    (hwTilde_lip : ∀ ψ₁ ψ₂, ‖wTilde ψ₁ - wTilde ψ₂‖ ≤ Kw * ‖ψ₁ - ψ₂‖)
    (hH_lip : ∀ p₁ p₂, ‖H p₁ - H p₂‖ ≤ KH * ‖p₁ - p₂‖)
    (hwTilde_c2 : ContDiffOn ℝ 2 wTilde (Metric.ball 0 δ))
    (hH_c2 : ContDiffOn ℝ 2 H (Metric.ball (wStar, ψStar) δ))
    (hφ_meas : AEStronglyMeasurable φ μE)
    (hφ'_meas : AEStronglyMeasurable φ' μE)
    (hr_meas : AEStronglyMeasurable r μE)
    (hφ_bound : ∀ e, ‖φ e‖ * ‖tdDelta γRL φ φ' e‖ ≤ Kφ)
    (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hM_eq : ∫ e, InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e) ∂μE = -M)
    (hC1 : RLFeatureCoverage
      ((fderiv ℝ H (wStar, ψStar)).comp (ContinuousLinearMap.inl ℝ _ _)) M)
    (hC2 : RLPolicyIdentifiable M (fderiv ℝ wTilde 0)) :
    let Hw := (fderiv ℝ H (wStar, ψStar)).comp (ContinuousLinearMap.inl ℝ _ _)
    let Jψ := fderiv ℝ wTilde 0
    let μ₀ := min (α * β * (Hw.comp M).smallestNonzeroSingularValue)
      (α * β' * (M.comp Jψ).smallestNonzeroSingularValue)
    let Q := rlAugmentedQ β' β wStar ψStar wTilde H
    let P := rlExpansion (dπ := d) α r γRL φ φ' wStar
    ∃ rad > 0, ∀ θ : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      ‖θ‖ ≤ rad → (μ₀ / 2) * ‖θ‖ ≤ ∫ e, orderGap Q P θ e ∂μE := by
  obtain ⟨_, _, _, _, _, hrkL, hrkU⟩ := rl_commutator_bounds hd hd hα hβ' hβ hC1 hC2
  set L := -(α * β) • (((fderiv ℝ H (wStar, ψStar)).comp (ContinuousLinearMap.inl ℝ _ _)).comp M)
  set U := (α * β') • (M.comp (fderiv ℝ wTilde 0))
  have hV_top : identifiableSubspace L U = ⊤ := by
    have hdimV : Module.finrank ℝ (identifiableSubspace L U) =
        Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) := by
      rw [finrank_identifiableSubspace, hrkL, hrkU, min_self]
      have heq : Module.finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) =
          Module.finrank ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
        LinearEquiv.finrank_eq
          (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      rw [heq, Module.finrank_prod, finrank_euclideanSpace_fin]
    exact Submodule.eq_top_of_finrank_eq hdimV
  obtain ⟨rad, hrad, hsens⟩ := rl_local_orderGap_sensitivity_subspace μE hd hd hα hβ' hβ hδ
    hKw hKH hKφ r φ φ' wStar ψStar wTilde H hwTilde_zero hH_zero hTD_zero hwTilde_lip hH_lip
    hwTilde_c2 hH_c2 hφ_meas hφ'_meas hr_meas hφ_bound M hM_eq hC1 hC2
  exact ⟨rad, hrad, fun θ hθ ↦ hsens θ (by rw [hV_top]; exact Submodule.mem_top) hθ⟩

/-- Noisy effective-equilibrium order-gap sensitivity for augmented actor-critic consolidation:
when raw TD transitions have nonzero per-sample residual at equilibrium and `θInf = (wInf, ψInf)`
is an effective equilibrium (`expectedStepMap Q P μE θInf = θInf`), evaluating the block
commutator Jacobian at `θInf` yields local order-gap lower bounds on the identifiable subspace
`VInf` and on the annulus above the residual noise floor. -/
theorem rl_noisy_orderGap_sensitivity_subspace {E : Type*} [MeasurableSpace E]
    (μE : Measure E) [IsProbabilityMeasure μE]
    {d dπ : ℕ} (hd : 0 < d) (hdπ : 0 < dπ)
    {α β' β γRL δ Kw KH Kφ : ℝ}
    (hα : 0 < α) (hβ' : 0 < β') (hβ : 0 < β) (hδ : 0 < δ)
    (hKw : 0 ≤ Kw) (hKH : 0 ≤ KH) (hKφ : 0 ≤ Kφ)
    (r : E → ℝ) (φ φ' : E → EuclideanSpace ℝ (Fin d))
    (wStar : EuclideanSpace ℝ (Fin d)) (ψStar : EuclideanSpace ℝ (Fin dπ))
    (wTilde : EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin d))
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ) → EuclideanSpace ℝ (Fin dπ))
    (wInf : EuclideanSpace ℝ (Fin d)) (ψInf : EuclideanSpace ℝ (Fin dπ))
    (hT_fix : expectedStepMap (rlAugmentedQ β' β wStar ψStar wTilde H)
      (rlExpansion α r γRL φ φ' wStar) μE (WithLp.toLp 2 (wInf, ψInf)) =
      WithLp.toLp 2 (wInf, ψInf))
    (hwTilde_lip : ∀ ψ₁ ψ₂, ‖wTilde ψ₁ - wTilde ψ₂‖ ≤ Kw * ‖ψ₁ - ψ₂‖)
    (hH_lip : ∀ p₁ p₂, ‖H p₁ - H p₂‖ ≤ KH * ‖p₁ - p₂‖)
    (hwTilde_c2 : ContDiffOn ℝ 2 wTilde (Metric.ball ψInf δ))
    (hH_c2 : ContDiffOn ℝ 2 H (Metric.ball (wInf + wStar, ψInf + ψStar) δ))
    (hφ_meas : AEStronglyMeasurable φ μE)
    (hφ'_meas : AEStronglyMeasurable φ' μE)
    (hr_meas : AEStronglyMeasurable r μE)
    (hP0_int : Integrable (fun e ↦ rlExpansion (dπ := dπ) α r γRL φ φ' wStar e 0) μE)
    (hφ_bound : ∀ e, ‖φ e‖ * ‖tdDelta γRL φ φ' e‖ ≤ Kφ)
    (M : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hM_eq : ∫ e, InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e) ∂μE = -M)
    (hC1 : RLFeatureCoverage
      ((fderiv ℝ H (wInf + wStar, ψInf + ψStar)).comp (ContinuousLinearMap.inl ℝ _ _)) M)
    (hC2 : RLPolicyIdentifiable M (fderiv ℝ wTilde ψInf)) :
    let θInf : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin dπ)) :=
      WithLp.toLp 2 (wInf, ψInf)
    let HwInf := (fderiv ℝ H (wInf + wStar, ψInf + ψStar)).comp (ContinuousLinearMap.inl ℝ _ _)
    let JψInf := fderiv ℝ wTilde ψInf
    let LInf := -(α * β) • (HwInf.comp M)
    let UInf := (α * β') • (M.comp JψInf)
    let VInf := identifiableSubspace LInf UInf
    let μ₀Inf := min (α * β * (HwInf.comp M).smallestNonzeroSingularValue)
      (α * β' * (M.comp JψInf).smallestNonzeroSingularValue)
    let Q := rlAugmentedQ β' β wStar ψStar wTilde H
    let P := rlExpansion (dπ := dπ) α r γRL φ φ' wStar
    ∃ rInf > 0, ∃ CInf > 0,
      (∀ θ, θ - θInf ∈ VInf → ‖θ - θInf‖ ≤ rInf →
        (μ₀Inf / 2) * ‖θ - θInf‖ - CInf * (∫ e, ‖P e θInf - θInf‖ ∂μE) ≤
          ∫ e, orderGap Q P θ e ∂μE) ∧
      (∀ θ, θ - θInf ∈ VInf →
        4 * CInf * (∫ e, ‖P e θInf - θInf‖ ∂μE) / μ₀Inf ≤ ‖θ - θInf‖ →
        ‖θ - θInf‖ ≤ rInf →
        (μ₀Inf / 4) * ‖θ - θInf‖ ≤ ∫ e, orderGap Q P θ e ∂μE) := by
  intro θInf HwInf JψInf LInf UInf VInf μ₀Inf Q P
  have hwTilde_diff : DifferentiableAt ℝ wTilde ψInf :=
    (hwTilde_c2.differentiableOn (by norm_num) ψInf (Metric.mem_ball_self hδ)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  have hH_diff : DifferentiableAt ℝ H (wInf + wStar, ψInf + ψStar) :=
    (hH_c2.differentiableOn (by norm_num) _ (Metric.mem_ball_self hδ)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  have hR_int := rl_rankOne_integrable μE hφ_meas hφ'_meas hφ_bound
  have hP_meas := rl_expansion_aestronglyMeasurable (dπ := dπ) (α := α) (r := r) (γRL := γRL)
    (wStar := wStar) μE hφ_meas hφ'_meas hr_meas
  have hQ_c2 : ContDiffOn ℝ 2 Q (Metric.ball θInf δ) := rlAugmentedQ_contDiffOn hwTilde_c2 hH_c2
  have hQ_c2_half : ContDiffOn ℝ 2 Q (Metric.ball θInf (δ / 2)) :=
    hQ_c2.mono (Metric.ball_subset_ball (half_le_self hδ.le))
  obtain ⟨MQ, hQ_hess⟩ := exists_hessian_bound_of_contDiffOn hδ hQ_c2
  set ρ : ℝ := |1 - β'| + |β'| * Kw + 1 + |β| * KH
  set L_P : ℝ := 1 + |α| * Kφ
  have hQ_lip : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖ :=
    rlAugmentedQ_lipschitz hKw hKH hwTilde_lip hH_lip
  have hP_lip : ∀ e θ₁ θ₂, ‖P e θ₁ - P e θ₂‖ ≤ L_P * ‖θ₁ - θ₂‖ :=
    rlExpansion_lipschitz α r γRL φ φ' wStar hKφ hφ_bound
  have hP_c2 : ∀ᵐ e ∂μE, ContDiffOn ℝ 2 (P e) (Metric.ball θInf (δ / 2)) :=
    Eventually.of_forall fun e ↦
      (rlExpansion_contDiff_and_hessian_zero α r γRL φ φ' wStar e).1.contDiffOn
  have hP_hess : ∀ᵐ e ∂μE, ∀ z ∈ Metric.ball θInf (δ / 2),
      ‖fderiv ℝ (fderiv ℝ (P e)) z‖ ≤ (0 : ℝ) :=
    Eventually.of_forall fun e z _ ↦ by
      rw [(rlExpansion_contDiff_and_hessian_zero α r γRL φ φ' wStar e).2 z, norm_zero]
  have hP_diff := ae_differentiableAt_of_ae_contDiffOn (half_pos hδ) hP_c2
  have h_int := integrable_commutatorJacobian_apply (by positivity) (by positivity)
    hQ_lip hP_lip hP_diff hP_meas
  have h_bound := exists_norm_integral_commutatorJacobian_le (by positivity) (by positivity)
    hQ_lip hP_lip hP_diff hP_meas
  obtain ⟨_, _, hμ₀_pos, hsvL, hsvU, _, _⟩ := rl_commutator_bounds hd hdπ hα hβ' hβ hC1 hC2
  have hcoerc : ∀ x ∈ VInf, μ₀Inf * ‖x‖ ≤
      ‖expectedCommutatorJacobian Q P θInf μE h_int h_bound x‖ := fun x hx ↦ by
    dsimp only [Q, P, θInf, μ₀Inf]
    rw [expectedCommutatorJacobian_rlAugmentedQ μE α β' β γRL r φ φ' wStar ψStar wTilde H
      wInf ψInf hwTilde_diff hH_diff M hR_int hM_eq, ← hsvL, ← hsvU]
    exact blockOp_offDiag_coercive_on_identifiableSubspace LInf UInf x hx
  exact noisy_local_orderGap_sensitivity μE Q P θInf hT_fix (by positivity) (by positivity)
    hQ_lip hP_lip (half_pos hδ) hQ_c2_half hQ_hess (integrable_const (0 : ℝ)) hP_c2 hP_hess
    hP_meas hP0_int VInf hμ₀_pos hcoerc

end ActorCriticSensitivity

/-! ### Nontrivial Joint Witness -/

section Witness

/-- Concrete `2 × 2` non-degenerate linear actor-critic witness (`d = dπ = 2`, uniform transitions
over `Fin 2`): `rlAugmentedQ` is globally contractive (`ρ < 1`), baseline `rlBaselineQ` has policy
perturbations `(0, x_ψ)` in the kernel of its expected commutator Jacobian, while `rlAugmentedQ`
satisfies `RLFeatureCoverage` and `RLPolicyIdentifiable` with positive-definite `M = (1 / 2) • 1`,
`μ₀ = 1 / 16 > 0`, and local order-gap sensitivity `∃ rad > 0, ∀ θ, ‖θ‖ ≤ rad →
((1 / 16) / 2) * ‖θ‖ ≤ ∫ e, orderGap Q P θ e ∂μE`. -/
theorem rl_nondegenerate_witness :
    ∃ (μE : Measure (Fin 2))
      (α β' β γRL : ℝ) (r : Fin 2 → ℝ) (φ φ' : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (wStar ψStar : EuclideanSpace ℝ (Fin 2))
      (wTilde : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (H : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (ρ rad : ℝ),
      IsProbabilityMeasure μE ∧
      0 < α ∧ 0 < β' ∧ 0 < β ∧ 0 ≤ ρ ∧ ρ < 1 ∧ 0 < rad ∧
      (∀ θ₁ θ₂, ‖rlAugmentedQ β' β wStar ψStar wTilde H θ₁ -
          rlAugmentedQ β' β wStar ψStar wTilde H θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖) ∧
      (∀ x_ψ, ∃ h_int h_bound,
        expectedCommutatorJacobian (rlBaselineQ β' β wStar ψStar H)
          (rlExpansion α r γRL φ φ' wStar) 0 μE h_int h_bound (WithLp.toLp 2 (0, x_ψ)) = 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → 0 < ⟪x, M x⟫_ℝ) ∧
      RLFeatureCoverage ((fderiv ℝ H (wStar, ψStar)).comp (ContinuousLinearMap.inl ℝ _ _)) M ∧
      RLPolicyIdentifiable M (fderiv ℝ wTilde 0) ∧
      (∀ θ, ‖θ‖ ≤ rad →
        ((1 / 16 : ℝ) / 2) * ‖θ‖ ≤
          ∫ e, orderGap (rlAugmentedQ β' β wStar ψStar wTilde H)
            (rlExpansion (dπ := 2) α r γRL φ φ' wStar) θ e ∂μE) := by
  let μE : Measure (Fin 2) := (1 / 2 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)
  have hprob : IsProbabilityMeasure μE := by
    refine ⟨by
      simp only [μE, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, smul_eq_mul, one_div]
      rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
      exact ENNReal.inv_mul_cancel (by norm_num) (by simp)⟩
  let α : ℝ := 1 / 2
  let β' : ℝ := 1 / 2
  let β : ℝ := 1 / 2
  let γRL : ℝ := 1 / 2
  let r : Fin 2 → ℝ := 0
  let eBasis := EuclideanSpace.basisFun (Fin 2) ℝ
  let φ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ eBasis i
  let φ' : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let wStar : EuclideanSpace ℝ (Fin 2) := 0
  let ψStar : EuclideanSpace ℝ (Fin 2) := 0
  let wTilde : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun ψ ↦ (1 / 2 : ℝ) • ψ
  let L_H : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) :=
    (1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ _ _ - (3 / 2 : ℝ) • ContinuousLinearMap.snd ℝ _ _
  let H : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := L_H
  let M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • 1
  let Q₀ := rlBaselineQ β' β wStar ψStar H
  let Q := rlAugmentedQ β' β wStar ψStar wTilde H
  let P := rlExpansion (dπ := 2) α r γRL φ φ' wStar
  have hQ_lin : Q = fun θ ↦ WithLp.toLp 2
      ((1 / 2 : ℝ) • θ.fst + (1 / 4 : ℝ) • θ.snd,
        (1 / 4 : ℝ) • θ.fst + (1 / 4 : ℝ) • θ.snd) := by
    ext θ; refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;>
      simp [Q, rlAugmentedQ_apply, β', β, wTilde, H, L_H, wStar, ψStar, smul_sub, smul_smul] <;>
      module
  have hρ_lip : ∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ (3 / 4 : ℝ) * ‖θ₁ - θ₂‖ := fun θ₁ θ₂ ↦ by
    set x := θ₁ - θ₂
    have hdiff : Q θ₁ - Q θ₂ = WithLp.toLp 2
        ((1 / 2 : ℝ) • x.fst + (1 / 4 : ℝ) • x.snd,
          (1 / 4 : ℝ) • x.fst + (1 / 4 : ℝ) • x.snd) := by
      rw [hQ_lin]
      refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp [x, smul_sub] <;> abel
    rw [hdiff, ← sq_le_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2, mul_pow,
      WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd]
    have h1 : ‖(1 / 2 : ℝ) • x.fst + (1 / 4 : ℝ) • x.snd‖ ^ 2 ≤
        ((1 / 2 : ℝ) * ‖x.fst‖ + (1 / 4 : ℝ) * ‖x.snd‖) ^ 2 := by
      rw [sq_le_sq₀ (norm_nonneg _) (by positivity)]
      calc
        ‖(1 / 2 : ℝ) • x.fst + (1 / 4 : ℝ) • x.snd‖
          ≤ ‖(1 / 2 : ℝ) • x.fst‖ + ‖(1 / 4 : ℝ) • x.snd‖ := norm_add_le _ _
        _ = (1 / 2 : ℝ) * ‖x.fst‖ + (1 / 4 : ℝ) * ‖x.snd‖ := by
          rw [norm_smul, norm_smul]; norm_num
    have h2 : ‖(1 / 4 : ℝ) • x.fst + (1 / 4 : ℝ) • x.snd‖ ^ 2 ≤
        ((1 / 4 : ℝ) * ‖x.fst‖ + (1 / 4 : ℝ) * ‖x.snd‖) ^ 2 := by
      rw [sq_le_sq₀ (norm_nonneg _) (by positivity)]
      calc
        ‖(1 / 4 : ℝ) • x.fst + (1 / 4 : ℝ) • x.snd‖
          ≤ ‖(1 / 4 : ℝ) • x.fst‖ + ‖(1 / 4 : ℝ) • x.snd‖ := norm_add_le _ _
        _ = (1 / 4 : ℝ) * ‖x.fst‖ + (1 / 4 : ℝ) * ‖x.snd‖ := by
          rw [norm_smul, norm_smul]; norm_num
    nlinarith [sq_nonneg (‖x.fst‖ - ‖x.snd‖)]
  have hM_eq : ∫ e, InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e) ∂μE = -M := by
    have hΔ : ∀ e, tdDelta γRL φ φ' e = -eBasis e := fun e ↦ by simp [tdDelta_def, φ, φ']
    have hsum_id : ∑ e : Fin 2, InnerProductSpace.rankOne ℝ (eBasis e) (eBasis e) = 1 := by
      ext x
      rw [sum_apply, one_apply_eq_self, Fin.sum_univ_two]
      have hx := eBasis.sum_repr x
      rw [Fin.sum_univ_two] at hx
      conv_rhs => rw [← hx]
      simp [eBasis.repr_apply_apply]
    have hint : ∫ e, InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e) ∂μE =
        (1 / 2 : ℝ) • (InnerProductSpace.rankOne ℝ (φ 0) (tdDelta γRL φ φ' 0) +
          InnerProductSpace.rankOne ℝ (φ 1) (tdDelta γRL φ φ' 1)) := by
      simp only [μE, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
        ENNReal.toReal_ofNat]
      rw [integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
        integral_dirac, integral_dirac]
    rw [hint, hΔ 0, hΔ 1, map_neg, map_neg, ← neg_add]
    have hsum2 : InnerProductSpace.rankOne ℝ (eBasis 0) (eBasis 0) +
        InnerProductSpace.rankOne ℝ (eBasis 1) (eBasis 1) = 1 := by
      simpa [Fin.sum_univ_two] using hsum_id
    simp only [φ, hsum2, smul_neg]
    rfl
  have hHw_eq : (fderiv ℝ H (wStar, ψStar)).comp (ContinuousLinearMap.inl ℝ _ _) =
      (1 / 2 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    change (fderiv ℝ L_H (wStar, ψStar)).comp (ContinuousLinearMap.inl ℝ _ _) = _
    rw [L_H.fderiv]
    ext x; simp [L_H]
  have hJψ_eq : fderiv ℝ wTilde 0 =
      (1 / 2 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    let L_w : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • 1
    change fderiv ℝ L_w 0 = _
    rw [L_w.fderiv]
  have hM_pd : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → 0 < ⟪x, M x⟫_ℝ := fun x hx ↦ by
    simp only [M, smul_apply, one_apply_eq_self, inner_smul_right, real_inner_self_eq_norm_sq]
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    positivity
  have hC1 : RLFeatureCoverage ((fderiv ℝ H (wStar, ψStar)).comp
      (ContinuousLinearMap.inl ℝ _ _)) M := by
    rw [rlFeatureCoverage_iff, hHw_eq]
    have hcomp : ((1 / 2 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))).comp
        M = (1 / 4 : ℝ) • 1 := by ext x; simp [M, smul_smul]; norm_num
    rw [hcomp, finrank_range_smul_eq (by norm_num)]
    have hr1 : LinearMap.range
        (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr fun x ↦ ⟨x, rfl⟩
    rw [hr1, finrank_top, min_self]
  have hC2 : RLPolicyIdentifiable M (fderiv ℝ wTilde 0) := by
    rw [rlPolicyIdentifiable_iff, hJψ_eq]
    have hcomp : M.comp ((1 / 2 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2))) = (1 / 4 : ℝ) • 1 := by
      ext x; simp [M, smul_smul]; norm_num
    rw [hcomp, finrank_range_smul_eq (by norm_num)]
    have hr1 : LinearMap.range
        (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr fun x ↦ ⟨x, rfl⟩
    rw [hr1, finrank_top, min_self]
  have hφ_bound : ∀ e, ‖φ e‖ * ‖tdDelta γRL φ φ' e‖ ≤ 1 := fun e ↦ by
    have hn : ‖eBasis e‖ = 1 := eBasis.norm_eq_one e
    simp [φ, φ', tdDelta_def, hn]
  have hHw_lip : ∀ p₁ p₂, ‖H p₁ - H p₂‖ ≤ 2 * ‖p₁ - p₂‖ := fun p₁ p₂ ↦ by
    have heq : H p₁ - H p₂ = (1 / 2 : ℝ) • (p₁.1 - p₂.1) - (3 / 2 : ℝ) • (p₁.2 - p₂.2) := by
      simp [H, L_H, smul_sub]; abel
    rw [heq]
    calc
      ‖(1 / 2 : ℝ) • (p₁.1 - p₂.1) - (3 / 2 : ℝ) • (p₁.2 - p₂.2)‖
        ≤ ‖(1 / 2 : ℝ) • (p₁.1 - p₂.1)‖ + ‖(3 / 2 : ℝ) • (p₁.2 - p₂.2)‖ := norm_sub_le _ _
      _ = (1 / 2 : ℝ) * ‖(p₁ - p₂).1‖ + (3 / 2 : ℝ) * ‖(p₁ - p₂).2‖ := by
        rw [norm_smul, norm_smul]; norm_num
      _ ≤ (1 / 2 : ℝ) * ‖p₁ - p₂‖ + (3 / 2 : ℝ) * ‖p₁ - p₂‖ := by
        gcongr
        · exact norm_fst_le _
        · exact norm_snd_le _
      _ = 2 * ‖p₁ - p₂‖ := by ring
  obtain ⟨rad, hrad, hsens⟩ := rl_local_orderGap_sensitivity_square μE (by omega : 0 < 2)
    (by norm_num : 0 < α) (by norm_num : 0 < β') (by norm_num : 0 < β) (by norm_num : 0 < (1 : ℝ))
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : 0 ≤ (2 : ℝ)) (by norm_num : 0 ≤ (1 : ℝ))
    r φ φ' wStar ψStar wTilde H (by simp [wTilde]) (by simp [H, L_H, wStar, ψStar])
    (Eventually.of_forall fun e ↦ by simp [tdError_def, r, wStar])
    (fun ψ₁ ψ₂ ↦ by simp [wTilde, ← smul_sub, norm_smul])
    hHw_lip ((1 / 2 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2))).contDiff.contDiffOn
    L_H.contDiff.contDiffOn
    continuous_of_discreteTopology.aestronglyMeasurable
    continuous_of_discreteTopology.aestronglyMeasurable
    continuous_of_discreteTopology.aestronglyMeasurable
    hφ_bound M hM_eq hC1 hC2
  have hμ₀_val : min (α * β *
      (((fderiv ℝ H (wStar, ψStar)).comp (ContinuousLinearMap.inl ℝ _ _)).comp
        M).smallestNonzeroSingularValue)
      (α * β' * (M.comp (fderiv ℝ wTilde 0)).smallestNonzeroSingularValue) = 1 / 16 := by
    rw [hHw_eq, hJψ_eq]
    have hc1 : ((1 / 2 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))).comp
        M = (1 / 4 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
      ext x; simp [M, smul_smul]; norm_num
    have hsv_id : (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2)).smallestNonzeroSingularValue = 1 := by
      have hne1 : (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
        intro h0; have h := DFunLike.congr_fun h0 (eBasis 0)
        simpa [eBasis.norm_eq_one 0] using congrArg norm h
      exact le_antisymm ((ContinuousLinearMap.smallestNonzeroSingularValue_le_opNorm _).trans
          ContinuousLinearMap.norm_id_le)
        (by obtain ⟨v, _, hv_norm, hv_eq⟩ :=
              ContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hne1
            simpa [hv_norm] using hv_eq.le)
    rw [hc1, ContinuousLinearMap.smallestNonzeroSingularValue_smul, hsv_id]
    norm_num [α, β, β']
  have hR_int : Integrable (fun e ↦ InnerProductSpace.rankOne ℝ (φ e) (tdDelta γRL φ φ' e)) μE :=
    Integrable.of_finite
  have h_int_0 : ∀ x, Integrable (fun e ↦ commutatorJacobian (fderiv ℝ Q₀ 0)
      (fderiv ℝ (P e) 0) x) μE := fun _ ↦ Integrable.of_finite
  have hQ0_eq : Q₀ = rlAugmentedQ β' β wStar ψStar 0 H := by
    ext θ; refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;>
      simp [Q₀, rlBaselineQ_apply, rlAugmentedQ_apply]
  have h_bound_0 : ∃ C : ℝ, ∀ x,
      ‖∫ e, commutatorJacobian (fderiv ℝ Q₀ 0) (fderiv ℝ (P e) 0) x ∂μE‖ ≤ C * ‖x‖ :=
    exists_norm_integral_commutatorJacobian_le
      (ρ := |1 - β'| + |β'| * 0 + 1 + |β| * 2) (L := 1 + |α| * 1)
      (by positivity) (by positivity)
      (by
        rw [hQ0_eq]
        exact rlAugmentedQ_lipschitz le_rfl (by norm_num) (fun _ _ ↦ by simp) hHw_lip)
      (rlExpansion_lipschitz α r γRL φ φ' wStar zero_le_one hφ_bound)
      (Eventually.of_forall fun e ↦ (rlExpansion_contDiff_and_hessian_zero α r γRL φ φ' wStar
        e).1.differentiable (by norm_num) 0)
      (fun _ ↦ continuous_of_discreteTopology.aestronglyMeasurable)
  refine ⟨μE, α, β', β, γRL, r, φ, φ', wStar, ψStar, wTilde, H, M, 3 / 4, rad, hprob,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hrad, hρ_lip, ?_, hM_pd, hC1,
    hC2, ?_⟩
  · intro x_ψ
    exact ⟨h_int_0, h_bound_0, rlBaseline_commutator_apply_policy μE α β' β γRL r φ φ' wStar ψStar H
      L_H.differentiableAt M hR_int hM_eq h_int_0 h_bound_0 x_ψ⟩
  · intro θ hθ
    simpa only [hμ₀_val] using hsens θ hθ

end Witness

end Papers.arxiv_2605_09968
