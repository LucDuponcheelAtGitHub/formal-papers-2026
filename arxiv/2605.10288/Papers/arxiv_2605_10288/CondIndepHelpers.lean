module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Hengrui Zhang, Boao Kong, Engao Zhang, and Kun Yuan, "BROS: Bias-Corrected Randomized
   Subspaces for Memory-Efficient Single-Loop Bilevel Optimization", arXiv:2605.10288 (v2),
   https://arxiv.org/abs/2605.10288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Probability.GraphicalModel.Graphoid
public import Papers.arxiv_2605_10288.OracleMoments

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Independence.Sup

/-!
# Pullback Jacobian Regularity, Conditional-Independence Helpers, and CLM Moment Extensions

This module formalizes:
* the mixed-Jacobian Fréchet differentiability and projected pullback bridge
  `BilevelSmoothModel.hasFDerivAt_gradGX_snd` and `BilevelSmoothModel.jacXY_projectedObj_g_zero`
  (completing Lemma 2(iv), `\label{lem:projection_moments_matrix}`(iv));
* `ESeminormedAddMonoid` / `ContinuousENorm` instance bridging for `MatrixBlockSpace`;
* measure-theoretic independence and conditional-independence helpers (`indep_sup_right`,
  `indep_prodMk_of_indep_sup`, `subsigmaCondIndep_sup_both`, `subsigmaCondIndep_of_indep`); and
* evaluation $\sigma$-algebras and orthonormal-basis extension lemmas for conditional expectations
  and conditional second moments of random continuous linear maps (`clmEvalSigma`,
  `clm_apply_memLp_two`, `clm_condExp_apply_eq_zero`, `clm_condVar_apply_le`,
  `condExp_clm_apply_memLp_eq_zero`)

from *BROS: Bias-Corrected Randomized Subspaces for Memory-Efficient Single-Loop Bilevel
Optimization* (`arXiv:2605.10288v2`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Matrix Matrix.Norms.Frobenius
  RealInnerProductSpace

namespace Papers.arxiv_2605_10288

/-- Exposed `ESeminormedAddMonoid` (and `ContinuousENorm`) instance on `MatrixBlockSpace m n`
bridging `PiLp.seminormedAddCommGroup` with `PiLp.topologicalSpace`. -/
scoped instance instESeminormedAddMonoidMatrixBlockSpace {L : ℕ} (m n : Fin L → ℕ) :
    ESeminormedAddMonoid (MatrixBlockSpace m n) :=
  { toContinuousENorm :=
      ⟨@continuous_eNorm (MatrixBlockSpace m n)
        (PiLp.seminormedAddCommGroup 2 _).toUniformSpace.toTopologicalSpace _⟩
    toAddMonoid := inferInstance
    eNorm_zero := @eNorm_zero (MatrixBlockSpace m n)
      (PiLp.seminormedAddCommGroup 2 _).toUniformSpace.toTopologicalSpace _
    eNorm_add_le := @eNorm_add_le (MatrixBlockSpace m n)
      (PiLp.seminormedAddCommGroup 2 _).toUniformSpace.toTopologicalSpace _ }

/-! ### 1. Mixed-Jacobian Regularity and Projected Pullback Bridge -/

section JacobianPullback

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private lemma norm_jacGYX_sub_le (M : BilevelSmoothModel X Y) (x₁ x₂ : X) (y₁ y₂ : Y) :
    ‖M.jacGYX x₁ y₁ - M.jacGYX x₂ y₂‖ ≤
      M.L_g2 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by have := M.L_g2_pos; positivity) fun u ↦ ?_
  set w := (M.jacGYX x₁ y₁ - M.jacGYX x₂ y₂) u
  rcases (norm_nonneg w).eq_or_lt with hw0 | hwpos
  · rw [← hw0]; have := M.L_g2_pos; positivity
  · have hid : ‖w‖ ^ 2 = ⟪u, (M.jacGXY x₁ y₁ - M.jacGXY x₂ y₂) w⟫ := by
      rw [← real_inner_self_eq_norm_sq]; dsimp only [w]
      simp only [sub_apply, inner_sub_left, inner_sub_right,
        M.inner_jacGYX_eq_inner_jacGXY, map_sub]
    have hcs : ‖w‖ ^ 2 ≤ ‖M.jacGXY x₁ y₁ - M.jacGXY x₂ y₂‖ * ‖u‖ * ‖w‖ := by
      calc ‖w‖ ^ 2 = ⟪u, (M.jacGXY x₁ y₁ - M.jacGXY x₂ y₂) w⟫ := hid
        _ ≤ ‖u‖ * ‖(M.jacGXY x₁ y₁ - M.jacGXY x₂ y₂) w‖ := real_inner_le_norm _ _
        _ ≤ ‖u‖ * (‖M.jacGXY x₁ y₁ - M.jacGXY x₂ y₂‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖M.jacGXY x₁ y₁ - M.jacGXY x₂ y₂‖ * ‖u‖ * ‖w‖ := by ring
    have hle : ‖w‖ ≤ ‖M.jacGXY x₁ y₁ - M.jacGXY x₂ y₂‖ * ‖u‖ :=
      le_of_mul_le_mul_right (by nlinarith) hwpos
    exact hle.trans (mul_le_mul_of_nonneg_right (M.lipschitz_jacGXY x₁ x₂ y₁ y₂) (norm_nonneg _))

/-- Mixed Fréchet differentiability of $y \mapsto \nabla_x g(x_0, y)$ with derivative
$\mathcal{J}(x_0, y_0) = \nabla^2_{x Y} g(x_0, y_0)$, derived via 2-D mean value bounds from
joint differentiability of $\nabla_Y g$ and Lipschitz continuity of $\mathcal{J}$. -/
theorem BilevelSmoothModel.hasFDerivAt_gradGX_snd (M : BilevelSmoothModel X Y)
    (x₀ : X) (y₀ : Y) : HasFDerivAt (M.gradGX x₀) (M.jacGXY x₀ y₀) y₀ := by
  rw [hasFDerivAt_iff_isLittleO]
  have hrem : ∀ h : Y, ‖M.gradGX x₀ (y₀ + h) - M.gradGX x₀ y₀ - M.jacGXY x₀ y₀ h‖ ≤
      M.L_g2 * ‖h‖ ^ 2 := fun h ↦ by
    set w : X := M.gradGX x₀ (y₀ + h) - M.gradGX x₀ y₀ - M.jacGXY x₀ y₀ h
    have hmvt : ∀ u : X, ∀ δ : ℝ, 0 < δ →
        |(M.g (x₀ + δ • u, y₀ + h) - M.g (x₀ + δ • u, y₀)) -
            (M.g (x₀, y₀ + h) - M.g (x₀, y₀)) -
            δ * ⟪u, M.jacGXY x₀ y₀ h⟫| ≤
          M.L_g2 * Real.sqrt ((δ * ‖u‖) ^ 2 + ‖h‖ ^ 2) * (δ * ‖u‖) * ‖h‖ := fun u δ hδ ↦ by
      let φ : ℝ → ℝ := fun t ↦
        M.g (x₀ + δ • u, y₀ + t • h) - M.g (x₀, y₀ + t • h) -
          t * (δ * ⟪M.jacGYX x₀ y₀ u, h⟫)
      let φ' : ℝ → ℝ := fun t ↦
        ⟪M.gradGY (x₀ + δ • u) (y₀ + t • h) - M.gradGY x₀ (y₀ + t • h) -
            δ • M.jacGYX x₀ y₀ u, h⟫
      have hderiv_φ : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
        have hp : HasDerivAt (fun t' : ℝ ↦ y₀ + t' • h) h t := by
          simpa using ((hasDerivAt_id t).smul_const h).const_add y₀
        have h1 := (M.hasFDerivAt_g_snd (x₀ + δ • u) (y₀ + t • h)).comp_hasDerivAt t hp
        have h2 := (M.hasFDerivAt_g_snd x₀ (y₀ + t • h)).comp_hasDerivAt t hp
        have h3 := (hasDerivAt_id t).smul_const (δ * ⟪M.jacGYX x₀ y₀ u, h⟫)
        refine ((h1.sub h2).sub h3).congr_deriv ?_
        dsimp only [φ']
        rw [innerSL_apply_apply, innerSL_apply_apply, smul_eq_mul, one_mul,
          inner_sub_left, inner_sub_left, real_inner_smul_left]
      let B : ℝ := M.L_g2 * Real.sqrt ((δ * ‖u‖) ^ 2 + ‖h‖ ^ 2) * (δ * ‖u‖) * ‖h‖
      have hφ'_bound : ∀ t ∈ Ico (0 : ℝ) 1, ‖φ' t‖ ≤ B := fun t ht ↦ by
        have ht_nn : 0 ≤ t := ht.1; have ht_le : t ≤ 1 := ht.2.le
        let ψ : ℝ → Y := fun s ↦
          M.gradGY (x₀ + s • (δ • u)) (y₀ + t • h) - s • (δ • M.jacGYX x₀ y₀ u)
        let ψ' : ℝ → Y := fun s ↦
          M.jacGYX (x₀ + s • (δ • u)) (y₀ + t • h) (δ • u) - δ • M.jacGYX x₀ y₀ u
        have hderiv_ψ : ∀ s : ℝ, HasDerivAt ψ (ψ' s) s := fun s ↦ by
          have hx : HasDerivAt (fun s' : ℝ ↦ x₀ + s' • (δ • u)) (δ • u) s := by
            simpa using ((hasDerivAt_id s).smul_const (δ • u)).const_add x₀
          have h1 :=
            (M.hasFDerivAt_gradGY_fst (x₀ + s • (δ • u)) (y₀ + t • h)).comp_hasDerivAt s hx
          have h2 : HasDerivAt (fun s' : ℝ ↦ s' • (δ • M.jacGYX x₀ y₀ u))
              (δ • M.jacGYX x₀ y₀ u) s := by
            simpa using (hasDerivAt_id s).smul_const (δ • M.jacGYX x₀ y₀ u)
          exact h1.sub h2
        have hψ'_bound : ∀ s ∈ Ico (0 : ℝ) 1,
            ‖ψ' s‖ ≤ M.L_g2 * Real.sqrt ((δ * ‖u‖) ^ 2 + ‖h‖ ^ 2) * (δ * ‖u‖) := fun s hs ↦ by
          have hs_nn : 0 ≤ s := hs.1; have hs_le : s ≤ 1 := hs.2.le
          have hrewrite : ψ' s =
              (M.jacGYX (x₀ + s • (δ • u)) (y₀ + t • h) - M.jacGYX x₀ y₀) (δ • u) := by
            dsimp only [ψ']; rw [sub_apply, map_smul, map_smul]
          rw [hrewrite]
          have h1 := ContinuousLinearMap.le_opNorm
            (M.jacGYX (x₀ + s • (δ • u)) (y₀ + t • h) - M.jacGYX x₀ y₀) (δ • u)
          have h2 := norm_jacGYX_sub_le M (x₀ + s • (δ • u)) x₀ (y₀ + t • h) y₀
          rw [add_sub_cancel_left, add_sub_cancel_left, norm_smul, norm_smul,
            Real.norm_of_nonneg hs_nn, norm_smul, Real.norm_of_nonneg hδ.le,
            Real.norm_of_nonneg ht_nn] at h2
          rw [norm_smul, Real.norm_of_nonneg hδ.le] at h1
          have hsq_le : (s * (δ * ‖u‖)) ^ 2 + (t * ‖h‖) ^ 2 ≤ (δ * ‖u‖) ^ 2 + ‖h‖ ^ 2 := by
            have ha : s * (δ * ‖u‖) ≤ δ * ‖u‖ := mul_le_of_le_one_left (by positivity) hs_le
            have hb : t * ‖h‖ ≤ ‖h‖ := mul_le_of_le_one_left (norm_nonneg _) ht_le
            exact add_le_add
              (pow_le_pow_left₀ (by positivity) ha 2) (pow_le_pow_left₀ (by positivity) hb 2)
          have hrt := Real.sqrt_le_sqrt hsq_le
          have hlip_u := h2.trans (mul_le_mul_of_nonneg_left hrt M.L_g2_pos.le)
          exact h1.trans (mul_le_mul_of_nonneg_right hlip_u (by positivity))
        have hmvt_ψ := norm_image_sub_le_of_norm_deriv_le_segment_01'
          (fun s _ ↦ (hderiv_ψ s).hasDerivWithinAt) hψ'_bound
        have hψ10 : ψ 1 - ψ 0 =
            M.gradGY (x₀ + δ • u) (y₀ + t • h) - M.gradGY x₀ (y₀ + t • h) -
              δ • M.jacGYX x₀ y₀ u := by
          simp only [ψ, one_smul, zero_smul, add_zero, sub_zero]; abel
        rw [hψ10] at hmvt_ψ
        dsimp only [φ', B]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right hmvt_ψ (norm_nonneg _))
      have hmvt_φ := norm_image_sub_le_of_norm_deriv_le_segment_01'
        (fun t _ ↦ (hderiv_φ t).hasDerivWithinAt) hφ'_bound
      have hφ10 : φ 1 - φ 0 =
          (M.g (x₀ + δ • u, y₀ + h) - M.g (x₀ + δ • u, y₀)) -
            (M.g (x₀, y₀ + h) - M.g (x₀, y₀)) - δ * ⟪u, M.jacGXY x₀ y₀ h⟫ := by
        simp only [φ, one_smul, zero_smul, add_zero, zero_mul, sub_zero, one_mul,
          M.inner_jacGYX_eq_inner_jacGXY]
        ring
      rwa [hφ10, Real.norm_eq_abs] at hmvt_φ
    have hinner_bound : ∀ u : X, |⟪w, u⟫| ≤ M.L_g2 * ‖h‖ ^ 2 * ‖u‖ := fun u ↦ by
      have hp0 : HasDerivAt (fun δ : ℝ ↦ x₀ + δ • u) u 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x₀
      have hd1 : HasDerivAt (fun δ : ℝ ↦ M.g (x₀ + δ • u, y₀ + h))
          ⟪M.gradGX x₀ (y₀ + h), u⟫ 0 := by
        have hg : HasFDerivAt (fun x' ↦ M.g (x', y₀ + h))
            (innerSL ℝ (M.gradGX x₀ (y₀ + h))) (x₀ + (0 : ℝ) • u) := by
          simpa only [zero_smul, add_zero] using M.hasFDerivAt_g_fst x₀ (y₀ + h)
        exact hg.comp_hasDerivAt 0 hp0
      have hd0 : HasDerivAt (fun δ : ℝ ↦ M.g (x₀ + δ • u, y₀))
          ⟪M.gradGX x₀ y₀, u⟫ 0 := by
        have hg : HasFDerivAt (fun x' ↦ M.g (x', y₀))
            (innerSL ℝ (M.gradGX x₀ y₀)) (x₀ + (0 : ℝ) • u) := by
          simpa only [zero_smul, add_zero] using M.hasFDerivAt_g_fst x₀ y₀
        exact hg.comp_hasDerivAt 0 hp0
      have hslope1 : Tendsto (fun δ : ℝ ↦ δ⁻¹ * (M.g (x₀ + δ • u, y₀ + h) - M.g (x₀, y₀ + h)))
          (𝓝[>] 0) (𝓝 ⟪M.gradGX x₀ (y₀ + h), u⟫) := by
        have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hd1).mono_left
          (nhdsWithin_mono 0 (s := Set.Ioi 0) fun _ ht ↦ ne_of_gt ht)
        simpa [zero_smul, add_zero, smul_eq_mul] using hs
      have hslope0 : Tendsto (fun δ : ℝ ↦ δ⁻¹ * (M.g (x₀ + δ • u, y₀) - M.g (x₀, y₀)))
          (𝓝[>] 0) (𝓝 ⟪M.gradGX x₀ y₀, u⟫) := by
        have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hd0).mono_left
          (nhdsWithin_mono 0 (s := Set.Ioi 0) fun _ ht ↦ ne_of_gt ht)
        simpa [zero_smul, add_zero, smul_eq_mul] using hs
      have hdiff_tendsto : Tendsto (fun δ : ℝ ↦
          |δ⁻¹ * ((M.g (x₀ + δ • u, y₀ + h) - M.g (x₀ + δ • u, y₀)) -
              (M.g (x₀, y₀ + h) - M.g (x₀, y₀))) - ⟪u, M.jacGXY x₀ y₀ h⟫|)
          (𝓝[>] 0) (𝓝 |⟪w, u⟫|) := by
        have hlim : Tendsto (fun δ : ℝ ↦
            δ⁻¹ * ((M.g (x₀ + δ • u, y₀ + h) - M.g (x₀ + δ • u, y₀)) -
                (M.g (x₀, y₀ + h) - M.g (x₀, y₀))) - ⟪u, M.jacGXY x₀ y₀ h⟫)
            (𝓝[>] 0) (𝓝 ⟪w, u⟫) := by
          have heq : (fun δ : ℝ ↦
              δ⁻¹ * ((M.g (x₀ + δ • u, y₀ + h) - M.g (x₀ + δ • u, y₀)) -
                  (M.g (x₀, y₀ + h) - M.g (x₀, y₀))) - ⟪u, M.jacGXY x₀ y₀ h⟫) =
              fun δ : ℝ ↦ (δ⁻¹ * (M.g (x₀ + δ • u, y₀ + h) - M.g (x₀, y₀ + h)) -
                  δ⁻¹ * (M.g (x₀ + δ • u, y₀) - M.g (x₀, y₀))) -
                ⟪u, M.jacGXY x₀ y₀ h⟫ := by ext δ; ring
          have htarget : ⟪w, u⟫ =
              (⟪M.gradGX x₀ (y₀ + h), u⟫ - ⟪M.gradGX x₀ y₀, u⟫) -
                ⟪u, M.jacGXY x₀ y₀ h⟫ := by
            dsimp only [w]
            rw [inner_sub_left, inner_sub_left, real_inner_comm (M.jacGXY x₀ y₀ h) u]
          rw [heq, htarget]
          exact (hslope1.sub hslope0).sub tendsto_const_nhds
        exact hlim.abs
      have hrhs_tendsto : Tendsto
          (fun δ : ℝ ↦ M.L_g2 * Real.sqrt ((δ * ‖u‖) ^ 2 + ‖h‖ ^ 2) * ‖u‖ * ‖h‖)
          (𝓝[>] 0) (𝓝 (M.L_g2 * ‖h‖ ^ 2 * ‖u‖)) := by
        have hcont : Continuous fun δ : ℝ ↦
            M.L_g2 * Real.sqrt ((δ * ‖u‖) ^ 2 + ‖h‖ ^ 2) * ‖u‖ * ‖h‖ := by fun_prop
        have hval : M.L_g2 * Real.sqrt (((0 : ℝ) * ‖u‖) ^ 2 + ‖h‖ ^ 2) * ‖u‖ * ‖h‖ =
            M.L_g2 * ‖h‖ ^ 2 * ‖u‖ := by
          rw [zero_mul, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg h)]
          ring
        rw [← hval]
        exact (hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto_of_tendsto hdiff_tendsto hrhs_tendsto ?_
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      have h0 := hmvt u δ hδ
      have hdiv := mul_le_mul_of_nonneg_right h0 (inv_nonneg.mpr hδ.le)
      rw [← abs_of_pos (inv_pos.mpr hδ), ← abs_mul, abs_of_pos (inv_pos.mpr hδ)] at hdiv
      have hL : δ⁻¹ * ((M.g (x₀ + δ • u, y₀ + h) - M.g (x₀ + δ • u, y₀)) -
            (M.g (x₀, y₀ + h) - M.g (x₀, y₀))) - ⟪u, M.jacGXY x₀ y₀ h⟫ =
          ((M.g (x₀ + δ • u, y₀ + h) - M.g (x₀ + δ • u, y₀)) -
            (M.g (x₀, y₀ + h) - M.g (x₀, y₀)) - δ * ⟪u, M.jacGXY x₀ y₀ h⟫) * δ⁻¹ := by
        field_simp [hδ.ne']
      have hR : M.L_g2 * Real.sqrt ((δ * ‖u‖) ^ 2 + ‖h‖ ^ 2) * (δ * ‖u‖) * ‖h‖ * δ⁻¹ =
          M.L_g2 * Real.sqrt ((δ * ‖u‖) ^ 2 + ‖h‖ ^ 2) * ‖u‖ * ‖h‖ := by
        field_simp [hδ.ne']
      rwa [hL, ← hR]
    rcases (norm_nonneg w).eq_or_lt with hw0 | hwpos
    · rw [← hw0]; have := M.L_g2_pos; positivity
    · have h1 := hinner_bound w
      rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖w‖)] at h1
      exact le_of_mul_le_mul_right (by linarith) hwpos
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨c / M.L_g2, div_pos hc M.L_g2_pos, fun y' hy' ↦ ?_⟩
  rw [dist_eq_norm] at hy'
  have h1 := hrem (y' - y₀)
  rw [add_sub_cancel] at h1
  have h2 : M.L_g2 * ‖y' - y₀‖ ≤ c := by
    have := mul_le_mul_of_nonneg_left hy'.le M.L_g2_pos.le
    rwa [mul_div_cancel₀ _ M.L_g2_pos.ne'] at this
  calc ‖M.gradGX x₀ y' - M.gradGX x₀ y₀ - M.jacGXY x₀ y₀ (y' - y₀)‖
      ≤ M.L_g2 * ‖y' - y₀‖ ^ 2 := h1
    _ = (M.L_g2 * ‖y' - y₀‖) * ‖y' - y₀‖ := by ring
    _ ≤ c * ‖y' - y₀‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

/-- Pullback of $\nabla^2_{x \boldsymbol{B}} \tilde g_k(x, 0)$ to
$\mathcal{J}(x, \boldsymbol{Y}^k) \circ \boldsymbol{P}^k$ (completing Lemma 2(iv),
`\label{lem:projection_moments_matrix}`(iv)). -/
theorem BilevelSmoothModel.jacXY_projectedObj_g_zero [CompleteSpace X]
    {L : ℕ} {m r n : Fin L → ℕ} (M : BilevelSmoothModel X (MatrixBlockSpace m n))
    (Y_k : MatrixBlockSpace m n) (P_k : LayerProjector m r) (x : X) :
    jacXY (projectedObj (fun x' y' ↦ M.g (x', y')) Y_k P_k) x 0 =
      (M.jacGXY x Y_k).comp (projLift P_k) := by
  have hgrad : (fun y' ↦ gradX (fun x' y'' ↦ M.g (x', y'')) x y') = M.gradGX x :=
    funext fun y' ↦ (hasGradientAt_iff_hasFDerivAt.mpr (M.hasFDerivAt_g_fst x y')).gradient
  rw [jacXY_projectedObj_zero _ _ _ _ (by
    rw [hgrad]; exact (M.hasFDerivAt_gradGX_snd x Y_k).differentiableAt)]
  rw [jacXY_def, hgrad, (M.hasFDerivAt_gradGX_snd x Y_k).fderiv]

end JacobianPullback

/-! ### 2. Conditional Independence Helpers and Basis-Expansion CLM Lemmas -/

section CondIndepAndCLMHelpers

/-- Supremum closure of independence: if `m₁` is independent of `m₂` and `m₁ ⊔ m₂` is
independent of `m₃`, then `m₁` is independent of `m₂ ⊔ m₃`. -/
theorem indep_sup_right {Ω : Type*} {m₁ m₂ m₃ mΩ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hm₃ : m₃ ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P]
    (h12 : Indep m₁ m₂ P) (h123 : Indep (m₁ ⊔ m₂) m₃ P) : Indep m₁ (m₂ ⊔ m₃) P :=
  (Indep.sup_left h12.symm (by simpa only [sup_comm] using h123.symm) hm₂ hm₃ hm₁).symm

/-- Pair-product independence from sequential independence `m₁ ⟂ Y` and `m₁ ⊔ σ(Y) ⟂ Z`. -/
theorem indep_prodMk_of_indep_sup {Ω α β : Type*} {m₁ mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableSpace β] (hm₁ : m₁ ≤ mΩ) {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → α} {Z : Ω → β}
    (hY : Measurable Y) (hZ : Measurable Z)
    (hY_ind : Indep m₁ (MeasurableSpace.comap Y inferInstance) P)
    (hZ_ind : Indep (m₁ ⊔ MeasurableSpace.comap Y inferInstance)
      (MeasurableSpace.comap Z inferInstance) P) :
    Indep m₁ (MeasurableSpace.comap (fun ω ↦ (Y ω, Z ω)) inferInstance) P := by
  have hsup := indep_sup_right hm₁ hY.comap_le hZ.comap_le hY_ind hZ_ind
  let _ : MeasurableSpace Ω :=
    MeasurableSpace.comap Y inferInstance ⊔ MeasurableSpace.comap Z inferInstance
  have hle : MeasurableSpace.comap (fun ω ↦ (Y ω, Z ω)) inferInstance ≤
      MeasurableSpace.comap Y inferInstance ⊔ MeasurableSpace.comap Z inferInstance :=
    Measurable.comap_le (Measurable.prodMk
      (Measurable.of_comap_le le_sup_left) (Measurable.of_comap_le le_sup_right))
  exact indep_of_indep_of_le_right hsup hle

/-- Lifting conditional independence `SubsigmaCondIndep 𝒢 m₁ m₂ P` to
`SubsigmaCondIndep 𝒢 (𝒢 ⊔ m₁) (𝒢 ⊔ m₂) P`. -/
theorem subsigmaCondIndep_sup_both {Ω : Type*} {𝒢 m₁ m₂ mΩ : MeasurableSpace Ω}
    (h𝒢 : 𝒢 ≤ mΩ) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P]
    (hCI : SubsigmaCondIndep 𝒢 m₁ m₂ P) :
    SubsigmaCondIndep 𝒢 (𝒢 ⊔ m₁) (𝒢 ⊔ m₂) P := by
  have h1 : SubsigmaCondIndep 𝒢 m₁ (𝒢 ⊔ m₂) P := by
    refine SubsigmaCondIndep.sup_right h𝒢 hm₁ h𝒢 hm₂
      (subsigmaCondIndep_of_le_right h𝒢 hm₁ le_rfl) ?_
    simpa only [sup_idem] using hCI
  refine SubsigmaCondIndep.sup_left h𝒢 h𝒢 hm₁ (sup_le h𝒢 hm₂)
    (subsigmaCondIndep_of_le_left h𝒢 le_rfl (sup_le h𝒢 hm₂)) ?_
  simpa only [sup_idem] using h1

/-- Conditional independence `SubsigmaCondIndep 𝒢 m₁ m₂ P` from joint independence `𝒢 ⟂ (m₁ ⊔ m₂)`
and `m₁ ⟂ m₂`. -/
theorem subsigmaCondIndep_of_indep {Ω : Type*} {𝒢 m₁ m₂ mΩ : MeasurableSpace Ω}
    (h𝒢 : 𝒢 ≤ mΩ) (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P]
    (h0 : Indep 𝒢 (m₁ ⊔ m₂) P) (h12 : Indep m₁ m₂ P) :
    SubsigmaCondIndep 𝒢 m₁ m₂ P := by
  intro t₁ ht₁ t₂ ht₂
  have ht₁₂_meas : MeasurableSet[m₁ ⊔ m₂] (t₁ ∩ t₂) :=
    ((le_sup_left : m₁ ≤ m₁ ⊔ m₂) _ ht₁).inter ((le_sup_right : m₂ ≤ m₁ ⊔ m₂) _ ht₂)
  have hf₁₂ : StronglyMeasurable[m₁ ⊔ m₂] ((t₁ ∩ t₂).indicator (1 : Ω → ℝ)) :=
    stronglyMeasurable_const.indicator ht₁₂_meas
  have hf₁ : StronglyMeasurable[m₁] (t₁.indicator (1 : Ω → ℝ)) :=
    stronglyMeasurable_const.indicator ht₁
  have hf₂ : StronglyMeasurable[m₂] (t₂.indicator (1 : Ω → ℝ)) :=
    stronglyMeasurable_const.indicator ht₂
  have hc₁₂ := condExp_indep_eq (sup_le hm₁ hm₂) h𝒢 hf₁₂ h0.symm
  have hc₁ := condExp_indep_eq hm₁ h𝒢 hf₁ (indep_of_indep_of_le_left h0.symm le_sup_left)
  have hc₂ := condExp_indep_eq hm₂ h𝒢 hf₂ (indep_of_indep_of_le_left h0.symm le_sup_right)
  have hm_eq : P.real (t₁ ∩ t₂) = P.real t₁ * P.real t₂ := by
    have hset := (h12.indepSet_of_measurableSet ht₁ ht₂).measure_inter_eq_mul
    simp only [Measure.real, hset, ENNReal.toReal_mul]
  filter_upwards [hc₁₂, hc₁, hc₂] with ω h12w h1w h2w
  simp only [Pi.mul_apply]
  change P[(t₁ ∩ t₂).indicator (1 : Ω → ℝ) | 𝒢] ω =
    P[t₁.indicator (1 : Ω → ℝ) | 𝒢] ω * P[t₂.indicator (1 : Ω → ℝ) | 𝒢] ω
  rw [h12w, h1w, h2w,
    integral_indicator_one ((hm₁ _ ht₁).inter (hm₂ _ ht₂)),
    integral_indicator_one (hm₁ _ ht₁),
    integral_indicator_one (hm₂ _ ht₂), hm_eq]

/-- Evaluation-generated sub-$\sigma$-algebra of a random continuous linear operator
`T : Ω → (E →L[ℝ] F)` without needing a `MeasurableSpace (E →L[ℝ] F)` instance. -/
@[expose, instance_reducible] def clmEvalSigma {Ω E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    (T : Ω → (E →L[ℝ] F)) : MeasurableSpace Ω :=
  ⨆ w : E, MeasurableSpace.comap (fun ω ↦ T ω w) (borel F)

theorem clmEvalSigma_le {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : Ω → (E →L[ℝ] F)} (hT : ∀ w : E, StronglyMeasurable (fun ω ↦ T ω w)) :
    clmEvalSigma T ≤ mΩ := by
  let _ : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  exact iSup_le fun w ↦ (hT w).measurable.comap_le

theorem stronglyMeasurable_clmEval_of_le {Ω E F : Type*} {m : MeasurableSpace Ω}
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [SecondCountableTopology F] {T : Ω → (E →L[ℝ] F)} (hm : clmEvalSigma T ≤ m) (w : E) :
    StronglyMeasurable[m] (fun ω ↦ T ω w) := by
  let _ : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  exact (@Measurable.of_comap_le Ω F m (borel F) (fun ω ↦ T ω w)
    ((le_iSup (fun v : E ↦ MeasurableSpace.comap (fun ω ↦ T ω v) (borel F)) w).trans
      hm)).stronglyMeasurable

theorem stronglyMeasurable_clm_apply {Ω E F : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : Ω → (E →L[ℝ] F)} {W : Ω → E}
    (hT : ∀ w : E, StronglyMeasurable[m] (fun ω ↦ T ω w)) (hW : StronglyMeasurable[m] W) :
    StronglyMeasurable[m] (fun ω ↦ T ω (W ω)) := by
  let b := stdOrthonormalBasis ℝ E
  have heq : (fun ω ↦ T ω (W ω)) = fun ω ↦ ∑ i, ⟪b i, W ω⟫ • T ω (b i) := by
    ext ω
    conv_lhs => rw [← b.sum_repr' (W ω)]
    simp only [map_sum, map_smul]
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    (continuous_inner.comp_stronglyMeasurable (stronglyMeasurable_const.prodMk hW)).smul
      (hT (b i))

private lemma norm_clm_apply_sq_le_sum_basis {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (W : E) :
    ‖T W‖ ^ 2 ≤ ‖W‖ ^ 2 * ∑ i, ‖T (stdOrthonormalBasis ℝ E i)‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  have heq : T W = ∑ i, ⟪b i, W⟫ • T (b i) := by
    conv_lhs => rw [← b.sum_repr' W]
    simp only [map_sum, map_smul]
  rw [heq]
  have htri : ‖∑ i, ⟪b i, W⟫ • T (b i)‖ ≤ ∑ i, |⟪b i, W⟫| * ‖T (b i)‖ := by
    refine (norm_sum_le _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
  have hsq : ‖∑ i, ⟪b i, W⟫ • T (b i)‖ ^ 2 ≤ (∑ i, |⟪b i, W⟫| * ‖T (b i)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i ↦ |⟪b i, W⟫|) (fun i ↦ ‖T (b i)‖)
  have hnorm : ∑ i, |⟪b i, W⟫| ^ 2 = ‖W‖ ^ 2 := by
    simpa [Real.norm_eq_abs] using b.sum_sq_norm_inner_right W
  rw [hnorm] at hcs
  exact hsq.trans hcs

private lemma integrable_smul_of_memLp_two {Ω F : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Ω → ℝ} {g : Ω → F} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ f ω • g ω) P :=
  memLp_one_iff_integrable.mp (MemLp.of_bilin (fun c x ↦ c • x) 1 hf hg continuous_smul
    (Eventually.of_forall fun ω ↦ by rw [nnNorm_smul, one_mul]))

private lemma clm_basis_sum_integrable_and_condExp_le {Ω E F : Type*}
    {𝒢 mΩ : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : Ω → (E →L[ℝ] F)} {W : Ω → E} {C : ℝ} (hC : 0 ≤ C)
    (hR_L2 : ∀ w : E, MemLp (fun ω ↦ R ω w) 2 P)
    (hR_var : ∀ w : E, P[fun ω ↦ ‖R ω w‖ ^ 2 | 𝒢] ≤ᵐ[P] fun _ ↦ C * ‖w‖ ^ 2)
    (hW_meas : StronglyMeasurable[𝒢] W) (hW_L2 : MemLp W 2 P) :
    Integrable (fun ω ↦ ‖W ω‖ ^ 2 * ∑ i, ‖R ω (stdOrthonormalBasis ℝ E i)‖ ^ 2) P := by
  let b := stdOrthonormalBasis ℝ E
  let u : Ω → ℝ := fun ω ↦ ‖W ω‖ ^ 2
  let v : Ω → ℝ := fun ω ↦ ∑ i : Fin (Module.finrank ℝ E), ‖R ω (b i)‖ ^ 2
  have hu_int : Integrable u P := hW_L2.integrable_norm_pow (by norm_num)
  have hv_i : ∀ i, Integrable (fun ω ↦ ‖R ω (b i)‖ ^ 2) P :=
    fun i ↦ (hR_L2 (b i)).integrable_norm_pow (by norm_num)
  have hv_int : Integrable v P := integrable_finsetSum Finset.univ fun i _ ↦ hv_i i
  have hv_eq : v = ∑ i : Fin (Module.finrank ℝ E), fun ω ↦ ‖R ω (b i)‖ ^ 2 := by
    ext ω; simp [v, Finset.sum_apply]
  have hv_cond : P[v | 𝒢] ≤ᵐ[P] fun _ ↦ ∑ i : Fin (Module.finrank ℝ E), C * ‖b i‖ ^ 2 := by
    have hsum := condExp_finsetSum (μ := P) (s := Finset.univ)
      (f := fun i ω ↦ ‖R ω (b i)‖ ^ 2) (fun i _ ↦ hv_i i) 𝒢
    have hall : ∀ i : Fin (Module.finrank ℝ E),
        ∀ᵐ ω ∂P, P[fun ω ↦ ‖R ω (b i)‖ ^ 2 | 𝒢] ω ≤ C * ‖b i‖ ^ 2 := fun i ↦ hR_var (b i)
    rw [← ae_all_iff] at hall
    rw [hv_eq]
    filter_upwards [hsum, hall] with ω hs hi
    change P[∑ i, fun ω' ↦ ‖R ω' (b i)‖ ^ 2 | 𝒢] ω ≤ _
    rw [hs, Finset.sum_apply]
    exact Finset.sum_le_sum fun i _ ↦ hi i
  have hCsum : 0 ≤ ∑ i : Fin (Module.finrank ℝ E), C * ‖b i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  exact (integrable_and_condExp_mul_le_of_condExp_le_const h𝒢 hCsum
    (fun _ ↦ sq_nonneg _) ((hW_meas.norm).pow 2) hu_int
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hv_int hv_cond).1

/-- Basis-expansion $L^2(P)$ extension for random continuous linear operators: if `R · w` has
uniformly quadratic conditional second moment given `𝒢` for every deterministic `w`, then
`R · (W ·)` lies in $L^2(P)$ for every `𝒢`-measurable $L^2(P)$ random direction `W`. -/
theorem clm_apply_memLp_two {Ω E F : Type*} {𝒢 mΩ : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : Ω → (E →L[ℝ] F)} {W : Ω → E} {C : ℝ} (hC : 0 ≤ C)
    (hR_meas : ∀ w : E, StronglyMeasurable (fun ω ↦ R ω w))
    (hR_L2 : ∀ w : E, MemLp (fun ω ↦ R ω w) 2 P)
    (hR_var : ∀ w : E, P[fun ω ↦ ‖R ω w‖ ^ 2 | 𝒢] ≤ᵐ[P] fun _ ↦ C * ‖w‖ ^ 2)
    (hW_meas : StronglyMeasurable[𝒢] W) (hW_L2 : MemLp W 2 P) :
    MemLp (fun ω ↦ R ω (W ω)) 2 P := by
  have hsm := stronglyMeasurable_clm_apply hR_meas (hW_meas.mono h𝒢)
  refine (memLp_two_iff_integrable_sq_norm hsm.aestronglyMeasurable).mpr ?_
  have huv := clm_basis_sum_integrable_and_condExp_le h𝒢 hC hR_L2 hR_var hW_meas hW_L2
  exact huv.mono' ((hsm.norm).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact norm_clm_apply_sq_le_sum_basis (R ω) (W ω))

/-- Basis-expansion zero conditional-mean extension for random continuous linear operators:
`E[R(·)[W(·)] | 𝒢] = 0` a.s. for any `𝒢`-measurable $L^2(P)$ direction `W`. -/
theorem clm_condExp_apply_eq_zero {Ω E F : Type*} {𝒢 mΩ : MeasurableSpace Ω} (_h𝒢 : 𝒢 ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {R : Ω → (E →L[ℝ] F)} {W : Ω → E} {C : ℝ} (_hC : 0 ≤ C)
    (_hR_meas : ∀ w : E, StronglyMeasurable (fun ω ↦ R ω w))
    (hR_L2 : ∀ w : E, MemLp (fun ω ↦ R ω w) 2 P)
    (hR_mean : ∀ w : E, P[fun ω ↦ R ω w | 𝒢] =ᵐ[P] 0)
    (_hR_var : ∀ w : E, P[fun ω ↦ ‖R ω w‖ ^ 2 | 𝒢] ≤ᵐ[P] fun _ ↦ C * ‖w‖ ^ 2)
    (hW_meas : StronglyMeasurable[𝒢] W) (hW_L2 : MemLp W 2 P) :
    P[fun ω ↦ R ω (W ω) | 𝒢] =ᵐ[P] 0 := by
  let b := stdOrthonormalBasis ℝ E
  have hterm_int : ∀ i : Fin (Module.finrank ℝ E),
      Integrable (fun ω ↦ ⟪b i, W ω⟫ • R ω (b i)) P := fun i ↦
    integrable_smul_of_memLp_two ((innerSL ℝ (b i)).comp_memLp' hW_L2) (hR_L2 (b i))
  have heq : (fun ω ↦ R ω (W ω)) = ∑ i : Fin (Module.finrank ℝ E),
      fun ω ↦ ⟪b i, W ω⟫ • R ω (b i) := by
    ext ω; conv_lhs => rw [← b.sum_repr' (W ω)]
    simp [Finset.sum_apply]
  have hterm0 : ∀ i : Fin (Module.finrank ℝ E),
      P[fun ω ↦ ⟪b i, W ω⟫ • R ω (b i) | 𝒢] =ᵐ[P] 0 := fun i ↦ by
    have hsm : StronglyMeasurable[𝒢] (fun ω ↦ ⟪b i, W ω⟫) :=
      continuous_inner.comp_stronglyMeasurable (stronglyMeasurable_const.prodMk hW_meas)
    have hpull := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.lsmul ℝ ℝ (E := F))
      hsm (hterm_int i) ((hR_L2 (b i)).integrable one_le_two)
    filter_upwards [hpull, hR_mean (b i)] with ω hp hm
    dsimp only [ContinuousLinearMap.lsmul_apply] at hp
    simp only [Pi.zero_apply] at hm ⊢
    change P[fun ω' ↦ ⟪b i, W ω'⟫ • R ω' (b i) | 𝒢] ω = 0
    rw [hp, hm, smul_zero]
  rw [heq]
  have hsum := condExp_finsetSum (μ := P) (s := Finset.univ)
    (f := fun i ω ↦ ⟪b i, W ω⟫ • R ω (b i)) (fun i _ ↦ hterm_int i) 𝒢
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin (Module.finrank ℝ E),
      P[fun ω' ↦ ⟪b i, W ω'⟫ • R ω' (b i) | 𝒢] ω = 0 := ae_all_iff.mpr hterm0
  filter_upwards [hsum, hall] with ω hs hi
  change P[∑ i, fun ω' ↦ ⟪b i, W ω'⟫ • R ω' (b i) | 𝒢] ω = 0
  rw [hs, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ hi i

private lemma clm_condVar_simpleFunc_le {Ω E F : Type*} {𝒢 mΩ : MeasurableSpace Ω}
    (h𝒢 : 𝒢 ≤ mΩ) {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : Ω → (E →L[ℝ] F)} {C : ℝ}
    (hR_L2 : ∀ w : E, MemLp (fun ω ↦ R ω w) 2 P)
    (hR_var : ∀ w : E, P[fun ω ↦ ‖R ω w‖ ^ 2 | 𝒢] ≤ᵐ[P] fun _ ↦ C * ‖w‖ ^ 2)
    (s : @SimpleFunc Ω 𝒢 E) :
    P[fun ω ↦ ‖R ω (s ω)‖ ^ 2 | 𝒢] ≤ᵐ[P] fun ω ↦ C * ‖s ω‖ ^ 2 := by
  have heq : (fun ω ↦ ‖R ω (s ω)‖ ^ 2) =
      ∑ c ∈ @SimpleFunc.range Ω E 𝒢 s,
        fun ω ↦ (s ⁻¹' {c}).indicator (fun ω' ↦ ‖R ω' c‖ ^ 2) ω := by
    ext ω; rw [Finset.sum_apply]
    have hmem : s ω ∈ @SimpleFunc.range Ω E 𝒢 s := @SimpleFunc.mem_range_self Ω E 𝒢 s ω
    have hzero : ∀ c ∈ @SimpleFunc.range Ω E 𝒢 s, c ≠ s ω →
        (s ⁻¹' {c}).indicator (fun ω' ↦ ‖R ω' c‖ ^ 2) ω = 0 := fun c _ hc ↦
      Set.indicator_of_notMem (s := s ⁻¹' {c}) (a := ω)
        (fun h ↦ hc (Set.mem_singleton_iff.mp h).symm) _
    exact ((Finset.sum_eq_single_of_mem (s ω) hmem hzero).trans
      (Set.indicator_of_mem rfl _)).symm
  have hfib : ∀ c : E, MeasurableSet[𝒢] (s ⁻¹' {c}) :=
    fun c ↦ @SimpleFunc.measurableSet_fiber' Ω 𝒢 E s c
  have hint_c : ∀ c : E, Integrable (fun ω ↦ ‖R ω c‖ ^ 2) P :=
    fun c ↦ (hR_L2 c).integrable_norm_pow (by norm_num)
  have hint_ind : ∀ c ∈ @SimpleFunc.range Ω E 𝒢 s,
      Integrable ((s ⁻¹' {c}).indicator (fun ω ↦ ‖R ω c‖ ^ 2)) P :=
    fun c _ ↦ (hint_c c).indicator (h𝒢 _ (hfib c))
  have hsum := condExp_finsetSum (μ := P) (s := @SimpleFunc.range Ω E 𝒢 s)
    (f := fun c ω ↦ (s ⁻¹' {c}).indicator (fun ω' ↦ ‖R ω' c‖ ^ 2) ω) hint_ind 𝒢
  have hind : ∀ c : @SimpleFunc.range Ω E 𝒢 s, ∀ᵐ ω ∂P,
      P[(s ⁻¹' {c.1}).indicator (fun ω' ↦ ‖R ω' c.1‖ ^ 2) | 𝒢] ω ≤
        (s ⁻¹' {c.1}).indicator (fun _ ↦ C * ‖c.1‖ ^ 2) ω := fun c ↦ by
    have hci := @condExp_indicator Ω ℝ 𝒢 mΩ _ _ _ P (fun ω ↦ ‖R ω c.1‖ ^ 2)
      (s ⁻¹' {c.1}) (hint_c c.1) (hfib c.1)
    filter_upwards [hci, hR_var c.1] with ω hc hv
    rw [hc]
    exact Set.indicator_le_indicator' (fun _ ↦ hv)
  have hall := ae_all_iff.mpr hind
  filter_upwards [hsum, hall] with ω hs hi
  change P[fun ω' ↦ ‖R ω' (s ω')‖ ^ 2 | 𝒢] ω ≤ C * ‖s ω‖ ^ 2
  rw [heq]
  change P[∑ c ∈ @SimpleFunc.range Ω E 𝒢 s,
    fun ω' ↦ (s ⁻¹' {c}).indicator (fun ω'' ↦ ‖R ω'' c‖ ^ 2) ω' | 𝒢] ω ≤ _
  rw [hs, Finset.sum_apply]
  have hle : ∑ c ∈ @SimpleFunc.range Ω E 𝒢 s,
        P[(s ⁻¹' {c}).indicator (fun ω' ↦ ‖R ω' c‖ ^ 2) | 𝒢] ω ≤
      ∑ c ∈ @SimpleFunc.range Ω E 𝒢 s, (s ⁻¹' {c}).indicator (fun _ ↦ C * ‖c‖ ^ 2) ω :=
    Finset.sum_le_sum fun c hc ↦ hi ⟨c, hc⟩
  have hpt : ∑ c ∈ @SimpleFunc.range Ω E 𝒢 s,
      (s ⁻¹' {c}).indicator (fun _ ↦ C * ‖c‖ ^ 2) ω = C * ‖s ω‖ ^ 2 := by
    have hmem : s ω ∈ @SimpleFunc.range Ω E 𝒢 s := @SimpleFunc.mem_range_self Ω E 𝒢 s ω
    exact (Finset.sum_eq_single_of_mem (s ω) hmem
      (fun c _ hc ↦ Set.indicator_of_notMem (f := fun _ ↦ C * ‖c‖ ^ 2)
        (fun h ↦ hc (Set.mem_singleton_iff.mp h).symm))).trans (Set.indicator_of_mem rfl _)
  exact hle.trans_eq hpt

/-- Basis-expansion dimension-free conditional second-moment bound for random continuous linear
operators: `E[‖R(·)[W(·)]‖² | 𝒢] ≤ C ‖W(·)‖²` a.s. for any `𝒢`-measurable $L^2(P)$ `W`. -/
theorem clm_condVar_apply_le {Ω E F : Type*} {𝒢 mΩ : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : Ω → (E →L[ℝ] F)} {W : Ω → E} {C : ℝ} (hC : 0 ≤ C)
    (hR_meas : ∀ w : E, StronglyMeasurable (fun ω ↦ R ω w))
    (hR_L2 : ∀ w : E, MemLp (fun ω ↦ R ω w) 2 P)
    (hR_var : ∀ w : E, P[fun ω ↦ ‖R ω w‖ ^ 2 | 𝒢] ≤ᵐ[P] fun _ ↦ C * ‖w‖ ^ 2)
    (hW_meas : StronglyMeasurable[𝒢] W) (hW_L2 : MemLp W 2 P) :
    P[fun ω ↦ ‖R ω (W ω)‖ ^ 2 | 𝒢] ≤ᵐ[P] fun ω ↦ C * ‖W ω‖ ^ 2 := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hW_m : @Measurable Ω E 𝒢 (borel E) W := hW_meas.measurable
  let Wn : ℕ → @SimpleFunc Ω 𝒢 E := fun n ↦
    @SimpleFunc.approxOn E Ω _ _ _ 𝒢 W hW_m (Set.range W ∪ {0}) 0 (by simp) _ n
  have hWn_lim : ∀ ω, Tendsto (fun n ↦ Wn n ω) atTop (𝓝 (W ω)) := fun ω ↦
    @SimpleFunc.tendsto_approxOn E Ω _ _ _ 𝒢 W hW_m (Set.range W ∪ {0}) 0
      (by simp : (0 : E) ∈ Set.range W ∪ {0}) _ ω (subset_closure (by simp))
  have hWn_bound : ∀ n ω, ‖Wn n ω‖ ≤ 2 * ‖W ω‖ := fun n ω ↦ by
    have hed := @SimpleFunc.edist_approxOn_y0_le E Ω _ _ _ 𝒢 W hW_m (Set.range W ∪ {0}) 0
      (by simp) _ ω n
    rw [edist_dist, dist_zero_left, edist_dist, dist_zero_left,
      ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ← two_mul] at hed
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed
  have huv := clm_basis_sum_integrable_and_condExp_le h𝒢 hC hR_L2 hR_var hW_meas hW_L2
  have hWsq_int : Integrable (fun ω ↦ ‖W ω‖ ^ 2) P := hW_L2.integrable_norm_pow (by norm_num)
  have hRW_L2 := clm_apply_memLp_two h𝒢 hC hR_meas hR_L2 hR_var hW_meas hW_L2
  have hRWsq_int : Integrable (fun ω ↦ ‖R ω (W ω)‖ ^ 2) P :=
    hRW_L2.integrable_norm_pow (by norm_num)
  have hset : ∀ A : Set Ω, MeasurableSet[𝒢] A →
      ∫ ω in A, P[fun ω ↦ ‖R ω (W ω)‖ ^ 2 | 𝒢] ω ∂P ≤ ∫ ω in A, C * ‖W ω‖ ^ 2 ∂P := by
    intro A hA
    rw [setIntegral_condExp h𝒢 hRWsq_int hA]
    have hA_sf : ∀ n : ℕ,
        ∫ ω in A, ‖R ω (Wn n ω)‖ ^ 2 ∂P ≤ ∫ ω in A, C * ‖Wn n ω‖ ^ 2 ∂P := fun n ↦ by
      have hWn_meas : StronglyMeasurable[𝒢] (Wn n) := (Wn n).stronglyMeasurable
      have hWn_L2 : MemLp (Wn n) 2 P := by
        obtain ⟨K, hK⟩ := @SimpleFunc.exists_forall_norm_le _ _ 𝒢 _ (Wn n)
        exact (memLp_const K).mono' ((hWn_meas.mono h𝒢).aestronglyMeasurable)
          (Eventually.of_forall hK)
      have hRWn_int : Integrable (fun ω ↦ ‖R ω (Wn n ω)‖ ^ 2) P :=
        (clm_apply_memLp_two h𝒢 hC hR_meas hR_L2 hR_var hWn_meas hWn_L2).integrable_norm_pow
          (by norm_num)
      have hCWn_int : Integrable (fun ω ↦ C * ‖Wn n ω‖ ^ 2) P :=
        (hWn_L2.integrable_norm_pow (by norm_num)).const_mul C
      have hmono := setIntegral_mono_ae (integrable_condExp.integrableOn (s := A))
        (hCWn_int.integrableOn (s := A)) (clm_condVar_simpleFunc_le h𝒢 hR_L2 hR_var (Wn n))
      rwa [setIntegral_condExp h𝒢 hRWn_int hA] at hmono
    have hL_lim : Tendsto (fun n ↦ ∫ ω in A, ‖R ω (Wn n ω)‖ ^ 2 ∂P) atTop
        (𝓝 (∫ ω in A, ‖R ω (W ω)‖ ^ 2 ∂P)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun ω ↦ 4 * (‖W ω‖ ^ 2 * ∑ i, ‖R ω (stdOrthonormalBasis ℝ E i)‖ ^ 2))
        (fun n ↦ ((stronglyMeasurable_clm_apply hR_meas
          ((Wn n).stronglyMeasurable.mono h𝒢)).norm.pow 2).aestronglyMeasurable)
        (huv.const_mul 4).integrableOn
        (fun n ↦ Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 := norm_clm_apply_sq_le_sum_basis (R ω) (Wn n ω)
          have h2 : ‖Wn n ω‖ ^ 2 ≤ 4 * ‖W ω‖ ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg _) (hWn_bound n ω) 2
            linarith [show (2 * ‖W ω‖) ^ 2 = 4 * ‖W ω‖ ^ 2 by ring]
          have hsum_nn : 0 ≤ ∑ i, ‖R ω (stdOrthonormalBasis ℝ E i)‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          nlinarith [mul_le_mul_of_nonneg_right h2 hsum_nn])
        (Eventually.of_forall fun ω ↦
          ((((R ω).continuous.tendsto (W ω)).comp (hWn_lim ω)).norm.pow 2))
    have hR_lim : Tendsto (fun n ↦ ∫ ω in A, C * ‖Wn n ω‖ ^ 2 ∂P) atTop
        (𝓝 (∫ ω in A, C * ‖W ω‖ ^ 2 ∂P)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun ω ↦ 4 * C * ‖W ω‖ ^ 2)
        (fun n ↦ (stronglyMeasurable_const.mul
          (((Wn n).stronglyMeasurable.mono h𝒢).norm.pow 2)).aestronglyMeasurable)
        (hWsq_int.const_mul (4 * C)).integrableOn
        (fun n ↦ Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg hC (sq_nonneg _))]
          have h2 : ‖Wn n ω‖ ^ 2 ≤ 4 * ‖W ω‖ ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg _) (hWn_bound n ω) 2
            linarith [show (2 * ‖W ω‖) ^ 2 = 4 * ‖W ω‖ ^ 2 by ring]
          nlinarith [mul_le_mul_of_nonneg_left h2 hC])
        (Eventually.of_forall fun ω ↦ tendsto_const_nhds.mul ((hWn_lim ω).norm.pow 2))
    exact le_of_tendsto_of_tendsto hL_lim hR_lim (Eventually.of_forall hA_sf)
  have hrhs_sm : StronglyMeasurable[𝒢] (fun ω ↦ C * ‖W ω‖ ^ 2) :=
    stronglyMeasurable_const.mul ((hW_meas.norm).pow 2)
  refine ae_of_ae_trim h𝒢 (@ae_le_of_forall_setIntegral_le Ω 𝒢 (P.trim h𝒢)
    P[fun ω ↦ ‖R ω (W ω)‖ ^ 2 | 𝒢] (fun ω ↦ C * ‖W ω‖ ^ 2)
    (integrable_condExp.trim h𝒢 stronglyMeasurable_condExp)
    ((hWsq_int.const_mul C).trim h𝒢 hrhs_sm) ?_)
  intro A hA _
  rw [← setIntegral_trim h𝒢 stronglyMeasurable_condExp hA,
    ← setIntegral_trim h𝒢 hrhs_sm hA]
  exact hset A hA

/-- Conditional linearity over random `𝒢`-measurable operators: if `L · w` is `𝒢`-measurable and
$L^2(P)$ for every deterministic `w`, while `M` is $L^2(P)$ with `E[M | 𝒢] = 0` a.s., then
`L · (M ·)` is integrable and `E[L(·)[M(·)] | 𝒢] = 0` a.s. -/
theorem condExp_clm_apply_memLp_eq_zero {Ω E F : Type*} {𝒢 mΩ : MeasurableSpace Ω}
    (_h𝒢 : 𝒢 ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {L : Ω → (E →L[ℝ] F)} {M : Ω → E}
    (hL_meas : ∀ w : E, StronglyMeasurable[𝒢] (fun ω ↦ L ω w))
    (hL_L2 : ∀ w : E, MemLp (fun ω ↦ L ω w) 2 P)
    (hM_L2 : MemLp M 2 P) (hM_zero : P[M | 𝒢] =ᵐ[P] 0) :
    Integrable (fun ω ↦ L ω (M ω)) P ∧ P[fun ω ↦ L ω (M ω) | 𝒢] =ᵐ[P] 0 := by
  let b := stdOrthonormalBasis ℝ E
  have hterm_int : ∀ i : Fin (Module.finrank ℝ E),
      Integrable (fun ω ↦ ⟪b i, M ω⟫ • L ω (b i)) P := fun i ↦
    integrable_smul_of_memLp_two ((innerSL ℝ (b i)).comp_memLp' hM_L2) (hL_L2 (b i))
  have heq : (fun ω ↦ L ω (M ω)) = ∑ i : Fin (Module.finrank ℝ E),
      fun ω ↦ ⟪b i, M ω⟫ • L ω (b i) := by
    ext ω; conv_lhs => rw [← b.sum_repr' (M ω)]
    simp [Finset.sum_apply]
  have heq_pt : (fun ω ↦ L ω (M ω)) =
      fun ω ↦ ∑ i : Fin (Module.finrank ℝ E), ⟪b i, M ω⟫ • L ω (b i) := by
    ext ω; exact (congrFun heq ω).trans (Finset.sum_apply _ _ _)
  have hLM_int : Integrable (fun ω ↦ L ω (M ω)) P := by
    rw [heq_pt]; exact integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i
  refine ⟨hLM_int, ?_⟩
  have hterm0 : ∀ i : Fin (Module.finrank ℝ E),
      P[fun ω ↦ ⟪b i, M ω⟫ • L ω (b i) | 𝒢] =ᵐ[P] 0 := fun i ↦ by
    have hpull :=
      condExp_bilin_of_stronglyMeasurable_right (ContinuousLinearMap.lsmul ℝ ℝ (E := F))
        (hL_meas (b i)) (hterm_int i) (((innerSL ℝ (b i)).comp_memLp' hM_L2).integrable one_le_two)
    have hcomm := (innerSL ℝ (b i)).comp_condExp_comm (m := 𝒢) (hM_L2.integrable one_le_two)
    filter_upwards [hpull, hcomm, hM_zero] with ω hp hc hm
    dsimp only [ContinuousLinearMap.lsmul_apply, Pi.zero_apply] at hp hm
    change ⟪b i, P[M | 𝒢] ω⟫ = P[fun ω' ↦ ⟪b i, M ω'⟫ | 𝒢] ω at hc
    change P[fun ω' ↦ ⟪b i, M ω'⟫ • L ω' (b i) | 𝒢] ω = 0
    rw [hp, ← hc, hm, inner_zero_right, zero_smul]
  rw [heq]
  have hsum := condExp_finsetSum (μ := P) (s := Finset.univ)
    (f := fun i ω ↦ ⟪b i, M ω⟫ • L ω (b i)) (fun i _ ↦ hterm_int i) 𝒢
  have hall : ∀ᵐ ω ∂P, ∀ i : Fin (Module.finrank ℝ E),
      P[fun ω' ↦ ⟪b i, M ω'⟫ • L ω' (b i) | 𝒢] ω = 0 := ae_all_iff.mpr hterm0
  filter_upwards [hsum, hall] with ω hs hi
  change P[∑ i, fun ω' ↦ ⟪b i, M ω'⟫ • L ω' (b i) | 𝒢] ω = 0
  rw [hs, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ ↦ hi i

end CondIndepAndCLMHelpers

end Papers.arxiv_2605_10288

end
