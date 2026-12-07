module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Hengrui Zhang, Boao Kong, Engao Zhang, and Kun Yuan, "BROS: Bias-Corrected Randomized
   Subspaces for Memory-Efficient Single-Loop Bilevel Optimization", arXiv:2605.10288 (v2),
   https://arxiv.org/abs/2605.10288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_10288.BrosRecursion

import PaperLib.Probability.StochasticApproximation.VarianceReduction
import Mathlib.Tactic.Positivity

/-!
# Filtered Stochastic Tracking Bounds, Variance Bounds, and Primal Descent for BROS

This module establishes end-to-end filtered stochastic inequalities for any `BrosFilteredProcess`
on `(Ω, mΩ, P)` with filtration `ℱ : Filtration ℕ mΩ` and bilevel model `BilevelSmoothModel`:

* the combined conditional and expected oracle second-moment bound controlled by $C_m$,
* one-step and finite-horizon summed tracking bounds for the lower-level iterate $\boldsymbol Y^k$
  and auxiliary iterate $\boldsymbol Z^k$,
* the expected hypergradient bias bound, hypergradient sample variance bound, and moving-average
  step-increment bound $\sigma_{h,k}^2$,
* one-step and finite-horizon summed moving-average hypergradient tracking bounds for $h^k$, and
* the expected primal progress summability inequality for $\sum_k \alpha_k E_x^k$,

from *BROS: Bias-Corrected Randomized Subspaces for Memory-Efficient Single-Loop Bilevel
Optimization* (`arXiv:2605.10288v2`).

## Main declarations

* `Papers.arxiv_2605_10288.BrosFilteredProcess.condExp_sum_moment_bound_le_Cm`,
  `BrosFilteredProcess.sum_moment_bound_le_Cm`: conditional and expected combined second-moment
  bound against $C_m (1 + E_Y^k + E_Z^k)$.
* `BrosFilteredProcess.one_step_errY_le`, `BrosFilteredProcess.sum_errY_le`,
  `BrosFilteredProcess.sum_range_errY_le`, `BrosFilteredProcess.one_step_errZ_le`,
  `BrosFilteredProcess.sum_errZ_le`, `BrosFilteredProcess.sum_range_errZ_le`: one-step contraction
  recursions and telescoped tracking inequalities for $\boldsymbol Y^k$ and $\boldsymbol Z^k$.
* `BrosFilteredProcess.errBias_le`, `BrosFilteredProcess.var_WHat_le`,
  `BrosFilteredProcess.norm_h_step_sq_le`: expected hypergradient bias, sample variance, and
  moving-average increment bounds.
* `BrosFilteredProcess.one_step_errH_le`, `BrosFilteredProcess.sum_errH_le`,
  `BrosFilteredProcess.sum_range_errH_le`: one-step and telescoped moving-average hypergradient
  tracking bounds.
* `BrosFilteredProcess.sum_errX_le`, `BrosFilteredProcess.sum_range_errX_le`: expected primal
  progress summability inequalities.

## Source correspondence

* Lemma 1 and Lemma 4:
  `BrosFilteredProcess.{condExp_sum_moment_bound_le_Cm,sum_moment_bound_le_Cm}`.
* Lemma 5:
  `BrosFilteredProcess.{one_step_errY_le,sum_errY_le,sum_range_errY_le}`,
  `BrosFilteredProcess.{one_step_errZ_le,sum_errZ_le,sum_range_errZ_le}`.
* Lemma 6: `BrosFilteredProcess.errBias_le`.
* Lemma 7:
  `BrosFilteredProcess.{var_WHat_le,norm_h_step_sq_le}`.
* Lemma 8:
  `BrosFilteredProcess.{one_step_errH_le,sum_errH_le,sum_range_errH_le}`.
* Lemma 9:
  `BrosFilteredProcess.{sum_errX_le,sum_range_errX_le}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2605_10288

/-! ### 1. Pointwise Contraction, Young, and Conditional-Expectation Helpers -/

section PrivateHelpers

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private lemma norm_add_sq_le_young {H : Type*} [SeminormedAddCommGroup H]
    (u v : H) {c : ℝ} (hc : 0 < c) :
    ‖u + v‖ ^ 2 ≤ (1 + c) * ‖u‖ ^ 2 + (1 + 1 / c) * ‖v‖ ^ 2 := by
  have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  have hdiv := div_le_div_of_nonneg_right (by linarith [sq_nonneg (c * ‖u‖ - ‖v‖)] :
    2 * c * ‖u‖ * ‖v‖ ≤ c ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2) hc.le
  have h1 : 2 * c * ‖u‖ * ‖v‖ / c = 2 * ‖u‖ * ‖v‖ := by field_simp [hc.ne']
  have h2 : (c ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2) / c = c * ‖u‖ ^ 2 + (1 / c) * ‖v‖ ^ 2 := by
    field_simp [hc.ne']
  linarith

private lemma norm_lip_step_sq_le {H : Type*} [SeminormedAddCommGroup H] {F : X → H} {L : ℝ}
    (hlip : ∀ x₁ x₂ : X, ‖F x₁ - F x₂‖ ≤ L * ‖x₁ - x₂‖) (x h : X) (α : ℝ) :
    ‖F (stepX x h α) - F x‖ ^ 2 ≤ α ^ 2 * L ^ 2 * ‖h‖ ^ 2 := by
  have h1 := hlip (stepX x h α) x
  have hstep : ‖stepX x h α - x‖ = |α| * ‖h‖ := by
    rw [stepX_def, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
  rw [hstep] at h1
  have := pow_le_pow_left₀ (norm_nonneg _) h1 2
  linarith [show (L * (|α| * ‖h‖)) ^ 2 = α ^ 2 * L ^ 2 * ‖h‖ ^ 2 by
    rw [mul_pow, mul_pow, sq_abs]; ring]

private lemma norm_Z_sq_le_two_mul_sub_ZStar_sq_add (M : BilevelSmoothModel X Y) (x : X) (z : Y) :
    ‖z‖ ^ 2 ≤ 2 * ‖z - M.ZStar x‖ ^ 2 + 2 * M.L_f0 ^ 2 / M.μ_g ^ 2 := by
  have htri : ‖z‖ ≤ ‖z - M.ZStar x‖ + ‖M.ZStar x‖ := by
    calc ‖z‖ = ‖(z - M.ZStar x) + M.ZStar x‖ := congrArg norm (by abel)
      _ ≤ ‖z - M.ZStar x‖ + ‖M.ZStar x‖ := norm_add_le _ _
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hZ := pow_le_pow_left₀ (norm_nonneg _) (M.norm_ZStar_le x) 2; rw [div_pow] at hZ
  have h2Z : 2 * ‖M.ZStar x‖ ^ 2 ≤ 2 * M.L_f0 ^ 2 / M.μ_g ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hZ zero_le_two,
      show 2 * (M.L_f0 ^ 2 / M.μ_g ^ 2) = 2 * M.L_f0 ^ 2 / M.μ_g ^ 2 by ring]
  nlinarith [sq_nonneg (‖z - M.ZStar x‖ - ‖M.ZStar x‖)]

private lemma norm_convex_drift_sq_le (e b d : X) {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) :
    ‖(1 - θ) • e + θ • b + d‖ ^ 2 ≤ (1 - θ) * ‖e‖ ^ 2 + 2 * θ * ‖b‖ ^ 2 + (2 / θ) * ‖d‖ ^ 2 := by
  set v : X := b + (1 / θ) • d
  have hrew : (1 - θ) • e + θ • b + d = (1 - θ) • e + θ • v := by
    simp only [v, smul_add, smul_smul, mul_one_div_cancel hθ₀.ne', one_smul, add_assoc]
  have hid : ((1 - θ) * ‖e‖ ^ 2 + θ * ‖v‖ ^ 2) - ‖(1 - θ) • e + θ • v‖ ^ 2 =
      θ * (1 - θ) * ‖e - v‖ ^ 2 := by
    rw [norm_add_sq_real ((1 - θ) • e) (θ • v), norm_sub_sq_real e v,
      real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.2 hθ₁), Real.norm_of_nonneg hθ₀.le, mul_pow, mul_pow]; ring
  have hnn : 0 ≤ θ * (1 - θ) * ‖e - v‖ ^ 2 :=
    mul_nonneg (mul_nonneg hθ₀.le (sub_nonneg.2 hθ₁)) (sq_nonneg _)
  have hv : ‖v‖ ^ 2 ≤ 2 * ‖b‖ ^ 2 + (2 / θ ^ 2) * ‖d‖ ^ 2 := by
    have htri : ‖v‖ ^ 2 ≤ (‖b‖ + ‖(1 / θ) • d‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_add_le b ((1 / θ) • d)) 2
    have hsm : ‖(1 / θ) • d‖ ^ 2 = (1 / θ ^ 2) * ‖d‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, one_div_pow]
    have h2 : 2 * ‖(1 / θ) • d‖ ^ 2 = (2 / θ ^ 2) * ‖d‖ ^ 2 := by rw [hsm]; ring
    nlinarith [sq_nonneg (‖b‖ - ‖(1 / θ) • d‖)]
  have hθv := mul_le_mul_of_nonneg_left hv hθ₀.le
  have hsimp : θ * (2 * ‖b‖ ^ 2 + (2 / θ ^ 2) * ‖d‖ ^ 2) = 2 * θ * ‖b‖ ^ 2 + (2 / θ) * ‖d‖ ^ 2 := by
    field_simp [hθ₀.ne']
  rw [hrew]; linarith

private lemma norm_sub_ZStar_sub_smul_dirZ_sq_le (M : BilevelSmoothModel X Y)
    (x : X) (y z : Y) {γ : ℝ} (hγ : 0 < γ) (hγL : γ ≤ 1 / M.L_g1) :
    ‖z - M.ZStar x - γ • M.fullSpaceDirZ x y z‖ ^ 2 ≤
      (1 + γ * M.μ_g / 2) * (1 - γ * M.μ_g) ^ 2 * ‖z - M.ZStar x‖ ^ 2 +
        (1 + 2 / (γ * M.μ_g)) * γ ^ 2 * M.BZY ^ 2 * ‖y - M.YStar x‖ ^ 2 := by
  let bz : Y := (M.hessGYY x y - M.hessGYY x (M.YStar x)) (M.ZStar x) -
    (M.gradFY x y - M.gradFY x (M.YStar x))
  have hdecomp : z - M.ZStar x - γ • M.fullSpaceDirZ x y z =
      ((z - M.ZStar x) - γ • M.hessGYY x y (z - M.ZStar x)) + (-(γ • bz)) := by
    have hbz : M.hessGYY x y (M.ZStar x) - M.gradFY x y = bz := by
      dsimp only [bz]; rw [sub_apply, M.hessGYY_ZStar]; abel
    have hdir : M.fullSpaceDirZ x y z = M.hessGYY x y (z - M.ZStar x) + bz := by
      rw [M.fullSpaceDirZ_def, map_sub, ← hbz]; abel
    rw [hdir, smul_add]; abel
  have hbz_le : ‖bz‖ ≤ M.BZY * ‖y - M.YStar x‖ := by
    dsimp only [bz]; rw [M.BZY_def]
    have hH : ‖M.hessGYY x y - M.hessGYY x (M.YStar x)‖ ≤ M.L_g2 * ‖y - M.YStar x‖ := by
      simpa [Real.sqrt_sq (norm_nonneg _)] using M.lipschitz_hessGYY x x y (M.YStar x)
    have h1 : ‖(M.hessGYY x y - M.hessGYY x (M.YStar x)) (M.ZStar x)‖ ≤
        (M.L_g2 * M.L_f0 / M.μ_g) * ‖y - M.YStar x‖ :=
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hH (M.norm_ZStar_le x) (norm_nonneg _)
        (by have := M.L_g2_pos; positivity))).trans_eq (by ring)
    linarith [M.norm_gradFY_sub_le_right x y (M.YStar x),
      norm_sub_le ((M.hessGYY x y - M.hessGYY x (M.YStar x)) (M.ZStar x))
        (M.gradFY x y - M.gradFY x (M.YStar x))]
  rw [hdecomp]
  have hyoung := norm_add_sq_le_young ((z - M.ZStar x) - γ • M.hessGYY x y (z - M.ZStar x))
    (-(γ • bz)) (c := γ * M.μ_g / 2) (by have := M.μ_g_pos; positivity)
  rw [norm_neg, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow] at hyoung
  have h1 := mul_le_mul_of_nonneg_left
    (M.norm_sub_smul_hessGYY_sq_le x y (z - M.ZStar x) hγ.le hγL)
    (by have := M.μ_g_pos; positivity : 0 ≤ 1 + γ * M.μ_g / 2)
  have hBZ := pow_le_pow_left₀ (norm_nonneg _) hbz_le 2; rw [mul_pow] at hBZ
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBZ (sq_nonneg γ))
    (by have := M.μ_g_pos; positivity : 0 ≤ 1 + 1 / (γ * M.μ_g / 2))
  have hrew : (1 + 1 / (γ * M.μ_g / 2)) * (γ ^ 2 * (M.BZY ^ 2 * ‖y - M.YStar x‖ ^ 2)) =
      (1 + 2 / (γ * M.μ_g)) * γ ^ 2 * M.BZY ^ 2 * ‖y - M.YStar x‖ ^ 2 := by ring
  linarith

private lemma condExp_norm_add_smul_sq_ae_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {k : ℕ} (z : Ω → E) {u ξ : Ω → E} {v : Ω → ℝ} (c : ℝ)
    (hu_meas : StronglyMeasurable[ℱ k] u) (hu_L2 : MemLp u 2 P) (hξ_L2 : MemLp ξ 2 P)
    (hξ_zero : P[ξ | ℱ k] =ᵐ[P] 0) (hz : z =ᵐ[P] fun ω ↦ u ω + c • ξ ω)
    (hv : P[fun ω ↦ ‖ξ ω‖ ^ 2 | ℱ k] ≤ᵐ[P] v) :
    P[fun ω ↦ ‖z ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun ω ↦ ‖u ω‖ ^ 2 + c ^ 2 * v ω := by
  have hcξ_zero : P[fun ω ↦ c • ξ ω | ℱ k] =ᵐ[P] 0 := by
    filter_upwards [condExp_smul c ξ (ℱ k), hξ_zero] with ω h1 h2
    simp only [Pi.smul_apply, Pi.zero_apply] at h1 h2 ⊢
    change P[c • ξ | ℱ k] ω = 0; rw [h1, h2, smul_zero]
  have hpyth := ProbabilityTheory.condExp_norm_add_sq_ae_eq_of_condExp_zero
    hu_meas hu_L2 (hξ_L2.const_smul c) hcξ_zero hz
  have hnorm_smul : (fun ω ↦ ‖c • ξ ω‖ ^ 2) = (c ^ 2) • fun ω ↦ ‖ξ ω‖ ^ 2 := by
    ext ω; simp [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  filter_upwards [hpyth, condExp_smul (c ^ 2) (fun ω ↦ ‖ξ ω‖ ^ 2) (ℱ k), hv] with ω hp hs hle
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp hs
  rw [hnorm_smul] at hp
  linarith [mul_le_mul_of_nonneg_left hle (sq_nonneg c)]

private lemma integral_target_shift_le {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup H] {F : X → H} {L α c a : ℝ} (hc : 0 < c) (hca : 1 + 1 / c ≤ a)
    (hlip : ∀ x₁ x₂ : X, ‖F x₁ - F x₂‖ ≤ L * ‖x₁ - x₂‖) {x xNext h : Ω → X} {w : Ω → H}
    (hstep : ∀ ω, xNext ω = stepX (x ω) (h ω) α)
    (hwNext : Integrable (fun ω ↦ ‖w ω - F (xNext ω)‖ ^ 2) P)
    (hw : Integrable (fun ω ↦ ‖w ω - F (x ω)‖ ^ 2) P) (hh : Integrable (fun ω ↦ ‖h ω‖ ^ 2) P) :
    ∫ ω, ‖w ω - F (xNext ω)‖ ^ 2 ∂P ≤
      (1 + c) * (∫ ω, ‖w ω - F (x ω)‖ ^ 2 ∂P) + (a * α ^ 2 * L ^ 2) * (∫ ω, ‖h ω‖ ^ 2 ∂P) := by
  have hint : Integrable
      (fun ω ↦ (1 + c) * ‖w ω - F (x ω)‖ ^ 2 + (a * α ^ 2 * L ^ 2) * ‖h ω‖ ^ 2) P :=
    (hw.const_mul _).add (hh.const_mul _)
  have ha_nn : 0 ≤ a := le_trans (by positivity) hca
  refine (integral_mono hwNext hint fun ω ↦ ?_).trans_eq ?_
  · have hy := norm_add_sq_le_young (w ω - F (x ω)) (F (x ω) - F (xNext ω)) hc
    rw [show (w ω - F (x ω)) + (F (x ω) - F (xNext ω)) = w ω - F (xNext ω) by abel,
      norm_sub_rev (F (x ω))] at hy
    rw [hstep ω] at hy ⊢
    have hmul := mul_le_mul hca (norm_lip_step_sq_le hlip (x ω) (h ω) α) (sq_nonneg _) ha_nn
    linarith [show a * (α ^ 2 * L ^ 2 * ‖h ω‖ ^ 2) = a * α ^ 2 * L ^ 2 * ‖h ω‖ ^ 2 by ring]
  · rw [integral_add (hw.const_mul _) (hh.const_mul _), integral_const_mul, integral_const_mul]

private lemma sum_telescope_le {e a b : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (he : ∀ k, 0 ≤ e k) (hstep : ∀ k, e (k + 1) ≤ e k - ρ * a k + b k) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), a k ≤
      (1 / ρ) * e 0 + (1 / ρ) * ∑ k ∈ Finset.range (K + 1), b k := by
  have hsum : ∑ k ∈ Finset.range (K + 1), ρ * a k ≤
      ∑ k ∈ Finset.range (K + 1), ((e k - e (k + 1)) + b k) :=
    Finset.sum_le_sum fun k _ ↦ by linarith [hstep k]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_sub' e (K + 1)] at hsum
  have hdrop : ρ * ∑ k ∈ Finset.range (K + 1), a k ≤ e 0 + ∑ k ∈ Finset.range (K + 1), b k := by
    linarith [he (K + 1)]
  have hmul := mul_le_mul_of_nonneg_left hdrop (by positivity : 0 ≤ 1 / ρ)
  have h1 : (1 / ρ) * (ρ * ∑ k ∈ Finset.range (K + 1), a k) = ∑ k ∈ Finset.range (K + 1), a k := by
    field_simp [hρ.ne']
  rw [h1] at hmul; linarith

end PrivateHelpers

section FilteredTrackingBounds

variable {X Y Ω : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

namespace BrosFilteredProcess

variable {M : BilevelSmoothModel X Y} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ mΩ} (S : BrosFilteredProcess M P ℱ)

private lemma int_errY (k : ℕ) : Integrable (fun ω ↦ ‖S.ySeq k ω - M.YStar (S.x k ω)‖ ^ 2) P :=
  ((S.ySeq_memLp k).sub (M.memLp_YStar (S.x_memLp k))).integrable_norm_pow (by norm_num)

private lemma int_errZ (k : ℕ) : Integrable (fun ω ↦ ‖S.zSeq k ω - M.ZStar (S.x k ω)‖ ^ 2) P :=
  ((S.zSeq_memLp k).sub (M.memLp_ZStar (S.x_memLp k))).integrable_norm_pow (by norm_num)

private lemma int_errH (k : ℕ) : Integrable (fun ω ↦ ‖S.h k ω - M.hypergrad (S.x k ω)‖ ^ 2) P :=
  ((S.h_memLp k).sub (M.memLp_hypergrad (S.x_memLp k))).integrable_norm_pow (by norm_num)

private lemma int_errBias (k : ℕ) : Integrable
    (fun ω ↦ ‖M.fullSpaceDirX (S.x k ω) (S.ySeq k ω) (S.zSeq k ω) - M.hypergrad (S.x k ω)‖ ^ 2) P :=
  ((M.memLp_fullSpaceDirX (S.x_memLp k) (S.ySeq_memLp k) (S.zSeq_memLp k)).sub
    (M.memLp_hypergrad (S.x_memLp k))).integrable_norm_pow (by norm_num)

private lemma int_hSq (k : ℕ) : Integrable (fun ω ↦ ‖S.h k ω‖ ^ 2) P :=
  (S.h_memLp k).integrable_norm_pow (by norm_num)

/-! ### 2. Combined Conditional and Expected Moment Bound -/

/-- Conditional combined second-moment bound given $\mathcal{F}_k$. -/
theorem condExp_sum_moment_bound_le_Cm (k : ℕ) :
    P[fun ω ↦ ‖S.VHat k ω - M.gradGY (S.x k ω) (S.ySeq k ω)‖ ^ 2 +
        ‖S.SHat k ω - M.fullSpaceDirZ (S.x k ω) (S.ySeq k ω) (S.zSeq k ω)‖ ^ 2 +
        ‖S.WHat k ω - M.fullSpaceDirX (S.x k ω) (S.ySeq k ω) (S.zSeq k ω)‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ M.Cm S.ω_P S.σ_f1 S.σ_g1 S.σ_g2 S.σ_S0 S.σ_S2 S.Λ_S *
        (1 + ‖S.ySeq k ω - M.YStar (S.x k ω)‖ ^ 2 + ‖S.zSeq k ω - M.ZStar (S.x k ω)‖ ^ 2) := by
  have hV_int : Integrable (fun ω ↦ ‖S.VHat k ω - M.gradGY (S.x k ω) (S.ySeq k ω)‖ ^ 2) P :=
    ((S.VHat_memLp k).sub (M.memLp_gradGY (S.x_memLp k)
      (S.ySeq_memLp k))).integrable_norm_pow (by norm_num)
  have hS_int : Integrable
      (fun ω ↦ ‖S.SHat k ω - M.fullSpaceDirZ (S.x k ω) (S.ySeq k ω) (S.zSeq k ω)‖ ^ 2) P :=
    ((S.SHat_memLp k).sub (M.memLp_fullSpaceDirZ (S.x_memLp k) (S.ySeq_memLp k)
      (S.zSeq_memLp k))).integrable_norm_pow (by norm_num)
  have hW_int : Integrable
      (fun ω ↦ ‖S.WHat k ω - M.fullSpaceDirX (S.x k ω) (S.ySeq k ω) (S.zSeq k ω)‖ ^ 2) P :=
    ((S.WHat_memLp k).sub (M.memLp_fullSpaceDirX (S.x_memLp k) (S.ySeq_memLp k)
      (S.zSeq_memLp k))).integrable_norm_pow (by norm_num)
  filter_upwards [condExp_add (hV_int.add hS_int) hW_int (ℱ k), condExp_add hV_int hS_int (ℱ k),
    S.condVar_VHat k, S.condVar_SHat k, S.condVar_WHat k] with ω h1 h2 hV hS hW
  simp only [Pi.add_apply] at h1 h2
  have hZ := norm_Z_sq_le_two_mul_sub_ZStar_sq_add M (S.x k ω) (S.zSeq k ω)
  have hSZ := mul_le_mul_of_nonneg_left hZ S.hΛ_S
  have hWZ := mul_le_mul_of_nonneg_left hZ (add_nonneg (sq_nonneg S.σ_g2) (M.lambdaY_nonneg S.hω_P))
  set C := M.Cm S.ω_P S.σ_f1 S.σ_g1 S.σ_g2 S.σ_S0 S.σ_S2 S.Λ_S
  have hC1 : sigmaYSq S.ω_P S.σ_g1 + M.barSigmaS0Sq S.σ_S0 S.Λ_S +
      M.sigmaWSq S.ω_P S.σ_f1 S.σ_g2 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : M.lambdaY S.ω_P + S.σ_S2 ^ 2 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC3 : lambdaZ S.Λ_S + M.cwZ S.ω_P S.σ_g2 ≤ C := by
    have : lambdaZ S.Λ_S + M.cwZ S.ω_P S.σ_g2 + 1 ≤ C := le_max_right _ _; linarith
  have hY_term := mul_le_mul_of_nonneg_right hC2 (sq_nonneg ‖S.ySeq k ω - M.YStar (S.x k ω)‖)
  have hZ_term := mul_le_mul_of_nonneg_right hC3 (sq_nonneg ‖S.zSeq k ω - M.ZStar (S.x k ω)‖)
  rw [BilevelSmoothModel.barSigmaS0Sq_def, BilevelSmoothModel.sigmaWSq_def,
    BilevelSmoothModel.cwZ_def] at hC1
  rw [lambdaZ_def, BilevelSmoothModel.cwZ_def] at hZ_term
  have hmul1 : S.Λ_S * (2 * M.L_f0 ^ 2 / M.μ_g ^ 2) = 2 * S.Λ_S * M.L_f0 ^ 2 / M.μ_g ^ 2 := by ring
  have hmul2 : (S.σ_g2 ^ 2 + M.lambdaY S.ω_P) * (2 * M.L_f0 ^ 2 / M.μ_g ^ 2) =
      2 * (S.σ_g2 ^ 2 + M.lambdaY S.ω_P) * (M.L_f0 ^ 2 / M.μ_g ^ 2) := by ring
  change P[(fun ω ↦ ‖S.VHat k ω - M.gradGY (S.x k ω) (S.ySeq k ω)‖ ^ 2) +
      (fun ω ↦ ‖S.SHat k ω - M.fullSpaceDirZ (S.x k ω) (S.ySeq k ω) (S.zSeq k ω)‖ ^ 2) +
      (fun ω ↦ ‖S.WHat k ω - M.fullSpaceDirX (S.x k ω) (S.ySeq k ω) (S.zSeq k ω)‖ ^ 2) | ℱ k] ω ≤ _
  rw [h1, h2]; linarith

/-- Expected combined second-moment bound:
$\mathbb{E}[\|\widehat{\boldsymbol V}^{k+1} - \nabla_Y g\|^2 +
\|\widehat{\boldsymbol S}^{k+1} - D_Z\|^2 + \|\widehat W^{k+1} - D_x\|^2]
\le C_m (1 + E_Y^k + E_Z^k)$. -/
theorem sum_moment_bound_le_Cm (k : ℕ) :
    ∫ ω, (‖S.VHat k ω - M.gradGY (S.x k ω) (S.ySeq k ω)‖ ^ 2 +
        ‖S.SHat k ω - M.fullSpaceDirZ (S.x k ω) (S.ySeq k ω) (S.zSeq k ω)‖ ^ 2 +
        ‖S.WHat k ω - M.fullSpaceDirX (S.x k ω) (S.ySeq k ω) (S.zSeq k ω)‖ ^ 2) ∂P ≤
      M.Cm S.ω_P S.σ_f1 S.σ_g1 S.σ_g2 S.σ_S0 S.σ_S2 S.Λ_S * (1 + S.errY k + S.errZ k) := by
  set C := M.Cm S.ω_P S.σ_f1 S.σ_g1 S.σ_g2 S.σ_S0 S.σ_S2 S.Λ_S
  have hrhs : Integrable (fun ω ↦ C * (1 + ‖S.ySeq k ω - M.YStar (S.x k ω)‖ ^ 2 +
      ‖S.zSeq k ω - M.ZStar (S.x k ω)‖ ^ 2)) P :=
    (((integrable_const (1 : ℝ)).add (S.int_errY k)).add (S.int_errZ k)).const_mul C
  have hmono := integral_mono_ae integrable_condExp hrhs (S.condExp_sum_moment_bound_le_Cm k)
  rw [integral_condExp (ℱ.le k)] at hmono
  refine hmono.trans_eq ?_
  rw [integral_const_mul,
    integral_add (f := fun ω ↦ 1 + ‖S.ySeq k ω - M.YStar (S.x k ω)‖ ^ 2)
      ((integrable_const (1 : ℝ)).add (S.int_errY k)) (S.int_errZ k),
    integral_add (integrable_const (1 : ℝ)) (S.int_errY k),
    integral_const, probReal_univ, one_smul, errY_def, errZ_def]

/-! ### 3. Stochastic Lower-Level and Auxiliary Tracking Bounds -/

/-- One-step expected lower-level tracking contraction inequality: under $\beta_k > 0$,
$\beta_k \le 2 / (\mu_g + L_{g,1})$, $\beta_k \mu_g \le 1 / 4$, and
$\beta_k \Lambda_Y \le \mu_g / 8$,
$E_Y^{k+1} \le (1 - \beta_k \mu_g / 4) E_Y^k +
\frac{2 \alpha_k^2 L_{Y^*}^2}{\beta_k \mu_g} E_x^k + 2 \beta_k^2 \sigma_Y^2$. -/
theorem one_step_errY_le [CompleteSpace Y] (k : ℕ) (hβ₀ : 0 < S.β k)
    (hβL : S.β k ≤ 2 / (M.μ_g + M.L_g1)) (hβμ : S.β k * M.μ_g ≤ 1 / 4)
    (hβΛ : S.β k * M.lambdaY S.ω_P ≤ M.μ_g / 8) :
    S.errY (k + 1) ≤ (1 - S.β k * M.μ_g / 4) * S.errY k +
      2 * (S.α k) ^ 2 * M.LYStar ^ 2 / (S.β k * M.μ_g) * S.errX k +
      2 * (S.β k) ^ 2 * sigmaYSq S.ω_P S.σ_g1 := by
  have hcond := condExp_norm_add_smul_sq_ae_le (P := P) (ℱ := ℱ) (k := k)
    (fun ω ↦ S.ySeq (k + 1) ω - M.YStar (S.x k ω)) (-(S.β k))
    (((S.ySeq_meas k).sub (M.stronglyMeasurable_YStar (S.x_meas k))).sub
      ((M.stronglyMeasurable_gradGY (S.x_meas k) (S.ySeq_meas k)).const_smul (S.β k)))
    (((S.ySeq_memLp k).sub (M.memLp_YStar (S.x_memLp k))).sub
      ((M.memLp_gradGY (S.x_memLp k) (S.ySeq_memLp k)).const_smul (S.β k)))
    ((S.VHat_memLp k).sub (M.memLp_gradGY (S.x_memLp k) (S.ySeq_memLp k))) (S.condExp_VHat k)
    (Eventually.of_forall fun ω ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, S.Y_step k ω, stepY_def, neg_smul, smul_sub]; abel)
    (S.condVar_VHat k)
  have hcond_to_Yk : P[fun ω ↦ ‖S.ySeq (k + 1) ω - M.YStar (S.x k ω)‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ ((1 - S.β k * M.μ_g) ^ 2 + (S.β k) ^ 2 * M.lambdaY S.ω_P) *
          ‖S.ySeq k ω - M.YStar (S.x k ω)‖ ^ 2 + (S.β k) ^ 2 * sigmaYSq S.ω_P S.σ_g1 := by
    filter_upwards [hcond] with ω hle
    have hgd := M.norm_sub_YStar_sub_smul_gradGY_sq_le (S.x k ω) (S.ySeq k ω) hβ₀.le hβL
    simp only [Pi.sub_apply, Pi.smul_apply, neg_sq] at hle; linarith
  have hE_to_Yk : ∫ ω, ‖S.ySeq (k + 1) ω - M.YStar (S.x k ω)‖ ^ 2 ∂P ≤
      ((1 - S.β k * M.μ_g) ^ 2 + (S.β k) ^ 2 * M.lambdaY S.ω_P) * S.errY k +
        (S.β k) ^ 2 * sigmaYSq S.ω_P S.σ_g1 := by
    have hrhs : Integrable (fun ω ↦ ((1 - S.β k * M.μ_g) ^ 2 + (S.β k) ^ 2 * M.lambdaY S.ω_P) *
        ‖S.ySeq k ω - M.YStar (S.x k ω)‖ ^ 2 + (S.β k) ^ 2 * sigmaYSq S.ω_P S.σ_g1) P :=
      ((S.int_errY k).const_mul _).add (integrable_const _)
    have hmono := integral_mono_ae integrable_condExp hrhs hcond_to_Yk
    rw [integral_condExp (ℱ.le k)] at hmono
    refine hmono.trans_eq ?_
    rw [integral_add ((S.int_errY k).const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul, errY_def]
  set t := S.β k * M.μ_g
  have ht_pos : 0 < t := mul_pos hβ₀ M.μ_g_pos
  have hshift_E : S.errY (k + 1) ≤ (1 + t) * (∫ ω, ‖S.ySeq (k + 1) ω - M.YStar (S.x k ω)‖ ^ 2 ∂P) +
      2 * (S.α k) ^ 2 * M.LYStar ^ 2 / t * S.errX k := by
    have hca : 1 + 1 / t ≤ 2 / t := by
      have : 1 ≤ 1 / t := by rw [le_div_iff₀ ht_pos]; linarith
      linarith [show 1 / t + 1 / t = 2 / t by ring]
    have hyk_int := ((S.ySeq_memLp (k + 1)).sub (M.memLp_YStar (S.x_memLp k))).integrable_norm_pow
      (by norm_num)
    have hsh := integral_target_shift_le ht_pos hca M.norm_YStar_sub_le (S.x_step k)
      (S.int_errY (k + 1)) hyk_int (S.int_hSq k)
    rw [errY_def, errX_eq_integral_norm_h_sq]
    have hcoef : 2 / t * (S.α k) ^ 2 * M.LYStar ^ 2 = 2 * (S.α k) ^ 2 * M.LYStar ^ 2 / t := by ring
    rwa [hcoef] at hsh
  have hc1 : (1 + t) * ((1 - t) ^ 2 + (S.β k) ^ 2 * M.lambdaY S.ω_P) ≤ 1 - t / 4 := by
    have h1 : (S.β k) ^ 2 * M.lambdaY S.ω_P ≤ t / 8 := by
      have := mul_le_mul_of_nonneg_left hβΛ hβ₀.le; linarith
    have h2 := mul_le_mul_of_nonneg_left (add_le_add_left h1 ((1 - t) ^ 2))
      (by linarith : 0 ≤ 1 + t)
    have hdiff : (1 - t / 4) - (1 + t) * ((1 - t) ^ 2 + t / 8) = t * (5 / 8 + t * (7 / 8 - t)) := by
      ring
    linarith [mul_nonneg ht_pos.le (by nlinarith : 0 ≤ 5 / 8 + t * (7 / 8 - t))]
  have hcomb1 := mul_le_mul_of_nonneg_left hE_to_Yk (by linarith : 0 ≤ 1 + t)
  have hcomb2 := mul_le_mul_of_nonneg_right hc1 (S.errY_nonneg k)
  have hσ_mul := mul_le_mul_of_nonneg_right (by linarith : 1 + t ≤ 2)
    (mul_nonneg (sq_nonneg (S.β k)) (sigmaYSq_nonneg (zero_le_one.trans S.hω_P) S.σ_g1))
  linarith

/-- Lower-level tracking sum bound over $k = 0, \dots, K$: under $\beta_k = c_1 \alpha_k$ with
$c_1 > 0$, $\alpha_k > 0$, $\beta_k \le 2 / (\mu_g + L_{g,1})$, $\beta_k \mu_g \le 1 / 4$, and
$\beta_k \Lambda_Y \le \mu_g / 8$,
$\sum_{k=0}^{K} \alpha_k E_Y^k \le C_{Yx} \sum_{k=0}^{K} \alpha_k E_x^k + C_{Y,0} +
C_{Y,1} \sum_{k=0}^{K} \alpha_k^2$. -/
theorem sum_errY_le [CompleteSpace Y] {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hβ : ∀ k : ℕ, S.β k = c₁ * S.α k) (hα : ∀ k : ℕ, 0 < S.α k)
    (hβL : ∀ k : ℕ, S.β k ≤ 2 / (M.μ_g + M.L_g1))
    (hβμ : ∀ k : ℕ, S.β k * M.μ_g ≤ 1 / 4)
    (hβΛ : ∀ k : ℕ, S.β k * M.lambdaY S.ω_P ≤ M.μ_g / 8) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), S.α k * S.errY k ≤
      M.CYx c₁ * ∑ k ∈ Finset.range (K + 1), S.α k * S.errX k +
        M.CY0 c₁ (S.errY 0) +
        M.CY1 c₁ S.ω_P S.σ_g1 * ∑ k ∈ Finset.range (K + 1), (S.α k) ^ 2 := by
  have hμ : 0 < M.μ_g := M.μ_g_pos
  have htel := sum_telescope_le (e := S.errY) (a := fun k ↦ S.α k * S.errY k)
    (b := fun k ↦ (2 * M.LYStar ^ 2 / (c₁ * M.μ_g)) * (S.α k * S.errX k) +
      (2 * c₁ ^ 2 * sigmaYSq S.ω_P S.σ_g1) * (S.α k) ^ 2)
    (ρ := c₁ * M.μ_g / 4) (by positivity) S.errY_nonneg (fun k ↦ by
      have hstep := S.one_step_errY_le k (by rw [hβ k]; exact mul_pos hc₁ (hα k))
        (hβL k) (hβμ k) (hβΛ k)
      rw [hβ k] at hstep
      have hrew : 2 * (S.α k) ^ 2 * M.LYStar ^ 2 / (c₁ * S.α k * M.μ_g) * S.errX k =
          (2 * M.LYStar ^ 2 / (c₁ * M.μ_g)) * (S.α k * S.errX k) := by
        field_simp [hc₁.ne', (hα k).ne', hμ.ne']
      linarith) K
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at htel
  refine htel.trans_eq ?_
  rw [BilevelSmoothModel.CYx_def, BilevelSmoothModel.CY0_def, BilevelSmoothModel.CY1_def]
  field_simp [hc₁.ne', hμ.ne']; ring

/-- Lower-level tracking sum bound over $k = 0, \dots, K - 1$. -/
theorem sum_range_errY_le [CompleteSpace Y] {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hβ : ∀ k : ℕ, S.β k = c₁ * S.α k) (hα : ∀ k : ℕ, 0 < S.α k)
    (hβL : ∀ k : ℕ, S.β k ≤ 2 / (M.μ_g + M.L_g1))
    (hβμ : ∀ k : ℕ, S.β k * M.μ_g ≤ 1 / 4)
    (hβΛ : ∀ k : ℕ, S.β k * M.lambdaY S.ω_P ≤ M.μ_g / 8) (K : ℕ) :
    ∑ k ∈ Finset.range K, S.α k * S.errY k ≤
      M.CYx c₁ * ∑ k ∈ Finset.range K, S.α k * S.errX k +
        M.CY0 c₁ (S.errY 0) +
        M.CY1 c₁ S.ω_P S.σ_g1 * ∑ k ∈ Finset.range K, (S.α k) ^ 2 := by
  rcases K with _ | K
  · simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, add_zero,
      BilevelSmoothModel.CY0_def]
    have := M.μ_g_pos; have := S.errY_nonneg 0; positivity
  · exact S.sum_errY_le hc₁ hβ hα hβL hβμ hβΛ K

/-- One-step expected auxiliary-level tracking contraction inequality: under $\gamma_k > 0$,
$\gamma_k \le 1 / L_{g,1}$, $\gamma_k \mu_g \le 1 / 4$, and $\gamma_k \Lambda_Z \le \mu_g / 16$,
$E_Z^{k+1} \le (1 - \gamma_k \mu_g / 4) E_Z^k +
\frac{9 B_{ZY}^2 + \sigma_{S,2}^2}{2 \mu_g} \gamma_k E_Y^k +
\frac{4 \alpha_k^2 L_{Z^*}^2}{\gamma_k \mu_g} E_x^k + 2 \gamma_k^2 \bar\sigma_{S,0}^2$. -/
theorem one_step_errZ_le [CompleteSpace Y] (k : ℕ) (hγ₀ : 0 < S.γ k)
    (hγL : S.γ k ≤ 1 / M.L_g1) (hγμ : S.γ k * M.μ_g ≤ 1 / 4)
    (hγΛ : S.γ k * lambdaZ S.Λ_S ≤ M.μ_g / 16) :
    S.errZ (k + 1) ≤ (1 - S.γ k * M.μ_g / 4) * S.errZ k +
      (9 * M.BZY ^ 2 + S.σ_S2 ^ 2) / (2 * M.μ_g) * S.γ k * S.errY k +
      4 * (S.α k) ^ 2 * M.LZStar ^ 2 / (S.γ k * M.μ_g) * S.errX k +
      2 * (S.γ k) ^ 2 * M.barSigmaS0Sq S.σ_S0 S.Λ_S := by
  have hcond := condExp_norm_add_smul_sq_ae_le (P := P) (ℱ := ℱ) (k := k)
    (fun ω ↦ S.zSeq (k + 1) ω - M.ZStar (S.x k ω)) (-(S.γ k))
    (((S.zSeq_meas k).sub (M.stronglyMeasurable_ZStar (S.x_meas k))).sub
      ((M.stronglyMeasurable_fullSpaceDirZ (S.x_meas k) (S.ySeq_meas k)
        (S.zSeq_meas k)).const_smul (S.γ k)))
    (((S.zSeq_memLp k).sub (M.memLp_ZStar (S.x_memLp k))).sub
      ((M.memLp_fullSpaceDirZ (S.x_memLp k) (S.ySeq_memLp k) (S.zSeq_memLp k)).const_smul (S.γ k)))
    ((S.SHat_memLp k).sub (M.memLp_fullSpaceDirZ (S.x_memLp k) (S.ySeq_memLp k) (S.zSeq_memLp k)))
    (S.condExp_SHat k)
    (Eventually.of_forall fun ω ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, S.Z_step k ω, stepZ_def, neg_smul, smul_sub]; abel)
    (S.condVar_SHat k)
  have hμ : 0 < M.μ_g := M.μ_g_pos
  set t := S.γ k * M.μ_g
  have ht_pos : 0 < t := mul_pos hγ₀ hμ
  have hcond_to_Zk : P[fun ω ↦ ‖S.zSeq (k + 1) ω - M.ZStar (S.x k ω)‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ ((1 + t / 2) * (1 - t) ^ 2 + (S.γ k) ^ 2 * lambdaZ S.Λ_S) *
          ‖S.zSeq k ω - M.ZStar (S.x k ω)‖ ^ 2 +
        ((1 + 2 / t) * (S.γ k) ^ 2 * M.BZY ^ 2 + (S.γ k) ^ 2 * S.σ_S2 ^ 2) *
          ‖S.ySeq k ω - M.YStar (S.x k ω)‖ ^ 2 + (S.γ k) ^ 2 * M.barSigmaS0Sq S.σ_S0 S.Λ_S := by
    filter_upwards [hcond] with ω hle
    have hdir := norm_sub_ZStar_sub_smul_dirZ_sq_le M (S.x k ω) (S.ySeq k ω) (S.zSeq k ω) hγ₀ hγL
    have hZ := mul_le_mul_of_nonneg_left
      (norm_Z_sq_le_two_mul_sub_ZStar_sq_add M (S.x k ω) (S.zSeq k ω)) S.hΛ_S
    have hvar := mul_le_mul_of_nonneg_left (show S.σ_S0 ^ 2 +
        S.σ_S2 ^ 2 * ‖S.ySeq k ω - M.YStar (S.x k ω)‖ ^ 2 + S.Λ_S * ‖S.zSeq k ω‖ ^ 2 ≤
        lambdaZ S.Λ_S * ‖S.zSeq k ω - M.ZStar (S.x k ω)‖ ^ 2 +
        S.σ_S2 ^ 2 * ‖S.ySeq k ω - M.YStar (S.x k ω)‖ ^ 2 + M.barSigmaS0Sq S.σ_S0 S.Λ_S by
        rw [lambdaZ_def, BilevelSmoothModel.barSigmaS0Sq_def]
        linarith [show S.Λ_S * (2 * M.L_f0 ^ 2 / M.μ_g ^ 2) =
          2 * S.Λ_S * M.L_f0 ^ 2 / M.μ_g ^ 2 by ring]) (sq_nonneg (S.γ k))
    simp only [Pi.sub_apply, Pi.smul_apply, neg_sq] at hle; linarith
  have hE_to_Zk_pre : ∫ ω, ‖S.zSeq (k + 1) ω - M.ZStar (S.x k ω)‖ ^ 2 ∂P ≤
      ((1 + t / 2) * (1 - t) ^ 2 + (S.γ k) ^ 2 * lambdaZ S.Λ_S) * S.errZ k +
        ((1 + 2 / t) * (S.γ k) ^ 2 * M.BZY ^ 2 + (S.γ k) ^ 2 * S.σ_S2 ^ 2) * S.errY k +
        (S.γ k) ^ 2 * M.barSigmaS0Sq S.σ_S0 S.Λ_S := by
    have hrhs : Integrable (fun ω ↦
        ((1 + t / 2) * (1 - t) ^ 2 + (S.γ k) ^ 2 * lambdaZ S.Λ_S) *
            ‖S.zSeq k ω - M.ZStar (S.x k ω)‖ ^ 2 +
          ((1 + 2 / t) * (S.γ k) ^ 2 * M.BZY ^ 2 + (S.γ k) ^ 2 * S.σ_S2 ^ 2) *
            ‖S.ySeq k ω - M.YStar (S.x k ω)‖ ^ 2 +
          (S.γ k) ^ 2 * M.barSigmaS0Sq S.σ_S0 S.Λ_S) P :=
      (((S.int_errZ k).const_mul _).add ((S.int_errY k).const_mul _)).add (integrable_const _)
    have hmono := integral_mono_ae integrable_condExp hrhs hcond_to_Zk
    rw [integral_condExp (ℱ.le k)] at hmono
    refine hmono.trans_eq ?_
    rw [integral_add (f := fun ω ↦
          ((1 + t / 2) * (1 - t) ^ 2 + (S.γ k) ^ 2 * lambdaZ S.Λ_S) *
              ‖S.zSeq k ω - M.ZStar (S.x k ω)‖ ^ 2 +
            ((1 + 2 / t) * (S.γ k) ^ 2 * M.BZY ^ 2 + (S.γ k) ^ 2 * S.σ_S2 ^ 2) *
              ‖S.ySeq k ω - M.YStar (S.x k ω)‖ ^ 2)
        (((S.int_errZ k).const_mul _).add ((S.int_errY k).const_mul _)) (integrable_const _),
      integral_add ((S.int_errZ k).const_mul _) ((S.int_errY k).const_mul _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
      errZ_def, errY_def]
  have hγsq_le : (S.γ k) ^ 2 ≤ S.γ k / (4 * M.μ_g) := by
    have hle : S.γ k ≤ 1 / (4 * M.μ_g) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith [mul_le_mul_of_nonneg_left hle hγ₀.le,
      show S.γ k * (1 / (4 * M.μ_g)) = S.γ k / (4 * M.μ_g) by ring]
  have hE_to_Zk : ∫ ω, ‖S.zSeq (k + 1) ω - M.ZStar (S.x k ω)‖ ^ 2 ∂P ≤
      (1 - 7 * t / 8) * S.errZ k + (9 * M.BZY ^ 2 + S.σ_S2 ^ 2) / (4 * M.μ_g) * S.γ k * S.errY k +
        (S.γ k) ^ 2 * M.barSigmaS0Sq S.σ_S0 S.Λ_S := by
    have hc_pre : (1 + t / 2) * (1 - t) ^ 2 + (S.γ k) ^ 2 * lambdaZ S.Λ_S ≤ 1 - 7 * t / 8 := by
      have h1 : (S.γ k) ^ 2 * lambdaZ S.Λ_S ≤ t / 16 := by
        have := mul_le_mul_of_nonneg_left hγΛ hγ₀.le; linarith
      have hdiff : (1 - 7 * t / 8) - ((1 + t / 2) * (1 - t) ^ 2 + t / 16) =
          t * (9 / 16 - t ^ 2 / 2) := by ring
      linarith [mul_nonneg ht_pos.le (by nlinarith : 0 ≤ 9 / 16 - t ^ 2 / 2)]
    have hBZY_c : (1 + 2 / t) * (S.γ k) ^ 2 ≤ 9 * S.γ k / (4 * M.μ_g) := by
      have heq : (1 + 2 / t) * (S.γ k) ^ 2 = (S.γ k) ^ 2 + 2 * S.γ k / M.μ_g := by
        dsimp only [t]; field_simp [hγ₀.ne', hμ.ne']
      linarith [show S.γ k / (4 * M.μ_g) + 2 * S.γ k / M.μ_g = 9 * S.γ k / (4 * M.μ_g) by ring]
    have hY_c := mul_le_mul_of_nonneg_right
      (show (1 + 2 / t) * (S.γ k) ^ 2 * M.BZY ^ 2 + (S.γ k) ^ 2 * S.σ_S2 ^ 2 ≤
          (9 * M.BZY ^ 2 + S.σ_S2 ^ 2) / (4 * M.μ_g) * S.γ k by
        have h1 := mul_le_mul_of_nonneg_right hBZY_c (sq_nonneg M.BZY)
        have h2 := mul_le_mul_of_nonneg_right hγsq_le (sq_nonneg S.σ_S2)
        linarith [show 9 * S.γ k / (4 * M.μ_g) * M.BZY ^ 2 + S.γ k / (4 * M.μ_g) * S.σ_S2 ^ 2 =
          (9 * M.BZY ^ 2 + S.σ_S2 ^ 2) / (4 * M.μ_g) * S.γ k by ring]) (S.errY_nonneg k)
    linarith [mul_le_mul_of_nonneg_right hc_pre (S.errZ_nonneg k)]
  have hshift_E : S.errZ (k + 1) ≤
      (1 + t / 3) * (∫ ω, ‖S.zSeq (k + 1) ω - M.ZStar (S.x k ω)‖ ^ 2 ∂P) +
        4 * (S.α k) ^ 2 * M.LZStar ^ 2 / t * S.errX k := by
    have hca : 1 + 1 / (t / 3) ≤ 4 / t := by
      have h1 : 1 / (t / 3) = 3 / t := by ring
      have h2 : 1 ≤ 1 / t := by rw [le_div_iff₀ ht_pos]; linarith
      linarith [show 1 / t + 3 / t = 4 / t by ring]
    have hzk_int := ((S.zSeq_memLp (k + 1)).sub (M.memLp_ZStar (S.x_memLp k))).integrable_norm_pow
      (by norm_num)
    have hsh := integral_target_shift_le (by positivity : 0 < t / 3) hca M.norm_ZStar_sub_le
      (S.x_step k) (S.int_errZ (k + 1)) hzk_int (S.int_hSq k)
    rw [errZ_def, errX_eq_integral_norm_h_sq]
    have hcoef : 4 / t * (S.α k) ^ 2 * M.LZStar ^ 2 = 4 * (S.α k) ^ 2 * M.LZStar ^ 2 / t := by ring
    rwa [hcoef] at hsh
  have hm := mul_le_mul_of_nonneg_left hE_to_Zk (by positivity : 0 ≤ 1 + t / 3)
  have hm1 := mul_le_mul_of_nonneg_right (by nlinarith : (1 + t / 3) * (1 - 7 * t / 8) ≤ 1 - t / 4)
    (S.errZ_nonneg k)
  have hm2 := mul_le_mul_of_nonneg_right (by linarith : 1 + t / 3 ≤ 2)
    (by have := S.errY_nonneg k; positivity :
      0 ≤ (9 * M.BZY ^ 2 + S.σ_S2 ^ 2) / (4 * M.μ_g) * S.γ k * S.errY k)
  have hm3 := mul_le_mul_of_nonneg_right (by linarith : 1 + t / 3 ≤ 2)
    (mul_nonneg (sq_nonneg (S.γ k)) (M.barSigmaS0Sq_nonneg S.σ_S0 S.hΛ_S))
  linarith [show 2 * ((9 * M.BZY ^ 2 + S.σ_S2 ^ 2) / (4 * M.μ_g) * S.γ k * S.errY k) =
    (9 * M.BZY ^ 2 + S.σ_S2 ^ 2) / (2 * M.μ_g) * S.γ k * S.errY k by ring]

/-- Auxiliary-level tracking sum bound over $k = 0, \dots, K$: under $\beta_k = c_1 \alpha_k$,
$\gamma_k = c_2 \alpha_k$ with $c_1, c_2 > 0$, $\alpha_k > 0$, and the step-size contraction
bounds,
$\sum_{k=0}^{K} \alpha_k E_Z^k \le C_{Zx} \sum_{k=0}^{K} \alpha_k E_x^k + C_{Z,0} +
C_{Z,1} \sum_{k=0}^{K} \alpha_k^2$. -/
theorem sum_errZ_le [CompleteSpace Y] {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hβ : ∀ k : ℕ, S.β k = c₁ * S.α k) (hγ : ∀ k : ℕ, S.γ k = c₂ * S.α k)
    (hα : ∀ k : ℕ, 0 < S.α k)
    (hβL : ∀ k : ℕ, S.β k ≤ 2 / (M.μ_g + M.L_g1))
    (hβμ : ∀ k : ℕ, S.β k * M.μ_g ≤ 1 / 4)
    (hβΛ : ∀ k : ℕ, S.β k * M.lambdaY S.ω_P ≤ M.μ_g / 8)
    (hγL : ∀ k : ℕ, S.γ k ≤ 1 / M.L_g1)
    (hγμ : ∀ k : ℕ, S.γ k * M.μ_g ≤ 1 / 4)
    (hγΛ : ∀ k : ℕ, S.γ k * lambdaZ S.Λ_S ≤ M.μ_g / 16) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), S.α k * S.errZ k ≤
      M.CZx c₁ c₂ S.σ_S2 * ∑ k ∈ Finset.range (K + 1), S.α k * S.errX k +
        M.CZ0 c₁ c₂ S.σ_S2 (S.errY 0) (S.errZ 0) +
        M.CZ1 c₁ c₂ S.ω_P S.σ_g1 S.σ_S0 S.σ_S2 S.Λ_S * ∑ k ∈ Finset.range (K + 1), (S.α k) ^ 2 := by
  have hμ : 0 < M.μ_g := M.μ_g_pos
  have hY_sum := S.sum_errY_le hc₁ hβ hα hβL hβμ hβΛ K
  have htel := sum_telescope_le (e := S.errZ) (a := fun k ↦ S.α k * S.errZ k)
    (b := fun k ↦ ((9 * M.BZY ^ 2 + S.σ_S2 ^ 2) * c₂ / (2 * M.μ_g)) * (S.α k * S.errY k) +
      (4 * M.LZStar ^ 2 / (c₂ * M.μ_g)) * (S.α k * S.errX k) +
      (2 * c₂ ^ 2 * M.barSigmaS0Sq S.σ_S0 S.Λ_S) * (S.α k) ^ 2)
    (ρ := c₂ * M.μ_g / 4) (by positivity) S.errZ_nonneg (fun k ↦ by
      have hstep := S.one_step_errZ_le k (by rw [hγ k]; exact mul_pos hc₂ (hα k))
        (hγL k) (hγμ k) (hγΛ k)
      rw [hγ k] at hstep
      have hrew1 : (9 * M.BZY ^ 2 + S.σ_S2 ^ 2) / (2 * M.μ_g) * (c₂ * S.α k) * S.errY k =
          ((9 * M.BZY ^ 2 + S.σ_S2 ^ 2) * c₂ / (2 * M.μ_g)) * (S.α k * S.errY k) := by ring
      have hrew2 : 4 * (S.α k) ^ 2 * M.LZStar ^ 2 / (c₂ * S.α k * M.μ_g) * S.errX k =
          (4 * M.LZStar ^ 2 / (c₂ * M.μ_g)) * (S.α k * S.errX k) := by
        field_simp [hc₂.ne', (hα k).ne', hμ.ne']
      linarith) K
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at htel
  have hY_scaled := mul_le_mul_of_nonneg_left hY_sum
    (by positivity : 0 ≤ 2 * (9 * M.BZY ^ 2 + S.σ_S2 ^ 2) / M.μ_g ^ 2)
  have hrew : 1 / (c₂ * M.μ_g / 4) * S.errZ 0 + 1 / (c₂ * M.μ_g / 4) *
      (((9 * M.BZY ^ 2 + S.σ_S2 ^ 2) * c₂ / (2 * M.μ_g)) *
          ∑ k ∈ Finset.range (K + 1), S.α k * S.errY k +
        (4 * M.LZStar ^ 2 / (c₂ * M.μ_g)) * ∑ k ∈ Finset.range (K + 1), S.α k * S.errX k +
        (2 * c₂ ^ 2 * M.barSigmaS0Sq S.σ_S0 S.Λ_S) * ∑ k ∈ Finset.range (K + 1), (S.α k) ^ 2) =
      4 / (c₂ * M.μ_g) * S.errZ 0 +
        (2 * (9 * M.BZY ^ 2 + S.σ_S2 ^ 2) / M.μ_g ^ 2) *
          ∑ k ∈ Finset.range (K + 1), S.α k * S.errY k +
        (16 * M.LZStar ^ 2 / (c₂ ^ 2 * M.μ_g ^ 2)) * ∑ k ∈ Finset.range (K + 1), S.α k * S.errX k +
        (8 * c₂ / M.μ_g * M.barSigmaS0Sq S.σ_S0 S.Λ_S) *
          ∑ k ∈ Finset.range (K + 1), (S.α k) ^ 2 := by field_simp [hc₂.ne', hμ.ne']; ring
  rw [hrew] at htel
  rw [BilevelSmoothModel.CZx_def, BilevelSmoothModel.CZ0_def, BilevelSmoothModel.CZ1_def]; linarith

/-- Auxiliary-level tracking sum bound over $k = 0, \dots, K - 1$. -/
theorem sum_range_errZ_le [CompleteSpace Y] {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hβ : ∀ k : ℕ, S.β k = c₁ * S.α k) (hγ : ∀ k : ℕ, S.γ k = c₂ * S.α k)
    (hα : ∀ k : ℕ, 0 < S.α k)
    (hβL : ∀ k : ℕ, S.β k ≤ 2 / (M.μ_g + M.L_g1))
    (hβμ : ∀ k : ℕ, S.β k * M.μ_g ≤ 1 / 4)
    (hβΛ : ∀ k : ℕ, S.β k * M.lambdaY S.ω_P ≤ M.μ_g / 8)
    (hγL : ∀ k : ℕ, S.γ k ≤ 1 / M.L_g1)
    (hγμ : ∀ k : ℕ, S.γ k * M.μ_g ≤ 1 / 4)
    (hγΛ : ∀ k : ℕ, S.γ k * lambdaZ S.Λ_S ≤ M.μ_g / 16) (K : ℕ) :
    ∑ k ∈ Finset.range K, S.α k * S.errZ k ≤
      M.CZx c₁ c₂ S.σ_S2 * ∑ k ∈ Finset.range K, S.α k * S.errX k +
        M.CZ0 c₁ c₂ S.σ_S2 (S.errY 0) (S.errZ 0) +
        M.CZ1 c₁ c₂ S.ω_P S.σ_g1 S.σ_S0 S.σ_S2 S.Λ_S * ∑ k ∈ Finset.range K, (S.α k) ^ 2 := by
  rcases K with _ | K
  · simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, add_zero,
      BilevelSmoothModel.CZ0_def, BilevelSmoothModel.CY0_def]
    have := M.μ_g_pos; have := S.errY_nonneg 0; have := S.errZ_nonneg 0; positivity
  · exact S.sum_errZ_le hc₁ hc₂ hβ hγ hα hβL hβμ hβΛ hγL hγμ hγΛ K

/-! ### 4. Expected Hypergradient Bias, Sample Variance, and $h^k$ Tracking -/

/-- Expected hypergradient bias bound:
$\mathbb{E}\|D_x(x^k, \boldsymbol Y^k, \boldsymbol Z^k) - \nabla \Phi(x^k)\|^2 \le
C_{x Y} E_Y^k + C_{x Z} E_Z^k$. -/
theorem errBias_le (k : ℕ) : S.errBias k ≤ M.CxY * S.errY k + M.CxZ * S.errZ k := by
  rw [errBias_def, errY_def, errZ_def]
  have hrhs : Integrable (fun ω ↦ M.CxY * ‖S.ySeq k ω - M.YStar (S.x k ω)‖ ^ 2 +
      M.CxZ * ‖S.zSeq k ω - M.ZStar (S.x k ω)‖ ^ 2) P :=
    ((S.int_errY k).const_mul M.CxY).add ((S.int_errZ k).const_mul M.CxZ)
  refine (integral_mono (S.int_errBias k) hrhs fun ω ↦
    M.norm_fullSpaceDirX_sub_hypergrad_sq_le (S.x k ω) (S.ySeq k ω) (S.zSeq k ω)).trans_eq ?_
  rw [integral_add ((S.int_errY k).const_mul M.CxY) ((S.int_errZ k).const_mul M.CxZ),
    integral_const_mul, integral_const_mul]

private lemma condVar_WHat_le_sigmaWSq_add_cwZ (k : ℕ) :
    P[fun ω ↦ ‖S.WHat k ω - M.fullSpaceDirX (S.x k ω) (S.ySeq k ω) (S.zSeq k ω)‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ M.sigmaWSq S.ω_P S.σ_f1 S.σ_g2 +
        M.cwZ S.ω_P S.σ_g2 * ‖S.zSeq k ω - M.ZStar (S.x k ω)‖ ^ 2 := by
  filter_upwards [S.condVar_WHat k] with ω hW
  have hZ := mul_le_mul_of_nonneg_left
    (norm_Z_sq_le_two_mul_sub_ZStar_sq_add M (S.x k ω) (S.zSeq k ω))
    (add_nonneg (sq_nonneg S.σ_g2) (M.lambdaY_nonneg S.hω_P))
  rw [BilevelSmoothModel.sigmaWSq_def, BilevelSmoothModel.cwZ_def]
  linarith [show (S.σ_g2 ^ 2 + M.lambdaY S.ω_P) * (2 * M.L_f0 ^ 2 / M.μ_g ^ 2) =
    2 * (S.σ_g2 ^ 2 + M.lambdaY S.ω_P) * (M.L_f0 ^ 2 / M.μ_g ^ 2) by ring]

/-- Expected hypergradient sample variance bound:
$\mathbb{E}\|\widehat W^{k+1} - D_x(x^k, \boldsymbol Y^k, \boldsymbol Z^k)\|^2 \le
\sigma_w^2 + c_{w Z} E_Z^k$. -/
theorem var_WHat_le (k : ℕ) :
    ∫ ω, ‖S.WHat k ω - M.fullSpaceDirX (S.x k ω) (S.ySeq k ω) (S.zSeq k ω)‖ ^ 2 ∂P ≤
      M.sigmaWSq S.ω_P S.σ_f1 S.σ_g2 + M.cwZ S.ω_P S.σ_g2 * S.errZ k := by
  have hrhs : Integrable (fun ω ↦ M.sigmaWSq S.ω_P S.σ_f1 S.σ_g2 +
      M.cwZ S.ω_P S.σ_g2 * ‖S.zSeq k ω - M.ZStar (S.x k ω)‖ ^ 2) P :=
    (integrable_const _).add ((S.int_errZ k).const_mul _)
  have hmono := integral_mono_ae integrable_condExp hrhs (S.condVar_WHat_le_sigmaWSq_add_cwZ k)
  rw [integral_condExp (ℱ.le k)] at hmono
  refine hmono.trans_eq ?_
  rw [integral_add (integrable_const _) ((S.int_errZ k).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, errZ_def]

/-- Expected moving-average step-increment bound:
$\mathbb{E}\|h^{k+1} - h^k\|^2 \le \sigma_{h,k}^2$. -/
theorem norm_h_step_sq_le [CompleteSpace X] (k : ℕ) :
    ∫ ω, ‖S.h (k + 1) ω - S.h k ω‖ ^ 2 ∂P ≤
      M.sigmaHStepSq S.ω_P S.σ_f1 S.σ_g2 (S.θ k) (S.errH k) (S.errBias k) (S.errZ k) := by
  have hcond := condExp_norm_add_smul_sq_ae_le (P := P) (ℱ := ℱ) (k := k)
    (fun ω ↦ S.h (k + 1) ω - S.h k ω) (S.θ k)
    (((M.stronglyMeasurable_fullSpaceDirX (S.x_meas k) (S.ySeq_meas k) (S.zSeq_meas k)).sub
      (S.h_meas k)).const_smul (S.θ k))
    (((M.memLp_fullSpaceDirX (S.x_memLp k) (S.ySeq_memLp k) (S.zSeq_memLp k)).sub
      (S.h_memLp k)).const_smul (S.θ k))
    ((S.WHat_memLp k).sub (M.memLp_fullSpaceDirX (S.x_memLp k) (S.ySeq_memLp k) (S.zSeq_memLp k)))
    (S.condExp_WHat k)
    (Eventually.of_forall fun ω ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, S.h_step k ω, stepH_sub_self, ← smul_add]
      congr 1; abel)
    (S.condVar_WHat_le_sigmaWSq_add_cwZ k)
  have hcond_le : P[fun ω ↦ ‖S.h (k + 1) ω - S.h k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ 2 * (S.θ k) ^ 2 * (‖S.h k ω - M.hypergrad (S.x k ω)‖ ^ 2 +
            ‖M.fullSpaceDirX (S.x k ω) (S.ySeq k ω) (S.zSeq k ω) - M.hypergrad (S.x k ω)‖ ^ 2) +
        (S.θ k) ^ 2 * (M.sigmaWSq S.ω_P S.σ_f1 S.σ_g2 +
          M.cwZ S.ω_P S.σ_g2 * ‖S.zSeq k ω - M.ZStar (S.x k ω)‖ ^ 2) := by
    filter_upwards [hcond] with ω hle
    have htri : ‖M.fullSpaceDirX (S.x k ω) (S.ySeq k ω) (S.zSeq k ω) - S.h k ω‖ ≤
        ‖M.fullSpaceDirX (S.x k ω) (S.ySeq k ω) (S.zSeq k ω) - M.hypergrad (S.x k ω)‖ +
          ‖S.h k ω - M.hypergrad (S.x k ω)‖ := by
      calc ‖M.fullSpaceDirX (S.x k ω) (S.ySeq k ω) (S.zSeq k ω) - S.h k ω‖
          = ‖(M.fullSpaceDirX (S.x k ω) (S.ySeq k ω) (S.zSeq k ω) - M.hypergrad (S.x k ω)) -
              (S.h k ω - M.hypergrad (S.x k ω))‖ := congrArg norm (by abel)
        _ ≤ _ := norm_sub_le _ _
    have hsq : ‖M.fullSpaceDirX (S.x k ω) (S.ySeq k ω) (S.zSeq k ω) - S.h k ω‖ ^ 2 ≤
        2 * (‖S.h k ω - M.hypergrad (S.x k ω)‖ ^ 2 +
          ‖M.fullSpaceDirX (S.x k ω) (S.ySeq k ω) (S.zSeq k ω) - M.hypergrad (S.x k ω)‖ ^ 2) := by
      have := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖S.h k ω - M.hypergrad (S.x k ω)‖ -
        ‖M.fullSpaceDirX (S.x k ω) (S.ySeq k ω) (S.zSeq k ω) - M.hypergrad (S.x k ω)‖)]
    simp only [Pi.sub_apply, Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hle
    linarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg (S.θ k))]
  have hL : Integrable (fun ω ↦ 2 * (S.θ k) ^ 2 * (‖S.h k ω - M.hypergrad (S.x k ω)‖ ^ 2 +
      ‖M.fullSpaceDirX (S.x k ω) (S.ySeq k ω) (S.zSeq k ω) - M.hypergrad (S.x k ω)‖ ^ 2)) P :=
    ((S.int_errH k).add (S.int_errBias k)).const_mul _
  have hR : Integrable (fun ω ↦ (S.θ k) ^ 2 * (M.sigmaWSq S.ω_P S.σ_f1 S.σ_g2 +
      M.cwZ S.ω_P S.σ_g2 * ‖S.zSeq k ω - M.ZStar (S.x k ω)‖ ^ 2)) P :=
    ((integrable_const _).add ((S.int_errZ k).const_mul _)).const_mul _
  have hrhs : Integrable (fun ω ↦ 2 * (S.θ k) ^ 2 * (‖S.h k ω - M.hypergrad (S.x k ω)‖ ^ 2 +
        ‖M.fullSpaceDirX (S.x k ω) (S.ySeq k ω) (S.zSeq k ω) - M.hypergrad (S.x k ω)‖ ^ 2) +
      (S.θ k) ^ 2 * (M.sigmaWSq S.ω_P S.σ_f1 S.σ_g2 +
        M.cwZ S.ω_P S.σ_g2 * ‖S.zSeq k ω - M.ZStar (S.x k ω)‖ ^ 2)) P := hL.add hR
  have hmono := integral_mono_ae integrable_condExp hrhs hcond_le
  rw [integral_condExp (ℱ.le k)] at hmono
  refine hmono.trans_eq ?_
  rw [BilevelSmoothModel.sigmaHStepSq_def, integral_add hL hR,
    integral_const_mul, integral_const_mul, integral_add (S.int_errH k) (S.int_errBias k),
    integral_add (integrable_const _) ((S.int_errZ k).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, errH_def, errBias_def, errZ_def]

/-- One-step expected moving-average hypergradient tracking inequality for $0 < \theta_k \le 1$:
$E_h^{k+1} \le (1 - \theta_k) E_h^k + 2 \theta_k E_{\mathrm{bias}}^k +
\frac{2 \alpha_k^2 L_{\nabla \Phi}^2}{\theta_k} E_x^k + \theta_k^2 \sigma_w^2 +
\theta_k^2 c_{w Z} E_Z^k$. -/
theorem one_step_errH_le [CompleteSpace X] (k : ℕ) (hθ₀ : 0 < S.θ k) (hθ₁ : S.θ k ≤ 1) :
    S.errH (k + 1) ≤ (1 - S.θ k) * S.errH k + 2 * S.θ k * S.errBias k +
      2 * (S.α k) ^ 2 * M.LNablaPhi ^ 2 / S.θ k * S.errX k +
      (S.θ k) ^ 2 * M.sigmaWSq S.ω_P S.σ_f1 S.σ_g2 +
      (S.θ k) ^ 2 * M.cwZ S.ω_P S.σ_g2 * S.errZ k := by
  have hxNext_meas : StronglyMeasurable[ℱ k] (S.x (k + 1)) := by
    rw [show S.x (k + 1) = fun ω ↦ S.x k ω - S.α k • S.h k ω from funext (S.x_step k)]
    exact (S.x_meas k).sub ((S.h_meas k).const_smul (S.α k))
  have hcond := condExp_norm_add_smul_sq_ae_le (P := P) (ℱ := ℱ) (k := k)
    (fun ω ↦ S.h (k + 1) ω - M.hypergrad (S.x (k + 1) ω)) (S.θ k)
    (((((S.h_meas k).sub (M.stronglyMeasurable_hypergrad (S.x_meas k))).const_smul (1 - S.θ k)).add
      (((M.stronglyMeasurable_fullSpaceDirX (S.x_meas k) (S.ySeq_meas k) (S.zSeq_meas k)).sub
        (M.stronglyMeasurable_hypergrad (S.x_meas k))).const_smul (S.θ k))).add
      ((M.stronglyMeasurable_hypergrad (S.x_meas k)).sub
        (M.stronglyMeasurable_hypergrad hxNext_meas)))
    (((((S.h_memLp k).sub (M.memLp_hypergrad (S.x_memLp k))).const_smul (1 - S.θ k)).add
      (((M.memLp_fullSpaceDirX (S.x_memLp k) (S.ySeq_memLp k) (S.zSeq_memLp k)).sub
        (M.memLp_hypergrad (S.x_memLp k))).const_smul (S.θ k))).add
      ((M.memLp_hypergrad (S.x_memLp k)).sub (M.memLp_hypergrad (S.x_memLp (k + 1)))))
    ((S.WHat_memLp k).sub (M.memLp_fullSpaceDirX (S.x_memLp k) (S.ySeq_memLp k) (S.zSeq_memLp k)))
    (S.condExp_WHat k)
    (Eventually.of_forall fun ω ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, S.h_step k ω, stepH_def,
        sub_smul, one_smul, smul_sub]; abel)
    (S.condVar_WHat_le_sigmaWSq_add_cwZ k)
  have hcond_le : P[fun ω ↦ ‖S.h (k + 1) ω - M.hypergrad (S.x (k + 1) ω)‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ (1 - S.θ k) * ‖S.h k ω - M.hypergrad (S.x k ω)‖ ^ 2 +
        2 * S.θ k *
          ‖M.fullSpaceDirX (S.x k ω) (S.ySeq k ω) (S.zSeq k ω) - M.hypergrad (S.x k ω)‖ ^ 2 +
        2 * (S.α k) ^ 2 * M.LNablaPhi ^ 2 / S.θ k * ‖S.h k ω‖ ^ 2 +
        (S.θ k) ^ 2 * M.sigmaWSq S.ω_P S.σ_f1 S.σ_g2 +
        (S.θ k) ^ 2 * M.cwZ S.ω_P S.σ_g2 * ‖S.zSeq k ω - M.ZStar (S.x k ω)‖ ^ 2 := by
    filter_upwards [hcond] with ω hle
    have hconv := norm_convex_drift_sq_le (S.h k ω - M.hypergrad (S.x k ω))
      (M.fullSpaceDirX (S.x k ω) (S.ySeq k ω) (S.zSeq k ω) - M.hypergrad (S.x k ω))
      (M.hypergrad (S.x k ω) - M.hypergrad (S.x (k + 1) ω)) hθ₀ hθ₁
    have hdrift : ‖M.hypergrad (S.x k ω) - M.hypergrad (S.x (k + 1) ω)‖ ^ 2 ≤
        (S.α k) ^ 2 * M.LNablaPhi ^ 2 * ‖S.h k ω‖ ^ 2 := by
      rw [norm_sub_rev (M.hypergrad (S.x k ω)), S.x_step k ω]
      exact norm_lip_step_sq_le M.norm_hypergrad_sub_le (S.x k ω) (S.h k ω) (S.α k)
    have hdrift' := mul_le_mul_of_nonneg_left hdrift (by positivity : 0 ≤ 2 / S.θ k)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at hle
    linarith [show (2 / S.θ k) * ((S.α k) ^ 2 * M.LNablaPhi ^ 2 * ‖S.h k ω‖ ^ 2) =
      2 * (S.α k) ^ 2 * M.LNablaPhi ^ 2 / S.θ k * ‖S.h k ω‖ ^ 2 by ring]
  have hA := (S.int_errH k).const_mul (1 - S.θ k)
  have hB := (S.int_errBias k).const_mul (2 * S.θ k)
  have hC := (S.int_hSq k).const_mul (2 * (S.α k) ^ 2 * M.LNablaPhi ^ 2 / S.θ k)
  have hD : Integrable (fun _ : Ω ↦ (S.θ k) ^ 2 * M.sigmaWSq S.ω_P S.σ_f1 S.σ_g2) P :=
    integrable_const _
  have hE := (S.int_errZ k).const_mul ((S.θ k) ^ 2 * M.cwZ S.ω_P S.σ_g2)
  have hAB : Integrable (fun ω ↦ (1 - S.θ k) * ‖S.h k ω - M.hypergrad (S.x k ω)‖ ^ 2 +
      2 * S.θ k * ‖M.fullSpaceDirX (S.x k ω) (S.ySeq k ω) (S.zSeq k ω) -
        M.hypergrad (S.x k ω)‖ ^ 2) P := hA.add hB
  have hABC : Integrable (fun ω ↦ (1 - S.θ k) * ‖S.h k ω - M.hypergrad (S.x k ω)‖ ^ 2 +
      2 * S.θ k * ‖M.fullSpaceDirX (S.x k ω) (S.ySeq k ω) (S.zSeq k ω) -
        M.hypergrad (S.x k ω)‖ ^ 2 +
      2 * (S.α k) ^ 2 * M.LNablaPhi ^ 2 / S.θ k * ‖S.h k ω‖ ^ 2) P := hAB.add hC
  have hABCD : Integrable (fun ω ↦ (1 - S.θ k) * ‖S.h k ω - M.hypergrad (S.x k ω)‖ ^ 2 +
      2 * S.θ k * ‖M.fullSpaceDirX (S.x k ω) (S.ySeq k ω) (S.zSeq k ω) -
        M.hypergrad (S.x k ω)‖ ^ 2 +
      2 * (S.α k) ^ 2 * M.LNablaPhi ^ 2 / S.θ k * ‖S.h k ω‖ ^ 2 +
      (S.θ k) ^ 2 * M.sigmaWSq S.ω_P S.σ_f1 S.σ_g2) P := hABC.add hD
  have hrhs : Integrable (fun ω ↦ (1 - S.θ k) * ‖S.h k ω - M.hypergrad (S.x k ω)‖ ^ 2 +
      2 * S.θ k * ‖M.fullSpaceDirX (S.x k ω) (S.ySeq k ω) (S.zSeq k ω) -
        M.hypergrad (S.x k ω)‖ ^ 2 +
      2 * (S.α k) ^ 2 * M.LNablaPhi ^ 2 / S.θ k * ‖S.h k ω‖ ^ 2 +
      (S.θ k) ^ 2 * M.sigmaWSq S.ω_P S.σ_f1 S.σ_g2 +
      (S.θ k) ^ 2 * M.cwZ S.ω_P S.σ_g2 * ‖S.zSeq k ω - M.ZStar (S.x k ω)‖ ^ 2) P := hABCD.add hE
  have hmono := integral_mono_ae integrable_condExp hrhs hcond_le
  rw [integral_condExp (ℱ.le k)] at hmono
  rw [errH_def, errH_def, errBias_def, errX_eq_integral_norm_h_sq, errZ_def]
  refine hmono.trans_eq ?_
  rw [integral_add hABCD hE, integral_add hABC hD, integral_add hAB hC, integral_add hA hB,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul]

/-- Moving-average hypergradient tracking sum bound over $k = 0, \dots, K$. -/
theorem sum_errH_le [CompleteSpace X] {c₃ : ℝ} (hc₃ : 0 < c₃)
    (hθ : ∀ k : ℕ, S.θ k = c₃ * S.α k) (hα : ∀ k : ℕ, 0 < S.α k)
    (hθ₁ : ∀ k : ℕ, S.θ k ≤ 1) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), S.α k * S.errH k ≤
      (1 / c₃) * S.errH 0 +
        2 * ∑ k ∈ Finset.range (K + 1), S.α k * S.errBias k +
        (2 * M.LNablaPhi ^ 2 / c₃ ^ 2) * ∑ k ∈ Finset.range (K + 1), S.α k * S.errX k +
        c₃ * M.cwZ S.ω_P S.σ_g2 * ∑ k ∈ Finset.range (K + 1), (S.α k) ^ 2 * S.errZ k +
        c₃ * M.sigmaWSq S.ω_P S.σ_f1 S.σ_g2 * ∑ k ∈ Finset.range (K + 1), (S.α k) ^ 2 := by
  have htel := sum_telescope_le (e := S.errH) (a := fun k ↦ S.α k * S.errH k)
    (b := fun k ↦ 2 * c₃ * (S.α k * S.errBias k) +
      (2 * M.LNablaPhi ^ 2 / c₃) * (S.α k * S.errX k) +
      (c₃ ^ 2 * M.cwZ S.ω_P S.σ_g2) * ((S.α k) ^ 2 * S.errZ k) +
      (c₃ ^ 2 * M.sigmaWSq S.ω_P S.σ_f1 S.σ_g2) * (S.α k) ^ 2)
    (ρ := c₃) hc₃ S.errH_nonneg (fun k ↦ by
      have hstep := S.one_step_errH_le k (by rw [hθ k]; exact mul_pos hc₃ (hα k)) (hθ₁ k)
      rw [hθ k] at hstep
      have hrew : 2 * (S.α k) ^ 2 * M.LNablaPhi ^ 2 / (c₃ * S.α k) * S.errX k =
          (2 * M.LNablaPhi ^ 2 / c₃) * (S.α k * S.errX k) := by
        field_simp [hc₃.ne', (hα k).ne']
      linarith) K
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at htel
  refine htel.trans_eq ?_; field_simp [hc₃.ne']; ring

/-- Moving-average hypergradient tracking sum bound over $k = 0, \dots, K - 1$. -/
theorem sum_range_errH_le [CompleteSpace X] {c₃ : ℝ} (hc₃ : 0 < c₃)
    (hθ : ∀ k : ℕ, S.θ k = c₃ * S.α k) (hα : ∀ k : ℕ, 0 < S.α k)
    (hθ₁ : ∀ k : ℕ, S.θ k ≤ 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, S.α k * S.errH k ≤
      (1 / c₃) * S.errH 0 +
        2 * ∑ k ∈ Finset.range K, S.α k * S.errBias k +
        (2 * M.LNablaPhi ^ 2 / c₃ ^ 2) * ∑ k ∈ Finset.range K, S.α k * S.errX k +
        c₃ * M.cwZ S.ω_P S.σ_g2 * ∑ k ∈ Finset.range K, (S.α k) ^ 2 * S.errZ k +
        c₃ * M.sigmaWSq S.ω_P S.σ_f1 S.σ_g2 * ∑ k ∈ Finset.range K, (S.α k) ^ 2 := by
  rcases K with _ | K
  · simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    have := S.errH_nonneg 0; positivity
  · exact S.sum_errH_le hc₃ hθ hα hθ₁ K

/-! ### 5. Stochastic Primal Progress Summability -/

/-- Expected primal progress summability inequality over $k = 0, \dots, K$:
$\sum_{k=0}^{K} \alpha_k E_x^k \le 4 (\mathbb{E}[\Phi(x^0)] - \Phi^*) +
2 \sum_{k=0}^{K} \alpha_k E_h^k$. -/
theorem sum_errX_le {Φ_star : ℝ} (hΦ : ∀ x' : X, Φ_star ≤ M.bilevelObj x')
    (hα₀ : ∀ k : ℕ, 0 ≤ S.α k) (hα : ∀ k : ℕ, S.α k ≤ 1 / (2 * M.LNablaPhi)) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), S.α k * S.errX k ≤
      4 * ((∫ ω, M.bilevelObj (S.x 0 ω) ∂P) - Φ_star) +
        2 * ∑ k ∈ Finset.range (K + 1), S.α k * S.errH k := by
  have h1 : ∀ k : ℕ, S.α k * S.errX k ≤
      4 * ((∫ ω, M.bilevelObj (S.x k ω) ∂P) - (∫ ω, M.bilevelObj (S.x (k + 1) ω) ∂P)) +
        2 * (S.α k * S.errH k) := fun k ↦ by
    have hΦk := M.integrable_bilevelObj (S.x_memLp k)
    have hΦk1 := M.integrable_bilevelObj (S.x_memLp (k + 1))
    have hL : Integrable (fun ω ↦ 4 * (M.bilevelObj (S.x k ω) - M.bilevelObj (S.x (k + 1) ω))) P :=
      (hΦk.sub hΦk1).const_mul 4
    have hR : Integrable (fun ω ↦ 2 * (S.α k * ‖S.h k ω - M.hypergrad (S.x k ω)‖ ^ 2)) P :=
      ((S.int_errH k).const_mul (S.α k)).const_mul 2
    have hrhs : Integrable (fun ω ↦ 4 * (M.bilevelObj (S.x k ω) - M.bilevelObj (S.x (k + 1) ω)) +
        2 * (S.α k * ‖S.h k ω - M.hypergrad (S.x k ω)‖ ^ 2)) P := hL.add hR
    rw [errX_eq_integral_norm_h_sq, errH_def, ← integral_const_mul]
    refine (integral_mono ((S.int_hSq k).const_mul (S.α k)) hrhs fun ω ↦ by
      have hx : ∀ j : ℕ, (fun i ↦ S.x i ω) (j + 1) = (fun i ↦ S.x i ω) j -
          S.α j • (fun i ↦ S.h i ω) j := fun j ↦ S.x_step j ω
      have hdesc := M.one_step_primal_descent_le (x := fun i ↦ S.x i ω) (h := fun i ↦ S.h i ω)
        (α := S.α) hx k (hα₀ k) (hα k)
      linarith).trans_eq ?_
    rw [integral_add hL hR, integral_const_mul, integral_sub hΦk hΦk1,
      integral_const_mul, integral_const_mul]
  have hsum : ∑ k ∈ Finset.range (K + 1), S.α k * S.errX k ≤
      ∑ k ∈ Finset.range (K + 1),
        (4 * ((∫ ω, M.bilevelObj (S.x k ω) ∂P) - (∫ ω, M.bilevelObj (S.x (k + 1) ω) ∂P)) +
          2 * (S.α k * S.errH k)) := Finset.sum_le_sum fun k _ ↦ h1 k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_range_sub' (fun k ↦ ∫ ω, M.bilevelObj (S.x k ω) ∂P) (K + 1)] at hsum
  have hlow : Φ_star ≤ ∫ ω, M.bilevelObj (S.x (K + 1) ω) ∂P := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const Φ_star) (M.integrable_bilevelObj (S.x_memLp (K + 1)))
        fun ω ↦ hΦ (S.x (K + 1) ω)
  linarith

/-- Expected primal progress summability inequality over $k = 0, \dots, K - 1$. -/
theorem sum_range_errX_le {Φ_star : ℝ} (hΦ : ∀ x' : X, Φ_star ≤ M.bilevelObj x')
    (hα₀ : ∀ k : ℕ, 0 ≤ S.α k) (hα : ∀ k : ℕ, S.α k ≤ 1 / (2 * M.LNablaPhi)) (K : ℕ) :
    ∑ k ∈ Finset.range K, S.α k * S.errX k ≤
      4 * ((∫ ω, M.bilevelObj (S.x 0 ω) ∂P) - Φ_star) +
        2 * ∑ k ∈ Finset.range K, S.α k * S.errH k := by
  rcases K with _ | K
  · simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    have hlow : Φ_star ≤ ∫ ω, M.bilevelObj (S.x 0 ω) ∂P := by
      simpa only [integral_const, probReal_univ, one_smul] using
        integral_mono (integrable_const Φ_star) (M.integrable_bilevelObj (S.x_memLp 0))
          fun ω ↦ hΦ (S.x 0 ω)
    linarith
  · exact S.sum_errX_le hΦ hα₀ hα K

end BrosFilteredProcess

end FilteredTrackingBounds

end Papers.arxiv_2605_10288

end
