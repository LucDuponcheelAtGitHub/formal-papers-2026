module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Hengrui Zhang, Boao Kong, Engao Zhang, and Kun Yuan, "BROS: Bias-Corrected Randomized
   Subspaces for Memory-Efficient Single-Loop Bilevel Optimization", arXiv:2605.10288 (v2),
   https://arxiv.org/abs/2605.10288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2605_10288.HessianUnbiasedness
public import Papers.arxiv_2605_10288.TrackingBounds

import PaperLib.Probability.StochasticApproximation.VarianceReduction
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Assumption 1 Constructor, Variance Constants, and Conditional-Expectation Helpers

This module formalizes the Assumption 1 constructor `BilevelSmoothModel.ofSmoothStronglyConvex`
deriving Hessian coercivity, second-derivative operator-norm bounds, unique lower-level minimizers,
and continuous lower-Hessian inverses via Banach contraction; projected derivative pullback bridges
for `BilevelSmoothModel` on `MatrixBlockSpace`; multilayer dimension and variance constants together
with rank-independent base bounds; and reusable subspace operator and conditional-expectation
helpers (`norm_sq_projCompress_scaledHaarProj_le`, `norm_detProjHess_apply_sq_le`,
`condExp_comp_indep_eq_integral`, `condExp_norm_add_sq_ae_eq_of_condExp_zero_sub`,
`condExp_norm_sub_sq_le`, `integrable_and_condExp_mul_le_of_condExp_le_const`, `memLp_condExp_two`,
and `condExp_inner_sub_eq_zero_of_condIndep_sets`) from *BROS: Bias-Corrected Randomized Subspaces
for Memory-Efficient Single-Loop Bilevel Optimization* (`arXiv:2605.10288v2`).

## Main declarations

* `Papers.arxiv_2605_10288.BilevelSmoothModel.ofSmoothStronglyConvex`: constructs a
  `BilevelSmoothModel X Y` on `[CompleteSpace Y]` purely from Assumption 1.
* `BilevelSmoothModel.{gradX_projectedObj_f_zero,gradY_projectedObj_f_zero}`,
  `BilevelSmoothModel.{gradY_projectedObj_g_zero,hessYY_projectedObj_g_zero}`: pullback identities
  for projected objectives $\tilde f_k, \tilde g_k$.
* `maxProjRatio`, `dimSumRN`, `dimMaxRN`, `barCorrCoeffA`, `barCorrCoeffB`, `barCorrCoeffC`,
  `LambdaA`, `LambdaB`, `LambdaC`, `LambdaH`, `sigmaS0Sq`, `sigmaS0`, `sigmaS2Sq`, `sigmaS2`,
  `LambdaS`, `LambdaSBase`, `sigmaS0SqBase`, `sigmaS2SqBase`: multilayer projection ratios,
  dimension aggregates, Lemma 4 variance constants, and rank-independent base bounds.
* `norm_sq_projCompress_scaledHaarProj_le`, `norm_detProjHess_apply_sq_le`,
  `condExp_comp_indep_eq_integral`, `condExp_norm_add_sq_ae_eq_of_condExp_zero_sub`,
  `condExp_norm_sub_sq_le`, `integrable_and_condExp_mul_le_of_condExp_le_const`,
  `memLp_condExp_two`, `condExp_inner_sub_eq_zero_of_condIndep_sets`: subspace and
  conditional-expectation tools.

## Source correspondence

* Assumption 1: `BilevelSmoothModel.ofSmoothStronglyConvex`.
* Lemma 2(iv) (`\label{lem:projection_moments_matrix}`(iv)):
  `BilevelSmoothModel.{gradX_projectedObj_f_zero,gradY_projectedObj_f_zero}`,
  `BilevelSmoothModel.{gradY_projectedObj_g_zero,hessYY_projectedObj_g_zero}`.
* Lemma 4 constants and
  Theorem 1 base bounds: `maxProjRatio`, `dimSumRN`, `dimMaxRN`,
  `barCorrCoeffA`, `barCorrCoeffB`, `barCorrCoeffC`, `LambdaA`, `LambdaB`, `LambdaC`, `LambdaH`,
  `sigmaS0Sq`, `sigmaS0`, `sigmaS2Sq`, `sigmaS2`, `LambdaS`, `LambdaSBase`, `sigmaS0SqBase`,
  `sigmaS2SqBase`, `sigmaS0_sq_le_base_mul_maxProjRatio`, `sigmaS2_sq_le_base_mul_maxProjRatio`,
  `LambdaS_le_base_mul_one_add_maxProjRatio_cube`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Matrix Matrix.Norms.Frobenius
  RealInnerProductSpace

namespace Papers.arxiv_2605_10288

/-! ### 1. Assumption 1 Constructor -/

section Assumption1Constructor

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private lemma exists_zero_of_strongMonotone_lipschitz [CompleteSpace Y]
    {F : Y → Y} {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hmono : ∀ y₁ y₂ : Y, μ * ‖y₁ - y₂‖ ^ 2 ≤ ⟪F y₁ - F y₂, y₁ - y₂⟫)
    (hlip : ∀ y₁ y₂ : Y, ‖F y₁ - F y₂‖ ≤ L * ‖y₁ - y₂‖) : ∃ yStar : Y, F yStar = 0 := by
  set M := max L μ; have hM_pos : 0 < M := lt_of_lt_of_le hL (le_max_left L μ)
  have hμM : μ ≤ M := le_max_right L μ; have hLM : L ≤ M := le_max_left L μ
  set τ := μ / (2 * M ^ 2); have hτ_pos : 0 < τ := by positivity
  set q := 1 - (3 / 4 : ℝ) * (μ / M) ^ 2
  have hdiv_pos : 0 < μ / M := div_pos hμ hM_pos
  have hdiv_le : μ / M ≤ 1 := (div_le_one hM_pos).mpr hμM
  have hq_nonneg : 0 ≤ q := by
    have : (μ / M) ^ 2 ≤ 1 := by nlinarith
    dsimp only [q]; linarith
  have hq_lt_one : Real.sqrt q < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; have : 0 < (μ / M) ^ 2 := sq_pos_of_pos hdiv_pos
    dsimp only [q]; linarith
  let T : Y → Y := fun y ↦ y - τ • F y
  let K : ℝ≥0 := ⟨Real.sqrt q, Real.sqrt_nonneg q⟩
  have hLipT : LipschitzWith K T := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : T y₁ - T y₂ = (y₁ - y₂) - τ • (F y₁ - F y₂) := by
      dsimp only [T]; rw [smul_sub]; abel
    have hFM : ‖F y₁ - F y₂‖ ≤ M * ‖y₁ - y₂‖ :=
      (hlip y₁ y₂).trans (mul_le_mul_of_nonneg_right hLM (norm_nonneg _))
    have hFsq : ‖F y₁ - F y₂‖ ^ 2 ≤ M ^ 2 * ‖y₁ - y₂‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hFM 2
      linarith [show (M * ‖y₁ - y₂‖) ^ 2 = M ^ 2 * ‖y₁ - y₂‖ ^ 2 by ring]
    have hinner : ⟪y₁ - y₂, F y₁ - F y₂⟫ ≥ μ * ‖y₁ - y₂‖ ^ 2 := by
      rw [real_inner_comm]; exact hmono y₁ y₂
    have hsq : ‖T y₁ - T y₂‖ ^ 2 ≤ (Real.sqrt q * ‖y₁ - y₂‖) ^ 2 := by
      rw [hdiff, norm_sub_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg hτ_pos.le, mul_pow, mul_pow, Real.sq_sqrt hq_nonneg]
      have hcoef : 1 - 2 * τ * μ + τ ^ 2 * M ^ 2 = q := by
        dsimp only [τ, q]; field_simp [hM_pos.ne']; ring
      have h1 := mul_le_mul_of_nonneg_left hinner (by positivity : 0 ≤ 2 * τ)
      have h2 := mul_le_mul_of_nonneg_left hFsq (sq_nonneg τ)
      nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hContract : ContractingWith K T := ⟨Subtype.mk_lt_mk.mpr hq_lt_one, hLipT⟩
  refine ⟨ContractingWith.fixedPoint T hContract, ?_⟩
  have h1 := hContract.fixedPoint_isFixedPt; dsimp only [T] at h1
  exact (smul_eq_zero.mp (sub_eq_self.mp h1)).resolve_left hτ_pos.ne'

private lemma opNorm_le_of_hasFDerivAt_lip {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : E → F} {D : E →L[ℝ] F} {x : E} {L : ℝ} (hL : 0 ≤ L)
    (hd : HasFDerivAt φ D x) (hlip : ∀ x₁ x₂ : E, ‖φ x₁ - φ x₂‖ ≤ L * ‖x₁ - x₂‖) : ‖D‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound D hL fun v ↦ ?_
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ φ (x + t • v)) (D v) 0 :=
    (by simpa using hd : HasFDerivAt φ D (x + (0 : ℝ) • v)).comp_hasDerivAt 0 hpath
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).norm.mono_left
    (nhdsWithin_mono 0 (s := Set.Ioi 0) fun _ ht ↦ ne_of_gt ht)
  refine le_of_tendsto hslope ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [zero_add, zero_smul, add_zero, norm_smul, norm_inv, Real.norm_of_nonneg ht.le]
  calc t⁻¹ * ‖φ (x + t • v) - φ x‖ ≤ t⁻¹ * (L * ‖(x + t • v) - x‖) :=
        mul_le_mul_of_nonneg_left (hlip (x + t • v) x) (inv_nonneg.mpr ht.le)
    _ = L * ‖v‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]; field_simp [ht.ne']

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] in
/-- Lower-level Hessian coercivity $\langle w, \mathcal{H}(x, y)[w] \rangle \ge \mu_g \|w\|^2$
derived from first-order $\mu_g$-strong convexity and differentiability of $\nabla_Y g$. -/
theorem hessGYY_coercive_of_strongConvex
    {g : X × Y → ℝ} {gradGY : X → Y → Y} {hessGYY : X → Y → (Y →L[ℝ] Y)} {μ_g : ℝ}
    (hstrong : ∀ (x : X) (y₁ y₂ : Y),
      g (x, y₁) + ⟪gradGY x y₁, y₂ - y₁⟫ + (μ_g / 2) * ‖y₂ - y₁‖ ^ 2 ≤ g (x, y₂))
    (hd : ∀ (x : X) (y : Y), HasFDerivAt (gradGY x) (hessGYY x y) y) (x : X) (y w : Y) :
    μ_g * ‖w‖ ^ 2 ≤ ⟪w, hessGYY x y w⟫ := by
  have hmono : ∀ y₁ y₂ : Y, μ_g * ‖y₁ - y₂‖ ^ 2 ≤ ⟪gradGY x y₁ - gradGY x y₂, y₁ - y₂⟫ := by
    intro y₁ y₂; have h₁ := hstrong x y₁ y₂; have h₂ := hstrong x y₂ y₁
    rw [norm_sub_rev y₂ y₁] at h₁
    have hinner : ⟪gradGY x y₁ - gradGY x y₂, y₁ - y₂⟫ =
        -⟪gradGY x y₁, y₂ - y₁⟫ - ⟪gradGY x y₂, y₁ - y₂⟫ := by
      rw [inner_sub_left, ← inner_neg_right (gradGY x y₁), neg_sub]
    linarith
  have hpath : HasDerivAt (fun t : ℝ ↦ y + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
  have hcomp : HasDerivAt (fun t : ℝ ↦ gradGY x (y + t • w)) (hessGYY x y w) 0 :=
    (by simpa using hd x y : HasFDerivAt (gradGY x) (hessGYY x y) (y + (0 : ℝ) • w)).comp_hasDerivAt
      0 hpath
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left
    (nhdsWithin_mono 0 (s := Set.Ioi 0) fun _ ht ↦ ne_of_gt ht)
  have htend : Tendsto (fun t : ℝ ↦ ⟪w, t⁻¹ • (gradGY x (y + t • w) - gradGY x y)⟫)
      (𝓝[>] 0) (𝓝 ⟪w, hessGYY x y w⟫) :=
    Filter.Tendsto.inner tendsto_const_nhds
      (by simpa only [zero_add, zero_smul, add_zero] using hslope)
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hm := hmono (y + t • w) y
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, mul_pow,
    real_inner_smul_right, real_inner_comm] at hm
  rw [real_inner_smul_right]; have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  calc μ_g * ‖w‖ ^ 2 = (μ_g * (t ^ 2 * ‖w‖ ^ 2)) / t ^ 2 := by field_simp [ht.ne']
    _ ≤ (t * ⟪w, gradGY x (y + t • w) - gradGY x y⟫) / t ^ 2 := by gcongr
    _ = t⁻¹ * ⟪w, gradGY x (y + t • w) - gradGY x y⟫ := by field_simp [ht.ne']

private lemma exists_clmInverseOfCoerciveBounded [CompleteSpace Y] (H : Y →L[ℝ] Y) {μ L : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hcoerc : ∀ w : Y, μ * ‖w‖ ^ 2 ≤ ⟪w, H w⟫) (hbound : ‖H‖ ≤ L) :
    ∃ HInv : Y →L[ℝ] Y, (∀ b : Y, H (HInv b) = b) ∧ (∀ w : Y, HInv (H w) = w) := by
  have hinj : Function.Injective H := fun w₁ w₂ hEq ↦ by
    have hc := hcoerc (w₁ - w₂); rw [map_sub, hEq, sub_self, inner_zero_right] at hc
    have hsq : ‖w₁ - w₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hc hμ
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (by nlinarith [norm_nonneg (w₁ - w₂)]) (norm_nonneg _)))
  have hsurj : Function.Surjective H := fun b ↦ by
    obtain ⟨w, hw⟩ := exists_zero_of_strongMonotone_lipschitz hμ hL (F := fun w ↦ H w - b)
      (fun w₁ w₂ ↦ by rw [sub_sub_sub_cancel_right, ← map_sub, real_inner_comm]; exact hcoerc _)
      (fun w₁ w₂ ↦ by
        rw [sub_sub_sub_cancel_right, ← map_sub]
        exact (H.le_opNorm _).trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg _)))
    exact ⟨w, sub_eq_zero.mp hw⟩
  let e : Y ≃ₗ[ℝ] Y := LinearEquiv.ofBijective H.toLinearMap ⟨hinj, hsurj⟩
  let HInv : Y →L[ℝ] Y := e.symm.toLinearMap.mkContinuous (1 / μ) fun b ↦ by
    set u := e.symm b; have hHu : H u = b := e.apply_symm_apply b
    have hc := hcoerc u; rw [hHu] at hc; have hcs := real_inner_le_norm u b
    rcases (norm_nonneg u).eq_or_lt with hu0 | hupos
    · change ‖u‖ ≤ (1 / μ) * ‖b‖; rw [← hu0]; positivity
    · have hle : μ * ‖u‖ ≤ ‖b‖ := le_of_mul_le_mul_right (by nlinarith) hupos
      change ‖u‖ ≤ (1 / μ) * ‖b‖; rwa [one_div_mul_eq_div, le_div_iff₀' hμ]
  exact ⟨HInv, fun b ↦ e.apply_symm_apply b, fun w ↦ e.symm_apply_apply w⟩

/-- Continuous linear inverse of a coercive bounded linear operator on `Y`. -/
def clmInverseOfCoerciveBounded [CompleteSpace Y] (H : Y →L[ℝ] Y) {μ L : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hcoerc : ∀ w : Y, μ * ‖w‖ ^ 2 ≤ ⟪w, H w⟫)
    (hbound : ‖H‖ ≤ L) : Y →L[ℝ] Y :=
  (exists_clmInverseOfCoerciveBounded H hμ hL hcoerc hbound).choose

@[simp] theorem apply_clmInverseOfCoerciveBounded [CompleteSpace Y] (H : Y →L[ℝ] Y) {μ L : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hcoerc : ∀ w : Y, μ * ‖w‖ ^ 2 ≤ ⟪w, H w⟫)
    (hbound : ‖H‖ ≤ L) (b : Y) : H (clmInverseOfCoerciveBounded H hμ hL hcoerc hbound b) = b :=
  (exists_clmInverseOfCoerciveBounded H hμ hL hcoerc hbound).choose_spec.1 b

@[simp] theorem clmInverseOfCoerciveBounded_apply [CompleteSpace Y] (H : Y →L[ℝ] Y) {μ L : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hcoerc : ∀ w : Y, μ * ‖w‖ ^ 2 ≤ ⟪w, H w⟫)
    (hbound : ‖H‖ ≤ L) (w : Y) : clmInverseOfCoerciveBounded H hμ hL hcoerc hbound (H w) = w :=
  (exists_clmInverseOfCoerciveBounded H hμ hL hcoerc hbound).choose_spec.2 w

namespace BilevelSmoothModel

/-- Uniqueness of lower-level stationary points: $\nabla_Y g(x, y) = 0 \implies y = Y^*(x)$. -/
theorem eq_YStar_of_gradGY_eq_zero (M : BilevelSmoothModel X Y) {x : X} {y : Y}
    (hy : M.gradGY x y = 0) : y = M.YStar x := by
  have h := M.mul_norm_sub_le_norm_gradGY_sub x y (M.YStar x)
  rw [hy, M.gradGY_YStar x, sub_self, norm_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (nonpos_of_mul_nonpos_right h M.μ_g_pos) (norm_nonneg _)))

/-- Constructs a `BilevelSmoothModel X Y` on `[CompleteSpace Y]` purely from Assumption 1,
deriving Hessian coercivity, operator-norm bounds on
$\mathcal{H}$ and $\mathcal{J}$, existence and uniqueness of $Y^*(x)$, and $\mathcal{H}(x,y)^{-1}$.
-/
def ofSmoothStronglyConvex [CompleteSpace Y]
    (f g : X × Y → ℝ) (gradFX : X → Y → X) (gradFY : X → Y → Y)
    (gradGX : X → Y → X) (gradGY : X → Y → Y) (hessGYY : X → Y → (Y →L[ℝ] Y))
    (jacGXY : X → Y → (Y →L[ℝ] X)) (jacGYX : X → Y → (X →L[ℝ] Y))
    (μ_g L_f0 L_f1 L_g1 L_g2 : ℝ) (μ_g_pos : 0 < μ_g) (L_f0_pos : 0 < L_f0)
    (L_f1_pos : 0 < L_f1) (L_g1_pos : 0 < L_g1) (L_g2_pos : 0 < L_g2)
    (hasFDerivAt_f : ∀ x y, HasFDerivAt f ((innerSL ℝ (gradFX x y)).coprod (innerSL ℝ (gradFY x y)))
      (x, y))
    (hasFDerivAt_g : ∀ x y, HasFDerivAt g ((innerSL ℝ (gradGX x y)).coprod (innerSL ℝ (gradGY x y)))
      (x, y))
    (hessGYY_selfAdjoint : ∀ x y u v, ⟪hessGYY x y u, v⟫ = ⟪u, hessGYY x y v⟫)
    (inner_jacGYX_eq_inner_jacGXY : ∀ x y u w, ⟪jacGYX x y u, w⟫ = ⟪u, jacGXY x y w⟫)
    (hasFDerivAt_gradGY_joint : ∀ x y,
      HasFDerivAt (fun p : X × Y ↦ gradGY p.1 p.2) ((jacGYX x y).coprod (hessGYY x y)) (x, y))
    (lipschitz_gradF : ∀ x₁ x₂ y₁ y₂,
      ‖gradFX x₁ y₁ - gradFX x₂ y₂‖ ^ 2 + ‖gradFY x₁ y₁ - gradFY x₂ y₂‖ ^ 2 ≤
        L_f1 ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (lipschitz_gradG : ∀ x₁ x₂ y₁ y₂,
      ‖gradGX x₁ y₁ - gradGX x₂ y₂‖ ^ 2 + ‖gradGY x₁ y₁ - gradGY x₂ y₂‖ ^ 2 ≤
        L_g1 ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (lipschitz_hessGYY : ∀ x₁ x₂ y₁ y₂,
      ‖hessGYY x₁ y₁ - hessGYY x₂ y₂‖ ≤ L_g2 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (lipschitz_jacGXY : ∀ x₁ x₂ y₁ y₂,
      ‖jacGXY x₁ y₁ - jacGXY x₂ y₂‖ ≤ L_g2 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (strongConvex_g : ∀ (x : X) (y₁ y₂ : Y),
      g (x, y₁) + ⟪gradGY x y₁, y₂ - y₁⟫ + (μ_g / 2) * ‖y₂ - y₁‖ ^ 2 ≤ g (x, y₂))
    (norm_gradFY_le_of_gradGY_eq_zero : ∀ x y, gradGY x y = 0 → ‖gradFY x y‖ ≤ L_f0) :
    BilevelSmoothModel X Y := by
  have hd_snd : ∀ x y, HasFDerivAt (gradGY x) (hessGYY x y) y := fun x y ↦ by
    have h := (hasFDerivAt_gradGY_joint x y).comp y ((hasFDerivAt_const x y).prodMk
      (hasFDerivAt_id y : HasFDerivAt id (ContinuousLinearMap.id ℝ Y) y))
    refine h.congr_fderiv ?_; ext w; simp
  have hd_fst : ∀ x y, HasFDerivAt (fun x' : X ↦ gradGY x' y) (jacGYX x y) x := fun x y ↦ by
    have h := (hasFDerivAt_gradGY_joint x y).comp x
      ((hasFDerivAt_id x : HasFDerivAt id (ContinuousLinearMap.id ℝ X) x).prodMk
        (hasFDerivAt_const y x))
    refine h.congr_fderiv ?_; ext u; simp
  have hlip_y : ∀ x y₁ y₂, ‖gradGY x y₁ - gradGY x y₂‖ ≤ L_g1 * ‖y₁ - y₂‖ := fun x y₁ y₂ ↦ by
    have hsq : ‖gradGY x y₁ - gradGY x y₂‖ ^ 2 ≤ (L_g1 * ‖y₁ - y₂‖) ^ 2 := by
      have h := lipschitz_gradG x x y₁ y₂; rw [sub_self, norm_zero] at h
      nlinarith [sq_nonneg ‖gradGX x y₁ - gradGX x y₂‖]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hlip_x : ∀ y x₁ x₂, ‖gradGY x₁ y - gradGY x₂ y‖ ≤ L_g1 * ‖x₁ - x₂‖ := fun y x₁ x₂ ↦ by
    have hsq : ‖gradGY x₁ y - gradGY x₂ y‖ ^ 2 ≤ (L_g1 * ‖x₁ - x₂‖) ^ 2 := by
      have h := lipschitz_gradG x₁ x₂ y y; rw [sub_self, norm_zero] at h
      nlinarith [sq_nonneg ‖gradGX x₁ y - gradGX x₂ y‖]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq
  have hnormH : ∀ x y, ‖hessGYY x y‖ ≤ L_g1 :=
    fun x y ↦ opNorm_le_of_hasFDerivAt_lip L_g1_pos.le (hd_snd x y) (hlip_y x)
  have hnormJ : ∀ x y, ‖jacGXY x y‖ ≤ L_g1 := fun x y ↦ by
    have hnormJYX := opNorm_le_of_hasFDerivAt_lip L_g1_pos.le (hd_fst x y) (hlip_x y)
    refine ContinuousLinearMap.opNorm_le_bound _ L_g1_pos.le fun w ↦ ?_
    set u := jacGXY x y w
    rcases (norm_nonneg u).eq_or_lt with hu0 | hupos
    · rw [← hu0]; positivity
    · have hid : ‖u‖ ^ 2 = ⟪jacGYX x y u, w⟫ := by
        rw [← real_inner_self_eq_norm_sq, ← inner_jacGYX_eq_inner_jacGXY]
      have hcs : ‖u‖ ^ 2 ≤ L_g1 * ‖u‖ * ‖w‖ := calc
        ‖u‖ ^ 2 = ⟪jacGYX x y u, w⟫ := hid
        _ ≤ ‖jacGYX x y u‖ * ‖w‖ := real_inner_le_norm _ _
        _ ≤ (‖jacGYX x y‖ * ‖u‖) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (L_g1 * ‖u‖) * ‖w‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hnormJYX (norm_nonneg _)) (norm_nonneg _)
        _ = L_g1 * ‖u‖ * ‖w‖ := by ring
      exact le_of_mul_le_mul_left (by nlinarith) hupos
  have hcoerc := hessGYY_coercive_of_strongConvex strongConvex_g hd_snd
  have hexY : ∀ x : X, ∃ y : Y, gradGY x y = 0 := fun x ↦
    exists_zero_of_strongMonotone_lipschitz μ_g_pos L_g1_pos (fun y₁ y₂ ↦ by
      have h₁ := strongConvex_g x y₁ y₂; have h₂ := strongConvex_g x y₂ y₁
      rw [norm_sub_rev y₂ y₁] at h₁
      have hinner : ⟪gradGY x y₁ - gradGY x y₂, y₁ - y₂⟫ =
          -⟪gradGY x y₁, y₂ - y₁⟫ - ⟪gradGY x y₂, y₁ - y₂⟫ := by
        rw [inner_sub_left, ← inner_neg_right (gradGY x y₁), neg_sub]
      linarith) (hlip_y x)
  exact
    { f := f, g := g, gradFX := gradFX, gradFY := gradFY, gradGX := gradGX, gradGY := gradGY
      hessGYY := hessGYY
      hessGYYInv := fun x y ↦
        clmInverseOfCoerciveBounded (hessGYY x y) μ_g_pos L_g1_pos (hcoerc x y) (hnormH x y)
      jacGXY := jacGXY, jacGYX := jacGYX, YStar := fun x ↦ (hexY x).choose
      μ_g := μ_g, L_f0 := L_f0, L_f1 := L_f1, L_g1 := L_g1, L_g2 := L_g2
      μ_g_pos := μ_g_pos, L_f0_pos := L_f0_pos, L_f1_pos := L_f1_pos
      L_g1_pos := L_g1_pos, L_g2_pos := L_g2_pos
      hasFDerivAt_f := hasFDerivAt_f, hasFDerivAt_g := hasFDerivAt_g
      hessGYY_selfAdjoint := hessGYY_selfAdjoint
      inner_jacGYX_eq_inner_jacGXY := inner_jacGYX_eq_inner_jacGXY
      hasFDerivAt_gradGY_joint := hasFDerivAt_gradGY_joint
      lipschitz_gradF := lipschitz_gradF, lipschitz_gradG := lipschitz_gradG
      norm_hessGYY_le := hnormH, norm_jacGXY_le := hnormJ
      lipschitz_hessGYY := lipschitz_hessGYY, lipschitz_jacGXY := lipschitz_jacGXY
      gradGY_YStar := fun x ↦ (hexY x).choose_spec
      norm_gradFY_YStar_le := fun x ↦ norm_gradFY_le_of_gradGY_eq_zero x _ (hexY x).choose_spec
      strongConvex_g := strongConvex_g, hessGYY_coercive := hcoerc
      hessGYY_hessGYYInv := fun x y w ↦ apply_clmInverseOfCoerciveBounded (hessGYY x y)
        μ_g_pos L_g1_pos (hcoerc x y) (hnormH x y) w
      hessGYYInv_hessGYY := fun x y w ↦ clmInverseOfCoerciveBounded_apply (hessGYY x y)
        μ_g_pos L_g1_pos (hcoerc x y) (hnormH x y) w }

end BilevelSmoothModel

end Assumption1Constructor

/-! ### 2. Projected Derivative Bridges on `MatrixBlockSpace` -/

section ProjectedModelBridges

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {L : ℕ} {m r n : Fin L → ℕ}

/-- Pullback of $\nabla_x \tilde f_k(x, 0)$ for a `BilevelSmoothModel`. -/
theorem BilevelSmoothModel.gradX_projectedObj_f_zero [CompleteSpace X]
    (M : BilevelSmoothModel X (MatrixBlockSpace m n))
    (Y_k : MatrixBlockSpace m n) (P_k : LayerProjector m r) (x : X) :
    gradX (projectedObj (fun x' y' ↦ M.f (x', y')) Y_k P_k) x 0 = M.gradFX x Y_k := by
  rw [gradX_projectedObj_zero, gradX_def]
  exact (hasGradientAt_iff_hasFDerivAt.mpr (M.hasFDerivAt_f_fst x Y_k)).gradient

/-- Pullback of $\nabla_{\boldsymbol{B}} \tilde f_k(x, 0)$ for a `BilevelSmoothModel`. -/
theorem BilevelSmoothModel.gradY_projectedObj_f_zero
    (M : BilevelSmoothModel X (MatrixBlockSpace m n))
    (Y_k : MatrixBlockSpace m n) (P_k : LayerProjector m r) (x : X) :
    gradY (projectedObj (fun x' y' ↦ M.f (x', y')) Y_k P_k) x 0 =
      projCompress P_k (M.gradFY x Y_k) := by
  rw [gradY_projectedObj_zero _ _ _ _ (M.hasFDerivAt_f_snd x Y_k).differentiableAt, gradY_def,
    (hasGradientAt_iff_hasFDerivAt.mpr (M.hasFDerivAt_f_snd x Y_k)).gradient]

/-- Pullback of $\nabla_{\boldsymbol{B}} \tilde g_k(x, 0)$ for a `BilevelSmoothModel`. -/
theorem BilevelSmoothModel.gradY_projectedObj_g_zero
    (M : BilevelSmoothModel X (MatrixBlockSpace m n))
    (Y_k : MatrixBlockSpace m n) (P_k : LayerProjector m r) (x : X) :
    gradY (projectedObj (fun x' y' ↦ M.g (x', y')) Y_k P_k) x 0 =
      projCompress P_k (M.gradGY x Y_k) := by
  rw [gradY_projectedObj_zero _ _ _ _ (M.hasFDerivAt_g_snd x Y_k).differentiableAt, gradY_def,
    (hasGradientAt_iff_hasFDerivAt.mpr (M.hasFDerivAt_g_snd x Y_k)).gradient]

/-- Pullback of $\nabla^2_{\boldsymbol{B}\boldsymbol{B}} \tilde g_k(x, 0)$ to `detProjHess`. -/
theorem BilevelSmoothModel.hessYY_projectedObj_g_zero
    (M : BilevelSmoothModel X (MatrixBlockSpace m n))
    (Y_k : MatrixBlockSpace m n) (P_k : LayerProjector m r) (x : X) :
    hessYY (projectedObj (fun x' y' ↦ M.g (x', y')) Y_k P_k) x 0 =
      detProjHess P_k (M.hessGYY x Y_k) := by
  have hgrad : (fun y' ↦ gradY (fun x' y'' ↦ M.g (x', y'')) x y') = M.gradGY x :=
    funext fun y' ↦ (hasGradientAt_iff_hasFDerivAt.mpr (M.hasFDerivAt_g_snd x y')).gradient
  rw [hessYY_projectedObj_zero _ _ _ _ (fun y' ↦ (M.hasFDerivAt_g_snd x y').differentiableAt)
    (by rw [hgrad]; exact (M.hasFDerivAt_gradGY x Y_k).differentiableAt)]
  rw [hessYY_def, hgrad, (M.hasFDerivAt_gradGY x Y_k).fderiv]; rfl

end ProjectedModelBridges

/-! ### 3. Multilayer Dimension & Variance Constants and Rank-Independent Base Bounds -/

section VarianceConstantsAndBounds

/-- Worst layerwise full-rank to subspace-rank ratio $\omega_P := \max_\ell (m_\ell / r_\ell)$. -/
@[expose] def maxProjRatio {L : ℕ} [NeZero L] (m r : Fin L → ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun ℓ : Fin L ↦ (m ℓ : ℝ) / (r ℓ : ℝ))
theorem maxProjRatio_def {L : ℕ} [NeZero L] (m r : Fin L → ℕ) :
    maxProjRatio m r =
      Finset.univ.sup' Finset.univ_nonempty (fun ℓ : Fin L ↦ (m ℓ : ℝ) / (r ℓ : ℝ)) := rfl

/-- Total reduced subspace dimension $D_{rn} := \sum_{\ell=1}^L r_\ell n_\ell$. -/
@[expose] def dimSumRN {L : ℕ} (r n : Fin L → ℕ) : ℝ := ∑ ℓ : Fin L, (r ℓ : ℝ) * (n ℓ : ℝ)
theorem dimSumRN_def {L : ℕ} (r n : Fin L → ℕ) :
    dimSumRN r n = ∑ ℓ : Fin L, (r ℓ : ℝ) * (n ℓ : ℝ) := rfl

/-- Maximum single-layer reduced dimension $\eta_{rn} := \max_\ell r_\ell n_\ell$. -/
@[expose] def dimMaxRN {L : ℕ} [NeZero L] (r n : Fin L → ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun ℓ : Fin L ↦ (r ℓ : ℝ) * (n ℓ : ℝ))
theorem dimMaxRN_def {L : ℕ} [NeZero L] (r n : Fin L → ℕ) :
    dimMaxRN r n =
      Finset.univ.sup' Finset.univ_nonempty (fun ℓ : Fin L ↦ (r ℓ : ℝ) * (n ℓ : ℝ)) := rfl

/-- Worst-layer primary bias-correction coefficient $\bar c_A := \max_\ell c_{A,\ell}$. -/
@[expose] def barCorrCoeffA {L : ℕ} [NeZero L] (m r : Fin L → ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun ℓ : Fin L ↦ corrCoeffA (m ℓ) (r ℓ))
theorem barCorrCoeffA_def {L : ℕ} [NeZero L] (m r : Fin L → ℕ) :
    barCorrCoeffA m r =
      Finset.univ.sup' Finset.univ_nonempty (fun ℓ : Fin L ↦ corrCoeffA (m ℓ) (r ℓ)) := rfl

/-- Worst-layer transpose-nuisance bias-correction coefficient $\bar c_B := \max_\ell c_{B,\ell}$.
-/
@[expose] def barCorrCoeffB {L : ℕ} [NeZero L] (m r : Fin L → ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun ℓ : Fin L ↦ corrCoeffB (m ℓ) (r ℓ))
theorem barCorrCoeffB_def {L : ℕ} [NeZero L] (m r : Fin L → ℕ) :
    barCorrCoeffB m r =
      Finset.univ.sup' Finset.univ_nonempty (fun ℓ : Fin L ↦ corrCoeffB (m ℓ) (r ℓ)) := rfl

/-- Worst-layer trace-nuisance bias-correction coefficient $\bar c_C := \max_\ell c_{C,\ell}$. -/
@[expose] def barCorrCoeffC {L : ℕ} [NeZero L] (m r : Fin L → ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun ℓ : Fin L ↦ corrCoeffC (m ℓ) (r ℓ))
theorem barCorrCoeffC_def {L : ℕ} [NeZero L] (m r : Fin L → ℕ) :
    barCorrCoeffC m r =
      Finset.univ.sup' Finset.univ_nonempty (fun ℓ : Fin L ↦ corrCoeffC (m ℓ) (r ℓ)) := rfl

theorem div_le_maxProjRatio {L : ℕ} [NeZero L] (m r : Fin L → ℕ) (ℓ : Fin L) :
    (m ℓ : ℝ) / (r ℓ : ℝ) ≤ maxProjRatio m r :=
  Finset.le_sup' (fun i : Fin L ↦ (m i : ℝ) / (r i : ℝ)) (Finset.mem_univ ℓ)

theorem one_le_maxProjRatio {L : ℕ} [NeZero L] {m r : Fin L → ℕ}
    (hr0 : ∀ ℓ, 0 < r ℓ) (hr : ∀ ℓ, r ℓ ≤ m ℓ) : 1 ≤ maxProjRatio m r :=
  ((one_le_div (Nat.cast_pos.mpr (hr0 0))).mpr (Nat.cast_le.mpr (hr 0))).trans
    (div_le_maxProjRatio m r 0)

theorem maxProjRatio_pos {L : ℕ} [NeZero L] {m r : Fin L → ℕ}
    (hr0 : ∀ ℓ, 0 < r ℓ) (hr : ∀ ℓ, r ℓ ≤ m ℓ) : 0 < maxProjRatio m r :=
  zero_lt_one.trans_le (one_le_maxProjRatio hr0 hr)

theorem maxProjRatio_eq_projRatio {L : ℕ} [NeZero L] {m r : Fin L → ℕ}
    (hr0 : ∀ ℓ, 0 < r ℓ) (hr : ∀ ℓ, r ℓ ≤ m ℓ) : maxProjRatio m r = projRatio m r :=
  (projRatio_eq_sup' m r Finset.univ_nonempty fun ℓ ↦ ⟨hr0 ℓ, hr ℓ⟩).symm

theorem projRatio_le_maxProjRatio {L : ℕ} [NeZero L] {m r : Fin L → ℕ}
    (hr0 : ∀ ℓ, 0 < r ℓ) (hr : ∀ ℓ, r ℓ ≤ m ℓ) : projRatio m r ≤ maxProjRatio m r :=
  (maxProjRatio_eq_projRatio hr0 hr).symm.le

theorem maxProjRatio_self {L : ℕ} [NeZero L] {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) :
    maxProjRatio m m = 1 := by
  apply le_antisymm
  · refine Finset.sup'_le Finset.univ_nonempty _ fun ℓ _ ↦ ?_
    rw [div_self (Nat.cast_ne_zero.mpr (hm ℓ).ne')]
  · exact one_le_maxProjRatio hm fun _ ↦ le_rfl

theorem maxProjRatio_eq_one_of_eq {L : ℕ} [NeZero L] {m r : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) (hrm : r = m) : maxProjRatio m r = 1 := by
  subst hrm; exact maxProjRatio_self hm

theorem dimSumRN_nonneg {L : ℕ} (r n : Fin L → ℕ) : 0 ≤ dimSumRN r n :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

theorem mul_le_dimMaxRN {L : ℕ} [NeZero L] (r n : Fin L → ℕ) (ℓ : Fin L) :
    (r ℓ : ℝ) * (n ℓ : ℝ) ≤ dimMaxRN r n :=
  Finset.le_sup' (fun i : Fin L ↦ (r i : ℝ) * (n i : ℝ)) (Finset.mem_univ ℓ)

theorem dimMaxRN_nonneg {L : ℕ} [NeZero L] (r n : Fin L → ℕ) : 0 ≤ dimMaxRN r n :=
  (by positivity : (0 : ℝ) ≤ (r 0 : ℝ) * (n 0 : ℝ)).trans (mul_le_dimMaxRN r n 0)

theorem dimSumRN_mono {L : ℕ} {r m n : Fin L → ℕ} (hr : ∀ ℓ, r ℓ ≤ m ℓ) :
    dimSumRN r n ≤ dimSumRN m n :=
  Finset.sum_le_sum fun ℓ _ ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr ℓ)) (Nat.cast_nonneg _)

theorem dimMaxRN_mono {L : ℕ} [NeZero L] {r m n : Fin L → ℕ} (hr : ∀ ℓ, r ℓ ≤ m ℓ) :
    dimMaxRN r n ≤ dimMaxRN m n :=
  Finset.sup'_le Finset.univ_nonempty _ fun ℓ _ ↦
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr ℓ)) (Nat.cast_nonneg _)).trans
      (mul_le_dimMaxRN m n ℓ)

theorem corrCoeffA_le_barCorrCoeffA {L : ℕ} [NeZero L] (m r : Fin L → ℕ) (ℓ : Fin L) :
    corrCoeffA (m ℓ) (r ℓ) ≤ barCorrCoeffA m r :=
  Finset.le_sup' (fun i : Fin L ↦ corrCoeffA (m i) (r i)) (Finset.mem_univ ℓ)

theorem corrCoeffB_le_barCorrCoeffB {L : ℕ} [NeZero L] (m r : Fin L → ℕ) (ℓ : Fin L) :
    corrCoeffB (m ℓ) (r ℓ) ≤ barCorrCoeffB m r :=
  Finset.le_sup' (fun i : Fin L ↦ corrCoeffB (m i) (r i)) (Finset.mem_univ ℓ)

theorem corrCoeffC_le_barCorrCoeffC {L : ℕ} [NeZero L] (m r : Fin L → ℕ) (ℓ : Fin L) :
    corrCoeffC (m ℓ) (r ℓ) ≤ barCorrCoeffC m r :=
  Finset.le_sup' (fun i : Fin L ↦ corrCoeffC (m i) (r i)) (Finset.mem_univ ℓ)

theorem barCorrCoeffA_nonneg {L : ℕ} [NeZero L] {m r : Fin L → ℕ}
    (hr2 : ∀ ℓ, 2 ≤ r ℓ) (hr : ∀ ℓ, r ℓ ≤ m ℓ) : 0 ≤ barCorrCoeffA m r :=
  (corrCoeffA_pos (hr2 0) (hr 0)).le.trans (corrCoeffA_le_barCorrCoeffA m r 0)

theorem barCorrCoeffB_nonneg {L : ℕ} [NeZero L] {m r : Fin L → ℕ}
    (hr2 : ∀ ℓ, 2 ≤ r ℓ) (hr : ∀ ℓ, r ℓ ≤ m ℓ) : 0 ≤ barCorrCoeffB m r :=
  (corrCoeffB_nonneg (hr2 0) (hr 0)).trans (corrCoeffB_le_barCorrCoeffB m r 0)

theorem barCorrCoeffC_nonneg {L : ℕ} [NeZero L] {m r : Fin L → ℕ}
    (hr2 : ∀ ℓ, 2 ≤ r ℓ) (hr : ∀ ℓ, r ℓ ≤ m ℓ) : 0 ≤ barCorrCoeffC m r :=
  (corrCoeffC_nonneg (hr2 0) (hr 0)).trans (corrCoeffC_le_barCorrCoeffC m r 0)

theorem barCorrCoeffA_le_three {L : ℕ} [NeZero L] {m r : Fin L → ℕ}
    (hr2 : ∀ ℓ, 2 ≤ r ℓ) (hr : ∀ ℓ, r ℓ ≤ m ℓ) : barCorrCoeffA m r ≤ 3 :=
  Finset.sup'_le Finset.univ_nonempty _ fun ℓ _ ↦ corrCoeffA_le_three (hr2 ℓ) (hr ℓ)

theorem barCorrCoeffB_le_one {L : ℕ} [NeZero L] {m r : Fin L → ℕ}
    (hr2 : ∀ ℓ, 2 ≤ r ℓ) (hr : ∀ ℓ, r ℓ ≤ m ℓ) : barCorrCoeffB m r ≤ 1 :=
  Finset.sup'_le Finset.univ_nonempty _ fun ℓ _ ↦ corrCoeffB_le_one (hr2 ℓ) (hr ℓ)

theorem barCorrCoeffC_le_half {L : ℕ} [NeZero L] {m r : Fin L → ℕ}
    (hr2 : ∀ ℓ, 2 ≤ r ℓ) (hr : ∀ ℓ, r ℓ ≤ m ℓ) : barCorrCoeffC m r ≤ 1 / 2 :=
  Finset.sup'_le Finset.univ_nonempty _ fun ℓ _ ↦ corrCoeffC_le_half (hr2 ℓ) (hr ℓ)

/-- Masked HVP variance coefficient
$\Lambda_A := 2 \omega_P (\tilde\sigma_{g,2}^2 + \omega_P^2 L_{g,1}^2)$. -/
@[expose] def LambdaA (ω_P σ_g2 L_g1 : ℝ) : ℝ := 2 * ω_P * (σ_g2 ^ 2 + ω_P ^ 2 * L_g1 ^ 2)
theorem LambdaA_def (ω_P σ_g2 L_g1 : ℝ) :
    LambdaA ω_P σ_g2 L_g1 = 2 * ω_P * (σ_g2 ^ 2 + ω_P ^ 2 * L_g1 ^ 2) := rfl

/-- Transpose-nuisance probe variance coefficient
$\Lambda_B := 2 \omega_P \eta_{rn} D_{rn} (\tilde\sigma_{g,2}^2 + \omega_P^2 L_{g,1}^2)$. -/
@[expose] def LambdaB (ω_P η_rn D_rn σ_g2 L_g1 : ℝ) : ℝ :=
  2 * ω_P * η_rn * D_rn * (σ_g2 ^ 2 + ω_P ^ 2 * L_g1 ^ 2)
theorem LambdaB_def (ω_P η_rn D_rn σ_g2 L_g1 : ℝ) :
    LambdaB ω_P η_rn D_rn σ_g2 L_g1 =
      2 * ω_P * η_rn * D_rn * (σ_g2 ^ 2 + ω_P ^ 2 * L_g1 ^ 2) := rfl

/-- Trace-nuisance probe variance coefficient
$\Lambda_C := 2 \eta_{rn} D_{rn} (\tilde\sigma_{g,2}^2 + \omega_P^2 L_{g,1}^2)$. -/
@[expose] def LambdaC (ω_P η_rn D_rn σ_g2 L_g1 : ℝ) : ℝ :=
  2 * η_rn * D_rn * (σ_g2 ^ 2 + ω_P ^ 2 * L_g1 ^ 2)
theorem LambdaC_def (ω_P η_rn D_rn σ_g2 L_g1 : ℝ) :
    LambdaC ω_P η_rn D_rn σ_g2 L_g1 =
      2 * η_rn * D_rn * (σ_g2 ^ 2 + ω_P ^ 2 * L_g1 ^ 2) := rfl

/-- Multilayer corrected-HVP variance coefficient
$\Lambda_H := L ((1 + 3 \bar c_A^2) \Lambda_A + 3 \bar c_B^2 \Lambda_B + 3 \bar c_C^2 \Lambda_C)$.
-/
@[expose] def LambdaH (L : ℕ) (cA cB cC Λ_A Λ_B Λ_C : ℝ) : ℝ :=
  (L : ℝ) * ((1 + 3 * cA ^ 2) * Λ_A + 3 * cB ^ 2 * Λ_B + 3 * cC ^ 2 * Λ_C)
theorem LambdaH_def (L : ℕ) (cA cB cC Λ_A Λ_B Λ_C : ℝ) :
    LambdaH L cA cB cC Λ_A Λ_B Λ_C =
      (L : ℝ) * ((1 + 3 * cA ^ 2) * Λ_A + 3 * cB ^ 2 * Λ_B + 3 * cC ^ 2 * Λ_C) := rfl

/-- Squared auxiliary baseline variance
$\sigma_{S,0}^2 := 2\omega_P\tilde\sigma_{f,2}^2 + 4(\omega_P-1)L_{f,0}^2$. -/
@[expose] def sigmaS0Sq (ω_P σ_f2 L_f0 : ℝ) : ℝ := 2 * ω_P * σ_f2 ^ 2 + 4 * (ω_P - 1) * L_f0 ^ 2
theorem sigmaS0Sq_def (ω_P σ_f2 L_f0 : ℝ) :
    sigmaS0Sq ω_P σ_f2 L_f0 = 2 * ω_P * σ_f2 ^ 2 + 4 * (ω_P - 1) * L_f0 ^ 2 := rfl

/-- Auxiliary baseline noise parameter $\sigma_{S,0} := \sqrt{\sigma_{S,0}^2}$. -/
@[expose] def sigmaS0 (ω_P σ_f2 L_f0 : ℝ) : ℝ := Real.sqrt (sigmaS0Sq ω_P σ_f2 L_f0)
theorem sigmaS0_def (ω_P σ_f2 L_f0 : ℝ) :
    sigmaS0 ω_P σ_f2 L_f0 = Real.sqrt (sigmaS0Sq ω_P σ_f2 L_f0) := rfl

/-- Squared auxiliary lower-tracking noise coefficient
$\sigma_{S,2}^2 := 4 (\omega_P - 1) L_{f,1}^2$. -/
@[expose] def sigmaS2Sq (ω_P L_f1 : ℝ) : ℝ := 4 * (ω_P - 1) * L_f1 ^ 2
theorem sigmaS2Sq_def (ω_P L_f1 : ℝ) : sigmaS2Sq ω_P L_f1 = 4 * (ω_P - 1) * L_f1 ^ 2 := rfl

/-- Auxiliary lower-tracking noise parameter $\sigma_{S,2} := 2 \sqrt{\omega_P - 1}\, L_{f,1}$. -/
@[expose] def sigmaS2 (ω_P L_f1 : ℝ) : ℝ := 2 * Real.sqrt (ω_P - 1) * L_f1
theorem sigmaS2_def (ω_P L_f1 : ℝ) : sigmaS2 ω_P L_f1 = 2 * Real.sqrt (ω_P - 1) * L_f1 := rfl

/-- Auxiliary $Z$-norm variance coefficient $\Lambda_S := 2 \Lambda_H$. -/
@[expose] def LambdaS (Λ_H : ℝ) : ℝ := 2 * Λ_H
theorem LambdaS_def (Λ_H : ℝ) : LambdaS Λ_H = 2 * Λ_H := rfl

theorem LambdaA_nonneg {ω_P : ℝ} (hω : 0 ≤ ω_P) (σ_g2 L_g1 : ℝ) : 0 ≤ LambdaA ω_P σ_g2 L_g1 := by
  rw [LambdaA_def]; positivity

theorem LambdaB_nonneg {ω_P η_rn D_rn : ℝ} (hω : 0 ≤ ω_P) (hη : 0 ≤ η_rn) (hD : 0 ≤ D_rn)
    (σ_g2 L_g1 : ℝ) : 0 ≤ LambdaB ω_P η_rn D_rn σ_g2 L_g1 := by
  rw [LambdaB_def]; positivity

theorem LambdaC_nonneg (ω_P : ℝ) {η_rn D_rn : ℝ} (hη : 0 ≤ η_rn) (hD : 0 ≤ D_rn)
    (σ_g2 L_g1 : ℝ) : 0 ≤ LambdaC ω_P η_rn D_rn σ_g2 L_g1 := by
  rw [LambdaC_def]; positivity

theorem LambdaH_nonneg (L : ℕ) (cA cB cC : ℝ) {Λ_A Λ_B Λ_C : ℝ}
    (hA : 0 ≤ Λ_A) (hB : 0 ≤ Λ_B) (hC : 0 ≤ Λ_C) : 0 ≤ LambdaH L cA cB cC Λ_A Λ_B Λ_C := by
  rw [LambdaH_def]; positivity

theorem LambdaS_nonneg {Λ_H : ℝ} (hH : 0 ≤ Λ_H) : 0 ≤ LambdaS Λ_H := by
  rw [LambdaS_def]; positivity

theorem sigmaS0Sq_nonneg {ω_P : ℝ} (hω : 1 ≤ ω_P) (σ_f2 L_f0 : ℝ) :
    0 ≤ sigmaS0Sq ω_P σ_f2 L_f0 := by
  rw [sigmaS0Sq_def]; have : 0 ≤ ω_P - 1 := sub_nonneg.mpr hω; positivity

theorem sq_sigmaS0 {ω_P : ℝ} (hω : 1 ≤ ω_P) (σ_f2 L_f0 : ℝ) :
    sigmaS0 ω_P σ_f2 L_f0 ^ 2 = sigmaS0Sq ω_P σ_f2 L_f0 :=
  Real.sq_sqrt (sigmaS0Sq_nonneg hω σ_f2 L_f0)

theorem sq_sigmaS2 {ω_P : ℝ} (hω : 1 ≤ ω_P) (L_f1 : ℝ) :
    sigmaS2 ω_P L_f1 ^ 2 = sigmaS2Sq ω_P L_f1 := by
  rw [sigmaS2_def, sigmaS2Sq_def, mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hω)]; ring

/-- Rank-independent ambient base constant for $\Lambda_S$ depending only on
$(L, m, n, \tilde\sigma_{g,2}, L_{g,1})$. -/
@[expose] def LambdaSBase (L : ℕ) [NeZero L] (m n : Fin L → ℕ) (σ_g2 L_g1 : ℝ) : ℝ :=
  (L : ℝ) * (112 + 15 * dimMaxRN m n * dimSumRN m n) * (σ_g2 ^ 2 + L_g1 ^ 2)
theorem LambdaSBase_def (L : ℕ) [NeZero L] (m n : Fin L → ℕ) (σ_g2 L_g1 : ℝ) :
    LambdaSBase L m n σ_g2 L_g1 =
      (L : ℝ) * (112 + 15 * dimMaxRN m n * dimSumRN m n) * (σ_g2 ^ 2 + L_g1 ^ 2) := rfl

/-- Rank-independent ambient base constant
$\sigma_{S,0,\mathrm{base}}^2 := 2 \tilde\sigma_{f,2}^2 + 4 L_{f,0}^2$. -/
@[expose] def sigmaS0SqBase (σ_f2 L_f0 : ℝ) : ℝ := 2 * σ_f2 ^ 2 + 4 * L_f0 ^ 2
theorem sigmaS0SqBase_def (σ_f2 L_f0 : ℝ) :
    sigmaS0SqBase σ_f2 L_f0 = 2 * σ_f2 ^ 2 + 4 * L_f0 ^ 2 := rfl

/-- Rank-independent ambient base constant $\sigma_{S,2,\mathrm{base}}^2 := 4 L_{f,1}^2$. -/
@[expose] def sigmaS2SqBase (L_f1 : ℝ) : ℝ := 4 * L_f1 ^ 2
theorem sigmaS2SqBase_def (L_f1 : ℝ) : sigmaS2SqBase L_f1 = 4 * L_f1 ^ 2 := rfl

theorem LambdaSBase_nonneg (L : ℕ) [NeZero L] (m n : Fin L → ℕ) (σ_g2 L_g1 : ℝ) :
    0 ≤ LambdaSBase L m n σ_g2 L_g1 := by
  rw [LambdaSBase_def]; have := dimMaxRN_nonneg m n; have := dimSumRN_nonneg m n; positivity

theorem LambdaSBase_pos (L : ℕ) [NeZero L] (m n : Fin L → ℕ) (σ_g2 : ℝ) {L_g1 : ℝ}
    (hLg1 : 0 < L_g1) : 0 < LambdaSBase L m n σ_g2 L_g1 := by
  rw [LambdaSBase_def]; have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have := dimMaxRN_nonneg m n; have := dimSumRN_nonneg m n; positivity

theorem sigmaS0_sq_le_base_mul_maxProjRatio {L : ℕ} [NeZero L] {m r : Fin L → ℕ}
    (hr2 : ∀ ℓ, 2 ≤ r ℓ) (hr : ∀ ℓ, r ℓ ≤ m ℓ) (σ_f2 L_f0 : ℝ) :
    sigmaS0 (maxProjRatio m r) σ_f2 L_f0 ^ 2 ≤ sigmaS0SqBase σ_f2 L_f0 * maxProjRatio m r := by
  have hr0 : ∀ ℓ, 0 < r ℓ := fun ℓ ↦ lt_of_lt_of_le (by decide : 0 < 2) (hr2 ℓ)
  rw [sq_sigmaS0 (one_le_maxProjRatio hr0 hr), sigmaS0Sq_def, sigmaS0SqBase_def]
  nlinarith [sq_nonneg L_f0]

theorem sigmaS2_sq_le_base_mul_maxProjRatio {L : ℕ} [NeZero L] {m r : Fin L → ℕ}
    (hr2 : ∀ ℓ, 2 ≤ r ℓ) (hr : ∀ ℓ, r ℓ ≤ m ℓ) {L_f1 : ℝ} (_hLf1 : 0 ≤ L_f1) :
    sigmaS2 (maxProjRatio m r) L_f1 ^ 2 ≤ sigmaS2SqBase L_f1 * maxProjRatio m r := by
  have hr0 : ∀ ℓ, 0 < r ℓ := fun ℓ ↦ lt_of_lt_of_le (by decide : 0 < 2) (hr2 ℓ)
  rw [sq_sigmaS2 (one_le_maxProjRatio hr0 hr), sigmaS2Sq_def, sigmaS2SqBase_def]
  nlinarith [sq_nonneg L_f1]

/-- Rank-independent cubic projection-ratio bound on $\Lambda_S$: for $2 \le r_\ell \le m_\ell$,
$\Lambda_S \le \Lambda_{S,\mathrm{base}}(L, m, n, \tilde\sigma_{g,2}, L_{g,1}) (1 + \omega_P^3)$. -/
theorem LambdaS_le_base_mul_one_add_maxProjRatio_cube {L : ℕ} [NeZero L] {m r n : Fin L → ℕ}
    (hr2 : ∀ ℓ, 2 ≤ r ℓ) (hr : ∀ ℓ, r ℓ ≤ m ℓ) (σ_g2 L_g1 : ℝ) :
    LambdaS (LambdaH L (barCorrCoeffA m r) (barCorrCoeffB m r) (barCorrCoeffC m r)
      (LambdaA (maxProjRatio m r) σ_g2 L_g1)
      (LambdaB (maxProjRatio m r) (dimMaxRN r n) (dimSumRN r n) σ_g2 L_g1)
      (LambdaC (maxProjRatio m r) (dimMaxRN r n) (dimSumRN r n) σ_g2 L_g1)) ≤
    LambdaSBase L m n σ_g2 L_g1 * (1 + maxProjRatio m r ^ 3) := by
  set ω_P := maxProjRatio m r
  have hr0 : ∀ ℓ, 0 < r ℓ := fun ℓ ↦ lt_of_lt_of_le (by decide : 0 < 2) (hr2 ℓ)
  have hω : 1 ≤ ω_P := one_le_maxProjRatio hr0 hr
  have hω2 : ω_P ≤ ω_P ^ 2 := by nlinarith
  have hω3 : ω_P ^ 2 ≤ ω_P ^ 3 := by nlinarith
  have hcA_nn := barCorrCoeffA_nonneg hr2 hr
  have hcB_nn := barCorrCoeffB_nonneg hr2 hr
  have hcC_nn := barCorrCoeffC_nonneg hr2 hr
  have hcA := barCorrCoeffA_le_three hr2 hr
  have hcB := barCorrCoeffB_le_one hr2 hr
  have hcC := barCorrCoeffC_le_half hr2 hr
  have hcA_sq : 1 + 3 * barCorrCoeffA m r ^ 2 ≤ 28 := by nlinarith
  have hcB_sq : 3 * barCorrCoeffB m r ^ 2 ≤ 3 := by nlinarith
  have hcC_sq : 3 * barCorrCoeffC m r ^ 2 ≤ 3 / 4 := by nlinarith
  have hdim_prod : dimMaxRN r n * dimSumRN r n ≤ dimMaxRN m n * dimSumRN m n :=
    mul_le_mul (dimMaxRN_mono hr) (dimSumRN_mono hr) (dimSumRN_nonneg r n) (dimMaxRN_nonneg m n)
  have hdim_nn := mul_nonneg (dimMaxRN_nonneg r n) (dimSumRN_nonneg r n)
  have hdim_m_nn := mul_nonneg (dimMaxRN_nonneg m n) (dimSumRN_nonneg m n)
  have hquad1 : ω_P * (σ_g2 ^ 2 + ω_P ^ 2 * L_g1 ^ 2) ≤
      (σ_g2 ^ 2 + L_g1 ^ 2) * (1 + ω_P ^ 3) := by nlinarith [sq_nonneg σ_g2, sq_nonneg L_g1]
  have hquad2 : σ_g2 ^ 2 + ω_P ^ 2 * L_g1 ^ 2 ≤
      (σ_g2 ^ 2 + L_g1 ^ 2) * (1 + ω_P ^ 3) := by nlinarith [sq_nonneg σ_g2, sq_nonneg L_g1]
  have hA : LambdaA ω_P σ_g2 L_g1 ≤ 2 * (σ_g2 ^ 2 + L_g1 ^ 2) * (1 + ω_P ^ 3) := by
    rw [LambdaA_def]; linarith
  have hB : LambdaB ω_P (dimMaxRN r n) (dimSumRN r n) σ_g2 L_g1 ≤
      2 * (dimMaxRN m n * dimSumRN m n) * (σ_g2 ^ 2 + L_g1 ^ 2) * (1 + ω_P ^ 3) := by
    rw [LambdaB_def]
    calc 2 * ω_P * dimMaxRN r n * dimSumRN r n * (σ_g2 ^ 2 + ω_P ^ 2 * L_g1 ^ 2)
        = 2 * (dimMaxRN r n * dimSumRN r n) * (ω_P * (σ_g2 ^ 2 + ω_P ^ 2 * L_g1 ^ 2)) := by ring
      _ ≤ 2 * (dimMaxRN m n * dimSumRN m n) * ((σ_g2 ^ 2 + L_g1 ^ 2) * (1 + ω_P ^ 3)) :=
          mul_le_mul (by linarith) hquad1 (by positivity) (by positivity)
      _ = 2 * (dimMaxRN m n * dimSumRN m n) * (σ_g2 ^ 2 + L_g1 ^ 2) * (1 + ω_P ^ 3) := by ring
  have hC : LambdaC ω_P (dimMaxRN r n) (dimSumRN r n) σ_g2 L_g1 ≤
      2 * (dimMaxRN m n * dimSumRN m n) * (σ_g2 ^ 2 + L_g1 ^ 2) * (1 + ω_P ^ 3) := by
    rw [LambdaC_def]
    calc 2 * dimMaxRN r n * dimSumRN r n * (σ_g2 ^ 2 + ω_P ^ 2 * L_g1 ^ 2)
        = 2 * (dimMaxRN r n * dimSumRN r n) * (σ_g2 ^ 2 + ω_P ^ 2 * L_g1 ^ 2) := by ring
      _ ≤ 2 * (dimMaxRN m n * dimSumRN m n) * ((σ_g2 ^ 2 + L_g1 ^ 2) * (1 + ω_P ^ 3)) :=
          mul_le_mul (by linarith) hquad2 (by positivity) (by positivity)
      _ = 2 * (dimMaxRN m n * dimSumRN m n) * (σ_g2 ^ 2 + L_g1 ^ 2) * (1 + ω_P ^ 3) := by ring
  have h1 := mul_le_mul hcA_sq hA (LambdaA_nonneg (zero_le_one.trans hω) σ_g2 L_g1) (by positivity)
  have h2 := mul_le_mul hcB_sq hB (LambdaB_nonneg (zero_le_one.trans hω) (dimMaxRN_nonneg r n)
    (dimSumRN_nonneg r n) σ_g2 L_g1) (by positivity)
  have h3 := mul_le_mul hcC_sq hC (LambdaC_nonneg ω_P (dimMaxRN_nonneg r n)
    (dimSumRN_nonneg r n) σ_g2 L_g1) (by positivity)
  have hsum : (1 + 3 * barCorrCoeffA m r ^ 2) * LambdaA ω_P σ_g2 L_g1 +
      3 * barCorrCoeffB m r ^ 2 * LambdaB ω_P (dimMaxRN r n) (dimSumRN r n) σ_g2 L_g1 +
      3 * barCorrCoeffC m r ^ 2 * LambdaC ω_P (dimMaxRN r n) (dimSumRN r n) σ_g2 L_g1 ≤
      (56 + (15 / 2 : ℝ) * (dimMaxRN m n * dimSumRN m n)) *
        (σ_g2 ^ 2 + L_g1 ^ 2) * (1 + ω_P ^ 3) := by linarith
  rw [LambdaS_def, LambdaH_def, LambdaSBase_def]
  calc 2 * ((L : ℝ) * ((1 + 3 * barCorrCoeffA m r ^ 2) * LambdaA ω_P σ_g2 L_g1 +
          3 * barCorrCoeffB m r ^ 2 * LambdaB ω_P (dimMaxRN r n) (dimSumRN r n) σ_g2 L_g1 +
          3 * barCorrCoeffC m r ^ 2 * LambdaC ω_P (dimMaxRN r n) (dimSumRN r n) σ_g2 L_g1))
      ≤ 2 * ((L : ℝ) * ((56 + (15 / 2 : ℝ) * (dimMaxRN m n * dimSumRN m n)) *
          (σ_g2 ^ 2 + L_g1 ^ 2) * (1 + ω_P ^ 3))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg L)) zero_le_two
    _ = (L : ℝ) * (112 + 15 * dimMaxRN m n * dimSumRN m n) *
          (σ_g2 ^ 2 + L_g1 ^ 2) * (1 + ω_P ^ 3) := by ring

end VarianceConstantsAndBounds

/-! ### 4. Subspace Operator Bounds and Conditional-Expectation Helpers -/

section OracleMomentHelpers

private lemma matrix_inner_eq_trace_aux {p q : ℕ} (A B : Matrix (Fin p) (Fin q) ℝ) :
    ⟪A, B⟫ = (Aᵀ * B).trace := by
  simpa using Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma norm_sq_transpose_scaledHaarProj_mul_le {m₀ r₀ n₀ : ℕ} (hr : r₀ ≤ m₀)
    (O : Matrix.orthogonalGroup (Fin m₀) ℝ) (Z : Matrix (Fin m₀) (Fin n₀) ℝ) :
    ‖(scaledHaarProj hr O)ᵀ * Z‖ ^ 2 ≤ ((m₀ : ℝ) / (r₀ : ℝ)) * ‖Z‖ ^ 2 := by
  have hscale : (scaledHaarProj hr O)ᵀ * Z =
      Real.sqrt ((m₀ : ℝ) / (r₀ : ℝ)) • ((Matrix.stiefelProj hr O)ᵀ * Z) := by
    rw [scaledHaarProj_def, Matrix.transpose_smul, Matrix.smul_mul]
  rw [hscale, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set Q₀ := unscaledLiftedHaarProj hr O
  have h1 : ‖(Matrix.stiefelProj hr O)ᵀ * Z‖ ^ 2 = (Zᵀ * Q₀ * Z).trace := by
    rw [← real_inner_self_eq_norm_sq, matrix_inner_eq_trace_aux]
    simp [Q₀, unscaledLiftedHaarProj_def, Matrix.transpose_mul, Matrix.mul_assoc]
  have h2 : ‖Q₀ * Z‖ ^ 2 = (Zᵀ * Q₀ * Z).trace := by
    rw [← real_inner_self_eq_norm_sq, matrix_inner_eq_trace_aux]
    have hQ : (Q₀ * Z)ᵀ * (Q₀ * Z) = Zᵀ * (Q₀ᵀ * Q₀) * Z := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hQ, transpose_unscaledLiftedHaarProj, unscaledLiftedHaarProj_mul_self]
  have horth : ⟪Q₀ * Z, Z - Q₀ * Z⟫ = 0 := by
    rw [matrix_inner_eq_trace_aux]
    have hQ : (Q₀ * Z)ᵀ * (Z - Q₀ * Z) = Zᵀ * Q₀ᵀ * Z - Zᵀ * (Q₀ᵀ * Q₀) * Z := by
      simp only [Matrix.transpose_mul, Matrix.mul_sub, Matrix.mul_assoc]
    rw [hQ, transpose_unscaledLiftedHaarProj, unscaledLiftedHaarProj_mul_self, sub_self,
      Matrix.trace_zero]
  have hpyth : ‖Z‖ ^ 2 = ‖Q₀ * Z‖ ^ 2 + ‖Z - Q₀ * Z‖ ^ 2 := by
    calc ‖Z‖ ^ 2 = ‖Q₀ * Z + (Z - Q₀ * Z)‖ ^ 2 := by abel_nf
      _ = ‖Q₀ * Z‖ ^ 2 + 2 * ⟪Q₀ * Z, Z - Q₀ * Z⟫ + ‖Z - Q₀ * Z‖ ^ 2 := norm_add_sq_real _ _
      _ = ‖Q₀ * Z‖ ^ 2 + ‖Z - Q₀ * Z‖ ^ 2 := by rw [horth]; ring
  linarith [sq_nonneg ‖Z - Q₀ * Z‖]

/-- Pointwise multilayer compression bound
$\|\boldsymbol{P}^\top \boldsymbol{Z}\|^2 \le \omega_P \|\boldsymbol{Z}\|^2$. -/
theorem norm_sq_projCompress_scaledHaarProj_le {L : ℕ} {m r n : Fin L → ℕ} (hr : ∀ ℓ, r ℓ ≤ m ℓ)
    (O : ∀ ℓ : Fin L, Matrix.orthogonalGroup (Fin (m ℓ)) ℝ) (Z : MatrixBlockSpace m n) :
    ‖projCompress (scaledHaarLayerProj hr O) Z‖ ^ 2 ≤ projRatio m r * ‖Z‖ ^ 2 := by
  rw [matrixBlockSpace_norm_sq, matrixBlockSpace_norm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  rw [projCompress_apply, scaledHaarLayerProj_apply]
  exact (norm_sq_transpose_scaledHaarProj_mul_le (hr ℓ) (O ℓ) (Z ℓ)).trans
    (mul_le_mul_of_nonneg_right (div_le_projRatio m r ℓ) (sq_nonneg _))

/-- Pointwise squared-norm bound on `detProjHess`: if $\|H[U]\| \le L_H \|U\|$ for all $U$, then
$\|\bar{\mathcal{H}}[W]\|^2 \le \omega_P^2 L_H^2 \|W\|^2$. -/
theorem norm_detProjHess_apply_sq_le {L : ℕ} {m r n : Fin L → ℕ} (hr : ∀ ℓ, r ℓ ≤ m ℓ)
    (O : ∀ ℓ : Fin L, Matrix.orthogonalGroup (Fin (m ℓ)) ℝ)
    (H : MatrixBlockSpace m n →L[ℝ] MatrixBlockSpace m n) {L_H : ℝ} (_hLH : 0 ≤ L_H)
    (hH : ∀ U : MatrixBlockSpace m n, ‖H U‖ ≤ L_H * ‖U‖) (W : MatrixBlockSpace r n) :
    ‖detProjHess (scaledHaarLayerProj hr O) H W‖ ^ 2 ≤
      projRatio m r ^ 2 * L_H ^ 2 * ‖W‖ ^ 2 := by
  have hω : 0 ≤ projRatio m r := (projRatio_pos m r).le
  have hHU : ‖H (projLift (scaledHaarLayerProj hr O) W)‖ ^ 2 ≤
      L_H ^ 2 * ‖projLift (scaledHaarLayerProj hr O) W‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (hH (projLift (scaledHaarLayerProj hr O) W)) 2
    linarith [show (L_H * ‖projLift (scaledHaarLayerProj hr O) W‖) ^ 2 =
      L_H ^ 2 * ‖projLift (scaledHaarLayerProj hr O) W‖ ^ 2 by ring]
  calc ‖detProjHess (scaledHaarLayerProj hr O) H W‖ ^ 2
      = ‖projCompress (scaledHaarLayerProj hr O) (H (projLift (scaledHaarLayerProj hr O) W))‖ ^ 2 :=
        rfl
    _ ≤ projRatio m r * ‖H (projLift (scaledHaarLayerProj hr O) W)‖ ^ 2 :=
        norm_sq_projCompress_scaledHaarProj_le hr O _
    _ ≤ projRatio m r * (L_H ^ 2 * (projRatio m r * ‖W‖ ^ 2)) := mul_le_mul_of_nonneg_left
        (hHU.trans (mul_le_mul_of_nonneg_left (norm_sq_projLift_scaledHaarProj_le hr O W)
          (sq_nonneg L_H))) hω
    _ = projRatio m r ^ 2 * L_H ^ 2 * ‖W‖ ^ 2 := by ring

/-- Conditional expectation of $\varphi(Y(\omega), Z(\omega))$ given $\mathcal{G}$ when $Y$ is
$\mathcal{G}$-strongly measurable, $Z$ is independent of $\mathcal{G}$ with law $\nu$, and
$\varphi$ is continuous and $P$-integrable. -/
theorem condExp_comp_indep_eq_integral
    {Ω α β E : Type*} {𝒢 mΩ : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P]
    [TopologicalSpace α] [TopologicalSpace.PseudoMetrizableSpace α] [SecondCountableTopology α]
    [TopologicalSpace β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β]
    {ν : Measure β} [IsProbabilityMeasure ν]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Y : Ω → α} {Z : Ω → β} {φ : α × β → E}
    (hY : StronglyMeasurable[𝒢] Y) (hZ : Measurable Z)
    (hindep : Indep 𝒢 (MeasurableSpace.comap Z inferInstance) P)
    (hlaw : P.map Z = ν) (hφ : Continuous φ) (hint : Integrable (fun ω ↦ φ (Y ω, Z ω)) P) :
    P[fun ω ↦ φ (Y ω, Z ω) | 𝒢] =ᵐ[P] fun ω ↦ ∫ z, φ (Y ω, z) ∂ν := by
  let _ : MeasurableSpace α := borel α
  have : BorelSpace α := ⟨rfl⟩
  have hY_meas : Measurable[𝒢] Y := hY.measurable
  have hY_mΩ : Measurable Y := hY_meas.mono h𝒢 le_rfl
  have hφ_sm : StronglyMeasurable φ := hφ.stronglyMeasurable
  have hg_sm : StronglyMeasurable (fun y : α ↦ ∫ z, φ (y, z) ∂ν) := hφ_sm.integral_prod_right'
  have hYZ : IndepFun Y Z P := indep_of_indep_of_le_left hindep hY_meas.comap_le
  have hmapYZ : P.map (fun ω ↦ (Y ω, Z ω)) = (P.map Y).prod ν := by
    rw [hYZ.map_prod_eq_prod_map_map hY_mΩ.aemeasurable hZ.aemeasurable, hlaw]
  have hint_prod : Integrable φ ((P.map Y).prod ν) := by
    rw [← hmapYZ]
    exact (integrable_map_measure hφ_sm.aestronglyMeasurable
      (hY_mΩ.prodMk hZ).aemeasurable).mpr hint
  have hgY_int : Integrable (fun ω ↦ ∫ z, φ (Y ω, z) ∂ν) P :=
    (integrable_map_measure hg_sm.aestronglyMeasurable hY_mΩ.aemeasurable).mp
      hint_prod.integral_prod_left
  refine (ae_eq_condExp_of_forall_setIntegral_eq h𝒢 hint
    (fun _ _ _ ↦ hgY_int.integrableOn) (fun s hs _ ↦ ?_)
    (hg_sm.comp_measurable hY_meas).aestronglyMeasurable).symm
  let ind : Ω → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
  let W : Ω → ℝ × α := fun ω ↦ (ind ω, Y ω)
  let ψ : (ℝ × α) × β → E := fun p ↦ p.1.1 • φ (p.1.2, p.2)
  have hW_meas : Measurable[𝒢] W := (measurable_const.indicator hs).prodMk hY_meas
  have hW_mΩ : Measurable W := hW_meas.mono h𝒢 le_rfl
  have hWZ : IndepFun W Z P := indep_of_indep_of_le_left hindep hW_meas.comap_le
  have hmapWZ : P.map (fun ω ↦ (W ω, Z ω)) = (P.map W).prod ν := by
    rw [hWZ.map_prod_eq_prod_map_map hW_mΩ.aemeasurable hZ.aemeasurable, hlaw]
  have hψ_cont : Continuous ψ :=
    (continuous_fst.comp continuous_fst).smul
      (hφ.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hψ_eq : (fun ω ↦ ψ (W ω, Z ω)) = s.indicator (fun ω ↦ φ (Y ω, Z ω)) := by
    ext ω; by_cases hω : ω ∈ s <;> simp [ψ, W, ind, hω]
  have hint_ψ : Integrable ψ ((P.map W).prod ν) := by
    rw [← hmapWZ]
    refine (integrable_map_measure hψ_cont.stronglyMeasurable.aestronglyMeasurable
      (hW_mΩ.prodMk hZ).aemeasurable).mpr ?_
    change Integrable (fun ω ↦ ψ (W ω, Z ω)) P
    rw [hψ_eq]; exact hint.indicator (h𝒢 s hs)
  have h1 : ∫ ω in s, φ (Y ω, Z ω) ∂P = ∫ p, ψ p ∂((P.map W).prod ν) := by
    rw [← integral_indicator (h𝒢 s hs), ← hψ_eq, ← hmapWZ,
      integral_map (hW_mΩ.prodMk hZ).aemeasurable hψ_cont.stronglyMeasurable.aestronglyMeasurable]
  have h2 : ∫ p, ψ p ∂((P.map W).prod ν) = ∫ w, w.1 • (∫ z, φ (w.2, z) ∂ν) ∂(P.map W) := by
    rw [integral_prod _ hint_ψ]
    exact integral_congr_ae (Eventually.of_forall fun w ↦ integral_smul w.1 _)
  have h3 : ∫ w, w.1 • (∫ z, φ (w.2, z) ∂ν) ∂(P.map W) =
      ∫ ω in s, (∫ z, φ (Y ω, z) ∂ν) ∂P := by
    let G : ℝ × α → E := fun w ↦ w.1 • ∫ z, φ (w.2, z) ∂ν
    have hm1 : Measurable (Prod.fst : ℝ × α → ℝ) := measurable_fst
    have hm2 : Measurable (Prod.snd : ℝ × α → α) := measurable_snd
    have hsm : StronglyMeasurable G := hm1.stronglyMeasurable.smul (hg_sm.comp_measurable hm2)
    rw [integral_map hW_mΩ.aemeasurable hsm.aestronglyMeasurable, ← integral_indicator (h𝒢 s hs)]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ s <;> simp [G, W, ind, hω]
  exact (h3.symm.trans h2.symm).trans h1.symm

/-- Conditional Pythagorean identity for $Z = X + Y$ a.e. with $X$ $\mathcal{G}$-measurable and
$\mathbb{E}[Y \mid \mathcal{G}] = 0$ a.e. -/
theorem condExp_norm_add_sq_ae_eq_of_condExp_zero_sub
    {Ω E : Type*} {𝒢 mΩ : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X Y Z : Ω → E}
    (hX_meas : StronglyMeasurable[𝒢] X) (hX_L2 : MemLp X 2 P)
    (hY_L2 : MemLp Y 2 P) (hY_zero : P[Y | 𝒢] =ᵐ[P] 0) (hZ : Z =ᵐ[P] X + Y) :
    P[fun ω ↦ ‖Z ω‖ ^ 2 | 𝒢] =ᵐ[P] (fun ω ↦ ‖X ω‖ ^ 2) + P[fun ω ↦ ‖Y ω‖ ^ 2 | 𝒢] := by
  let ℱ₀ : Filtration ℕ mΩ :=
    { seq := fun _ ↦ 𝒢, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ h𝒢 }
  exact ProbabilityTheory.condExp_norm_add_sq_ae_eq_of_condExp_zero (μ := P) (ℱ := ℱ₀) (k := 0)
    hX_meas hX_L2 hY_L2 hY_zero hZ

/-- Conditional second-moment contraction around the conditional mean:
$\mathbb{E}[\|X - \mu_X\|^2 \mid \mathcal{G}] \le \mathbb{E}[\|X\|^2 \mid \mathcal{G}]$ a.e. -/
theorem condExp_norm_sub_sq_le
    {Ω E : Type*} {𝒢 mΩ : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X μX : Ω → E} (hX_L2 : MemLp X 2 P) (hμ_meas : StronglyMeasurable[𝒢] μX)
    (hμ_L2 : MemLp μX 2 P) (hzero : P[fun ω ↦ X ω - μX ω | 𝒢] =ᵐ[P] 0) :
    P[fun ω ↦ ‖X ω - μX ω‖ ^ 2 | 𝒢] ≤ᵐ[P] P[fun ω ↦ ‖X ω‖ ^ 2 | 𝒢] := by
  have hpyth := condExp_norm_add_sq_ae_eq_of_condExp_zero_sub h𝒢 hμ_meas hμ_L2
    (hX_L2.sub hμ_L2) hzero (Z := X) (Eventually.of_forall fun ω ↦ by simp)
  filter_upwards [hpyth] with ω hω
  simp only [Pi.add_apply] at hω
  change P[fun ω ↦ ‖(X - μX) ω‖ ^ 2 | 𝒢] ω ≤ P[fun ω ↦ ‖X ω‖ ^ 2 | 𝒢] ω
  linarith [sq_nonneg ‖μX ω‖]

/-- Pull-out integrability and conditional bound for products $u \cdot v$ of nonnegative variables
with $u$ $\mathcal{G}$-measurable and $\mathbb{E}[v \mid \mathcal{G}] \le C$ a.e. -/
theorem integrable_and_condExp_mul_le_of_condExp_le_const
    {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P]
    {u v : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hu_nn : ∀ ω, 0 ≤ u ω) (hu_meas : StronglyMeasurable[𝒢] u) (hu_int : Integrable u P)
    (hv_nn : ∀ ω, 0 ≤ v ω) (hv_int : Integrable v P) (hv_cond : P[v | 𝒢] ≤ᵐ[P] fun _ ↦ C) :
    Integrable (fun ω ↦ u ω * v ω) P ∧ (P[fun ω ↦ u ω * v ω | 𝒢] ≤ᵐ[P] fun ω ↦ C * u ω) := by
  let uN : ℕ → Ω → ℝ := fun N ω ↦ min (u ω) (N : ℝ)
  have huN_nn : ∀ N ω, 0 ≤ uN N ω := fun N ω ↦ le_min (hu_nn ω) (Nat.cast_nonneg N)
  have huN_le : ∀ N ω, uN N ω ≤ u ω := fun N ω ↦ min_le_left _ _
  have huN_meas : ∀ N, StronglyMeasurable[𝒢] (uN N) :=
    fun N ↦ continuous_min.comp_stronglyMeasurable (hu_meas.prodMk stronglyMeasurable_const)
  have huNv_int : ∀ N, Integrable (uN N * v) P := fun N ↦
    hv_int.bdd_mul ((huN_meas N).mono h𝒢).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (huN_nn N ω)]; exact min_le_right _ _)
  have huNv_int_le : ∀ N, ∫ ω, uN N ω * v ω ∂P ≤ C * ∫ ω, u ω ∂P := fun N ↦ by
    have hpull := condExp_mul_of_stronglyMeasurable_left (huN_meas N) (huNv_int N) hv_int
    have hcond_le : P[uN N * v | 𝒢] ≤ᵐ[P] fun ω ↦ C * u ω := by
      filter_upwards [hpull, hv_cond] with ω hp hvc
      simp only [Pi.mul_apply] at hp; rw [hp]
      calc uN N ω * P[v | 𝒢] ω ≤ uN N ω * C := mul_le_mul_of_nonneg_left hvc (huN_nn N ω)
        _ ≤ u ω * C := mul_le_mul_of_nonneg_right (huN_le N ω) hC
        _ = C * u ω := mul_comm _ _
    have hmono := integral_mono_ae integrable_condExp (hu_int.const_mul C) hcond_le
    rw [integral_condExp h𝒢, integral_const_mul] at hmono; exact hmono
  have huv_int : Integrable (u * v) P := by
    refine ⟨((hu_meas.mono h𝒢).aestronglyMeasurable).mul hv_int.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun ω ↦ ‖(u * v) ω‖ₑ) = fun ω ↦ ⨆ N : ℕ, ‖(uN N * v) ω‖ₑ := by
      ext ω; simp only [Pi.mul_apply]
      simp_rw [Real.eNorm_eq_ofReal (mul_nonneg (hu_nn ω) (hv_nn ω)),
        Real.eNorm_eq_ofReal (mul_nonneg (huN_nn _ ω) (hv_nn ω))]
      apply le_antisymm
      · exact le_iSup_of_le (Nat.ceil (u ω)) (by rw [show uN (Nat.ceil (u ω)) ω = u ω from
          min_eq_left (Nat.le_ceil (u ω))])
      · exact iSup_le fun N ↦ ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (huN_le N ω) (hv_nn ω))
    rw [heq, lintegral_iSup' (fun N ↦ (huNv_int N).aestronglyMeasurable.eNorm)
      (Eventually.of_forall fun ω N₁ N₂ hN ↦ by
        simp only [Pi.mul_apply]
        rw [Real.eNorm_eq_ofReal (mul_nonneg (huN_nn N₁ ω) (hv_nn ω)),
          Real.eNorm_eq_ofReal (mul_nonneg (huN_nn N₂ ω) (hv_nn ω))]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (min_le_min_left (u ω) (Nat.cast_le.mpr hN)) (hv_nn ω)))]
    refine lt_of_le_of_lt (iSup_le fun N ↦ ?_) (ENNReal.ofReal_lt_top (r := C * ∫ ω, u ω ∂P))
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (huNv_int N)]
    have hnorm_eq : (∫ ω, ‖(uN N * v) ω‖ ∂P) = ∫ ω, uN N ω * v ω ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦
        Real.norm_of_nonneg (mul_nonneg (huN_nn N ω) (hv_nn ω)))
    rw [hnorm_eq]; exact ENNReal.ofReal_le_ofReal (huNv_int_le N)
  refine ⟨huv_int, ?_⟩
  change P[u * v | 𝒢] ≤ᵐ[P] fun ω ↦ C * u ω
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hu_meas huv_int hv_int, hv_cond]
    with ω hp hvc
  simp only [Pi.mul_apply] at hp; rw [hp, mul_comm C (u ω)]
  exact mul_le_mul_of_nonneg_left hvc (hu_nn ω)

/-- Conditional expectation preserves $L^2(P)$ (`MemLp · 2 P`). -/
theorem memLp_condExp_two {Ω E : Type*} {𝒢 mΩ : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ)
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {u : Ω → E} (hu : MemLp u 2 P) : MemLp (P[u | 𝒢]) 2 P :=
  (Lp.memLp (condExpL2 E ℝ h𝒢 hu.toLp : Lp E 2 P)).ae_eq (hu.condExpL2_ae_eq_condExp h𝒢)

/-- The pointwise inner product of two `MemLp · 2 P` functions is `Integrable`. -/
theorem int_inner_of_memLp_two {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v : Ω → E}
    (hu : MemLp u 2 P) (hv : MemLp v 2 P) : Integrable (fun ω ↦ ⟪u ω, v ω⟫) P :=
  memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hu hv)

private lemma sf_memLp_two {Ω E : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (P : Measure Ω) [IsFiniteMeasure P] [NormedAddCommGroup E] (h : @SimpleFunc Ω m E) :
    MemLp h 2 P := by
  obtain ⟨C, hC⟩ := @SimpleFunc.exists_forall_norm_le _ _ m _ h
  exact (memLp_const C).mono' (h.stronglyMeasurable.mono hm).aestronglyMeasurable
    (Eventually.of_forall hC)

private lemma condExp_inner_simpleFunc_eq
    {Ω E : Type*} {𝒢 m₁ m₂ mΩ : MeasurableSpace Ω} (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    (hindep : ∀ t₁, MeasurableSet[m₁] t₁ → ∀ t₂, MeasurableSet[m₂] t₂ →
      P[(t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) | 𝒢] =ᵐ[P]
        P[t₁.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] * P[t₂.indicator (fun _ ↦ (1 : ℝ)) | 𝒢])
    (f : @SimpleFunc Ω m₁ E) (g : @SimpleFunc Ω m₂ E) :
    P[fun ω ↦ ⟪f ω, g ω⟫ | 𝒢] =ᵐ[P] fun ω ↦ ⟪P[f | 𝒢] ω, P[g | 𝒢] ω⟫ := by
  have hind_smul : ∀ {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (c : E) (t : Set Ω),
      MeasurableSet[m] t → P[t.indicator (Function.const Ω c) | 𝒢] =ᵐ[P]
        fun ω ↦ (P[t.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] ω) • c := by
    intro m hm c t ht
    let Tc : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight c
    have heq : t.indicator (Function.const Ω c) = Tc ∘ t.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases hω : ω ∈ t <;> simp [Tc, hω]
    rw [heq]
    exact (Tc.comp_condExp_comm ((integrable_const (1 : ℝ)).indicator (hm t ht)) (m := 𝒢)).symm
  apply @SimpleFunc.induction _ _ m₁ _
    (fun f ↦ P[fun ω ↦ ⟪f ω, g ω⟫ | 𝒢] =ᵐ[P] fun ω ↦ ⟪P[f | 𝒢] ω, P[g | 𝒢] ω⟫)
    (fun c₁ t₁ ht₁ ↦ ?_) (fun f₁ f₂ _ hf₁ hf₂ ↦ ?_) f
  · simp only [SimpleFunc.const_zero, SimpleFunc.coe_piecewise, SimpleFunc.coe_const,
      FunLike.coe_zero, Set.piecewise_eq_indicator]
    apply @SimpleFunc.induction _ _ m₂ _
      (fun g ↦ P[fun ω ↦ ⟪t₁.indicator (Function.const Ω c₁) ω, g ω⟫ | 𝒢] =ᵐ[P]
        fun ω ↦ ⟪P[t₁.indicator (Function.const Ω c₁) | 𝒢] ω, P[g | 𝒢] ω⟫)
      (fun c₂ t₂ ht₂ ↦ ?_) (fun g₁ g₂ _ hg₁ hg₂ ↦ ?_) g
    · simp only [SimpleFunc.const_zero, SimpleFunc.coe_piecewise, SimpleFunc.coe_const,
        FunLike.coe_zero, Set.piecewise_eq_indicator]
      have hpt : (fun ω ↦ ⟪t₁.indicator (Function.const Ω c₁) ω,
          t₂.indicator (Function.const Ω c₂) ω⟫) =
          ⟪c₁, c₂⟫ • (t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases h1 : ω ∈ t₁ <;> by_cases h2 : ω ∈ t₂ <;> simp [h1, h2]
      rw [hpt]
      filter_upwards [condExp_smul ⟪c₁, c₂⟫ ((t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ))) 𝒢,
        hindep t₁ ht₁ t₂ ht₂, hind_smul hm₁ c₁ t₁ ht₁, hind_smul hm₂ c₂ t₂ ht₂]
        with ω hs hi h1 h2
      simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at hs hi
      rw [hs, hi, h1, h2, real_inner_smul_left, real_inner_smul_right]; ring
    · have hc₁_L2 : MemLp (t₁.indicator (Function.const Ω c₁)) 2 P :=
        (memLp_const c₁).indicator ((hm₁ t₁ ht₁).nullMeasurableSet)
      have hg₁_L2 := sf_memLp_two hm₂ P g₁; have hg₂_L2 := sf_memLp_two hm₂ P g₂
      have hadd : (fun ω ↦ ⟪t₁.indicator (Function.const Ω c₁) ω, (g₁ + g₂) ω⟫) =
          (fun ω ↦ ⟪t₁.indicator (Function.const Ω c₁) ω, g₁ ω⟫) +
            fun ω ↦ ⟪t₁.indicator (Function.const Ω c₁) ω, g₂ ω⟫ := by
        ext ω; simp [inner_add_right]
      rw [hadd]
      filter_upwards [condExp_add (int_inner_of_memLp_two hc₁_L2 hg₁_L2)
          (int_inner_of_memLp_two hc₁_L2 hg₂_L2) 𝒢,
        condExp_add (hg₁_L2.integrable one_le_two) (hg₂_L2.integrable one_le_two) 𝒢, hg₁, hg₂]
        with ω h_in h_g e₁ e₂
      simp only [Pi.add_apply] at h_in h_g
      change P[(fun ω ↦ ⟪t₁.indicator (Function.const Ω c₁) ω, g₁ ω⟫) +
        (fun ω ↦ ⟪t₁.indicator (Function.const Ω c₁) ω, g₂ ω⟫) | 𝒢] ω =
        ⟪P[t₁.indicator (Function.const Ω c₁) | 𝒢] ω, P[⇑g₁ + ⇑g₂ | 𝒢] ω⟫
      rw [h_in, h_g, e₁, e₂, inner_add_right]
  · have hf₁_L2 := sf_memLp_two hm₁ P f₁; have hf₂_L2 := sf_memLp_two hm₁ P f₂
    have hg_L2 := sf_memLp_two hm₂ P g
    have hadd : (fun ω ↦ ⟪(f₁ + f₂) ω, g ω⟫) =
        (fun ω ↦ ⟪f₁ ω, g ω⟫) + fun ω ↦ ⟪f₂ ω, g ω⟫ := by ext ω; simp [inner_add_left]
    rw [hadd]
    filter_upwards [condExp_add (int_inner_of_memLp_two hf₁_L2 hg_L2)
        (int_inner_of_memLp_two hf₂_L2 hg_L2) 𝒢,
      condExp_add (hf₁_L2.integrable one_le_two) (hf₂_L2.integrable one_le_two) 𝒢, hf₁, hf₂]
      with ω h_in h_f e₁ e₂
    simp only [Pi.add_apply] at h_in h_f
    change P[(fun ω ↦ ⟪f₁ ω, g ω⟫) + (fun ω ↦ ⟪f₂ ω, g ω⟫) | 𝒢] ω =
      ⟪P[⇑f₁ + ⇑f₂ | 𝒢] ω, P[g | 𝒢] ω⟫
    rw [h_in, h_f, e₁, e₂, inner_add_left]

private def approxOnZero {Ω E : Type*} (m : MeasurableSpace Ω)
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (u : Ω → E) (hu : Measurable[m] u) (n : ℕ) : @SimpleFunc Ω m E := by
  let _ : MeasurableSpace Ω := m
  exact SimpleFunc.approxOn u hu (Set.range u ∪ {0}) 0 (by simp) n

private lemma tendsto_approxOnZero {Ω E : Type*} (m : MeasurableSpace Ω)
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (u : Ω → E) (hu : Measurable[m] u) (ω : Ω) :
    Tendsto (fun n ↦ approxOnZero m u hu n ω) atTop (𝓝 (u ω)) := by
  let _ : MeasurableSpace Ω := m
  exact SimpleFunc.tendsto_approxOn hu (by simp : (0 : E) ∈ Set.range u ∪ {0})
    (subset_closure (by simp))

private lemma norm_approxOnZero_le_two_mul {Ω E : Type*} (m : MeasurableSpace Ω)
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (u : Ω → E) (hu : Measurable[m] u) (n : ℕ) (ω : Ω) :
    ‖approxOnZero m u hu n ω‖ ≤ 2 * ‖u ω‖ := by
  let _ : MeasurableSpace Ω := m
  have hed := SimpleFunc.edist_approxOn_y0_le hu (by simp : (0 : E) ∈ Set.range u ∪ {0}) ω n
  rw [edist_dist, dist_zero_left, edist_dist, dist_zero_left,
    ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ← two_mul] at hed
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hed

private lemma condExp_inner_simpleFunc_right_eq
    {Ω E : Type*} {𝒢 m₁ m₂ mΩ : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ)
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (hindep : ∀ t₁, MeasurableSet[m₁] t₁ → ∀ t₂, MeasurableSet[m₂] t₂ →
      P[(t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) | 𝒢] =ᵐ[P]
        P[t₁.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] * P[t₂.indicator (fun _ ↦ (1 : ℝ)) | 𝒢])
    {R₁ : Ω → E} (hR₁_m₁ : Measurable[m₁] R₁) (hR₁_L2 : MemLp R₁ 2 P)
    (g : @SimpleFunc Ω m₂ E) :
    P[fun ω ↦ ⟪R₁ ω, g ω⟫ | 𝒢] =ᵐ[P] fun ω ↦ ⟪P[R₁ | 𝒢] ω, P[g | 𝒢] ω⟫ := by
  let fs : ℕ → @SimpleFunc Ω m₁ E := approxOnZero m₁ R₁ hR₁_m₁
  have hfs_t : ∀ ω, Tendsto (fun n ↦ fs n ω) atTop (𝓝 (R₁ ω)) := tendsto_approxOnZero m₁ R₁ hR₁_m₁
  have hfs_b : ∀ n ω, ‖fs n ω‖ ≤ 2 * ‖R₁ ω‖ := norm_approxOnZero_le_two_mul m₁ R₁ hR₁_m₁
  have hg_L2 := sf_memLp_two hm₂ P g
  have hcg_L2 := memLp_condExp_two h𝒢 hg_L2
  have hlim : P[fun ω ↦ ⟪R₁ ω, g ω⟫ | 𝒢] =ᵐ[P] P[fun ω ↦ ⟪R₁ ω, P[g | 𝒢] ω⟫ | 𝒢] := by
    refine tendsto_condExp_unique (fun n ω ↦ ⟪fs n ω, g ω⟫)
      (fun n ω ↦ ⟪fs n ω, P[g | 𝒢] ω⟫) (fun ω ↦ ⟪R₁ ω, g ω⟫) (fun ω ↦ ⟪R₁ ω, P[g | 𝒢] ω⟫)
      (fun n ↦ int_inner_of_memLp_two (sf_memLp_two hm₁ P (fs n)) hg_L2)
      (fun n ↦ int_inner_of_memLp_two (sf_memLp_two hm₁ P (fs n)) hcg_L2)
      (Eventually.of_forall fun ω ↦ Filter.Tendsto.inner (hfs_t ω) tendsto_const_nhds)
      (Eventually.of_forall fun ω ↦ Filter.Tendsto.inner (hfs_t ω) tendsto_const_nhds)
      (fun ω ↦ 4 * ‖R₁ ω‖ ^ 2 + ‖g ω‖ ^ 2)
      (((hR₁_L2.integrable_norm_pow (by norm_num)).const_mul 4).add
        (hg_L2.integrable_norm_pow (by norm_num)))
      (fun ω ↦ 4 * ‖R₁ ω‖ ^ 2 + ‖P[g | 𝒢] ω‖ ^ 2)
      (((hR₁_L2.integrable_norm_pow (by norm_num)).const_mul 4).add
        (hcg_L2.integrable_norm_pow (by norm_num)))
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        have hcs := (abs_real_inner_le_norm (fs n ω) (g ω)).trans
          (mul_le_mul_of_nonneg_right (hfs_b n ω) (norm_nonneg _))
        nlinarith [sq_nonneg (2 * ‖R₁ ω‖ - ‖g ω‖)])
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        have hcs := (abs_real_inner_le_norm (fs n ω) (P[g | 𝒢] ω)).trans
          (mul_le_mul_of_nonneg_right (hfs_b n ω) (norm_nonneg _))
        nlinarith [sq_nonneg (2 * ‖R₁ ω‖ - ‖P[g | 𝒢] ω‖)])
      fun n ↦ (condExp_inner_simpleFunc_eq hm₁ hm₂ hindep (fs n) g).trans
        (condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ) stronglyMeasurable_condExp
          (int_inner_of_memLp_two (sf_memLp_two hm₁ P (fs n)) hcg_L2)
          ((sf_memLp_two hm₁ P (fs n)).integrable one_le_two)).symm
  exact hlim.trans (condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ)
    stronglyMeasurable_condExp (int_inner_of_memLp_two hR₁_L2 hcg_L2)
    (hR₁_L2.integrable one_le_two))

private lemma condExp_inner_eq_inner_condExp_of_condIndep
    {Ω E : Type*} {𝒢 mΩ : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {R₁ R₂ : Ω → E} (hR₁_meas : Measurable R₁) (hR₂_meas : Measurable R₂)
    (hR₁_L2 : MemLp R₁ 2 P) (hR₂_L2 : MemLp R₂ 2 P)
    (hindep : ∀ t₁, MeasurableSet[MeasurableSpace.comap R₁ inferInstance] t₁ →
      ∀ t₂, MeasurableSet[MeasurableSpace.comap R₂ inferInstance] t₂ →
        P[(t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) | 𝒢] =ᵐ[P]
          P[t₁.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] * P[t₂.indicator (fun _ ↦ (1 : ℝ)) | 𝒢]) :
    P[fun ω ↦ ⟪R₁ ω, R₂ ω⟫ | 𝒢] =ᵐ[P] fun ω ↦ ⟪P[R₁ | 𝒢] ω, P[R₂ | 𝒢] ω⟫ := by
  let m₁ := MeasurableSpace.comap R₁ inferInstance
  let m₂ := MeasurableSpace.comap R₂ inferInstance
  let gs : ℕ → @SimpleFunc Ω m₂ E := approxOnZero m₂ R₂ (measurable_iff_comap_le.mpr le_rfl)
  have hgs_t : ∀ ω, Tendsto (fun n ↦ gs n ω) atTop (𝓝 (R₂ ω)) :=
    tendsto_approxOnZero m₂ R₂ (measurable_iff_comap_le.mpr le_rfl)
  have hgs_b : ∀ n ω, ‖gs n ω‖ ≤ 2 * ‖R₂ ω‖ :=
    norm_approxOnZero_le_two_mul m₂ R₂ (measurable_iff_comap_le.mpr le_rfl)
  have hcR₁_L2 := memLp_condExp_two h𝒢 hR₁_L2
  have hlim : P[fun ω ↦ ⟪R₁ ω, R₂ ω⟫ | 𝒢] =ᵐ[P] P[fun ω ↦ ⟪P[R₁ | 𝒢] ω, R₂ ω⟫ | 𝒢] := by
    refine tendsto_condExp_unique (fun n ω ↦ ⟪R₁ ω, gs n ω⟫)
      (fun n ω ↦ ⟪P[R₁ | 𝒢] ω, gs n ω⟫) (fun ω ↦ ⟪R₁ ω, R₂ ω⟫) (fun ω ↦ ⟪P[R₁ | 𝒢] ω, R₂ ω⟫)
      (fun n ↦ int_inner_of_memLp_two hR₁_L2 (sf_memLp_two hR₂_meas.comap_le P (gs n)))
      (fun n ↦ int_inner_of_memLp_two hcR₁_L2 (sf_memLp_two hR₂_meas.comap_le P (gs n)))
      (Eventually.of_forall fun ω ↦ Filter.Tendsto.inner tendsto_const_nhds (hgs_t ω))
      (Eventually.of_forall fun ω ↦ Filter.Tendsto.inner tendsto_const_nhds (hgs_t ω))
      (fun ω ↦ ‖R₁ ω‖ ^ 2 + 4 * ‖R₂ ω‖ ^ 2)
      ((hR₁_L2.integrable_norm_pow (by norm_num)).add
        ((hR₂_L2.integrable_norm_pow (by norm_num)).const_mul 4))
      (fun ω ↦ ‖P[R₁ | 𝒢] ω‖ ^ 2 + 4 * ‖R₂ ω‖ ^ 2)
      ((hcR₁_L2.integrable_norm_pow (by norm_num)).add
        ((hR₂_L2.integrable_norm_pow (by norm_num)).const_mul 4))
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        have hcs := (abs_real_inner_le_norm (R₁ ω) (gs n ω)).trans
          (mul_le_mul_of_nonneg_left (hgs_b n ω) (norm_nonneg _))
        nlinarith [sq_nonneg (‖R₁ ω‖ - 2 * ‖R₂ ω‖)])
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        have hcs := (abs_real_inner_le_norm (P[R₁ | 𝒢] ω) (gs n ω)).trans
          (mul_le_mul_of_nonneg_left (hgs_b n ω) (norm_nonneg _))
        nlinarith [sq_nonneg (‖P[R₁ | 𝒢] ω‖ - 2 * ‖R₂ ω‖)])
      fun n ↦ (condExp_inner_simpleFunc_right_eq h𝒢 hR₁_meas.comap_le hR₂_meas.comap_le hindep
        (measurable_iff_comap_le.mpr le_rfl) hR₁_L2 (gs n)).trans
        (condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) stronglyMeasurable_condExp
          (int_inner_of_memLp_two hcR₁_L2 (sf_memLp_two hR₂_meas.comap_le P (gs n)))
          ((sf_memLp_two hR₂_meas.comap_le P (gs n)).integrable one_le_two)).symm
  exact hlim.trans (condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ)
    stronglyMeasurable_condExp (int_inner_of_memLp_two hcR₁_L2 hR₂_L2)
    (hR₂_L2.integrable one_le_two))

/-- Conditional orthogonality $\mathbb{E}[\langle R_1 - g_1, R_2 - g_2 \rangle \mid \mathcal{G}] =
0$ a.s. from set-level conditional independence of $\sigma(R_1)$ and $\sigma(R_2)$ given
$\mathcal{G}$. -/
theorem condExp_inner_sub_eq_zero_of_condIndep_sets
    {Ω E : Type*} {𝒢 mΩ : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ) {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {R₁ R₂ g₁ g₂ : Ω → E}
    (hR₁_meas : Measurable R₁) (hR₂_meas : Measurable R₂)
    (hR₁_L2 : MemLp R₁ 2 P) (hR₂_L2 : MemLp R₂ 2 P)
    (hg₁_meas : StronglyMeasurable[𝒢] g₁) (hg₂_meas : StronglyMeasurable[𝒢] g₂)
    (hg₁_L2 : MemLp g₁ 2 P) (hg₂_L2 : MemLp g₂ 2 P)
    (hR₁_cond : P[fun ω ↦ R₁ ω - g₁ ω | 𝒢] =ᵐ[P] 0)
    (hR₂_cond : P[fun ω ↦ R₂ ω - g₂ ω | 𝒢] =ᵐ[P] 0)
    (hindep : ∀ t₁, MeasurableSet[MeasurableSpace.comap R₁ inferInstance] t₁ →
      ∀ t₂, MeasurableSet[MeasurableSpace.comap R₂ inferInstance] t₂ →
        P[(t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) | 𝒢] =ᵐ[P]
          P[t₁.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] * P[t₂.indicator (fun _ ↦ (1 : ℝ)) | 𝒢]) :
    P[fun ω ↦ ⟪R₁ ω - g₁ ω, R₂ ω - g₂ ω⟫ | 𝒢] =ᵐ[P] 0 := by
  have hprod := condExp_inner_eq_inner_condExp_of_condIndep h𝒢 hR₁_meas hR₂_meas hR₁_L2 hR₂_L2
    hindep
  have hc₁ : P[R₁ | 𝒢] =ᵐ[P] g₁ := by
    have hs := condExp_sub (hR₁_L2.integrable one_le_two) (hg₁_L2.integrable one_le_two) 𝒢
    have hg := condExp_of_stronglyMeasurable h𝒢 hg₁_meas (hg₁_L2.integrable one_le_two)
    filter_upwards [hR₁_cond, hs] with ω h0 hsub
    simp only [Pi.sub_apply, Pi.zero_apply] at h0 hsub; rw [hg] at hsub
    exact sub_eq_zero.mp (hsub.symm.trans h0)
  have hc₂ : P[R₂ | 𝒢] =ᵐ[P] g₂ := by
    have hs := condExp_sub (hR₂_L2.integrable one_le_two) (hg₂_L2.integrable one_le_two) 𝒢
    have hg := condExp_of_stronglyMeasurable h𝒢 hg₂_meas (hg₂_L2.integrable one_le_two)
    filter_upwards [hR₂_cond, hs] with ω h0 hsub
    simp only [Pi.sub_apply, Pi.zero_apply] at h0 hsub; rw [hg] at hsub
    exact sub_eq_zero.mp (hsub.symm.trans h0)
  have h_exp : (fun ω ↦ ⟪R₁ ω - g₁ ω, R₂ ω - g₂ ω⟫) =
      ((fun ω ↦ ⟪R₁ ω, R₂ ω⟫) - fun ω ↦ ⟪R₁ ω, g₂ ω⟫) -
        ((fun ω ↦ ⟪g₁ ω, R₂ ω⟫) - fun ω ↦ ⟪g₁ ω, g₂ ω⟫) := by
    ext ω; simp only [Pi.sub_apply, inner_sub_left, inner_sub_right]; abel
  have hi12 := int_inner_of_memLp_two hR₁_L2 hR₂_L2
  have hi1g := int_inner_of_memLp_two hR₁_L2 hg₂_L2
  have hig2 := int_inner_of_memLp_two hg₁_L2 hR₂_L2
  have higg := int_inner_of_memLp_two hg₁_L2 hg₂_L2
  have hpull1 := condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ) hg₂_meas hi1g
    (hR₁_L2.integrable one_le_two)
  have hpull2 := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hg₁_meas hig2
    (hR₂_L2.integrable one_le_two)
  have hconst_gg : P[fun ω ↦ ⟪g₁ ω, g₂ ω⟫ | 𝒢] = fun ω ↦ ⟪g₁ ω, g₂ ω⟫ :=
    condExp_of_stronglyMeasurable h𝒢
      (continuous_inner.comp_stronglyMeasurable (hg₁_meas.prodMk hg₂_meas)) higg
  rw [h_exp]
  filter_upwards [condExp_sub (hi12.sub hi1g) (hig2.sub higg) 𝒢,
    condExp_sub hi12 hi1g 𝒢, condExp_sub hig2 higg 𝒢,
    hprod, hpull1, hpull2, hc₁, hc₂] with ω hs0 hs1 hs2 hp hp1 hp2 e1 e2
  simp only [Pi.sub_apply, Pi.zero_apply] at hs0 hs1 hs2 ⊢
  change P[fun ω ↦ ⟪R₁ ω, g₂ ω⟫ | 𝒢] ω = ⟪P[R₁ | 𝒢] ω, g₂ ω⟫ at hp1
  change P[fun ω ↦ ⟪g₁ ω, R₂ ω⟫ | 𝒢] ω = ⟪g₁ ω, P[R₂ | 𝒢] ω⟫ at hp2
  rw [hconst_gg] at hs2
  rw [hs0, hs1, hs2, hp, hp1, hp2, e1, e2]; ring

end OracleMomentHelpers

end Papers.arxiv_2605_10288

end
