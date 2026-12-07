module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Ali Farzin, Yuen-Man Pun, Philipp
   Braun, Iman Shames, "Spherical-Design Oracles for Zeroth-Order Optimisation: Deterministic,
   Variance-Free Gradient Estimation", arXiv:2610.24373v1, https://arxiv.org/abs/2610.24373v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_24373.RandomisedOracles
public import Papers.arxiv_2610_24373.DesignOracles
public import TauCeti.Analysis.Convex.Subdifferential
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Gradient Estimation Accuracy, Sample Complexity Separation, and Max-of-Quadratics

Formalization of Section 5.2, Remark 5,
and the non-differentiable max-of-quadratics analysis in Section 6.3 of `arXiv:2610.24373v1`:

1. **Theorem 11(i) (`thm:accuracy`), Gaussian and unit-sphere sample complexity**:
   non-asymptotic and `\mu \to 0` sharp sample-complexity lower bounds `(d + 1) / \delta^2`
   (Gaussian) and `(d - 1) / \delta^2` (unit-sphere, faithfully establishing the sharp
   unit-sphere bound (see Papers/arxiv_2610_24373/README.md) across general `smoothRegion`,
   sublevel `r = 0`, and `r = \mu` hypotheses).
2. **Theorem 11(ii) (`thm:accuracy`), spherical-design accuracy**:
   relative-error guarantees for `designOracle` under the `\frac{d}{6} \mu^2 M_3 \le \delta
   \Vert \nabla f(x) \Vert` condition, non-circular fixed-`\mu_0` `\mu_\delta` thresholds, and
   `N = d + 1` simplex-design instantiation independent of `\delta`.
3. **Remark 5 (`rem:design-removes`)**: zero sampling variance of the deterministic design
   oracle and `O(\mu^2)` relative error vanishing as `\mu \to 0^+`, contrasted with the
   `\mu`-independent variance floor of the Gaussian and unit-sphere oracles.
4. **Section 6.3 (`sec:numerics-nonsmooth`), max-of-quadratics**:
   `maxQuadObj`, shifted Gram matrices `gramShiftMatrix`, strong convexity / quadratic lower
   bound, global minimum `0` at `x^\star = 0`, convexity, exact subdifferential `\partial f(0) =
   \mathrm{conv}\{b_1, \dots, b_J\}`, and a joint non-vacuity witness for `d \ge 1, J \ge 1`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open NonsmoothOptimization (uniformSphereBatchMeasure)
open scoped Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2610_24373

/-! ### 1. Private Sample-Complexity and Threshold Helpers -/

section AccuracyHelpers

private lemma sample_lb_of_lower_bound {A m relRMSE c δ : ℝ} (hm : 0 < m) (hA : 0 ≤ A)
    (hc : 0 ≤ c) (hδ : 0 < δ) (hlb : c * Real.sqrt (A / m) ≤ relRMSE)
    (hrel : relRMSE ≤ δ) : c ^ 2 * A / δ ^ 2 ≤ m := by
  have hle : c * Real.sqrt (A / m) ≤ δ := hlb.trans hrel
  have hsq : (c * Real.sqrt (A / m)) ^ 2 ≤ δ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hc (Real.sqrt_nonneg _)) hle 2
  rw [mul_pow, Real.sq_sqrt (div_nonneg hA hm.le)] at hsq
  have hdiv : c ^ 2 * A ≤ δ ^ 2 * m := by
    calc
      c ^ 2 * A = (c ^ 2 * (A / m)) * m := by field_simp [hm.ne']
      _ ≤ δ ^ 2 * m := mul_le_mul_of_nonneg_right hsq hm.le
  exact (div_le_iff₀ (sq_pos_of_pos hδ)).mpr (by linarith)

private lemma relRMSE_lb_of_scaled_diff {A B G m rmse c : ℝ} (hA : 0 ≤ A) (hG : 0 < G)
    (hB : B ≤ (1 - c) * Real.sqrt A * G)
    (hlb : (Real.sqrt m)⁻¹ * max (Real.sqrt A * G - B) 0 ≤ rmse) :
    c * Real.sqrt (A / m) ≤ rmse / G := by
  have hdiff : c * Real.sqrt A * G ≤ max (Real.sqrt A * G - B) 0 :=
    le_max_of_le_left (by linarith)
  have hmul : (Real.sqrt m)⁻¹ * (c * Real.sqrt A * G) ≤ rmse :=
    (mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr (Real.sqrt_nonneg m))).trans hlb
  refine (le_div_iff₀ hG).mpr ?_
  rw [Real.sqrt_div hA, div_eq_inv_mul]
  linarith

private lemma le_of_forall_Ioo_sq_mul_le {A B : ℝ} (hA : 0 ≤ A)
    (h : ∀ c ∈ Set.Ioo (0 : ℝ) 1, c ^ 2 * A ≤ B) : A ≤ B := by
  by_contra hlt
  push Not at hlt
  rcases hA.eq_or_lt with rfl | hA_pos
  · have hhalf := h (1 / 2) ⟨by norm_num, by norm_num⟩
    linarith
  · rcases le_or_gt B 0 with hB0 | hB_pos
    · have hhalf := h (1 / 2) ⟨by norm_num, by norm_num⟩
      have hpos : 0 < (1 / 2 : ℝ) ^ 2 * A := mul_pos (by norm_num) hA_pos
      linarith
    · have hr_lt : B / A < 1 := (div_lt_one hA_pos).mpr hlt
      have hs_pos : 0 < Real.sqrt (B / A) := Real.sqrt_pos.mpr (div_pos hB_pos hA_pos)
      have hs_lt : Real.sqrt (B / A) < 1 := by
        by_contra hge
        push Not at hge
        have h1 : (1 : ℝ) ≤ B / A := by
          simpa [Real.sq_sqrt (div_pos hB_pos hA_pos).le] using
            pow_le_pow_left₀ (by norm_num) hge 2
        linarith
      let c : ℝ := (Real.sqrt (B / A) + 1) / 2
      have hc_mem : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
      have hs_lt_c : Real.sqrt (B / A) < c := by dsimp [c]; linarith
      have hsq_lt : B / A < c ^ 2 := by
        calc
          B / A = (Real.sqrt (B / A)) ^ 2 := (Real.sq_sqrt (div_pos hB_pos hA_pos).le).symm
          _ < c ^ 2 := pow_lt_pow_left₀ hs_lt_c hs_pos.le (by norm_num)
      have hBA : B < c ^ 2 * A := (div_lt_iff₀ hA_pos).mp hsq_lt
      linarith [h c hc_mem]

private lemma exists_Ioo_mul_sq_le {μ₀ coeff target : ℝ} (hμ₀ : 0 < μ₀) (hcoeff : 0 ≤ coeff)
    (htarget : 0 < target) : ∃ μ ∈ Set.Ioo (0 : ℝ) μ₀, coeff * μ ^ 2 ≤ target := by
  rcases hcoeff.eq_or_lt with rfl | hcoeff_pos
  · exact ⟨μ₀ / 2, ⟨half_pos hμ₀, half_lt_self hμ₀⟩, by simp [htarget.le]⟩
  · let μ : ℝ := min (μ₀ / 2) (Real.sqrt (target / coeff))
    have hs_pos : 0 < Real.sqrt (target / coeff) := Real.sqrt_pos.mpr (div_pos htarget hcoeff_pos)
    have hμ_pos : 0 < μ := lt_min (half_pos hμ₀) hs_pos
    have hμ_lt : μ < μ₀ := (min_le_left _ _).trans_lt (half_lt_self hμ₀)
    have hμ_le_sq : μ ^ 2 ≤ target / coeff := by
      calc
        μ ^ 2 ≤ (Real.sqrt (target / coeff)) ^ 2 :=
          pow_le_pow_left₀ hμ_pos.le (min_le_right _ _) 2
        _ = target / coeff := Real.sq_sqrt (div_pos htarget hcoeff_pos).le
    exact ⟨μ, ⟨hμ_pos, hμ_lt⟩, (le_div_iff₀' hcoeff_pos).mp hμ_le_sq⟩

end AccuracyHelpers

/-! ### 2. Theorem 11(i): Gaussian and Unit-Sphere Sample Complexity -/

section RandomisedSampleComplexity

/-- Non-asymptotic sample complexity lower bound for the `m`-sample central-difference Gaussian
gradient oracle under the small-radius threshold: relative RMSE at most `δ` requires
`m ≥ (d + 1) / (4 δ²)`. -/
theorem thm_accuracy_gaussian_sample_lb {d m p : ℕ} (hm : 1 ≤ m) {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothObjective p L f) (hp : 3 ≤ p)
    {μ M₃ δ : ℝ} (hμ : 0 < μ)
    (hM₃ : ∀ y : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ 3 f y‖ ≤ M₃)
    {x : EuclideanSpace ℝ (Fin d)} (hgrad : gradient f x ≠ 0) (hδ : 0 < δ)
    (hthresh : μ ^ 2 * M₃ *
        Real.sqrt ((d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4) * ((d : ℝ) + 6)) ≤
      3 * Real.sqrt ((d : ℝ) + 1) * ‖gradient f x‖) :
    let relRMSE :=
      Real.sqrt (∫ u, ‖gaussianOracle f μ x u - gradient f x‖ ^ 2
        ∂gaussianBatchMeasure d m) / ‖gradient f x‖
    (1 / 2 : ℝ) * Real.sqrt (((d : ℝ) + 1) / (m : ℝ)) ≤ relRMSE ∧
      (relRMSE ≤ δ → ((d : ℝ) + 1) / (4 * δ ^ 2) ≤ (m : ℝ)) := by
  intro relRMSE
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hG_pos : 0 < ‖gradient f x‖ := norm_pos_iff.mpr hgrad
  have hlb_raw := (prop_rand_error_G_iii_iv hm hf hp hμ hM₃ x).2.2.2 hthresh
  have hlb : (1 / 2 : ℝ) * Real.sqrt (((d : ℝ) + 1) / (m : ℝ)) ≤ relRMSE :=
    (le_div_iff₀ hG_pos).mpr hlb_raw
  refine ⟨hlb, fun hrel ↦ ?_⟩
  have hsamp := sample_lb_of_lower_bound hm_pos (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hδ hlb hrel
  simpa only [show (1 / 2 : ℝ) ^ 2 * ((d : ℝ) + 1) / δ ^ 2 = ((d : ℝ) + 1) / (4 * δ ^ 2) by
    ring] using hsamp

/-- Scaled-factor Gaussian sample complexity lower bound: for `c ∈ (0, 1)`, when the third-order
bias is at most `(1 - c) √(d + 1) ‖∇f(x)‖`, relative RMSE at most `δ` requires
`c² (d + 1) / δ² ≤ m`. -/
theorem thm_accuracy_gaussian_sample_lb_of_factor {d m p : ℕ} (hm : 1 ≤ m) {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothObjective p L f) (hp : 3 ≤ p)
    {μ M₃ c δ : ℝ} (hμ : 0 < μ) (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    (hM₃ : ∀ y : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ 3 f y‖ ≤ M₃)
    {x : EuclideanSpace ℝ (Fin d)} (hgrad : gradient f x ≠ 0) (hδ : 0 < δ)
    (hbias : (μ ^ 2 / 6) * M₃ *
        Real.sqrt ((d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4) * ((d : ℝ) + 6)) ≤
      (1 - c) * Real.sqrt ((d : ℝ) + 1) * ‖gradient f x‖) :
    let relRMSE :=
      Real.sqrt (∫ u, ‖gaussianOracle f μ x u - gradient f x‖ ^ 2
        ∂gaussianBatchMeasure d m) / ‖gradient f x‖
    c * Real.sqrt (((d : ℝ) + 1) / (m : ℝ)) ≤ relRMSE ∧
      (relRMSE ≤ δ → c ^ 2 * ((d : ℝ) + 1) / δ ^ 2 ≤ (m : ℝ)) := by
  intro relRMSE
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hG_pos : 0 < ‖gradient f x‖ := norm_pos_iff.mpr hgrad
  have hlb_raw := (prop_rand_error_G_iii_iv hm hf hp hμ hM₃ x).2.2.1
  have hlb : c * Real.sqrt (((d : ℝ) + 1) / (m : ℝ)) ≤ relRMSE :=
    relRMSE_lb_of_scaled_diff (by positivity) hG_pos hbias hlb_raw
  exact ⟨hlb, fun hrel ↦ sample_lb_of_lower_bound hm_pos (by positivity) hc.1.le hδ hlb hrel⟩

/-- Sharp `μ → 0` sample complexity lower bound for the `m`-sample Gaussian oracle: attaining
relative RMSE at most `δ > 0` for all sufficiently small `μ ∈ (0, μ₀)` implies
`m ≥ (d + 1) / δ²`. -/
theorem thm_accuracy_gaussian_limit_lb {d m p : ℕ} (hm : 1 ≤ m) {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothObjective p L f) (hp : 3 ≤ p)
    {M₃ μ₀ δ : ℝ} (hμ₀ : 0 < μ₀)
    (hM₃ : ∀ y : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ 3 f y‖ ≤ M₃)
    {x : EuclideanSpace ℝ (Fin d)} (hgrad : gradient f x ≠ 0) (hδ : 0 < δ)
    (hrel : ∀ μ ∈ Set.Ioo (0 : ℝ) μ₀,
      Real.sqrt (∫ u, ‖gaussianOracle f μ x u - gradient f x‖ ^ 2
        ∂gaussianBatchMeasure d m) / ‖gradient f x‖ ≤ δ) :
    ((d : ℝ) + 1) / δ ^ 2 ≤ (m : ℝ) := by
  have hG_pos : 0 < ‖gradient f x‖ := norm_pos_iff.mpr hgrad
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ x)
  let D : ℝ := (d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4) * ((d : ℝ) + 6)
  refine le_of_forall_Ioo_sq_mul_le (by positivity) fun c hc ↦ ?_
  have htarget_pos : 0 < (1 - c) * Real.sqrt ((d : ℝ) + 1) * ‖gradient f x‖ :=
    mul_pos (mul_pos (sub_pos.mpr hc.2) (Real.sqrt_pos.mpr (by positivity))) hG_pos
  have hcoeff_nn : 0 ≤ (M₃ * Real.sqrt D) / 6 := by positivity
  obtain ⟨μ, hμ_mem, hμ_le⟩ := exists_Ioo_mul_sq_le hμ₀ hcoeff_nn htarget_pos
  have hbias : (μ ^ 2 / 6) * M₃ * Real.sqrt D ≤
      (1 - c) * Real.sqrt ((d : ℝ) + 1) * ‖gradient f x‖ := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hμ_le
  have hres :=
    (thm_accuracy_gaussian_sample_lb_of_factor hm hf hp hμ_mem.1 hc hM₃ hgrad hδ hbias).2
      (hrel μ hμ_mem)
  simpa only [mul_div_assoc] using hres

/-- For every `δ ∈ (0, 1)`, any `m ≥ (d + 1) / δ²` strictly exceeds the `d + 1` directions of a
regular simplex design. -/
theorem thm_accuracy_gaussian_strictly_cheaper {d m : ℕ} {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hm : ((d : ℝ) + 1) / δ ^ 2 ≤ (m : ℝ)) : (d : ℝ) + 1 < (m : ℝ) := by
  have hδsq_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ₀
  have hδsq_lt : δ ^ 2 < 1 := by nlinarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  exact ((lt_div_iff₀ hδsq_pos).mpr (by nlinarith)).trans_le hm

/-- For every dimension `d ≥ 2` and target relative error `δ > 0` with
`δ² < (d - 1) / (d + 1)`, any `m ≥ (d - 1) / δ²` strictly exceeds the `d + 1`
directions of a regular simplex design. -/
theorem thm_accuracy_sphere_strictly_cheaper {d m : ℕ} (hd : 2 ≤ d) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ ^ 2 < ((d : ℝ) - 1) / ((d : ℝ) + 1))
    (hm : ((d : ℝ) - 1) / δ ^ 2 ≤ (m : ℝ)) : (d : ℝ) + 1 < (m : ℝ) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith only [hd2]
  have hδsq_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ₀
  exact ((lt_div_iff₀' hδsq_pos).mpr ((lt_div_iff₀ hd1_pos).mp hδ₁)).trans_le hm

/-- For every dimension `d ≥ 2` and target relative error `δ ∈ (0, 1 / 2]`, any
`m ≥ (d - 1) / δ²` strictly exceeds the `d + 1` directions of a regular simplex design. -/
theorem thm_accuracy_sphere_strictly_cheaper_of_le_half {d m : ℕ} (hd : 2 ≤ d) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2)
    (hm : ((d : ℝ) - 1) / δ ^ 2 ≤ (m : ℝ)) : (d : ℝ) + 1 < (m : ℝ) := by
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith only [hd2]
  have hsq : δ ^ 2 ≤ 1 / 4 := by nlinarith
  have hmul : δ ^ 2 * ((d : ℝ) + 1) ≤ (1 / 4 : ℝ) * ((d : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right hsq hd1_pos.le
  have hδsq : δ ^ 2 < ((d : ℝ) - 1) / ((d : ℝ) + 1) :=
    (lt_div_iff₀ hd1_pos).mpr (by linarith only [hd2, hmul])
  exact thm_accuracy_sphere_strictly_cheaper hd hδ₀ hδsq hm

/-- Non-asymptotic sample complexity lower bound for the `m`-sample unit-sphere oracle on
`smoothRegion f x₀ Δ₀ r`: relative RMSE at most `δ` requires `m ≥ (d - 1) / (4 δ²)`. -/
theorem thm_accuracy_sphere_sample_lb_of_region {d m p : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothObjective p L f) (hp : 3 ≤ p)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ r μ δ : ℝ} (hμ : 0 < μ)
    (hx : x ∈ smoothRegion f x₀ Δ₀ r) (hfin : HasFiniteDerivBounds f x₀ Δ₀ (r + μ) 3)
    (hgrad : gradient f x ≠ 0) (hδ : 0 < δ)
    (hthresh : μ ^ 2 * (d : ℝ) * derivBound f x₀ Δ₀ (r + μ) 3 ≤
      3 * Real.sqrt ((d : ℝ) - 1) * ‖gradient f x‖) :
    let relRMSE :=
      Real.sqrt (∫ u, ‖sphereOracle f μ x u - gradient f x‖ ^ 2
        ∂uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin d)) m) / ‖gradient f x‖
    (1 / 2 : ℝ) * Real.sqrt (((d : ℝ) - 1) / (m : ℝ)) ≤ relRMSE ∧
      (relRMSE ≤ δ → ((d : ℝ) - 1) / (4 * δ ^ 2) ≤ (m : ℝ)) := by
  intro relRMSE
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hd_sub_nn : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hd)
  have hG_pos : 0 < ‖gradient f x‖ := norm_pos_iff.mpr hgrad
  have hlb_raw := (prop_rand_error_S_iii_iv_of_region hd hm hf hp hμ hx hfin).2.2.2 hthresh
  have hlb : (1 / 2 : ℝ) * Real.sqrt (((d : ℝ) - 1) / (m : ℝ)) ≤ relRMSE :=
    (le_div_iff₀ hG_pos).mpr hlb_raw
  refine ⟨hlb, fun hrel ↦ ?_⟩
  have hsamp := sample_lb_of_lower_bound hm_pos hd_sub_nn (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hδ hlb hrel
  simpa only [show (1 / 2 : ℝ) ^ 2 * ((d : ℝ) - 1) / δ ^ 2 = ((d : ℝ) - 1) / (4 * δ ^ 2) by
    ring] using hsamp

/-- Non-asymptotic unit-sphere sample complexity lower bound on `sublevelSet f x₀ Δ₀` (`r = 0`). -/
theorem thm_accuracy_sphere_sample_lb_sublevel {d m p : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothObjective p L f) (hp : 3 ≤ p)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ μ δ : ℝ} (hμ : 0 < μ)
    (hx : x ∈ sublevelSet f x₀ Δ₀) (hfin : HasFiniteDerivBounds f x₀ Δ₀ μ 3)
    (hgrad : gradient f x ≠ 0) (hδ : 0 < δ)
    (hthresh : μ ^ 2 * (d : ℝ) * derivBound f x₀ Δ₀ μ 3 ≤
      3 * Real.sqrt ((d : ℝ) - 1) * ‖gradient f x‖) :
    let relRMSE :=
      Real.sqrt (∫ u, ‖sphereOracle f μ x u - gradient f x‖ ^ 2
        ∂uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin d)) m) / ‖gradient f x‖
    (1 / 2 : ℝ) * Real.sqrt (((d : ℝ) - 1) / (m : ℝ)) ≤ relRMSE ∧
      (relRMSE ≤ δ → ((d : ℝ) - 1) / (4 * δ ^ 2) ≤ (m : ℝ)) :=
  thm_accuracy_sphere_sample_lb_of_region hd hm hf hp hμ
    (sublevelSet_subset_smoothRegion le_rfl hx) (by simpa only [zero_add] using hfin)
    hgrad hδ (by simpa only [zero_add] using hthresh)

/-- Non-asymptotic unit-sphere sample complexity lower bound on `smoothRegion f x₀ Δ₀ μ`
using `M₃(x₀, Δ₀, 2 * μ)`. -/
theorem thm_accuracy_sphere_sample_lb {d m p : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothObjective p L f) (hp : 3 ≤ p)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ μ δ : ℝ} (hμ : 0 < μ)
    (hx : x ∈ smoothRegion f x₀ Δ₀ μ) (hfin : HasFiniteDerivBounds f x₀ Δ₀ (2 * μ) 3)
    (hgrad : gradient f x ≠ 0) (hδ : 0 < δ)
    (hthresh : μ ^ 2 * (d : ℝ) * derivBound f x₀ Δ₀ (2 * μ) 3 ≤
      3 * Real.sqrt ((d : ℝ) - 1) * ‖gradient f x‖) :
    let relRMSE :=
      Real.sqrt (∫ u, ‖sphereOracle f μ x u - gradient f x‖ ^ 2
        ∂uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin d)) m) / ‖gradient f x‖
    (1 / 2 : ℝ) * Real.sqrt (((d : ℝ) - 1) / (m : ℝ)) ≤ relRMSE ∧
      (relRMSE ≤ δ → ((d : ℝ) - 1) / (4 * δ ^ 2) ≤ (m : ℝ)) :=
  thm_accuracy_sphere_sample_lb_of_region hd hm hf hp hμ hx (by simpa only [two_mul] using hfin)
    hgrad hδ (by simpa only [two_mul] using hthresh)

/-- Scaled-factor unit-sphere sample complexity lower bound on `smoothRegion f x₀ Δ₀ r`. -/
theorem thm_accuracy_sphere_sample_lb_of_factor_of_region {d m p : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothObjective p L f) (hp : 3 ≤ p)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ r μ c δ : ℝ} (hμ : 0 < μ)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hx : x ∈ smoothRegion f x₀ Δ₀ r)
    (hfin : HasFiniteDerivBounds f x₀ Δ₀ (r + μ) 3) (hgrad : gradient f x ≠ 0) (hδ : 0 < δ)
    (hbias : ((d : ℝ) * μ ^ 2 / 6) * derivBound f x₀ Δ₀ (r + μ) 3 ≤
      (1 - c) * Real.sqrt ((d : ℝ) - 1) * ‖gradient f x‖) :
    let relRMSE :=
      Real.sqrt (∫ u, ‖sphereOracle f μ x u - gradient f x‖ ^ 2
        ∂uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin d)) m) / ‖gradient f x‖
    c * Real.sqrt (((d : ℝ) - 1) / (m : ℝ)) ≤ relRMSE ∧
      (relRMSE ≤ δ → c ^ 2 * ((d : ℝ) - 1) / δ ^ 2 ≤ (m : ℝ)) := by
  intro relRMSE
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hd_sub_nn : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hd)
  have hG_pos : 0 < ‖gradient f x‖ := norm_pos_iff.mpr hgrad
  have hlb_raw := (prop_rand_error_S_iii_iv_of_region hd hm hf hp hμ hx hfin).2.2.1
  have hlb : c * Real.sqrt (((d : ℝ) - 1) / (m : ℝ)) ≤ relRMSE :=
    relRMSE_lb_of_scaled_diff hd_sub_nn hG_pos hbias hlb_raw
  exact ⟨hlb, fun hrel ↦ sample_lb_of_lower_bound hm_pos hd_sub_nn hc.1.le hδ hlb hrel⟩

/-- Sharp `μ → 0` sample complexity lower bound for the `m`-sample unit-sphere oracle on
`smoothRegion f x₀ Δ₀ r`: relative RMSE at most `δ > 0` for all `μ ∈ (0, μ₀)` implies
`m ≥ (d - 1) / δ²`. -/
theorem thm_accuracy_sphere_limit_lb_of_region {d m p : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothObjective p L f) (hp : 3 ≤ p)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ r μ₀ δ : ℝ} (hΔ : 0 ≤ Δ₀) (hr : 0 ≤ r)
    (hμ₀ : 0 < μ₀) (hx : x ∈ smoothRegion f x₀ Δ₀ r)
    (hfin : HasFiniteDerivBounds f x₀ Δ₀ (r + μ₀) 3) (hgrad : gradient f x ≠ 0) (hδ : 0 < δ)
    (hrel : ∀ μ ∈ Set.Ioo (0 : ℝ) μ₀,
      Real.sqrt (∫ u, ‖sphereOracle f μ x u - gradient f x‖ ^ 2
        ∂uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin d)) m) / ‖gradient f x‖ ≤ δ) :
    ((d : ℝ) - 1) / δ ^ 2 ≤ (m : ℝ) := by
  have hd_sub_nn : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hd)
  rcases eq_or_lt_of_le hd_sub_nn with hd1 | hd_gt1
  · have h0 : ((d : ℝ) - 1) / δ ^ 2 = 0 := by rw [← hd1, zero_div]
    rw [h0]
    exact Nat.cast_nonneg m
  · have hG_pos : 0 < ‖gradient f x‖ := norm_pos_iff.mpr hgrad
    let M₃₀ := derivBound f x₀ Δ₀ (r + μ₀) 3
    have hM₃₀_nn : 0 ≤ M₃₀ := derivBound_nonneg f x₀ Δ₀ (r + μ₀) 3
    refine le_of_forall_Ioo_sq_mul_le (div_nonneg hd_sub_nn (sq_nonneg δ)) fun c hc ↦ ?_
    have htarget_pos : 0 < (1 - c) * Real.sqrt ((d : ℝ) - 1) * ‖gradient f x‖ :=
      mul_pos (mul_pos (sub_pos.mpr hc.2) (Real.sqrt_pos.mpr hd_gt1)) hG_pos
    have hcoeff_nn : 0 ≤ ((d : ℝ) * M₃₀) / 6 := by positivity
    obtain ⟨μ, hμ_mem, hμ_le⟩ := exists_Ioo_mul_sq_le hμ₀ hcoeff_nn htarget_pos
    have hfin_μ : HasFiniteDerivBounds f x₀ Δ₀ (r + μ) 3 :=
      hfin.mono_radius (by linarith [hμ_mem.2])
    have hM₃_mono : derivBound f x₀ Δ₀ (r + μ) 3 ≤ M₃₀ :=
      derivBound_mono_radius hΔ (by linarith [hμ_mem.1]) (by linarith [hμ_mem.2])
        hfin (by norm_num) le_rfl
    have hbias : ((d : ℝ) * μ ^ 2 / 6) * derivBound f x₀ Δ₀ (r + μ) 3 ≤
        (1 - c) * Real.sqrt ((d : ℝ) - 1) * ‖gradient f x‖ := by
      have h1 : ((d : ℝ) * μ ^ 2 / 6) * derivBound f x₀ Δ₀ (r + μ) 3 ≤
          ((d : ℝ) * μ ^ 2 / 6) * M₃₀ :=
        mul_le_mul_of_nonneg_left hM₃_mono (by positivity)
      have h2 : ((d : ℝ) * μ ^ 2 / 6) * M₃₀ = ((d : ℝ) * M₃₀ / 6) * μ ^ 2 := by ring
      linarith
    have hres := (thm_accuracy_sphere_sample_lb_of_factor_of_region hd hm hf hp hμ_mem.1 hc hx
      hfin_μ hgrad hδ hbias).2 (hrel μ hμ_mem)
    simpa only [mul_div_assoc] using hres

/-- Sharp `μ → 0` unit-sphere sample complexity lower bound on `sublevelSet f x₀ Δ₀` (`r = 0`). -/
theorem thm_accuracy_sphere_limit_lb_sublevel {d m p : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothObjective p L f) (hp : 3 ≤ p)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ μ₀ δ : ℝ} (hΔ : 0 ≤ Δ₀) (hμ₀ : 0 < μ₀)
    (hx : x ∈ sublevelSet f x₀ Δ₀) (hfin : HasFiniteDerivBounds f x₀ Δ₀ μ₀ 3)
    (hgrad : gradient f x ≠ 0) (hδ : 0 < δ)
    (hrel : ∀ μ ∈ Set.Ioo (0 : ℝ) μ₀,
      Real.sqrt (∫ u, ‖sphereOracle f μ x u - gradient f x‖ ^ 2
        ∂uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin d)) m) / ‖gradient f x‖ ≤ δ) :
    ((d : ℝ) - 1) / δ ^ 2 ≤ (m : ℝ) :=
  thm_accuracy_sphere_limit_lb_of_region hd hm hf hp hΔ le_rfl hμ₀
    (sublevelSet_subset_smoothRegion le_rfl hx)
    (by simpa only [zero_add] using hfin) hgrad hδ hrel

/-- Sharp `μ → 0` unit-sphere sample complexity lower bound for the `r = μ` family over
`μ ∈ (0, μ₀)`. -/
theorem thm_accuracy_sphere_limit_lb {d m p : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothObjective p L f) (hp : 3 ≤ p)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ μ₀ δ : ℝ} (hΔ : 0 ≤ Δ₀) (hμ₀ : 0 < μ₀)
    (hx : ∀ μ ∈ Set.Ioo (0 : ℝ) μ₀, x ∈ smoothRegion f x₀ Δ₀ μ)
    (hfin : HasFiniteDerivBounds f x₀ Δ₀ (2 * μ₀) 3) (hgrad : gradient f x ≠ 0) (hδ : 0 < δ)
    (hrel : ∀ μ ∈ Set.Ioo (0 : ℝ) μ₀,
      Real.sqrt (∫ u, ‖sphereOracle f μ x u - gradient f x‖ ^ 2
        ∂uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin d)) m) / ‖gradient f x‖ ≤ δ) :
    ((d : ℝ) - 1) / δ ^ 2 ≤ (m : ℝ) := by
  have hd_sub_nn : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hd)
  rcases eq_or_lt_of_le hd_sub_nn with hd1 | hd_gt1
  · have h0 : ((d : ℝ) - 1) / δ ^ 2 = 0 := by rw [← hd1, zero_div]
    rw [h0]
    exact Nat.cast_nonneg m
  · have hG_pos : 0 < ‖gradient f x‖ := norm_pos_iff.mpr hgrad
    let M₃₀ := derivBound f x₀ Δ₀ (2 * μ₀) 3
    have hM₃₀_nn : 0 ≤ M₃₀ := derivBound_nonneg f x₀ Δ₀ (2 * μ₀) 3
    refine le_of_forall_Ioo_sq_mul_le (div_nonneg hd_sub_nn (sq_nonneg δ)) fun c hc ↦ ?_
    have htarget_pos : 0 < (1 - c) * Real.sqrt ((d : ℝ) - 1) * ‖gradient f x‖ :=
      mul_pos (mul_pos (sub_pos.mpr hc.2) (Real.sqrt_pos.mpr hd_gt1)) hG_pos
    obtain ⟨μ, hμ_mem, hμ_le⟩ := exists_Ioo_mul_sq_le hμ₀ (by positivity : 0 ≤ (d : ℝ) * M₃₀ / 6)
      htarget_pos
    have hfin_μ : HasFiniteDerivBounds f x₀ Δ₀ (2 * μ) 3 :=
      hfin.mono_radius (by linarith [hμ_mem.2])
    have hM₃_mono : derivBound f x₀ Δ₀ (2 * μ) 3 ≤ M₃₀ :=
      derivBound_mono_radius hΔ (by linarith [hμ_mem.1]) (by linarith [hμ_mem.2])
        hfin (by norm_num) le_rfl
    have hbias : ((d : ℝ) * μ ^ 2 / 6) * derivBound f x₀ Δ₀ (2 * μ) 3 ≤
        (1 - c) * Real.sqrt ((d : ℝ) - 1) * ‖gradient f x‖ := by
      have h1 : ((d : ℝ) * μ ^ 2 / 6) * derivBound f x₀ Δ₀ (2 * μ) 3 ≤
          ((d : ℝ) * μ ^ 2 / 6) * M₃₀ :=
        mul_le_mul_of_nonneg_left hM₃_mono (by positivity)
      have h2 : ((d : ℝ) * μ ^ 2 / 6) * M₃₀ = ((d : ℝ) * M₃₀ / 6) * μ ^ 2 := by ring
      linarith
    have hres := (thm_accuracy_sphere_sample_lb_of_factor_of_region hd hm hf hp hμ_mem.1 hc
      (hx μ hμ_mem) (by simpa only [two_mul] using hfin_μ) hgrad hδ
      (by simpa only [two_mul] using hbias)).2 (hrel μ hμ_mem)
    simpa only [mul_div_assoc] using hres

end RandomisedSampleComplexity

/-! ### 3. Theorem 11(ii): Spherical-Design Oracle Accuracy and `N = d + 1` Separation -/

section DesignOracleAccuracy

/-- Relative error guarantee for `designOracle` on `smoothRegion f x₀ Δ₀ r`: for a spherical
`t`-design (`t \ge 2`), if `\frac{d}{6}\mu^2 M_3(x_0, \Delta_0, r + \mu) \le
\delta \Vert \nabla f(x)\Vert`, then the relative gradient error is at most `\delta`. -/
theorem thm_accuracy_design_of_region {d N t p : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ p f) (hp : 3 ≤ p) {u : Fin N → EuclideanSpace ℝ (Fin d)}
    (hu : IsSphericalDesignVec t u) (ht : 2 ≤ t) {μ : ℝ} (hμ : 0 < μ)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ r δ : ℝ} (hx : x ∈ smoothRegion f x₀ Δ₀ r)
    (hfin : HasFiniteDerivBounds f x₀ Δ₀ (r + μ) p) (hgrad : gradient f x ≠ 0)
    (hbound : ((d : ℝ) * μ ^ 2 / 6) * derivBound f x₀ Δ₀ (r + μ) 3 ≤
      δ * ‖gradient f x‖) :
    ‖designOracle u f μ x - gradient f x‖ / ‖gradient f x‖ ≤ δ := by
  have hG_pos : 0 < ‖gradient f x‖ := norm_pos_iff.mpr hgrad
  have hbias := lem_bias_i_of_region hf hp hu ht hμ hx hfin
  refine (div_le_iff₀ hG_pos).mpr ?_
  calc
    ‖designOracle u f μ x - gradient f x‖
        ≤ ((d : ℝ) / 6) * μ ^ 2 * derivBound f x₀ Δ₀ (r + μ) 3 := hbias
    _ = ((d : ℝ) * μ ^ 2 / 6) * derivBound f x₀ Δ₀ (r + μ) 3 := by ring
    _ ≤ δ * ‖gradient f x‖ := hbound

/-- Square-root `\mu_\delta` relative-error guarantee for `designOracle` on
`smoothRegion f x₀ Δ₀ r` when `0 < derivBound f x₀ Δ₀ (r + μ) 3`. -/
theorem thm_accuracy_design_of_region_of_le_sqrt {d N t p : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ p f) (hp : 3 ≤ p) {u : Fin N → EuclideanSpace ℝ (Fin d)}
    (hu : IsSphericalDesignVec t u) (ht : 2 ≤ t) {μ : ℝ} (hμ : 0 < μ)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ r δ : ℝ} (hx : x ∈ smoothRegion f x₀ Δ₀ r)
    (hfin : HasFiniteDerivBounds f x₀ Δ₀ (r + μ) p) (hgrad : gradient f x ≠ 0)
    (hM₃_pos : 0 < derivBound f x₀ Δ₀ (r + μ) 3)
    (hμ_le : μ ≤ Real.sqrt (6 * δ * ‖gradient f x‖ /
      ((d : ℝ) * derivBound f x₀ Δ₀ (r + μ) 3))) :
    ‖designOracle u f μ x - gradient f x‖ / ‖gradient f x‖ ≤ δ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hu.one_le_dim
  have hs_pos : 0 < Real.sqrt (6 * δ * ‖gradient f x‖ /
      ((d : ℝ) * derivBound f x₀ Δ₀ (r + μ) 3)) := hμ.trans_le hμ_le
  have harg_pos : 0 < 6 * δ * ‖gradient f x‖ /
      ((d : ℝ) * derivBound f x₀ Δ₀ (r + μ) 3) := Real.sqrt_pos.mp hs_pos
  have hsq : μ ^ 2 ≤ 6 * δ * ‖gradient f x‖ / ((d : ℝ) * derivBound f x₀ Δ₀ (r + μ) 3) := by
    calc
      μ ^ 2 ≤ (Real.sqrt (6 * δ * ‖gradient f x‖ /
          ((d : ℝ) * derivBound f x₀ Δ₀ (r + μ) 3))) ^ 2 :=
        pow_le_pow_left₀ hμ.le hμ_le 2
      _ = 6 * δ * ‖gradient f x‖ / ((d : ℝ) * derivBound f x₀ Δ₀ (r + μ) 3) :=
        Real.sq_sqrt harg_pos.le
  have hmul := (le_div_iff₀ (mul_pos hd_pos hM₃_pos)).mp hsq
  exact thm_accuracy_design_of_region hf hp hu ht hμ hx hfin hgrad (by linarith)

/-- Relative error guarantee for `designOracle` on `sublevelSet f x₀ Δ₀` (`r = 0`). -/
theorem thm_accuracy_design_sublevel {d N t p : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ p f) (hp : 3 ≤ p) {u : Fin N → EuclideanSpace ℝ (Fin d)}
    (hu : IsSphericalDesignVec t u) (ht : 2 ≤ t) {μ : ℝ} (hμ : 0 < μ)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ δ : ℝ} (hx : x ∈ sublevelSet f x₀ Δ₀)
    (hfin : HasFiniteDerivBounds f x₀ Δ₀ μ p) (hgrad : gradient f x ≠ 0)
    (hbound : ((d : ℝ) * μ ^ 2 / 6) * derivBound f x₀ Δ₀ μ 3 ≤ δ * ‖gradient f x‖) :
    ‖designOracle u f μ x - gradient f x‖ / ‖gradient f x‖ ≤ δ :=
  thm_accuracy_design_of_region hf hp hu ht hμ (sublevelSet_subset_smoothRegion le_rfl hx)
    (by simpa only [zero_add] using hfin) hgrad (by simpa only [zero_add] using hbound)

/-- Square-root `\mu_\delta` relative-error guarantee for `designOracle` on
`sublevelSet f x₀ Δ₀` (`r = 0`). -/
theorem thm_accuracy_design_sublevel_of_le_sqrt {d N t p : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ p f) (hp : 3 ≤ p) {u : Fin N → EuclideanSpace ℝ (Fin d)}
    (hu : IsSphericalDesignVec t u) (ht : 2 ≤ t) {μ : ℝ} (hμ : 0 < μ)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ δ : ℝ} (hx : x ∈ sublevelSet f x₀ Δ₀)
    (hfin : HasFiniteDerivBounds f x₀ Δ₀ μ p) (hgrad : gradient f x ≠ 0)
    (hM₃_pos : 0 < derivBound f x₀ Δ₀ μ 3)
    (hμ_le : μ ≤ Real.sqrt (6 * δ * ‖gradient f x‖ / ((d : ℝ) * derivBound f x₀ Δ₀ μ 3))) :
    ‖designOracle u f μ x - gradient f x‖ / ‖gradient f x‖ ≤ δ :=
  thm_accuracy_design_of_region_of_le_sqrt hf hp hu ht hμ
    (sublevelSet_subset_smoothRegion le_rfl hx) (by simpa only [zero_add] using hfin) hgrad
    (by simpa only [zero_add] using hM₃_pos) (by simpa only [zero_add] using hμ_le)

/-- Relative error guarantee for `designOracle` on `smoothRegion f x₀ Δ₀ μ` using
`M_3(x_0, \Delta_0, 2 \mu)`. -/
theorem thm_accuracy_design {d N t p : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ p f) (hp : 3 ≤ p) {u : Fin N → EuclideanSpace ℝ (Fin d)}
    (hu : IsSphericalDesignVec t u) (ht : 2 ≤ t) {μ : ℝ} (hμ : 0 < μ)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ δ : ℝ} (hx : x ∈ smoothRegion f x₀ Δ₀ μ)
    (hfin : HasFiniteDerivBounds f x₀ Δ₀ (2 * μ) p) (hgrad : gradient f x ≠ 0)
    (hbound : ((d : ℝ) * μ ^ 2 / 6) * derivBound f x₀ Δ₀ (2 * μ) 3 ≤ δ * ‖gradient f x‖) :
    ‖designOracle u f μ x - gradient f x‖ / ‖gradient f x‖ ≤ δ :=
  thm_accuracy_design_of_region hf hp hu ht hμ hx (by simpa only [two_mul] using hfin) hgrad
    (by simpa only [two_mul] using hbound)

/-- Square-root `\mu_\delta` relative-error guarantee for `designOracle` on
`smoothRegion f x₀ Δ₀ μ` using `M_3(x_0, \Delta_0, 2 \mu)`. -/
theorem thm_accuracy_design_of_le_sqrt {d N t p : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ p f) (hp : 3 ≤ p) {u : Fin N → EuclideanSpace ℝ (Fin d)}
    (hu : IsSphericalDesignVec t u) (ht : 2 ≤ t) {μ : ℝ} (hμ : 0 < μ)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ δ : ℝ} (hx : x ∈ smoothRegion f x₀ Δ₀ μ)
    (hfin : HasFiniteDerivBounds f x₀ Δ₀ (2 * μ) p) (hgrad : gradient f x ≠ 0)
    (hM₃_pos : 0 < derivBound f x₀ Δ₀ (2 * μ) 3)
    (hμ_le : μ ≤ Real.sqrt (6 * δ * ‖gradient f x‖ /
      ((d : ℝ) * derivBound f x₀ Δ₀ (2 * μ) 3))) :
    ‖designOracle u f μ x - gradient f x‖ / ‖gradient f x‖ ≤ δ :=
  thm_accuracy_design_of_region_of_le_sqrt hf hp hu ht hμ hx (by simpa only [two_mul] using hfin)
    hgrad (by simpa only [two_mul] using hM₃_pos) (by simpa only [two_mul] using hμ_le)

/-- Non-circular fixed-`\mu_0` accuracy threshold on `smoothRegion f x₀ Δ₀ r`: given a fixed
outer bound `M_{3,0} = M_3(x_0, \Delta_0, r + \mu_0)`, there is an explicit threshold
`\mu_\delta > 0` such that every `\mu \in (0, \mu_\delta]` attains relative error at most
`\delta`. -/
theorem thm_accuracy_design_threshold_of_region {d N t p : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ p f) (hp : 3 ≤ p) {u : Fin N → EuclideanSpace ℝ (Fin d)}
    (hu : IsSphericalDesignVec t u) (ht : 2 ≤ t) {x₀ x : EuclideanSpace ℝ (Fin d)}
    {Δ₀ r μ₀ δ : ℝ} (hΔ : 0 ≤ Δ₀) (hr : 0 ≤ r) (hμ₀ : 0 < μ₀)
    (hx : x ∈ smoothRegion f x₀ Δ₀ r) (hfin : HasFiniteDerivBounds f x₀ Δ₀ (r + μ₀) p)
    (hgrad : gradient f x ≠ 0) (hδ : 0 < δ) :
    let M₃₀ := derivBound f x₀ Δ₀ (r + μ₀) 3
    let μ_δ := if M₃₀ = 0 then μ₀
      else min μ₀ (Real.sqrt (6 * δ * ‖gradient f x‖ / ((d : ℝ) * M₃₀)))
    0 < μ_δ ∧ ∀ μ ∈ Set.Ioc (0 : ℝ) μ_δ,
      ‖designOracle u f μ x - gradient f x‖ / ‖gradient f x‖ ≤ δ := by
  intro M₃₀ μ_δ
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hu.one_le_dim
  have hG_pos : 0 < ‖gradient f x‖ := norm_pos_iff.mpr hgrad
  have hM₃₀_nn : 0 ≤ M₃₀ := derivBound_nonneg f x₀ Δ₀ (r + μ₀) 3
  by_cases h0 : M₃₀ = 0
  · have hμδ_eq : μ_δ = μ₀ := ite_eq_left_iff.mpr fun h ↦ (h h0).elim
    refine ⟨hμδ_eq ▸ hμ₀, fun μ hμ_mem ↦ ?_⟩
    rw [hμδ_eq] at hμ_mem
    have hfin_μ : HasFiniteDerivBounds f x₀ Δ₀ (r + μ) p :=
      hfin.mono_radius (by linarith [hμ_mem.2])
    have hM₃_le : derivBound f x₀ Δ₀ (r + μ) 3 ≤ M₃₀ :=
      derivBound_mono_radius hΔ (by linarith [hμ_mem.1]) (by linarith [hμ_mem.2])
        hfin (by norm_num) hp
    have hM₃_eq : derivBound f x₀ Δ₀ (r + μ) 3 = 0 :=
      le_antisymm (h0 ▸ hM₃_le) (derivBound_nonneg f x₀ Δ₀ (r + μ) 3)
    refine thm_accuracy_design_of_region hf hp hu ht hμ_mem.1 hx hfin_μ hgrad ?_
    rw [hM₃_eq, mul_zero]
    positivity
  · have hM₃₀_pos : 0 < M₃₀ := lt_of_le_of_ne hM₃₀_nn (Ne.symm h0)
    have hμδ_eq : μ_δ = min μ₀ (Real.sqrt (6 * δ * ‖gradient f x‖ / ((d : ℝ) * M₃₀))) :=
      ite_eq_right_iff.mpr fun h ↦ (h0 h).elim
    have hs_pos : 0 < Real.sqrt (6 * δ * ‖gradient f x‖ / ((d : ℝ) * M₃₀)) :=
      Real.sqrt_pos.mpr (div_pos (by positivity) (mul_pos hd_pos hM₃₀_pos))
    have hμδ_pos : 0 < μ_δ := hμδ_eq ▸ lt_min hμ₀ hs_pos
    refine ⟨hμδ_pos, fun μ hμ_mem ↦ ?_⟩
    rw [hμδ_eq] at hμ_mem
    have hμ_le_μ₀ : μ ≤ μ₀ := hμ_mem.2.trans (min_le_left _ _)
    have hfin_μ : HasFiniteDerivBounds f x₀ Δ₀ (r + μ) p :=
      hfin.mono_radius (by linarith)
    have hM₃_le : derivBound f x₀ Δ₀ (r + μ) 3 ≤ M₃₀ :=
      derivBound_mono_radius hΔ (by linarith [hμ_mem.1]) (by linarith) hfin (by norm_num) hp
    have hμ_le_sq : μ ^ 2 ≤ 6 * δ * ‖gradient f x‖ / ((d : ℝ) * M₃₀) := by
      have h1 : μ ≤ Real.sqrt (6 * δ * ‖gradient f x‖ / ((d : ℝ) * M₃₀)) :=
        hμ_mem.2.trans (min_le_right _ _)
      calc
        μ ^ 2 ≤ (Real.sqrt (6 * δ * ‖gradient f x‖ / ((d : ℝ) * M₃₀))) ^ 2 :=
          pow_le_pow_left₀ hμ_mem.1.le h1 2
        _ = 6 * δ * ‖gradient f x‖ / ((d : ℝ) * M₃₀) :=
          Real.sq_sqrt (div_nonneg (by positivity) (mul_pos hd_pos hM₃₀_pos).le)
    have hbound₀ : ((d : ℝ) * μ ^ 2 / 6) * M₃₀ ≤ δ * ‖gradient f x‖ := by
      have := (le_div_iff₀ (mul_pos hd_pos hM₃₀_pos)).mp hμ_le_sq
      linarith
    have hbound : ((d : ℝ) * μ ^ 2 / 6) * derivBound f x₀ Δ₀ (r + μ) 3 ≤ δ * ‖gradient f x‖ :=
      (mul_le_mul_of_nonneg_left hM₃_le (by positivity)).trans hbound₀
    exact thm_accuracy_design_of_region hf hp hu ht hμ_mem.1 hx hfin_μ hgrad hbound

/-- Non-circular fixed-`\mu_0` accuracy threshold on `sublevelSet f x₀ Δ₀` (`r = 0`). -/
theorem thm_accuracy_design_threshold_sublevel {d N t p : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ p f) (hp : 3 ≤ p) {u : Fin N → EuclideanSpace ℝ (Fin d)}
    (hu : IsSphericalDesignVec t u) (ht : 2 ≤ t) {x₀ x : EuclideanSpace ℝ (Fin d)}
    {Δ₀ μ₀ δ : ℝ} (hΔ : 0 ≤ Δ₀) (hμ₀ : 0 < μ₀) (hx : x ∈ sublevelSet f x₀ Δ₀)
    (hfin : HasFiniteDerivBounds f x₀ Δ₀ μ₀ p) (hgrad : gradient f x ≠ 0) (hδ : 0 < δ) :
    let M₃₀ := derivBound f x₀ Δ₀ μ₀ 3
    let μ_δ := if M₃₀ = 0 then μ₀
      else min μ₀ (Real.sqrt (6 * δ * ‖gradient f x‖ / ((d : ℝ) * M₃₀)))
    0 < μ_δ ∧ ∀ μ ∈ Set.Ioc (0 : ℝ) μ_δ,
      ‖designOracle u f μ x - gradient f x‖ / ‖gradient f x‖ ≤ δ := by
  simpa only [zero_add] using thm_accuracy_design_threshold_of_region hf hp hu ht hΔ le_rfl hμ₀
    (sublevelSet_subset_smoothRegion le_rfl hx) (by simpa only [zero_add] using hfin) hgrad hδ

/-- Simplex `2`-design instantiation (`N = d + 1` independent of `\delta`): for every `d \ge 1`,
there exists a fixed `(d + 1)`-point spherical `2`-design `u` (independent of `\delta`) attaining
every target relative accuracy `\delta > 0` for all `\mu \in (0, \mu_\delta]`. -/
theorem thm_accuracy_design_simplex {d p : ℕ} (hd : 1 ≤ d) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ p f) (hp : 3 ≤ p) {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ r μ₀ : ℝ}
    (hΔ : 0 ≤ Δ₀) (hr : 0 ≤ r) (hμ₀ : 0 < μ₀) (hx : x ∈ smoothRegion f x₀ Δ₀ r)
    (hfin : HasFiniteDerivBounds f x₀ Δ₀ (r + μ₀) p) (hgrad : gradient f x ≠ 0) :
    ∃ u : Fin (d + 1) → EuclideanSpace ℝ (Fin d), IsSphericalDesignVec 2 u ∧
      ∀ δ : ℝ, 0 < δ → ∃ μ_δ : ℝ, 0 < μ_δ ∧ ∀ μ ∈ Set.Ioc (0 : ℝ) μ_δ,
        ‖designOracle u f μ x - gradient f x‖ / ‖gradient f x‖ ≤ δ := by
  obtain ⟨u, hu⟩ := exists_simplex_design d hd
  refine ⟨u, hu, fun δ hδ ↦ ?_⟩
  obtain ⟨hpos, hacc⟩ := thm_accuracy_design_threshold_of_region hf hp hu le_rfl hΔ hr hμ₀ hx
    hfin hgrad hδ
  exact ⟨_, hpos, hacc⟩

end DesignOracleAccuracy

/-! ### 4. Remark 5 (`rem:design-removes`): Zero Sampling Variance vs. Randomised Variance Floor -/

section DesignRemovesRemark

/-- The spherical-design oracle is deterministic (zero sampling variance under the Dirac
point-mass on `u`) with `O(\mu^2)` relative error vanishing as `\mu \to 0^+`, whereas both the
Gaussian and unit-sphere randomised oracles retain a `\mu`-independent sampling-variance floor as
`\mu \to 0^+`. -/
theorem rem_design_removes {d N t m p : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothObjective p L f) (hp : 3 ≤ p)
    {u : Fin N → EuclideanSpace ℝ (Fin d)} (hu : IsSphericalDesignVec t u) (ht : 2 ≤ t)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ r μ₀ M₃ : ℝ} (hΔ : 0 ≤ Δ₀) (hr : 0 ≤ r)
    (hμ₀ : 0 < μ₀) (hx : x ∈ smoothRegion f x₀ Δ₀ r)
    (hfin : HasFiniteDerivBounds f x₀ Δ₀ (r + μ₀) p)
    (hM₃ : ∀ y : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ 3 f y‖ ≤ M₃)
    (hgrad : gradient f x ≠ 0) :
    (∀ μ : ℝ, ∫ v, ‖designOracle v f μ x -
        ∫ w, designOracle w f μ x ∂Measure.dirac u‖ ^ 2 ∂Measure.dirac u = 0) ∧
      (∀ μ ∈ Set.Ioo (0 : ℝ) μ₀,
        ‖designOracle u f μ x - gradient f x‖ / ‖gradient f x‖ ≤
          ((d : ℝ) * μ ^ 2 / 6) * derivBound f x₀ Δ₀ (r + μ₀) 3 / ‖gradient f x‖) ∧
      Tendsto (fun μ ↦ ‖designOracle u f μ x - gradient f x‖ / ‖gradient f x‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      (∀ c ∈ Set.Ioo (0 : ℝ) 1, ∃ μ₁ ∈ Set.Ioo (0 : ℝ) μ₀, ∀ μ ∈ Set.Ioo (0 : ℝ) μ₁,
        c * Real.sqrt (((d : ℝ) + 1) / (m : ℝ)) ≤
          Real.sqrt (∫ v, ‖gaussianOracle f μ x v - gradient f x‖ ^ 2
            ∂gaussianBatchMeasure d m) / ‖gradient f x‖ ∧
        c * Real.sqrt (((d : ℝ) - 1) / (m : ℝ)) ≤
          Real.sqrt (∫ v, ‖sphereOracle f μ x v - gradient f x‖ ^ 2
            ∂uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin d)) m) / ‖gradient f x‖) := by
  have hG_pos : 0 < ‖gradient f x‖ := norm_pos_iff.mpr hgrad
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ x)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let M₃₀ := derivBound f x₀ Δ₀ (r + μ₀) 3
  have hM₃₀_nn : 0 ≤ M₃₀ := derivBound_nonneg f x₀ Δ₀ (r + μ₀) 3
  have hdesign_bound : ∀ μ ∈ Set.Ioo (0 : ℝ) μ₀,
      ‖designOracle u f μ x - gradient f x‖ / ‖gradient f x‖ ≤
        ((d : ℝ) * μ ^ 2 / 6) * M₃₀ / ‖gradient f x‖ := by
    intro μ hμ_mem
    have hfin_μ : HasFiniteDerivBounds f x₀ Δ₀ (r + μ) p :=
      hfin.mono_radius (by linarith [hμ_mem.2])
    have hM₃_mono : derivBound f x₀ Δ₀ (r + μ) 3 ≤ M₃₀ :=
      derivBound_mono_radius hΔ (by linarith [hμ_mem.1]) (by linarith [hμ_mem.2])
        hfin (by norm_num) hp
    have hbias := lem_bias_i_of_region hf.contDiff hp hu ht hμ_mem.1 hx hfin_μ
    refine div_le_div_of_nonneg_right ?_ hG_pos.le
    calc
      ‖designOracle u f μ x - gradient f x‖
          ≤ ((d : ℝ) / 6) * μ ^ 2 * derivBound f x₀ Δ₀ (r + μ) 3 := hbias
      _ = ((d : ℝ) * μ ^ 2 / 6) * derivBound f x₀ Δ₀ (r + μ) 3 := by ring
      _ ≤ ((d : ℝ) * μ ^ 2 / 6) * M₃₀ := mul_le_mul_of_nonneg_left hM₃_mono (by positivity)
  refine ⟨fun μ ↦ ?_, hdesign_bound, ?_, fun c hc ↦ ?_⟩
  · have hm_int : ∫ w, designOracle w f μ x ∂Measure.dirac u = designOracle u f μ x :=
      integral_dirac (fun w ↦ designOracle w f μ x) u
    rw [hm_int]
    simp [integral_dirac]
  · have hmem : Set.Ioo (0 : ℝ) μ₀ ∈ 𝓝[>] (0 : ℝ) := by
      rw [← Set.Ioi_inter_Iio]
      exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hμ₀))
    have htend_rhs : Tendsto (fun μ : ℝ ↦ ((d : ℝ) * μ ^ 2 / 6) * M₃₀ / ‖gradient f x‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous fun μ : ℝ ↦ ((d : ℝ) * μ ^ 2 / 6) * M₃₀ / ‖gradient f x‖ := by
        fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs ?_ ?_
    · filter_upwards with μ
      exact div_nonneg (norm_nonneg _) hG_pos.le
    · filter_upwards [hmem] with μ hμ_mem
      exact hdesign_bound μ hμ_mem
  · let D : ℝ := (d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4) * ((d : ℝ) + 6)
    have hD_nn : 0 ≤ D := by dsimp [D]; positivity
    have hcoeff_nn : 0 ≤ (M₃ * Real.sqrt D) / 6 + ((d : ℝ) * M₃₀) / 6 :=
      add_nonneg (div_nonneg (mul_nonneg hM₃_nn (Real.sqrt_nonneg D)) (by norm_num))
        (div_nonneg (mul_nonneg (Nat.cast_nonneg d) hM₃₀_nn) (by norm_num))
    let target : ℝ := min ((1 - c) * Real.sqrt ((d : ℝ) + 1) * ‖gradient f x‖)
      ((1 - c) * Real.sqrt ((d : ℝ) - 1) * ‖gradient f x‖)
    have hd_sub_nn : (0 : ℝ) ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hd)
    by_cases hd1 : d = 1
    · have htarget_pos : 0 < (1 - c) * Real.sqrt ((d : ℝ) + 1) * ‖gradient f x‖ :=
        mul_pos (mul_pos (sub_pos.mpr hc.2) (Real.sqrt_pos.mpr (by positivity))) hG_pos
      have hcoeffG_nn : 0 ≤ M₃ * Real.sqrt D / 6 :=
        div_nonneg (mul_nonneg hM₃_nn (Real.sqrt_nonneg D)) (by norm_num)
      obtain ⟨μ₁, hμ₁_mem, hμ₁_le⟩ := exists_Ioo_mul_sq_le hμ₀ hcoeffG_nn htarget_pos
      refine ⟨μ₁, hμ₁_mem, fun μ hμ_mem ↦ ⟨?_, ?_⟩⟩
      · have hμ_sq : μ ^ 2 ≤ μ₁ ^ 2 := pow_le_pow_left₀ hμ_mem.1.le hμ_mem.2.le 2
        have hbias : (μ ^ 2 / 6) * M₃ * Real.sqrt D ≤
            (1 - c) * Real.sqrt ((d : ℝ) + 1) * ‖gradient f x‖ := by
          have h1 : (M₃ * Real.sqrt D / 6) * μ ^ 2 ≤ (M₃ * Real.sqrt D / 6) * μ₁ ^ 2 :=
            mul_le_mul_of_nonneg_left hμ_sq hcoeffG_nn
          linarith
        exact relRMSE_lb_of_scaled_diff (by positivity) hG_pos hbias
          (prop_rand_error_G_iii_iv hm hf hp hμ_mem.1 hM₃ x).2.2.1
      · have hd1_sub : (d : ℝ) - 1 = 0 := by simp [hd1]
        rw [hd1_sub, zero_div, Real.sqrt_zero, mul_zero]
        positivity
    · have hd_gt1 : 0 < (d : ℝ) - 1 := by
        have : 2 ≤ d := by omega
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast this
        linarith
      have htarget_pos : 0 < target :=
        lt_min (mul_pos (mul_pos (sub_pos.mpr hc.2) (Real.sqrt_pos.mpr (by positivity))) hG_pos)
          (mul_pos (mul_pos (sub_pos.mpr hc.2) (Real.sqrt_pos.mpr hd_gt1)) hG_pos)
      obtain ⟨μ₁, hμ₁_mem, hμ₁_le⟩ := exists_Ioo_mul_sq_le hμ₀ hcoeff_nn htarget_pos
      refine ⟨μ₁, hμ₁_mem, fun μ hμ_mem ↦ ⟨?_, ?_⟩⟩
      · have hμ_sq : μ ^ 2 ≤ μ₁ ^ 2 := pow_le_pow_left₀ hμ_mem.1.le hμ_mem.2.le 2
        have hbiasG : (μ ^ 2 / 6) * M₃ * Real.sqrt D ≤
            (1 - c) * Real.sqrt ((d : ℝ) + 1) * ‖gradient f x‖ := by
          have hadd_nn : 0 ≤ (d : ℝ) * M₃₀ / 6 :=
            div_nonneg (mul_nonneg (Nat.cast_nonneg d) hM₃₀_nn) (by norm_num)
          have h1 : (M₃ * Real.sqrt D / 6) * μ ^ 2 ≤
              (M₃ * Real.sqrt D / 6 + (d : ℝ) * M₃₀ / 6) * μ₁ ^ 2 :=
            mul_le_mul (le_add_of_nonneg_right hadd_nn) hμ_sq (sq_nonneg μ) hcoeff_nn
          have h2 := h1.trans hμ₁_le
          have h3 : target ≤ (1 - c) * Real.sqrt ((d : ℝ) + 1) * ‖gradient f x‖ := min_le_left _ _
          linarith
        exact relRMSE_lb_of_scaled_diff (by positivity) hG_pos hbiasG
          (prop_rand_error_G_iii_iv hm hf hp hμ_mem.1 hM₃ x).2.2.1
      · have hμ_lt_μ₀ : μ < μ₀ := hμ_mem.2.trans hμ₁_mem.2
        have hfin_μ : HasFiniteDerivBounds f x₀ Δ₀ (r + μ) 3 :=
          (hfin.of_le_order hp).mono_radius (by linarith)
        have hM₃_mono : derivBound f x₀ Δ₀ (r + μ) 3 ≤ M₃₀ :=
          derivBound_mono_radius hΔ (by linarith [hμ_mem.1]) (by linarith) hfin (by norm_num) hp
        have hμ_sq : μ ^ 2 ≤ μ₁ ^ 2 := pow_le_pow_left₀ hμ_mem.1.le hμ_mem.2.le 2
        have hbiasS : ((d : ℝ) * μ ^ 2 / 6) * derivBound f x₀ Δ₀ (r + μ) 3 ≤
            (1 - c) * Real.sqrt ((d : ℝ) - 1) * ‖gradient f x‖ := by
          have h1 : ((d : ℝ) * μ ^ 2 / 6) * derivBound f x₀ Δ₀ (r + μ) 3 ≤
              ((d : ℝ) * μ ^ 2 / 6) * M₃₀ :=
            mul_le_mul_of_nonneg_left hM₃_mono (by positivity)
          have hadd_nn : 0 ≤ M₃ * Real.sqrt D / 6 :=
            div_nonneg (mul_nonneg hM₃_nn (Real.sqrt_nonneg D)) (by norm_num)
          have h2 : ((d : ℝ) * M₃₀ / 6) * μ ^ 2 ≤
              (M₃ * Real.sqrt D / 6 + (d : ℝ) * M₃₀ / 6) * μ₁ ^ 2 :=
            mul_le_mul (le_add_of_nonneg_left hadd_nn) hμ_sq (sq_nonneg μ) hcoeff_nn
          have h3 : target ≤ (1 - c) * Real.sqrt ((d : ℝ) - 1) * ‖gradient f x‖ :=
            min_le_right _ _
          linarith
        exact relRMSE_lb_of_scaled_diff hd_sub_nn hG_pos hbiasS
          (prop_rand_error_S_iii_iv_of_region hd hm hf hp hμ_mem.1 hx hfin_μ).2.2.1

end DesignRemovesRemark

/-! ### 5. Section 6.3 (`sec:numerics-nonsmooth`): Non-Differentiable Max-of-Quadratics -/

section MaxOfQuadratics

/-- Convex max-of-quadratics objective
`f(x) = \max_{1 \le j \le J} (\frac{1}{2} x^\top A_j x + \langle b_j, x\rangle)`. -/
def maxQuadObj {d J : ℕ} (hJ : 1 ≤ J) (A : Fin J → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin J → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ fun j ↦
    (2⁻¹ : ℝ) * dotProduct x.ofLp ((A j) *ᵥ x.ofLp) + ⟪b j, x⟫

/-- Unapplied definitional equality for `maxQuadObj`. -/
theorem maxQuadObj_def {d J : ℕ} (hJ : 1 ≤ J) (A : Fin J → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin J → EuclideanSpace ℝ (Fin d)) :
    maxQuadObj hJ A b = fun x ↦ Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ fun j ↦
      (2⁻¹ : ℝ) * dotProduct x.ofLp ((A j) *ᵥ x.ofLp) + ⟪b j, x⟫ := by
  rfl

/-- Applied unfolding lemma for `maxQuadObj`. -/
@[simp]
theorem maxQuadObj_apply {d J : ℕ} (hJ : 1 ≤ J) (A : Fin J → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin J → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    maxQuadObj hJ A b x = Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ fun j ↦
      (2⁻¹ : ℝ) * dotProduct x.ofLp ((A j) *ᵥ x.ofLp) + ⟪b j, x⟫ := by
  rfl

/-- Shifted Gram matrix `A = \frac{1}{d} B B^\top + \gamma I_d`. -/
def gramShiftMatrix {d : ℕ} (γ : ℝ) (B : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (d : ℝ)⁻¹ • (B * Bᵀ) + γ • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional equality for `gramShiftMatrix`. -/
theorem gramShiftMatrix_def {d : ℕ} (γ : ℝ) (B : Matrix (Fin d) (Fin d) ℝ) :
    gramShiftMatrix γ B = (d : ℝ)⁻¹ • (B * Bᵀ) + γ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rfl

/-- For `0 < \gamma`, `gramShiftMatrix \gamma B` is positive definite. -/
theorem gramShiftMatrix_posDef {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (B : Matrix (Fin d) (Fin d) ℝ) : (gramShiftMatrix γ B).PosDef := by
  have hBBt : (B * Bᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose B
  have h1 : ((d : ℝ)⁻¹ • (B * Bᵀ)).PosSemidef :=
    hBBt.smul (by positivity : (0 : ℝ) ≤ (d : ℝ)⁻¹)
  have h2 : (γ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hγ
  rw [gramShiftMatrix_def]
  exact h2.posSemidef_add h1

/-- Quadratic lower bound `x^\top (\frac{1}{d} B B^\top + \gamma I_d) x \ge \gamma \Vert x\Vert^2`
for any `\gamma \in \mathbb{R}`. -/
theorem dotProduct_mulVec_gramShiftMatrix_ge {d : ℕ} (γ : ℝ)
    (B : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    γ * ‖x‖ ^ 2 ≤ dotProduct x.ofLp (gramShiftMatrix γ B *ᵥ x.ofLp) := by
  have hBBt : (B * Bᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose B
  have hpsd_nn : 0 ≤ dotProduct x.ofLp (((d : ℝ)⁻¹ • (B * Bᵀ)) *ᵥ x.ofLp) := by
    have h1 := (hBBt.smul (by positivity : (0 : ℝ) ≤ (d : ℝ)⁻¹)).dotProduct_mulVec_nonneg x.ofLp
    simpa only [star_trivial] using h1
  have hnorm : dotProduct x.ofLp x.ofLp = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [dotProduct, sq]
  rw [gramShiftMatrix_def, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec]
  simp_rw [dotProduct_smul, smul_eq_mul]
  rw [hnorm]
  have hterm : 0 ≤ (d : ℝ)⁻¹ * dotProduct x.ofLp ((B * Bᵀ) *ᵥ x.ofLp) := by
    simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hpsd_nn
  linarith

/-- Pointwise average lower bound `f(x) \ge \frac{1}{J} \sum_{j=1}^J (\frac{1}{2} x^\top A_j x +
\langle b_j, x\rangle)` for `maxQuadObj`. -/
theorem maxQuadObj_ge_avg {d J : ℕ} (hJ : 1 ≤ J) (A : Fin J → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin J → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    (J : ℝ)⁻¹ * ∑ j : Fin J,
        ((2⁻¹ : ℝ) * dotProduct x.ofLp ((A j) *ᵥ x.ofLp) + ⟪b j, x⟫) ≤
      maxQuadObj hJ A b x := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hle : ∑ j : Fin J, ((2⁻¹ : ℝ) * dotProduct x.ofLp ((A j) *ᵥ x.ofLp) + ⟪b j, x⟫) ≤
      ∑ _j : Fin J, maxQuadObj hJ A b x :=
    Finset.sum_le_sum fun j _ ↦ Finset.le_sup' (fun k : Fin J ↦
      (2⁻¹ : ℝ) * dotProduct x.ofLp ((A k) *ᵥ x.ofLp) + ⟪b k, x⟫) (Finset.mem_univ j)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  calc
    (J : ℝ)⁻¹ * ∑ j : Fin J, ((2⁻¹ : ℝ) * dotProduct x.ofLp ((A j) *ᵥ x.ofLp) + ⟪b j, x⟫)
        ≤ (J : ℝ)⁻¹ * ((J : ℝ) * maxQuadObj hJ A b x) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hJ_pos.le)
    _ = maxQuadObj hJ A b x := by field_simp [hJ_pos.ne']

/-- Quadratic lower bound `f(x) \ge \frac{\gamma}{2} \Vert x\Vert^2` when every `A_j` satisfies
`x^\top A_j x \ge \gamma \Vert x\Vert^2` and `\sum_j b_j = 0`. -/
theorem maxQuadObj_ge_quad {d J : ℕ} (hJ : 1 ≤ J) {A : Fin J → Matrix (Fin d) (Fin d) ℝ}
    {b : Fin J → EuclideanSpace ℝ (Fin d)} {γ : ℝ}
    (hA : ∀ (j : Fin J) (x : EuclideanSpace ℝ (Fin d)),
      γ * ‖x‖ ^ 2 ≤ dotProduct x.ofLp ((A j) *ᵥ x.ofLp))
    (hb : ∑ j : Fin J, b j = 0) (x : EuclideanSpace ℝ (Fin d)) :
    (γ / 2) * ‖x‖ ^ 2 ≤ maxQuadObj hJ A b x := by
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hsum_b : ∑ j : Fin J, ⟪b j, x⟫ = 0 := by
    rw [← sum_inner, hb, inner_zero_left]
  have hsum_ge : (J : ℝ) * ((γ / 2) * ‖x‖ ^ 2) ≤
      ∑ j : Fin J, ((2⁻¹ : ℝ) * dotProduct x.ofLp ((A j) *ᵥ x.ofLp) + ⟪b j, x⟫) := by
    rw [Finset.sum_add_distrib, hsum_b, add_zero]
    calc
      (J : ℝ) * ((γ / 2) * ‖x‖ ^ 2)
          = ∑ _j : Fin J, (2⁻¹ : ℝ) * (γ * ‖x‖ ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
      _ ≤ ∑ j : Fin J, (2⁻¹ : ℝ) * dotProduct x.ofLp ((A j) *ᵥ x.ofLp) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hA j x) (by norm_num)
  calc
    (γ / 2) * ‖x‖ ^ 2 = (J : ℝ)⁻¹ * ((J : ℝ) * ((γ / 2) * ‖x‖ ^ 2)) := by
      field_simp [hJ_pos.ne']
    _ ≤ (J : ℝ)⁻¹ * ∑ j : Fin J,
        ((2⁻¹ : ℝ) * dotProduct x.ofLp ((A j) *ᵥ x.ofLp) + ⟪b j, x⟫) :=
      mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hJ_pos.le)
    _ ≤ maxQuadObj hJ A b x := maxQuadObj_ge_avg hJ A b x

/-- Evaluation at the origin: `maxQuadObj hJ A b 0 = 0`. -/
theorem maxQuadObj_zero {d J : ℕ} (hJ : 1 ≤ J) (A : Fin J → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin J → EuclideanSpace ℝ (Fin d)) : maxQuadObj hJ A b 0 = 0 := by
  rw [maxQuadObj_apply]
  exact Finset.sup'_eq_of_forall ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ _ fun j _ ↦ by simp

/-- Global optimality at `0`: under `A_j \succeq 0` and `\sum_j b_j = 0`, `0` minimizes
`maxQuadObj hJ A b` over `\mathbb{R}^d`. -/
theorem isMinOn_maxQuadObj_zero {d J : ℕ} (hJ : 1 ≤ J) {A : Fin J → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j : Fin J, (A j).PosSemidef) {b : Fin J → EuclideanSpace ℝ (Fin d)}
    (hb : ∑ j : Fin J, b j = 0) : IsMinOn (maxQuadObj hJ A b) Set.univ 0 := by
  intro x _
  rw [maxQuadObj_zero]
  have h0 := maxQuadObj_ge_quad hJ (γ := 0) (fun j y ↦ by
    have hpsd := (hA j).dotProduct_mulVec_nonneg y.ofLp
    simpa only [star_trivial, zero_mul] using hpsd) hb x
  simpa using h0

/-- Optimal objective value `f^\star = f(0) = 0` under `A_j \succeq 0` and `\sum_j b_j = 0`. -/
theorem fStar_maxQuadObj_eq_zero {d J : ℕ} (hJ : 1 ≤ J) {A : Fin J → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j : Fin J, (A j).PosSemidef) {b : Fin J → EuclideanSpace ℝ (Fin d)}
    (hb : ∑ j : Fin J, b j = 0) : fStar (maxQuadObj hJ A b) = 0 := by
  rw [fStar_def]
  have hnonneg : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ maxQuadObj hJ A b x := fun x ↦
    (maxQuadObj_zero hJ A b).symm.le.trans (isMinOn_maxQuadObj_zero hJ hA hb (mem_univ x))
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact hnonneg x⟩ ⟨0, maxQuadObj_zero hJ A b⟩
  · refine le_csInf ⟨0, ⟨0, maxQuadObj_zero hJ A b⟩⟩ ?_
    rintro _ ⟨x, rfl⟩
    exact hnonneg x

/-- Convexity of `maxQuadObj`: whenever every `A_j` is positive semidefinite, `maxQuadObj hJ A b`
is globally convex on `\mathbb{R}^d`. -/
theorem convexOn_maxQuadObj {d J : ℕ} (hJ : 1 ≤ J) {A : Fin J → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j : Fin J, (A j).PosSemidef) (b : Fin J → EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (maxQuadObj hJ A b) := by
  refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [maxQuadObj_apply]
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  have hsymm : (A j)ᵀ = A j := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (hA j).isHermitian.eq
  have hxy : dotProduct x.ofLp ((A j) *ᵥ y.ofLp) = dotProduct y.ofLp ((A j) *ᵥ x.ofLp) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.vecMul_transpose, hsymm]
  have hdiff_nn : 0 ≤ dotProduct (x - y).ofLp ((A j) *ᵥ (x - y).ofLp) := by
    simpa only [star_trivial] using (hA j).dotProduct_mulVec_nonneg (x - y).ofLp
  have hcomb :
      (2⁻¹ : ℝ) * dotProduct (a • x + c • y).ofLp ((A j) *ᵥ (a • x + c • y).ofLp) +
          ⟪b j, a • x + c • y⟫ ≤
        a * ((2⁻¹ : ℝ) * dotProduct x.ofLp ((A j) *ᵥ x.ofLp) + ⟪b j, x⟫) +
          c * ((2⁻¹ : ℝ) * dotProduct y.ofLp ((A j) *ᵥ y.ofLp) + ⟪b j, y⟫) := by
    have hlin : ⟪b j, a • x + c • y⟫ = a * ⟪b j, x⟫ + c * ⟪b j, y⟫ := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hq_exp :
        dotProduct (a • x + c • y).ofLp ((A j) *ᵥ (a • x + c • y).ofLp) =
          a ^ 2 * dotProduct x.ofLp ((A j) *ᵥ x.ofLp) +
            2 * a * c * dotProduct x.ofLp ((A j) *ᵥ y.ofLp) +
            c ^ 2 * dotProduct y.ofLp ((A j) *ᵥ y.ofLp) := by
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
        dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [hxy]
      ring
    have hdiff_exp :
        dotProduct (x - y).ofLp ((A j) *ᵥ (x - y).ofLp) =
          dotProduct x.ofLp ((A j) *ᵥ x.ofLp) - 2 * dotProduct x.ofLp ((A j) *ᵥ y.ofLp) +
            dotProduct y.ofLp ((A j) *ᵥ y.ofLp) := by
      simp only [WithLp.ofLp_sub, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
      rw [hxy]
      ring
    have ha_sq : a ^ 2 = a - a * c := by nlinarith
    have hc_sq : c ^ 2 = c - a * c := by nlinarith
    have hid :
        a * ((2⁻¹ : ℝ) * dotProduct x.ofLp ((A j) *ᵥ x.ofLp) + ⟪b j, x⟫) +
            c * ((2⁻¹ : ℝ) * dotProduct y.ofLp ((A j) *ᵥ y.ofLp) + ⟪b j, y⟫) -
          ((2⁻¹ : ℝ) * dotProduct (a • x + c • y).ofLp ((A j) *ᵥ (a • x + c • y).ofLp) +
            ⟪b j, a • x + c • y⟫) =
          (2⁻¹ : ℝ) * (a * c) * dotProduct (x - y).ofLp ((A j) *ᵥ (x - y).ofLp) := by
      rw [hlin, hq_exp, hdiff_exp, ha_sq, hc_sq]
      ring
    have hrhs_nn : 0 ≤ (2⁻¹ : ℝ) * (a * c) * dotProduct (x - y).ofLp ((A j) *ᵥ (x - y).ofLp) :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg ha hc)) hdiff_nn
    linarith
  refine hcomb.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k : Fin J ↦
      (2⁻¹ : ℝ) * dotProduct x.ofLp ((A k) *ᵥ x.ofLp) + ⟪b k, x⟫) (Finset.mem_univ j)) ha
  · exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k : Fin J ↦
      (2⁻¹ : ℝ) * dotProduct y.ofLp ((A k) *ᵥ y.ofLp) + ⟪b k, y⟫) (Finset.mem_univ j)) hc

/-- Exact subdifferential of `maxQuadObj` at the origin: for any `J \ge 1` and
positive semidefinite matrices `A_j \succeq 0`,
`\partial f(0) = \mathrm{conv}\{b_1, \dots, b_J\}`. -/
theorem subdifferential_maxQuadObj_zero {d J : ℕ} (hJ : 1 ≤ J)
    {A : Fin J → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ j : Fin J, (A j).PosSemidef)
    (b : Fin J → EuclideanSpace ℝ (Fin d)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun x ↦ (maxQuadObj hJ A b x : EReal)) 0 =
      convexHull ℝ (Set.range b) := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := maxQuadObj hJ A b
  let K : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (Set.range b)
  refine Set.Subset.antisymm ?_ ?_
  · intro v hv
    by_contra hvK
    have hK_conv : Convex ℝ K := convex_convexHull ℝ (Set.range b)
    have hK_cpt : IsCompact K := (Set.finite_range b).isCompact_convexHull (𝕜 := ℝ)
    have hK_closed : IsClosed K := hK_cpt.isClosed
    obtain ⟨l, u, hlK, hlu⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hvK
    let w : EuclideanSpace ℝ (Fin d) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm l
    have hlw (z : EuclideanSpace ℝ (Fin d)) : ⟪w, z⟫ = l z :=
      InnerProductSpace.toDual_symm_apply
    have hlt_u : ∀ j : Fin J, ⟪b j, w⟫ < u := fun j ↦ by
      rw [real_inner_comm, hlw]
      exact hlK (b j) (subset_convexHull ℝ (Set.range b) ⟨j, rfl⟩)
    have hJ_ne : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0, hJ⟩, Finset.mem_univ _⟩
    let M : ℝ := Finset.univ.sup' hJ_ne fun j ↦ ⟪b j, w⟫
    have hM_lt : M < u := by
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hJ_ne fun j ↦ ⟪b j, w⟫
      calc
        M = ⟪b j₀, w⟫ := hj₀
        _ < u := hlt_u j₀
    have hwv_gt : u < ⟪w, v⟫ := by rwa [hlw]
    let Qmax : ℝ := Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ fun j ↦
      (2⁻¹ : ℝ) * dotProduct w.ofLp ((A j) *ᵥ w.ofLp)
    have hQmax_nn : 0 ≤ Qmax := by
      have h0 : 0 ≤ (2⁻¹ : ℝ) * dotProduct w.ofLp ((A ⟨0, hJ⟩) *ᵥ w.ofLp) := by
        have := (hA ⟨0, hJ⟩).dotProduct_mulVec_nonneg w.ofLp
        simpa only [star_trivial] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) this
      exact h0.trans (Finset.le_sup' (fun j : Fin J ↦
        (2⁻¹ : ℝ) * dotProduct w.ofLp ((A j) *ᵥ w.ofLp)) (Finset.mem_univ ⟨0, hJ⟩))
    let t : ℝ := (⟪w, v⟫ - M) / (2 * (Qmax + 1))
    have ht_pos : 0 < t := div_pos (by linarith) (by linarith)
    have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ (EuclideanSpace ℝ (Fin d))) f).mp hv
      (t • w)
    rw [sub_zero, innerₗ_apply_apply, real_inner_smul_left] at hsub
    have hf0 : f 0 = 0 := maxQuadObj_zero hJ A b
    have hft : f (t • w) ≤ t ^ 2 * Qmax + t * M := by
      dsimp only [f]
      rw [maxQuadObj_apply]
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      have hq_le : (2⁻¹ : ℝ) * dotProduct w.ofLp ((A j) *ᵥ w.ofLp) ≤ Qmax :=
        Finset.le_sup' (fun k : Fin J ↦ (2⁻¹ : ℝ) * dotProduct w.ofLp ((A k) *ᵥ w.ofLp))
          (Finset.mem_univ j)
      have hb_le : ⟪b j, w⟫ ≤ M :=
        Finset.le_sup' (fun k : Fin J ↦ ⟪b k, w⟫) (Finset.mem_univ j)
      have hquad_eq :
          (2⁻¹ : ℝ) * dotProduct (t • w).ofLp ((A j) *ᵥ (t • w).ofLp) + ⟪b j, t • w⟫ =
            t ^ 2 * ((2⁻¹ : ℝ) * dotProduct w.ofLp ((A j) *ᵥ w.ofLp)) + t * ⟪b j, w⟫ := by
        simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
          smul_eq_mul, inner_smul_right]
        ring
      rw [hquad_eq]
      exact add_le_add (mul_le_mul_of_nonneg_left hq_le (sq_nonneg t))
        (mul_le_mul_of_nonneg_left hb_le ht_pos.le)
    have hdiv : ⟪w, v⟫ ≤ t * Qmax + M := by
      have hmul : t * ⟪w, v⟫ ≤ t * (t * Qmax + M) := by
        rw [hf0, zero_add] at hsub
        linarith [hsub, hft]
      exact le_of_mul_le_mul_left hmul ht_pos
    have hlt_contr : t * Qmax + M < ⟪w, v⟫ := by
      have hQ_lt : t * Qmax < (⟪w, v⟫ - M) / 2 := by
        have h1 : t * Qmax < t * (Qmax + 1) := mul_lt_mul_of_pos_left (by linarith) ht_pos
        have h2 : t * (Qmax + 1) = (⟪w, v⟫ - M) / 2 := by
          dsimp only [t]
          field_simp [(by linarith : Qmax + 1 ≠ 0)]
        linarith
      linarith
    linarith
  · refine convexHull_min ?_ (TauCeti.convex_subdifferential _ _ 0)
    rintro _ ⟨j, rfl⟩
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro x
    rw [sub_zero, innerₗ_apply_apply, real_inner_comm, maxQuadObj_zero, zero_add]
    have hpsd : 0 ≤ (2⁻¹ : ℝ) * dotProduct x.ofLp ((A j) *ᵥ x.ofLp) := by
      have := (hA j).dotProduct_mulVec_nonneg x.ofLp
      simpa only [star_trivial] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) this
    have hmem_le : (2⁻¹ : ℝ) * dotProduct x.ofLp ((A j) *ᵥ x.ofLp) + ⟪b j, x⟫ ≤
        maxQuadObj hJ A b x := by
      rw [maxQuadObj_apply]
      exact Finset.le_sup' (fun k : Fin J ↦
        (2⁻¹ : ℝ) * dotProduct x.ofLp ((A k) *ᵥ x.ofLp) + ⟪b k, x⟫) (Finset.mem_univ j)
    linarith

/-- Centered shifted-Gram construction: for any `d`, `J \ge 1`, `\gamma > 0`, raw matrices `B`,
and raw vectors `bRaw`, setting `A_j = \frac{1}{d} B_j B_j^\top + \gamma I_d` and
`b_j = \tilde b_j - \frac{1}{J}\sum_i \tilde b_i` jointly satisfies positive definiteness,
strong quadratic growth, optimality at `0`, convexity, and exact subdifferential at `0`. -/
theorem maxQuadObj_gramShiftMatrix_instantiation {d J : ℕ} (hJ : 1 ≤ J) {γ : ℝ}
    (hγ : 0 < γ) (B : Fin J → Matrix (Fin d) (Fin d) ℝ)
    (bRaw : Fin J → EuclideanSpace ℝ (Fin d)) :
    let A : Fin J → Matrix (Fin d) (Fin d) ℝ := fun j ↦ gramShiftMatrix γ (B j)
    let b : Fin J → EuclideanSpace ℝ (Fin d) :=
      fun j ↦ bRaw j - (J : ℝ)⁻¹ • ∑ i : Fin J, bRaw i
    (∀ j : Fin J, (A j).PosDef) ∧
      (∀ (j : Fin J) (x : EuclideanSpace ℝ (Fin d)),
        γ * ‖x‖ ^ 2 ≤ dotProduct x.ofLp ((A j) *ᵥ x.ofLp)) ∧
      ∑ j : Fin J, b j = 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin d), (γ / 2) * ‖x‖ ^ 2 ≤ maxQuadObj hJ A b x) ∧
      IsMinOn (maxQuadObj hJ A b) Set.univ 0 ∧
      fStar (maxQuadObj hJ A b) = 0 ∧
      ConvexOn ℝ Set.univ (maxQuadObj hJ A b) ∧
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun x ↦ (maxQuadObj hJ A b x : EReal)) 0 =
        convexHull ℝ (Set.range b) := by
  intro A b
  have hJ_ne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hA_pd : ∀ j : Fin J, (A j).PosDef := fun j ↦ gramShiftMatrix_posDef hγ (B j)
  have hA_psd : ∀ j : Fin J, (A j).PosSemidef := fun j ↦ (hA_pd j).posSemidef
  have hA_ge : ∀ (j : Fin J) (x : EuclideanSpace ℝ (Fin d)),
      γ * ‖x‖ ^ 2 ≤ dotProduct x.ofLp ((A j) *ᵥ x.ofLp) :=
    fun j x ↦ dotProduct_mulVec_gramShiftMatrix_ge γ (B j) x
  have hb_sum : ∑ j : Fin J, b j = 0 := by
    simp only [b, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hJ_ne, one_smul, sub_self]
  exact ⟨hA_pd, hA_ge, hb_sum, maxQuadObj_ge_quad hJ hA_ge hb_sum,
    isMinOn_maxQuadObj_zero hJ hA_psd hb_sum, fStar_maxQuadObj_eq_zero hJ hA_psd hb_sum,
    convexOn_maxQuadObj hJ hA_psd b, subdifferential_maxQuadObj_zero hJ hA_psd b⟩

/-- Concrete joint non-vacuity witness for `maxQuadObj`: for every `d \ge 1` and `J \ge 1`,
there exist positive-definite matrices `A_j` and centered vectors `b_j` with `\sum_j b_j = 0`
satisfying quadratic growth, convexity, zero minimum, and exact subdifferential
`\partial f(0) = \mathrm{conv}\{b_1, \dots, b_J\}` (non-singleton when `J \ge 2`). -/
theorem exists_maxQuadObj_gramShiftMatrix_witness {d J : ℕ} (hd : 1 ≤ d) (hJ : 1 ≤ J) :
    ∃ (A : Fin J → Matrix (Fin d) (Fin d) ℝ) (b : Fin J → EuclideanSpace ℝ (Fin d)),
      (∀ j : Fin J, (A j).PosDef) ∧
      (∀ (j : Fin J) (x : EuclideanSpace ℝ (Fin d)),
        (2⁻¹ : ℝ) * ‖x‖ ^ 2 ≤ dotProduct x.ofLp ((A j) *ᵥ x.ofLp)) ∧
      ∑ j : Fin J, b j = 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin d), (4⁻¹ : ℝ) * ‖x‖ ^ 2 ≤ maxQuadObj hJ A b x) ∧
      IsMinOn (maxQuadObj hJ A b) Set.univ 0 ∧
      fStar (maxQuadObj hJ A b) = 0 ∧
      ConvexOn ℝ Set.univ (maxQuadObj hJ A b) ∧
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun x ↦ (maxQuadObj hJ A b x : EReal)) 0 =
        convexHull ℝ (Set.range b) ∧
      (2 ≤ J → ∃ y z : EuclideanSpace ℝ (Fin d),
        y ≠ z ∧
        y ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun x ↦ (maxQuadObj hJ A b x : EReal)) 0 ∧
        z ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
          (fun x ↦ (maxQuadObj hJ A b x : EReal)) 0) := by
  let B : Fin J → Matrix (Fin d) (Fin d) ℝ := fun _ ↦ 1
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  let bRaw : Fin J → EuclideanSpace ℝ (Fin d) := fun j ↦ (j : ℝ) • e₀
  have hinst :=
    maxQuadObj_gramShiftMatrix_instantiation hJ (by norm_num : (0 : ℝ) < 2⁻¹) B bRaw
  refine ⟨_, _, hinst.1, hinst.2.1, hinst.2.2.1, ?_, hinst.2.2.2.2.1, hinst.2.2.2.2.2.1,
    hinst.2.2.2.2.2.2.1, hinst.2.2.2.2.2.2.2, fun hJ2 ↦ ?_⟩
  · intro x
    simpa only [show (2⁻¹ : ℝ) / 2 = (4⁻¹ : ℝ) by norm_num] using hinst.2.2.2.1 x
  · let j₀ : Fin J := ⟨0, hJ⟩
    let j₁ : Fin J := ⟨1, hJ2⟩
    let b : Fin J → EuclideanSpace ℝ (Fin d) :=
      fun j ↦ bRaw j - (J : ℝ)⁻¹ • ∑ i : Fin J, bRaw i
    refine ⟨b j₀, b j₁, fun h_eq ↦ ?_, ?_, ?_⟩
    · have he₀_ne : e₀ ≠ 0 := by
        intro h0
        have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h0
        simp [e₀] at this
      have hdiff : b j₁ - b j₀ = e₀ := by
        simp [b, bRaw, j₀, j₁]
      rw [h_eq, sub_self] at hdiff
      exact he₀_ne hdiff.symm
    · rw [hinst.2.2.2.2.2.2.2]
      exact subset_convexHull ℝ (Set.range b) ⟨j₀, rfl⟩
    · rw [hinst.2.2.2.2.2.2.2]
      exact subset_convexHull ℝ (Set.range b) ⟨j₁, rfl⟩

end MaxOfQuadratics

end Papers.arxiv_2610_24373

end
