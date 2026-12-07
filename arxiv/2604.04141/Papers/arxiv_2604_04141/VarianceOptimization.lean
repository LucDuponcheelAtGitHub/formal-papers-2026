module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Kawano, Paul A. Parker, and
   Zehang Richard Li, "On Data Thinning for Model Validation in Small Area Estimation",
   arXiv:2604.04141 (v3), https://arxiv.org/abs/2604.04141. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04141.FayHerriotThinning
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Variance Optimization for Thinned MSE Estimators

Formalization of Section 3.4, Appendix G, and Appendix H of Sho Kawano, Paul A. Parker, and
Zehang Richard Li, *On Data
Thinning for Model Validation in Small Area Estimation* (`arXiv:2604.04141v3`).

## Main declarations

- `Papers.arxiv_2604_04141.directTrainEstimator`,
  `Papers.arxiv_2604_04141.variance_directTrainEstimator`,
  `Papers.arxiv_2604_04141.directMSEVariance_min_at_half`,
  `Papers.arxiv_2604_04141.directMSEVariance_strictMin_at_half`,
  `Papers.arxiv_2604_04141.directMSEVariance_strictMonoOn_half`: rescaled direct training
  estimator, its exact closed-form MSE-estimator variance, global optimality at `ε = 1 / 2`, and
  strict monotonicity on `[1 / 2, 1)`.
- `Papers.arxiv_2604_04141.fhAreaVarFactor`,
  `Papers.arxiv_2604_04141.fhMSEVarianceFormula`,
  `Papers.arxiv_2604_04141.fhAreaOptEps`,
  `Papers.arxiv_2604_04141.variance_fhMSEEstimator`: exact variance of the single-split MSE
  estimator for the known-parameter Fay--Herriot posterior mean under `fhThinningMeasure`.
- `Papers.arxiv_2604_04141.hasDerivAt_fhAreaVarFactor`,
  `Papers.arxiv_2604_04141.hasDerivAt_fhMSEVarianceFormula`,
  `Papers.arxiv_2604_04141.fhMSEVarianceFormula_deriv_strictMonoOn`,
  `Papers.arxiv_2604_04141.fhMSEVarianceFormula_strictMonoOn_half`,
  `Papers.arxiv_2604_04141.variance_fhMSEEstimator_strictMonoOn_half`: first-derivative formulas,
  strict derivative monotonicity on `[0, 1)`, and strict monotonicity of the Fay--Herriot variance
  on `[1 / 2, 1)`.
- `Papers.arxiv_2604_04141.fhAreaOptEps_mem_Ico`,
  `Papers.arxiv_2604_04141.fhAreaVarFactor_sq_min`,
  `Papers.arxiv_2604_04141.fhAreaVarFactor_sq_strictMin`,
  `Papers.arxiv_2604_04141.existsUnique_fhMSEVarianceFormula_min_Ico`,
  `Papers.arxiv_2604_04141.fhMSEVarianceFormula_interior_min_iff`,
  `Papers.arxiv_2604_04141.variance_fhMSEEstimator_interior_min_iff`,
  `Papers.arxiv_2604_04141.existsUnique_variance_fhMSEEstimator_interior_min_of_lt`:
  area-specific minimizer `ε_i^*`, unique global minimizer on `[0, 1 / 2)`, exact sharp
  interior-minimum characterization, and sufficient condition `∀ i, d_i < σ^2`.
- `Papers.arxiv_2604_04141.prop_fh_var_minimize_counterexample`,
  `Papers.arxiv_2604_04141.joint_nonvacuity_variance_optimization`: genuine `fhThinningMeasure`
  counterexample to the unconditional `(0, 1 / 2)` claim when `σ^2 ≤ d_i`, and a concrete two-area
  joint non-vacuity example.

## Source correspondence

From `main_v2.tex` (`arXiv:2604.04141v3`):

- Section 3.4 & Appendix G (`\label{app:direct_var_opt}`,
  lines 523--527, 1294--1330): `directTrainEstimator`, `variance_directTrainEstimator`,
  `directMSEVariance_min_at_half`, `directMSEVariance_strictMin_at_half`,
  `directMSEVariance_strictMonoOn_half`.
- Section 3.4 & Appendix H (`\label{app:fh_var_minimize}`,
  lines 530--546, 1334--1425): `fhAreaVarFactor`, `fhMSEVarianceFormula`, `fhAreaOptEps`,
  `variance_fhMSEEstimator`, `hasDerivAt_fhAreaVarFactor`, `hasDerivAt_fhMSEVarianceFormula`,
  `fhMSEVarianceFormula_deriv_strictMonoOn`, `fhMSEVarianceFormula_strictMonoOn_half`,
  `variance_fhMSEEstimator_strictMonoOn_half`, `fhAreaVarFactor_sq_min`,
  `existsUnique_fhMSEVarianceFormula_min_Ico`, `fhMSEVarianceFormula_interior_min_iff`,
  `variance_fhMSEEstimator_interior_min_iff`, `prop_fh_var_minimize_counterexample`.

## Formalization Notes

Proposition `\label{prop:fh_var_minimize}` (`main_v2.tex` lines 530--538, 1334--1405) asserts
unconditionally that the variance is minimized at some `ε^* ∈ (0, 1 / 2)`. When
`∑_i (d_i + σ^2)^2 (σ^2 - d_i) / d_i ≤ 0` (for example `m = 1, σ^2 = 1, d_1 = 2`), `V'(0) ≥ 0`
and `V` is strictly increasing on `[0, 1)`, so no minimizer exists in `(0, 1 / 2)`. See
`README.md#formalization-notes` and `prop_fh_var_minimize_counterexample`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real ProbabilityTheory.DataThinning
open scoped ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2604_04141

/-! ### Private Measure-Theoretic and Analytic Helpers -/

section PrivateHelpers

private lemma memLp_two_sq_of_memLp_four {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {f : Ω → ℝ} (hf_meas : Measurable f) (hf4 : MemLp f 4 Q) :
    MemLp (fun ω ↦ f ω ^ 2) 2 Q := by
  refine (memLp_two_iff_integrable_sq (hf_meas.pow_const 2).aestronglyMeasurable).mpr ?_
  have h4 : Integrable (fun ω ↦ |f ω| ^ (4 : ℝ)) Q := by
    simpa [Real.norm_eq_abs] using hf4.integrable_norm_rpow (by norm_num) (by norm_num)
  refine h4.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hpow : |f ω| ^ (4 : ℝ) = |f ω| ^ (4 : ℕ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hpow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]

private lemma variance_comp_of_hasLaw {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {Q : Measure Ω} {μ : Measure α} {Y : Ω → α} (hY : HasLaw Y μ Q)
    {f : α → ℝ} (hf : Measurable f) :
    Var[fun ω ↦ f (Y ω); Q] = Var[f; μ] := by
  have hfY : AEMeasurable (fun ω ↦ f (Y ω)) Q := hf.aemeasurable.comp_aemeasurable hY.aemeasurable
  rw [variance_eq_integral hfY, variance_eq_integral hf.aemeasurable]
  have hm : ∫ ω', f (Y ω') ∂Q = ∫ x', f x' ∂μ := hY.integral_comp hf.aestronglyMeasurable
  rw [hm]
  exact hY.integral_comp ((hf.sub_const (∫ x', f x' ∂μ)).pow_const 2).aestronglyMeasurable

private lemma exists_lt_right_of_hasDerivAt_pos {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (hf' : 0 < f') {a : ℝ} (hax : a < x) :
    ∃ t ∈ Set.Ioo a x, f t < f x := by
  have htend := (hasDerivAt_iff_tendsto_slope_left_right.mp hf).1
  have hev : ∀ᶠ t in 𝓝[<] x, 0 < slope f x t := htend.eventually (Ioi_mem_nhds hf')
  obtain ⟨t, ht_slope, ht_mem⟩ := (hev.and (Ioo_mem_nhdsLT hax)).exists
  refine ⟨t, ht_mem, ?_⟩
  rw [slope_def_field] at ht_slope
  have hneg : t - x < 0 := sub_neg.mpr ht_mem.2
  have hnum : f t - f x < 0 := by
    by_contra hge
    push Not at hge
    exact absurd (div_nonpos_of_nonneg_of_nonpos hge hneg.le) (not_le.mpr ht_slope)
  linarith

private lemma exists_lt_left_of_hasDerivAt_neg {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (hf' : f' < 0) {b : ℝ} (hxb : x < b) :
    ∃ t ∈ Set.Ioo x b, f t < f x := by
  have htend := (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2
  have hev : ∀ᶠ t in 𝓝[>] x, slope f x t < 0 := htend.eventually (Iio_mem_nhds hf')
  obtain ⟨t, ht_slope, ht_mem⟩ := (hev.and (Ioo_mem_nhdsGT hxb)).exists
  refine ⟨t, ht_mem, ?_⟩
  rw [slope_def_field] at ht_slope
  have hpos : 0 < t - x := sub_pos.mpr ht_mem.1
  have hnum : f t - f x < 0 := by
    by_contra hge
    push Not at hge
    exact absurd (div_nonneg hge hpos.le) (not_le.mpr ht_slope)
  linarith

end PrivateHelpers

/-! ### Section 3.4 & Appendix G: Direct Estimator Variance Optimization -/

section DirectEstimatorVariance

/-- Rescaled direct training estimator `thetaHat_i^{(1)}(y^{(1)}) = y_i^{(1)} / ε`. -/
def directTrainEstimator {m : ℕ} (ε : ℝ) (y1 : Fin m → ℝ) (i : Fin m) : ℝ :=
  y1 i / ε

lemma directTrainEstimator_def {m : ℕ} (ε : ℝ) (y1 : Fin m → ℝ) (i : Fin m) :
    directTrainEstimator ε y1 i = y1 i / ε := by rfl

@[simp, grind =]
lemma directTrainEstimator_apply {m : ℕ} (ε : ℝ) (y1 : Fin m → ℝ) (i : Fin m) :
    directTrainEstimator ε y1 i = y1 i / ε := by rfl

@[fun_prop]
lemma measurable_directTrainEstimator {m : ℕ} (ε : ℝ) :
    Measurable (directTrainEstimator (m := m) ε) := by
  rw [measurable_pi_iff]
  intro i
  change Measurable fun y1 : Fin m → ℝ ↦ y1 i / ε
  fun_prop

/-- **Lemma, Part 1:** Exact variance of the single-split MSE
estimator using the direct training estimator `y_i^{(1)} / ε`. -/
theorem variance_directTrainEstimator {m : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 ≤ d i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Var[thinnedMSEEstimator d ε (directTrainEstimator ε);
        multiAreaThinningMeasure θ d ε] =
      (2 / (m : ℝ) ^ 2) * ∑ i : Fin m, (d i) ^ 2 / (ε ^ 2 * (1 - ε) ^ 2) := by
  let P := multiAreaThinningMeasure θ d ε
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hmeas : Measurable (directTrainEstimator (m := m) ε) := measurable_directTrainEstimator ε
  have hmem4 : ∀ i : Fin m,
      MemLp (fun ω ↦ directTrainEstimator ε (multiAreaTrain ε ω) i) 4 P := fun i ↦
    (hasLaw_multiAreaTrain_div_coord θ hd hε0 hε1 i).memLp
      (memLp_id_gaussianReal' 4 ENNReal.ofNat_ne_top)
  have hclosed := variance_thinnedMSEEstimator_closedForm θ hd hε0 hε1 hmeas hmem4
  have herr_law : ∀ i : Fin m,
      HasLaw (fun ω ↦ directTrainEstimator ε (multiAreaTrain ε ω) i - θ i)
        (gaussianReal 0 (d i / ε).toNNReal) P := by
    intro i
    have hdiv := hasLaw_multiAreaTrain_div_coord θ hd hε0 hε1 i
    have hdiv_meas : Measurable (fun ω : Fin m → ℝ × ℝ ↦ multiAreaTrain ε ω i / ε) :=
      ((measurable_thinningTrain ε).comp (measurable_pi_apply i)).div_const ε
    have hsub : (fun ω : Fin m → ℝ × ℝ ↦
        directTrainEstimator ε (multiAreaTrain ε ω) i - θ i) =
        (fun x : ℝ ↦ (-θ i) + x) ∘ (fun ω ↦ multiAreaTrain ε ω i / ε) := by
      ext ω
      simp [directTrainEstimator_apply, sub_eq_neg_add]
    refine ⟨(hdiv_meas.sub_const _).aemeasurable, ?_⟩
    rw [hsub, ← Measure.map_map (measurable_const_add (-θ i)) hdiv_meas, hdiv.map_eq,
      gaussianReal_map_const_add, add_neg_cancel]
  have hmean : ∀ i : Fin m,
      ∫ ω, (directTrainEstimator ε (multiAreaTrain ε ω) i - θ i) ^ 2 ∂P = d i / ε := by
    intro i
    have hcomp := (herr_law i).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    change ∫ ω, (directTrainEstimator ε (multiAreaTrain ε ω) i - θ i) ^ 2 ∂P =
      ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (d i / ε).toNNReal at hcomp
    rw [hcomp, sq_gaussianReal_mean (div_nonneg (hd i) hε0.le)]
  let W : Fin m → (Fin m → ℝ × ℝ) → ℝ := fun i ω ↦
    (directTrainEstimator ε (multiAreaTrain ε ω) i - θ i) ^ 2
  have hW_mem : ∀ i : Fin m, MemLp (W i) 2 P := by
    intro i
    have hm : Measurable (fun ω : Fin m → ℝ × ℝ ↦
        directTrainEstimator ε (multiAreaTrain ε ω) i - θ i) :=
      (((measurable_thinningTrain ε).comp (measurable_pi_apply i)).div_const ε).sub_const _
    exact memLp_two_sq_of_memLp_four hm
      ((herr_law i).memLp (memLp_id_gaussianReal' 4 ENNReal.ofNat_ne_top))
  have hind_W : Pairwise fun i j ↦ IndepFun (W i) (W j) P := fun i j hij ↦
    ((iIndepFun_multiAreaTrain_div θ d ε).indepFun hij).comp
      (by fun_prop : Measurable fun x ↦ (x - θ i) ^ 2)
      (by fun_prop : Measurable fun x ↦ (x - θ j) ^ 2)
  have hW_var : ∀ i : Fin m, Var[W i; P] = 2 * (d i / ε) ^ 2 := by
    intro i
    have hcomp := variance_comp_of_hasLaw (herr_law i) (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    change Var[W i; P] = Var[fun x : ℝ ↦ x ^ 2; gaussianReal 0 (d i / ε).toNNReal] at hcomp
    rw [hcomp, sq_gaussianReal_variance (div_nonneg (hd i) hε0.le)]
  have hsum_eq : (fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m,
      (directTrainEstimator ε (multiAreaTrain ε ω) i - θ i) ^ 2) =
      (m : ℝ)⁻¹ • ∑ i : Fin m, W i := by
    ext ω
    simp [W]
  have hvar_train : Var[fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m,
      (directTrainEstimator ε (multiAreaTrain ε ω) i - θ i) ^ 2; P] =
      (2 / (m : ℝ) ^ 2) * ∑ i : Fin m, (d i / ε) ^ 2 := by
    rw [hsum_eq, variance_smul, IndepFun.variance_sum (fun i _ ↦ hW_mem i)
      (fun i _ j _ hij ↦ hind_W hij)]
    simp_rw [hW_var, ← Finset.mul_sum]
    ring
  rw [hclosed, hvar_train]
  simp_rw [show ∀ i : Fin m, ∫ ω, (directTrainEstimator ε (multiAreaTrain ε ω) i - θ i) ^ 2
    ∂(multiAreaThinningMeasure θ d ε) = d i / ε from hmean]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hε0.ne', h1ε.ne']
  ring

private lemma sq_mul_one_sub_le_quarter_sq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ε ^ 2 * (1 - ε) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) ^ 2 := by
  have hprod_pos : 0 < ε * (1 - ε) := mul_pos hε0 (sub_pos.mpr hε1)
  have hprod_le : ε * (1 - ε) ≤ 1 / 4 := by
    have hid : ε * (1 - ε) = 1 / 4 - (ε - 1 / 2) ^ 2 := by ring
    linarith [sq_nonneg (ε - 1 / 2)]
  have hsq : (ε * (1 - ε)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
  linarith [show (ε * (1 - ε)) ^ 2 = ε ^ 2 * (1 - ε) ^ 2 by ring,
    show (1 / 4 : ℝ) ^ 2 = (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) ^ 2 by norm_num]

private lemma sq_mul_one_sub_lt_quarter_sq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hε_ne : ε ≠ 1 / 2) :
    ε ^ 2 * (1 - ε) ^ 2 < (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) ^ 2 := by
  have hprod_pos : 0 < ε * (1 - ε) := mul_pos hε0 (sub_pos.mpr hε1)
  have hsq_pos : 0 < (ε - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hε_ne)
  have hprod_lt : ε * (1 - ε) < 1 / 4 := by
    have hid : ε * (1 - ε) = 1 / 4 - (ε - 1 / 2) ^ 2 := by ring
    linarith
  have hsq : (ε * (1 - ε)) ^ 2 < (1 / 4 : ℝ) ^ 2 := by nlinarith
  linarith [show (ε * (1 - ε)) ^ 2 = ε ^ 2 * (1 - ε) ^ 2 by ring,
    show (1 / 4 : ℝ) ^ 2 = (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) ^ 2 by norm_num]

/-- **Lemma, Part 2:** For the direct estimator, the MSE
estimator variance is minimized at `ε = 1 / 2` over all `ε ∈ (0, 1)`. -/
theorem directMSEVariance_min_at_half {m : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 ≤ d i) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    Var[thinnedMSEEstimator d (1 / 2) (directTrainEstimator (1 / 2));
        multiAreaThinningMeasure θ d (1 / 2)] ≤
      Var[thinnedMSEEstimator d ε (directTrainEstimator ε);
        multiAreaThinningMeasure θ d ε] := by
  rw [variance_directTrainEstimator θ hd (by norm_num) (by norm_num),
    variance_directTrainEstimator θ hd hε.1 hε.2]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  have hden_pos : 0 < ε ^ 2 * (1 - ε) ^ 2 :=
    mul_pos (sq_pos_of_pos hε.1) (sq_pos_of_pos (sub_pos.mpr hε.2))
  exact div_le_div_of_nonneg_left (sq_nonneg _) hden_pos (sq_mul_one_sub_le_quarter_sq hε.1 hε.2)

/-- Strict optimality at `ε = 1 / 2` for the direct estimator when at least one area has
positive sampling variance. -/
theorem directMSEVariance_strictMin_at_half {m : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 ≤ d i) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hε_ne : ε ≠ 1 / 2)
    (hd_pos : ∃ i, 0 < d i) :
    Var[thinnedMSEEstimator d (1 / 2) (directTrainEstimator (1 / 2));
        multiAreaThinningMeasure θ d (1 / 2)] <
      Var[thinnedMSEEstimator d ε (directTrainEstimator ε);
        multiAreaThinningMeasure θ d ε] := by
  obtain ⟨i₀, hi₀⟩ := hd_pos
  have hm : 0 < m := Fin.pos i₀
  rw [variance_directTrainEstimator θ hd (by norm_num) (by norm_num),
    variance_directTrainEstimator θ hd hε.1 hε.2]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have hden_pos : 0 < ε ^ 2 * (1 - ε) ^ 2 :=
    mul_pos (sq_pos_of_pos hε.1) (sq_pos_of_pos (sub_pos.mpr hε.2))
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · exact div_le_div_of_nonneg_left (sq_nonneg _) hden_pos (sq_mul_one_sub_le_quarter_sq hε.1 hε.2)
  · exact div_lt_div_of_pos_left (sq_pos_of_pos hi₀) hden_pos
      (sq_mul_one_sub_lt_quarter_sq hε.1 hε.2 hε_ne)

/-- For the direct estimator, the MSE estimator variance is strictly increasing on `[1 / 2, 1)`
when at least one area has positive sampling variance. -/
theorem directMSEVariance_strictMonoOn_half {m : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hd_pos : ∃ i, 0 < d i) :
    StrictMonoOn
      (fun ε ↦ Var[thinnedMSEEstimator d ε (directTrainEstimator ε);
        multiAreaThinningMeasure θ d ε])
      (Set.Ico (1 / 2 : ℝ) 1) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  dsimp only
  obtain ⟨i₀, hi₀⟩ := hd_pos
  have hm : 0 < m := Fin.pos i₀
  have hε₁_pos : 0 < ε₁ := lt_of_lt_of_le (by norm_num) hε₁.1
  have hε₂_pos : 0 < ε₂ := lt_trans hε₁_pos hlt
  rw [variance_directTrainEstimator θ hd hε₁_pos hε₁.2,
    variance_directTrainEstimator θ hd hε₂_pos hε₂.2]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have hprod₂ : 0 < ε₂ * (1 - ε₂) := mul_pos hε₂_pos (sub_pos.mpr hε₂.2)
  have hprod_lt : ε₂ * (1 - ε₂) < ε₁ * (1 - ε₁) := by
    have h1 : ε₁ * (1 - ε₁) = 1 / 4 - (ε₁ - 1 / 2) ^ 2 := by ring
    have h2 : ε₂ * (1 - ε₂) = 1 / 4 - (ε₂ - 1 / 2) ^ 2 := by ring
    have hsq : (ε₁ - 1 / 2) ^ 2 < (ε₂ - 1 / 2) ^ 2 := by
      have ha : 0 ≤ ε₁ - 1 / 2 := sub_nonneg.mpr hε₁.1
      have hb : ε₁ - 1 / 2 < ε₂ - 1 / 2 := sub_lt_sub_right hlt _
      nlinarith
    linarith
  have hden_lt : ε₂ ^ 2 * (1 - ε₂) ^ 2 < ε₁ ^ 2 * (1 - ε₁) ^ 2 := by
    have h1 : ε₁ ^ 2 * (1 - ε₁) ^ 2 = (ε₁ * (1 - ε₁)) ^ 2 := by ring
    have h2 : ε₂ ^ 2 * (1 - ε₂) ^ 2 = (ε₂ * (1 - ε₂)) ^ 2 := by ring
    nlinarith
  have hden₂_pos : 0 < ε₂ ^ 2 * (1 - ε₂) ^ 2 :=
    mul_pos (sq_pos_of_pos hε₂_pos) (sq_pos_of_pos (sub_pos.mpr hε₂.2))
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · exact div_le_div_of_nonneg_left (sq_nonneg _) hden₂_pos hden_lt.le
  · exact div_lt_div_of_pos_left (sq_pos_of_pos hi₀) hden₂_pos hden_lt

end DirectEstimatorVariance

/-! ### Appendix H (Part 1): Exact Fay--Herriot MSE Estimator Variance -/

section FayHerriotVarianceFormula

/-- Area-specific variance factor `f_i(ε) = d_i / (1 - ε) + σ^2 d_i / (ε σ^2 + d_i)`.
For `ε > 0` and `σ^2 > 0`, the second term equals the Prasad--Rao term `fhPrasadRaoG1 σsq d ε i`;
the rational form extends continuously to `ε = 0` with value `d_i + σ^2`. -/
def fhAreaVarFactor {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (i : Fin m) (ε : ℝ) : ℝ :=
  d i / (1 - ε) + (σsq * d i) / (ε * σsq + d i)

lemma fhAreaVarFactor_def {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (i : Fin m) (ε : ℝ) :
    fhAreaVarFactor σsq d i ε = d i / (1 - ε) + (σsq * d i) / (ε * σsq + d i) := by rfl

lemma fhAreaVarFactor_eq_add_fhPrasadRaoG1 {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq)
    (d : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε) (i : Fin m) :
    fhAreaVarFactor σsq d i ε = d i / (1 - ε) + fhPrasadRaoG1 σsq d ε i := by
  rw [fhAreaVarFactor_def, fhPrasadRaoG1_eq_div hσ d hε i]

lemma fhAreaVarFactor_pos {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ}
    {i : Fin m} (hd : 0 < d i) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    0 < fhAreaVarFactor σsq d i ε := by
  rw [fhAreaVarFactor_def]
  have h1 : 0 < d i / (1 - ε) := div_pos hd (sub_pos.mpr hε1)
  have h2 : 0 < (σsq * d i) / (ε * σsq + d i) :=
    div_pos (mul_pos hσ hd) (add_pos_of_nonneg_of_pos (mul_nonneg hε0 hσ.le) hd)
  linarith

/-- Closed-form variance `V(ε) = (2 / m^2) ∑_i f_i(ε)^2` of the single-split MSE estimator for
the known-parameter Fay--Herriot posterior mean. -/
def fhMSEVarianceFormula {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) : ℝ :=
  (2 / (m : ℝ) ^ 2) * ∑ i : Fin m, (fhAreaVarFactor σsq d i ε) ^ 2

lemma fhMSEVarianceFormula_def {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (ε : ℝ) :
    fhMSEVarianceFormula σsq d ε =
      (2 / (m : ℝ) ^ 2) * ∑ i : Fin m, (fhAreaVarFactor σsq d i ε) ^ 2 := by rfl

lemma fhMSEVarianceFormula_eq_prasadRao {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq)
    (d : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε) :
    fhMSEVarianceFormula σsq d ε =
      (2 / (m : ℝ) ^ 2) * ∑ i : Fin m, (d i / (1 - ε) + fhPrasadRaoG1 σsq d ε i) ^ 2 := by
  rw [fhMSEVarianceFormula_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fhAreaVarFactor_eq_add_fhPrasadRaoG1 hσ d hε i]

/-- Area-specific variance-minimizing thinning parameter
`ε_i^* = max {0, 1 / 2 - d_i / (2 σ^2)}`. -/
def fhAreaOptEps {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (i : Fin m) : ℝ :=
  max 0 (1 / 2 - d i / (2 * σsq))

lemma fhAreaOptEps_def {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (i : Fin m) :
    fhAreaOptEps σsq d i = max 0 (1 / 2 - d i / (2 * σsq)) := by rfl

private lemma fh_coord_joint_hasLaw {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ}
    (hd : ∀ i, 0 ≤ d i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (i : Fin m) :
    HasLaw
      (fun q : ℝ × (ℝ × ℝ) ↦
        (fhThinShrinkage σsq d ε i * (thinningTrain ε q.2 / ε) -
            (1 - fhThinShrinkage σsq d ε i) * q.1,
          thinningTest ε q.2 / (1 - ε)))
      ((gaussianReal 0 (fhPrasadRaoG1 σsq d ε i).toNNReal).prod
        (gaussianReal 0 (d i / (1 - ε)).toNNReal))
      ((gaussianReal 0 σsq.toNNReal).prod (thinningBaseMeasure 0 (d i) (d i) ε)) := by
  let ν_u := gaussianReal 0 σsq.toNNReal
  let ν_ew := thinningBaseMeasure 0 (d i) (d i) ε
  let ν_tr := gaussianReal 0 (d i / ε).toNNReal
  let ν_te := gaussianReal 0 (d i / (1 - ε)).toNNReal
  let tr_fn : ℝ × ℝ → ℝ := fun ew ↦ thinningTrain ε ew / ε
  let te_fn : ℝ × ℝ → ℝ := fun ew ↦ thinningTest ε ew / (1 - ε)
  have htr_meas : Measurable tr_fn := (measurable_thinningTrain ε).div_const ε
  have hte_meas : Measurable te_fn := (measurable_thinningTest ε).div_const (1 - ε)
  have hpair_ew : HasLaw (fun ew ↦ (tr_fn ew, te_fn ew)) (ν_tr.prod ν_te) ν_ew :=
    (indepFun_iff_hasLaw_prodMk_prod (hasLaw_thinningTrain_div 0 (hd i) hε0 hε1)
      (hasLaw_thinningTest_div 0 (hd i) hε0 hε1)).mp
      ((indepFun_thinningTrain_thinningTest 0 (hd i) hε0.le hε1.le).comp
        (measurable_id.div_const ε) (measurable_id.div_const (1 - ε)))
  have hstep1 : HasLaw (fun q : ℝ × (ℝ × ℝ) ↦ (q.1, (tr_fn q.2, te_fn q.2)))
      (ν_u.prod (ν_tr.prod ν_te)) (ν_u.prod ν_ew) := by
    refine ⟨(measurable_fst.prodMk
      ((htr_meas.comp measurable_snd).prodMk (hte_meas.comp measurable_snd))).aemeasurable, ?_⟩
    change (ν_u.prod ν_ew).map (Prod.map id (fun ew ↦ (tr_fn ew, te_fn ew))) = _
    rw [← Measure.map_prod_map ν_u ν_ew measurable_id (htr_meas.prodMk hte_meas),
      Measure.map_id, hpair_ew.map_eq]
  have hassoc : MeasurePreserving (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)).symm
      (ν_u.prod (ν_tr.prod ν_te)) ((ν_u.prod ν_tr).prod ν_te) :=
    (measurePreserving_prodAssoc ν_u ν_tr ν_te).symm
  have hstep2 : HasLaw (fun q : ℝ × (ℝ × ℝ) ↦ ((q.1, tr_fn q.2), te_fn q.2))
      ((ν_u.prod ν_tr).prod ν_te) (ν_u.prod ν_ew) :=
    (⟨hassoc.measurable.aemeasurable, hassoc.map_eq⟩ :
      HasLaw (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)).symm _ _).comp hstep1
  let γ : ℝ := fhThinShrinkage σsq d ε i
  let φ : ℝ × ℝ → ℝ := fun ut ↦ γ * ut.2 - (1 - γ) * ut.1
  have hφ_meas : Measurable φ :=
    (measurable_const.mul measurable_snd).sub (measurable_const.mul measurable_fst)
  have hφ_law : HasLaw φ (gaussianReal 0 (fhPrasadRaoG1 σsq d ε i).toNNReal) (ν_u.prod ν_tr) := by
    have hfst : HasLaw (fun ut : ℝ × ℝ ↦ -(1 - γ) * ut.1)
        (gaussianReal 0 (NNReal.mk ((-(1 - γ)) ^ 2) (sq_nonneg _) * σsq.toNNReal))
        (ν_u.prod ν_tr) := by
      refine ⟨(measurable_const.mul measurable_fst).aemeasurable, ?_⟩
      change (ν_u.prod ν_tr).map ((-(1 - γ) * ·) ∘ Prod.fst) = _
      rw [← Measure.map_map (measurable_const_mul _) measurable_fst,
        Measure.map_fst_prod, measure_univ, one_smul, gaussianReal_map_const_mul, mul_zero]
    have hsnd : HasLaw (fun ut : ℝ × ℝ ↦ γ * ut.2)
        (gaussianReal 0 (NNReal.mk (γ ^ 2) (sq_nonneg _) * (d i / ε).toNNReal))
        (ν_u.prod ν_tr) := by
      refine ⟨(measurable_const.mul measurable_snd).aemeasurable, ?_⟩
      change (ν_u.prod ν_tr).map ((γ * ·) ∘ Prod.snd) = _
      rw [← Measure.map_map (measurable_const_mul _) measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul, gaussianReal_map_const_mul, mul_zero]
    have hadd := ((indepFun_prod₀ aemeasurable_id aemeasurable_id).symm.comp
      (measurable_const_mul γ) (measurable_const_mul (-(1 - γ)))).hasLaw_add hsnd hfst
    rw [gaussianReal_conv_gaussianReal, add_zero] at hadd
    have hφ_eq : φ = (fun ut : ℝ × ℝ ↦ γ * ut.2) + (fun ut : ℝ × ℝ ↦ -(1 - γ) * ut.1) := by
      ext ut; dsimp [φ]; ring
    have hg1_nn : 0 ≤ fhPrasadRaoG1 σsq d ε i := by
      rw [fhPrasadRaoG1_eq_div hσ d hε0 i]
      exact div_nonneg (mul_nonneg hσ.le (hd i)) (add_nonneg (mul_pos hε0 hσ).le (hd i))
    have hv_eq : NNReal.mk (γ ^ 2) (sq_nonneg _) * (d i / ε).toNNReal +
        NNReal.mk ((-(1 - γ)) ^ 2) (sq_nonneg _) * σsq.toNNReal =
        (fhPrasadRaoG1 σsq d ε i).toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_mk,
        Real.coe_toNNReal _ hσ.le, Real.coe_toNNReal _ (div_nonneg (hd i) hε0.le),
        Real.coe_toNNReal _ hg1_nn, neg_sq]
      exact fhPrasadRaoG1_eq_var_comb hσ hd hε0 i
    rwa [← hφ_eq, hv_eq] at hadd
  refine ⟨((hφ_meas.comp (measurable_fst.prodMk (htr_meas.comp measurable_snd))).prodMk
    (hte_meas.comp measurable_snd)).aemeasurable, ?_⟩
  have h2meas : Measurable (fun q : ℝ × (ℝ × ℝ) ↦ ((q.1, tr_fn q.2), te_fn q.2)) :=
    (measurable_fst.prodMk (htr_meas.comp measurable_snd)).prodMk (hte_meas.comp measurable_snd)
  have hcomp :
      (fun q : ℝ × (ℝ × ℝ) ↦
        (fhThinShrinkage σsq d ε i * (thinningTrain ε q.2 / ε) -
            (1 - fhThinShrinkage σsq d ε i) * q.1,
          thinningTest ε q.2 / (1 - ε))) =
        (Prod.map φ id) ∘ (fun q ↦ ((q.1, tr_fn q.2), te_fn q.2)) := rfl
  rw [hcomp, ← Measure.map_map (hφ_meas.prodMap measurable_id) h2meas, hstep2.map_eq,
    ← Measure.map_prod_map (ν_u.prod ν_tr) ν_te hφ_meas measurable_id, Measure.map_id,
    hφ_law.map_eq]

/-- Exact variance of the single-split MSE estimator under the joint Fay--Herriot data-thinning
model `fhThinningMeasure σsq d ε`. -/
theorem variance_fhMSEEstimator {m p : ℕ} (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ)
    {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Var[fhMSEEstimator X β d ε
          (fun y1 ↦ fhKnownPosteriorMean X β σsq d ε (fun i ↦ y1 i / ε));
        fhThinningMeasure σsq d ε] =
      fhMSEVarianceFormula σsq d ε := by
  let P := fhThinningMeasure σsq d ε
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  let thetaHatε : (Fin m → ℝ) → Fin m → ℝ :=
    fun y1 ↦ fhKnownPosteriorMean X β σsq d ε (fun i ↦ y1 i / ε)
  let err : (Fin m → ℝ × (ℝ × ℝ)) → (Fin m → ℝ) := fun ω i ↦
    fhThinShrinkage σsq d ε i * (thinningTrain ε (ω i).2 / ε) -
      (1 - fhThinShrinkage σsq d ε i) * (ω i).1
  let te : (Fin m → ℝ × (ℝ × ℝ)) → (Fin m → ℝ) := fun ω i ↦ thinningTest ε (ω i).2 / (1 - ε)
  have herr_meas : Measurable err := by
    rw [measurable_pi_iff]
    exact fun i ↦ (measurable_const.mul (((measurable_thinningTrain ε).comp
      (measurable_snd.comp (measurable_pi_apply i))).div_const ε)).sub
      (measurable_const.mul (measurable_fst.comp (measurable_pi_apply i)))
  have hte_meas : Measurable te := by
    rw [measurable_pi_iff]
    exact fun i ↦ ((measurable_thinningTest ε).comp
      (measurable_snd.comp (measurable_pi_apply i))).div_const (1 - ε)
  let μErr : Measure (Fin m → ℝ) :=
    Measure.pi fun i : Fin m ↦ gaussianReal 0 (fhPrasadRaoG1 σsq d ε i).toNNReal
  let μTe : Measure (Fin m → ℝ) :=
    Measure.pi fun i : Fin m ↦ gaussianReal 0 (d i / (1 - ε)).toNNReal
  have hpair_law : HasLaw (fun ω ↦ (err ω, te ω)) (μErr.prod μTe) P := by
    let ψ : ∀ _ : Fin m, ℝ × (ℝ × ℝ) → ℝ × ℝ := fun i q ↦
      (fhThinShrinkage σsq d ε i * (thinningTrain ε q.2 / ε) -
          (1 - fhThinShrinkage σsq d ε i) * q.1,
        thinningTest ε q.2 / (1 - ε))
    have hψ_meas : ∀ i, Measurable (ψ i) := fun i ↦
      ((measurable_const.mul (((measurable_thinningTrain ε).comp measurable_snd).div_const ε)).sub
        (measurable_const.mul measurable_fst)).prodMk
        (((measurable_thinningTest ε).comp measurable_snd).div_const (1 - ε))
    have hpi_meas : Measurable (fun (ω : Fin m → ℝ × (ℝ × ℝ)) (i : Fin m) ↦ ψ i (ω i)) :=
      measurable_pi_iff.mpr fun i ↦ (hψ_meas i).comp (measurable_pi_apply i)
    have hpi_map : P.map (fun ω i ↦ ψ i (ω i)) = Measure.pi fun i : Fin m ↦
        (gaussianReal 0 (fhPrasadRaoG1 σsq d ε i).toNNReal).prod
          (gaussianReal 0 (d i / (1 - ε)).toNNReal) := by
      dsimp only [P]
      rw [fhThinningMeasure_def, Measure.pi_map_pi fun i ↦ (hψ_meas i).aemeasurable]
      congr 1; ext i : 1
      exact (fh_coord_joint_hasLaw hσ hd hε0 hε1 i).map_eq
    have hp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m)
      (fun i ↦ gaussianReal 0 (fhPrasadRaoG1 σsq d ε i).toNNReal)
      (fun i ↦ gaussianReal 0 (d i / (1 - ε)).toNNReal)
    refine ⟨(herr_meas.prodMk hte_meas).aemeasurable, ?_⟩
    change P.map ((MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin m)) ∘
      fun ω i ↦ ψ i (ω i)) = _
    rw [← Measure.map_map (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin m)).measurable hpi_meas,
      hpi_map]
    exact hp.map_eq
  have herr_law : HasLaw err μErr P :=
    (⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod]; simp⟩ :
      HasLaw Prod.fst μErr (μErr.prod μTe)).comp hpair_law
  have hte_law : HasLaw te μTe P :=
    (⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod]; simp⟩ :
      HasLaw Prod.snd μTe (μErr.prod μTe)).comp hpair_law
  have hind_vec : IndepFun err te P :=
    (indepFun_iff_hasLaw_prodMk_prod herr_law hte_law).mpr hpair_law
  let g : (Fin m → ℝ) → (Fin m → ℝ) → ℝ := fun e t ↦
    (m : ℝ)⁻¹ * ∑ i : Fin m, ((e i - t i) ^ 2 - d i / (1 - ε))
  have hg_meas : Measurable (Function.uncurry g) := by
    refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) (m : ℝ)⁻¹
    exact ((((measurable_pi_apply i).comp measurable_fst).sub
      ((measurable_pi_apply i).comp measurable_snd)).pow_const 2).sub_const _
  have hmse_eq : fhMSEEstimator X β d ε thetaHatε = fun ω ↦ g (err ω) (te ω) := by
    ext ω
    simp only [fhMSEEstimator_apply, thinnedMSEEstimator_apply, g]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiff : thetaHatε (multiAreaTrain ε (fhThinningSample X β ω)) i -
        multiAreaTest ε (fhThinningSample X β ω) i / (1 - ε) = err ω i - te ω i := by
      simp only [thetaHatε, fhKnownPosteriorMean_def, multiAreaTrain_apply, multiAreaTest_apply,
        fhThinningSample_apply, err, te, thinningTrain_apply, thinningTest_apply]
      field_simp [hε0.ne', h1ε.ne']
      ring
    rw [hdiff]
  have hg1_nn : ∀ i : Fin m, 0 ≤ fhPrasadRaoG1 σsq d ε i := fun i ↦ by
    rw [fhPrasadRaoG1_eq_div hσ d hε0 i]
    exact div_nonneg (mul_nonneg hσ.le (hd i)) (add_nonneg (mul_pos hε0 hσ).le (hd i))
  have herr_coord : ∀ i : Fin m,
      HasLaw (fun e : Fin m → ℝ ↦ e i) (gaussianReal 0 (fhPrasadRaoG1 σsq d ε i).toNNReal) μErr :=
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hte_coord : ∀ i : Fin m,
      HasLaw (fun t : Fin m → ℝ ↦ t i) (gaussianReal 0 (d i / (1 - ε)).toNNReal) μTe :=
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hg_mem2 : MemLp (Function.uncurry g) 2 (μErr.prod μTe) := by
    have hfst_law : HasLaw Prod.fst μErr (μErr.prod μTe) :=
      ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod]; simp⟩
    have hsnd_law : HasLaw Prod.snd μTe (μErr.prod μTe) :=
      ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod]; simp⟩
    have hterm : ∀ i : Fin m,
        MemLp (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ (p.1 i - p.2 i) ^ 2 - d i / (1 - ε)) 2
          (μErr.prod μTe) := fun i ↦ by
      have h1 := ((herr_coord i).comp hfst_law).memLp
        (memLp_id_gaussianReal' 4 ENNReal.ofNat_ne_top)
      have h2 := ((hte_coord i).comp hsnd_law).memLp
        (memLp_id_gaussianReal' 4 ENNReal.ofNat_ne_top)
      have hm12 : Measurable (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ p.1 i - p.2 i) :=
        ((measurable_pi_apply i).comp measurable_fst).sub
          ((measurable_pi_apply i).comp measurable_snd)
      exact (memLp_two_sq_of_memLp_four hm12 (h1.sub h2)).sub (memLp_const _)
    have hsum : MemLp (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
        ∑ i : Fin m, ((p.1 i - p.2 i) ^ 2 - d i / (1 - ε))) 2 (μErr.prod μTe) :=
      (memLp_finsetSum' Finset.univ fun i _ ↦ hterm i).ae_eq
        (Filter.Eventually.of_forall fun p ↦ by simp only [Finset.sum_apply])
    exact hsum.const_mul (m : ℝ)⁻¹
  have hmse_mem2 : MemLp (fhMSEEstimator X β d ε thetaHatε) 2 P := by
    rw [hmse_eq]
    rw [← hpair_law.map_eq] at hg_mem2
    exact (memLp_map_measure_iff hg_meas.aestronglyMeasurable hpair_law.aemeasurable).mp hg_mem2
  have hce_slice : ∀ e : Fin m → ℝ,
      ∫ t, g e t ∂μTe = (m : ℝ)⁻¹ * ∑ i : Fin m, (e i) ^ 2 := by
    intro e
    have hint_i : ∀ i : Fin m,
        Integrable (fun t : Fin m → ℝ ↦ (e i - t i) ^ 2 - d i / (1 - ε)) μTe := fun i ↦
      ((memLp_const _).sub ((hte_coord i).memLp
        (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top))).integrable_sq.sub (integrable_const _)
    dsimp [g]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hint_sq : Integrable (fun t : Fin m → ℝ ↦ (e i - t i) ^ 2) μTe :=
      ((hint_i i).add (integrable_const (d i / (1 - ε)))).congr
        (Filter.Eventually.of_forall fun t ↦ by simp only [Pi.add_apply]; ring)
    rw [integral_sub hint_sq (integrable_const _)]
    have hcomp := (hte_coord i).integral_comp (f := fun x : ℝ ↦ (e i - x) ^ 2) (by fun_prop)
    change ∫ t : Fin m → ℝ, (e i - t i) ^ 2 ∂μTe =
      ∫ x : ℝ, (e i - x) ^ 2 ∂gaussianReal 0 (d i / (1 - ε)).toNNReal at hcomp
    rw [hcomp, integral_const_sub_sq_gaussianReal _ (div_nonneg (hd i) h1ε.le),
      integral_const, smul_eq_mul, probReal_univ, one_mul]
    ring
  have hcv_slice : ∀ e : Fin m → ℝ,
      Var[fun t ↦ g e t; μTe] = (2 / (m : ℝ) ^ 2) * ∑ i : Fin m,
        ((d i / (1 - ε)) ^ 2 + 2 * (d i / (1 - ε)) * (e i) ^ 2) := by
    intro e
    let Z : Fin m → (Fin m → ℝ) → ℝ := fun i t ↦ (e i - t i) ^ 2 - d i / (1 - ε)
    have hZ_mem : ∀ i : Fin m, MemLp (Z i) 2 μTe := fun i ↦
      (memLp_two_sq_of_memLp_four (by fun_prop : Measurable fun t : Fin m → ℝ ↦ e i - t i)
        ((memLp_const _).sub ((hte_coord i).memLp
          (memLp_id_gaussianReal' 4 ENNReal.ofNat_ne_top)))).sub (memLp_const _)
    have hind_Z : Pairwise fun i j ↦ IndepFun (Z i) (Z j) μTe := fun i j hij ↦
      ((iIndepFun_pi (μ := fun i ↦ gaussianReal 0 (d i / (1 - ε)).toNNReal)
        fun _ ↦ aemeasurable_id).indepFun hij).comp
        (by fun_prop : Measurable fun x ↦ (e i - x) ^ 2 - _)
        (by fun_prop : Measurable fun x ↦ (e j - x) ^ 2 - _)
    have hg_eq : (fun t : Fin m → ℝ ↦ g e t) = (m : ℝ)⁻¹ • ∑ i : Fin m, Z i := by
      ext t; simp [g, Z]
    rw [hg_eq, variance_smul, IndepFun.variance_sum (fun i _ ↦ hZ_mem i)
      (fun i _ j _ hij ↦ hind_Z hij)]
    have hvar_i : ∀ i : Fin m,
        Var[Z i; μTe] = 2 * ((d i / (1 - ε)) ^ 2 + 2 * (d i / (1 - ε)) * (e i) ^ 2) := by
      intro i
      have hsq_mem : MemLp (fun t : Fin m → ℝ ↦ (e i - t i) ^ 2) 2 μTe :=
        ((hZ_mem i).add (memLp_const (d i / (1 - ε)))).ae_eq
          (Filter.Eventually.of_forall fun t ↦ by dsimp [Z]; ring)
      change Var[fun t : Fin m → ℝ ↦ (e i - t i) ^ 2 - d i / (1 - ε); μTe] = _
      rw [variance_sub_const hsq_mem.aestronglyMeasurable]
      have hcomp := variance_comp_of_hasLaw (hte_coord i)
        (f := fun x : ℝ ↦ (e i - x) ^ 2) (by fun_prop)
      change Var[fun t : Fin m → ℝ ↦ (e i - t i) ^ 2; μTe] =
        Var[fun x : ℝ ↦ (e i - x) ^ 2; gaussianReal 0 (d i / (1 - ε)).toNNReal] at hcomp
      rw [hcomp, variance_const_sub_sq_gaussianReal _ (div_nonneg (hd i) h1ε.le)]
      ring
    simp_rw [hvar_i, ← Finset.mul_sum]
    ring
  have hg_mem2_map : MemLp (Function.uncurry g) 2 ((P.map err).prod (P.map te)) := by
    rwa [herr_law.map_eq, hte_law.map_eq]
  have hce_ae : P[fhMSEEstimator X β d ε thetaHatε |
      MeasurableSpace.comap err inferInstance] =ᵐ[P]
      fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, (err ω i) ^ 2 := by
    rw [hmse_eq]
    filter_upwards [condExp_comp_of_indepFun herr_meas hte_meas hind_vec
      (hg_mem2_map.integrable one_le_two)] with ω hω
    rw [hte_law.map_eq] at hω
    exact hω.trans (hce_slice (err ω))
  have hcv_ae : Var[fhMSEEstimator X β d ε thetaHatε; P |
      MeasurableSpace.comap err inferInstance] =ᵐ[P]
      fun ω ↦ (2 / (m : ℝ) ^ 2) * ∑ i : Fin m,
        ((d i / (1 - ε)) ^ 2 + 2 * (d i / (1 - ε)) * (err ω i) ^ 2) := by
    rw [hmse_eq]
    filter_upwards [condVar_comp_of_indepFun herr_meas hte_meas hind_vec hg_mem2_map] with ω hω
    rw [hte_law.map_eq] at hω
    exact hω.trans (hcv_slice (err ω))
  rw [(integral_condVar_add_variance_condExp herr_meas.comap_le hmse_mem2).symm,
    variance_congr hce_ae, integral_congr_ae hcv_ae]
  have hint_sq : ∀ i : Fin m, Integrable (fun ω ↦ (err ω i) ^ 2) P := fun i ↦
    (((herr_coord i).comp herr_law).memLp
      (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)).integrable_sq
  have hint_term : ∀ i : Fin m, Integrable (fun ω ↦
      (d i / (1 - ε)) ^ 2 + 2 * (d i / (1 - ε)) * (err ω i) ^ 2) P := fun i ↦
    (integrable_const _).add ((hint_sq i).const_mul _)
  have hcv_int : ∫ ω, (2 / (m : ℝ) ^ 2) * ∑ i : Fin m,
      ((d i / (1 - ε)) ^ 2 + 2 * (d i / (1 - ε)) * (err ω i) ^ 2) ∂P =
      (2 / (m : ℝ) ^ 2) * ∑ i : Fin m,
        ((d i / (1 - ε)) ^ 2 + 2 * (d i / (1 - ε)) * fhPrasadRaoG1 σsq d ε i) := by
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_term i]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomp := ((herr_coord i).comp herr_law).integral_comp (f := fun x : ℝ ↦ x ^ 2)
      (by fun_prop)
    change ∫ ω, (err ω i) ^ 2 ∂P =
      ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (fhPrasadRaoG1 σsq d ε i).toNNReal at hcomp
    rw [integral_add (integrable_const _) ((hint_sq i).const_mul _), integral_const, smul_eq_mul,
      probReal_univ, one_mul, integral_const_mul, hcomp, sq_gaussianReal_mean (hg1_nn i)]
  have hvar_err : Var[fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, (err ω i) ^ 2; P] =
      (2 / (m : ℝ) ^ 2) * ∑ i : Fin m, (fhPrasadRaoG1 σsq d ε i) ^ 2 := by
    have hcomp := variance_comp_of_hasLaw herr_law
      (f := fun e : Fin m → ℝ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, (e i) ^ 2) (by fun_prop)
    change Var[fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, (err ω i) ^ 2; P] =
      Var[fun e : Fin m → ℝ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, (e i) ^ 2; μErr] at hcomp
    rw [hcomp]
    let W : Fin m → (Fin m → ℝ) → ℝ := fun i e ↦ (e i) ^ 2
    have hW_mem : ∀ i : Fin m, MemLp (W i) 2 μErr := fun i ↦
      memLp_two_sq_of_memLp_four (measurable_pi_apply i)
        ((herr_coord i).memLp (memLp_id_gaussianReal' 4 ENNReal.ofNat_ne_top))
    have hind_W : Pairwise fun i j ↦ IndepFun (W i) (W j) μErr := fun i j hij ↦
      ((iIndepFun_pi (μ := fun i ↦ gaussianReal 0 (fhPrasadRaoG1 σsq d ε i).toNNReal)
        fun _ ↦ aemeasurable_id).indepFun hij).comp
        (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2)
        (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2)
    have hW_var : ∀ i : Fin m, Var[W i; μErr] = 2 * (fhPrasadRaoG1 σsq d ε i) ^ 2 := fun i ↦ by
      have hv := variance_comp_of_hasLaw (herr_coord i) (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
      change Var[W i; μErr] =
        Var[fun x : ℝ ↦ x ^ 2; gaussianReal 0 (fhPrasadRaoG1 σsq d ε i).toNNReal] at hv
      rw [hv, sq_gaussianReal_variance (hg1_nn i)]
    have heq_smul : (fun e : Fin m → ℝ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, (e i) ^ 2) =
        (m : ℝ)⁻¹ • ∑ i : Fin m, W i := by
      ext e; simp [W]
    rw [heq_smul, variance_smul, IndepFun.variance_sum (fun i _ ↦ hW_mem i)
      (fun i _ j _ hij ↦ hind_W hij)]
    simp_rw [hW_var, ← Finset.mul_sum]
    ring
  rw [hcv_int, hvar_err, fhMSEVarianceFormula_eq_prasadRao hσ d hε0, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end FayHerriotVarianceFormula

/-! ### Appendix H (Part 2): Derivatives, Monotonicity, Optima, and Counterexample -/

section FayHerriotVarianceOptimization

private def fhAreaVarFactorDeriv {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (i : Fin m) (ε : ℝ) : ℝ :=
  d i * (d i + σsq) * (d i + (2 * ε - 1) * σsq) / ((1 - ε) ^ 2 * (ε * σsq + d i) ^ 2)

private lemma fhAreaVarFactorDeriv_eq_sub {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (i : Fin m)
    {ε : ℝ} (h1 : ε ≠ 1) (h2 : ε * σsq + d i ≠ 0) :
    fhAreaVarFactorDeriv σsq d i ε =
      d i / (1 - ε) ^ 2 - (σsq ^ 2 * d i) / (ε * σsq + d i) ^ 2 := by
  have h1' : 1 - ε ≠ 0 := sub_ne_zero.mpr h1.symm
  have h1sq : (1 - ε) ^ 2 ≠ 0 := pow_ne_zero 2 h1'
  have h2sq : (ε * σsq + d i) ^ 2 ≠ 0 := pow_ne_zero 2 h2
  dsimp [fhAreaVarFactorDeriv]
  rw [div_sub_div _ _ h1sq h2sq]
  congr 1
  ring

/-- First derivative of the area-specific Fay--Herriot variance factor `fhAreaVarFactor`. -/
theorem hasDerivAt_fhAreaVarFactor {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (i : Fin m)
    {ε : ℝ} (h1 : ε ≠ 1) (h2 : ε * σsq + d i ≠ 0) :
    HasDerivAt (fhAreaVarFactor σsq d i)
      (d i * (d i + σsq) * (d i + (2 * ε - 1) * σsq) /
        ((1 - ε) ^ 2 * (ε * σsq + d i) ^ 2)) ε := by
  have h1' : 1 - ε ≠ 0 := sub_ne_zero.mpr h1.symm
  have h1sq : (1 - ε) ^ 2 ≠ 0 := pow_ne_zero 2 h1'
  have h2sq : (ε * σsq + d i) ^ 2 ≠ 0 := pow_ne_zero 2 h2
  have hd1 : HasDerivAt (fun x : ℝ ↦ d i / (1 - x)) (d i / (1 - ε) ^ 2) ε := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) ε := by
      simpa using (hasDerivAt_id ε).const_sub (1 : ℝ)
    exact ((hasDerivAt_const ε (d i)).fun_div hsub h1').congr_deriv (by ring)
  have hd2 : HasDerivAt (fun x : ℝ ↦ (σsq * d i) / (x * σsq + d i))
      (-(σsq ^ 2 * d i) / (ε * σsq + d i) ^ 2) ε := by
    have hlin : HasDerivAt (fun x : ℝ ↦ x * σsq + d i) σsq ε := by
      simpa using ((hasDerivAt_id ε).mul_const σsq).add_const (d i)
    exact ((hasDerivAt_const ε (σsq * d i)).fun_div hlin h2).congr_deriv (by ring)
  have hsum : HasDerivAt (fhAreaVarFactor σsq d i)
      (d i / (1 - ε) ^ 2 + -(σsq ^ 2 * d i) / (ε * σsq + d i) ^ 2) ε :=
    hd1.add hd2
  refine hsum.congr_deriv ?_
  field_simp [h1', h2, h1sq, h2sq]
  ring

/-- First derivative of the closed-form Fay--Herriot MSE estimator variance
`fhMSEVarianceFormula`. -/
theorem hasDerivAt_fhMSEVarianceFormula {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ)
    {ε : ℝ} (h1 : ε ≠ 1) (h2 : ∀ i, ε * σsq + d i ≠ 0) :
    HasDerivAt (fhMSEVarianceFormula σsq d)
      ((4 / (m : ℝ) ^ 2) * ∑ i : Fin m, fhAreaVarFactor σsq d i ε *
        (d i * (d i + σsq) * (d i + (2 * ε - 1) * σsq) /
          ((1 - ε) ^ 2 * (ε * σsq + d i) ^ 2))) ε := by
  have hterm : ∀ i : Fin m,
      HasDerivAt (fun x : ℝ ↦ (fhAreaVarFactor σsq d i x) ^ 2)
        (2 * fhAreaVarFactor σsq d i ε * fhAreaVarFactorDeriv σsq d i ε) ε := fun i ↦ by
    simpa [Nat.cast_ofNat, pow_one, mul_assoc, fhAreaVarFactorDeriv] using
      ((hasDerivAt_fhAreaVarFactor σsq d i h1 (h2 i)).fun_pow 2)
  have hmul := (HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm i).const_mul (2 / (m : ℝ) ^ 2)
  have hfun : (fun x : ℝ ↦ (2 / (m : ℝ) ^ 2) *
      (∑ i : Fin m, fun y : ℝ ↦ (fhAreaVarFactor σsq d i y) ^ 2) x) =
      fhMSEVarianceFormula σsq d := by
    ext x
    simp [fhMSEVarianceFormula_def]
  rw [hfun] at hmul
  refine hmul.congr_deriv ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [fhAreaVarFactorDeriv]
  ring

private lemma hasDerivAt_fhAreaVarFactorDeriv_sub {m : ℕ} (σsq : ℝ) (d : Fin m → ℝ) (i : Fin m)
    {ε : ℝ} (h1 : ε ≠ 1) (h2 : ε * σsq + d i ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ d i / (1 - x) ^ 2 - (σsq ^ 2 * d i) / (x * σsq + d i) ^ 2)
      (2 * d i / (1 - ε) ^ 3 + 2 * σsq ^ 3 * d i / (ε * σsq + d i) ^ 3) ε := by
  have h1' : 1 - ε ≠ 0 := sub_ne_zero.mpr h1.symm
  have hd1 : HasDerivAt (fun x : ℝ ↦ d i / (1 - x) ^ 2) (2 * d i / (1 - ε) ^ 3) ε := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) ε := by
      simpa using (hasDerivAt_id ε).const_sub (1 : ℝ)
    have hsq : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (2 * (1 - ε) * (-1)) ε := by
      simpa [Nat.cast_ofNat, pow_one] using hsub.fun_pow 2
    exact ((hasDerivAt_const ε (d i)).fun_div hsq (pow_ne_zero 2 h1')).congr_deriv
      (by field_simp [h1']; ring)
  have hd2 : HasDerivAt (fun x : ℝ ↦ (σsq ^ 2 * d i) / (x * σsq + d i) ^ 2)
      (-(2 * σsq ^ 3 * d i / (ε * σsq + d i) ^ 3)) ε := by
    have hlin : HasDerivAt (fun x : ℝ ↦ x * σsq + d i) σsq ε := by
      simpa using ((hasDerivAt_id ε).mul_const σsq).add_const (d i)
    have hsq : HasDerivAt (fun x : ℝ ↦ (x * σsq + d i) ^ 2) (2 * (ε * σsq + d i) * σsq) ε := by
      simpa [Nat.cast_ofNat, pow_one] using hlin.fun_pow 2
    exact ((hasDerivAt_const ε (σsq ^ 2 * d i)).fun_div hsq (pow_ne_zero 2 h2)).congr_deriv
      (by field_simp [h2]; ring)
  exact (hd1.sub hd2).congr_deriv (by ring)

private lemma fhAreaVarFactor_mul_deriv_strictMonoOn {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq)
    {d : Fin m → ℝ} (hd : ∀ i, 0 < d i) (i : Fin m) :
    StrictMonoOn (fun ε ↦ fhAreaVarFactor σsq d i ε * fhAreaVarFactorDeriv σsq d i ε)
      (Set.Ico (0 : ℝ) 1) := by
  let f' : ℝ → ℝ := fun x ↦ d i / (1 - x) ^ 2 - (σsq ^ 2 * d i) / (x * σsq + d i) ^ 2
  let g : ℝ → ℝ := fun x ↦ fhAreaVarFactor σsq d i x * f' x
  let g' : ℝ → ℝ := fun x ↦ f' x * f' x +
    fhAreaVarFactor σsq d i x * (2 * d i / (1 - x) ^ 3 + 2 * σsq ^ 3 * d i / (x * σsq + d i) ^ 3)
  have hg_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (g' x) x := by
    intro x hx
    have hx2 : x * σsq + d i ≠ 0 :=
      (add_pos_of_nonneg_of_pos (mul_nonneg hx.1 hσ.le) (hd i)).ne'
    have h1 := hasDerivAt_fhAreaVarFactor σsq d i hx.2.ne hx2
    have h2 := hasDerivAt_fhAreaVarFactorDeriv_sub σsq d i hx.2.ne hx2
    refine (h1.mul h2).congr_deriv ?_
    dsimp [g', f']
    rw [← fhAreaVarFactorDeriv_eq_sub σsq d i hx.2.ne hx2]
    dsimp [fhAreaVarFactorDeriv]
  have hg_mono : StrictMonoOn g (Set.Ico (0 : ℝ) 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := g') (convex_Ico 0 1)
      (fun x hx ↦ (hg_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hg_deriv x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    rw [interior_Ico] at hx
    have hf : 0 < fhAreaVarFactor σsq d i x := fhAreaVarFactor_pos hσ (hd i) hx.1.le hx.2
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have h2x : 0 < x * σsq + d i := add_pos_of_nonneg_of_pos (mul_nonneg hx.1.le hσ.le) (hd i)
    have hpos2 : 0 < 2 * d i / (1 - x) ^ 3 + 2 * σsq ^ 3 * d i / (x * σsq + d i) ^ 3 := by
      have := hd i; positivity
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_pos hf hpos2)
  intro ε₁ hε₁ ε₂ hε₂ hlt
  have h2₁ : ε₁ * σsq + d i ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg hε₁.1 hσ.le) (hd i)).ne'
  have h2₂ : ε₂ * σsq + d i ≠ 0 :=
    (add_pos_of_nonneg_of_pos (mul_nonneg hε₂.1 hσ.le) (hd i)).ne'
  dsimp only
  rw [fhAreaVarFactorDeriv_eq_sub σsq d i hε₁.2.ne h2₁,
    fhAreaVarFactorDeriv_eq_sub σsq d i hε₂.2.ne h2₂]
  exact hg_mono hε₁ hε₂ hlt

/-- The first derivative of `fhMSEVarianceFormula` is strictly increasing on `[0, 1)`. -/
theorem fhMSEVarianceFormula_deriv_strictMonoOn {m : ℕ} (hm : 0 < m)
    {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ} (hd : ∀ i, 0 < d i) :
    StrictMonoOn
      (fun ε ↦ (4 / (m : ℝ) ^ 2) * ∑ i : Fin m, fhAreaVarFactor σsq d i ε *
        (d i * (d i + σsq) * (d i + (2 * ε - 1) * σsq) /
          ((1 - ε) ^ 2 * (ε * σsq + d i) ^ 2)))
      (Set.Ico (0 : ℝ) 1) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have i₀ : Fin m := ⟨0, hm⟩
  exact Finset.sum_lt_sum
    (fun i _ ↦ (fhAreaVarFactor_mul_deriv_strictMonoOn hσ hd i hε₁ hε₂ hlt).le)
    ⟨i₀, Finset.mem_univ i₀, fhAreaVarFactor_mul_deriv_strictMonoOn hσ hd i₀ hε₁ hε₂ hlt⟩

private lemma fhMSEVarianceFormula_continuousOn {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq)
    {d : Fin m → ℝ} (hd : ∀ i, 0 < d i) :
    ContinuousOn (fhMSEVarianceFormula σsq d) (Set.Ico (0 : ℝ) 1) := fun _ hε ↦
  (hasDerivAt_fhMSEVarianceFormula σsq d hε.2.ne
    fun i ↦ (add_pos_of_nonneg_of_pos (mul_nonneg hε.1 hσ.le)
      (hd i)).ne').continuousAt.continuousWithinAt

private lemma fhMSEVarianceFormula_deriv_half_pos {m : ℕ} (hm : 0 < m)
    {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ} (hd : ∀ i, 0 < d i) :
    0 < (4 / (m : ℝ) ^ 2) * ∑ i : Fin m, fhAreaVarFactor σsq d i (1 / 2) *
      (d i * (d i + σsq) * (d i + (2 * (1 / 2 : ℝ) - 1) * σsq) /
        ((1 - (1 / 2 : ℝ)) ^ 2 * ((1 / 2 : ℝ) * σsq + d i) ^ 2)) := by
  refine mul_pos (by positivity) (Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, hm⟩, Finset.mem_univ _⟩)
  have hf := fhAreaVarFactor_pos hσ (hd i) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : d i + (2 * (1 / 2 : ℝ) - 1) * σsq = d i := by ring
  rw [hmid]
  have := hd i
  positivity

/-- **Proposition, Monotonicity Part:** Under the Fay--Herriot
model with known `β` and `σ^2`, `fhMSEVarianceFormula` is strictly increasing on `[1 / 2, 1)`. -/
theorem fhMSEVarianceFormula_strictMonoOn_half {m : ℕ} (hm : 0 < m)
    {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ} (hd : ∀ i, 0 < d i) :
    StrictMonoOn (fhMSEVarianceFormula σsq d) (Set.Ico (1 / 2 : ℝ) 1) := by
  let V' : ℝ → ℝ := fun ε ↦ (4 / (m : ℝ) ^ 2) * ∑ i : Fin m, fhAreaVarFactor σsq d i ε *
    (d i * (d i + σsq) * (d i + (2 * ε - 1) * σsq) / ((1 - ε) ^ 2 * (ε * σsq + d i) ^ 2))
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := V') (convex_Ico (1 / 2 : ℝ) 1)
    ((fhMSEVarianceFormula_continuousOn hσ hd).mono (Set.Ico_subset_Ico_left (by norm_num))) ?_ ?_
  · intro ε hε
    have hI : ε ∈ Set.Ico (1 / 2 : ℝ) 1 := interior_subset hε
    exact (hasDerivAt_fhMSEVarianceFormula σsq d hI.2.ne
      fun i ↦ (add_pos_of_nonneg_of_pos (mul_nonneg (le_trans (by norm_num) hI.1) hσ.le)
        (hd i)).ne').hasDerivWithinAt
  · intro ε hε
    rw [interior_Ico] at hε
    have h0 := fhMSEVarianceFormula_deriv_half_pos hm hσ hd
    have hmono := fhMSEVarianceFormula_deriv_strictMonoOn hm hσ hd
      ⟨by norm_num, by norm_num⟩ ⟨le_trans (by norm_num) hε.1.le, hε.2⟩ hε.1
    linarith

/-- Strict monotonicity on `[1 / 2, 1)` directly for the genuine `fhThinningMeasure` MSE
estimator variance. -/
theorem variance_fhMSEEstimator_strictMonoOn_half {m p : ℕ} (hm : 0 < m)
    (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ)
    {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ} (hd : ∀ i, 0 < d i) :
    StrictMonoOn
      (fun ε ↦ Var[fhMSEEstimator X β d ε
          (fun y1 ↦ fhKnownPosteriorMean X β σsq d ε (fun i ↦ y1 i / ε));
        fhThinningMeasure σsq d ε])
      (Set.Ico (1 / 2 : ℝ) 1) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  dsimp only
  have hε₁_pos : 0 < ε₁ := lt_of_lt_of_le (by norm_num) hε₁.1
  have hε₂_pos : 0 < ε₂ := lt_trans hε₁_pos hlt
  rw [variance_fhMSEEstimator X β hσ (fun i ↦ (hd i).le) hε₁_pos hε₁.2,
    variance_fhMSEEstimator X β hσ (fun i ↦ (hd i).le) hε₂_pos hε₂.2]
  exact fhMSEVarianceFormula_strictMonoOn_half hm hσ hd hε₁ hε₂ hlt

/-- For `σ^2 > 0` and `d_i > 0`, the area-specific minimizer `ε_i^* = max {0, 1/2 - d_i/(2σ^2)}`
belongs to `[0, 1 / 2)`. -/
theorem fhAreaOptEps_mem_Ico {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ}
    {i : Fin m} (hd : 0 < d i) :
    fhAreaOptEps σsq d i ∈ Set.Ico (0 : ℝ) (1 / 2) := by
  rw [fhAreaOptEps_def]
  refine ⟨le_max_left _ _, max_lt (by norm_num) ?_⟩
  have hpos : 0 < d i / (2 * σsq) := div_pos hd (by linarith)
  linarith

private lemma fhAreaVarFactor_strictAntiOn_le_opt {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq)
    {d : Fin m → ℝ} (hd : ∀ i, 0 < d i) (i : Fin m) :
    StrictAntiOn (fhAreaVarFactor σsq d i)
      (Set.Ico (0 : ℝ) 1 ∩ Set.Iic (1 / 2 - d i / (2 * σsq))) := by
  let D : Set ℝ := Set.Ico (0 : ℝ) 1 ∩ Set.Iic (1 / 2 - d i / (2 * σsq))
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fhAreaVarFactorDeriv σsq d i)
    ((convex_Ico 0 1).inter (convex_Iic _))
    (fun x hx ↦ (hasDerivAt_fhAreaVarFactor σsq d i hx.1.2.ne
      (add_pos_of_nonneg_of_pos (mul_nonneg hx.1.1 hσ.le)
        (hd i)).ne').continuousAt.continuousWithinAt) ?_ ?_
  · intro ε hε
    have hD : ε ∈ D := interior_subset hε
    exact (hasDerivAt_fhAreaVarFactor σsq d i hD.1.2.ne
      (add_pos_of_nonneg_of_pos (mul_nonneg hD.1.1 hσ.le) (hd i)).ne').hasDerivWithinAt
  · intro ε hε
    rw [interior_inter, interior_Ico, interior_Iic] at hε
    have h2 : 0 < ε * σsq + d i := add_pos_of_nonneg_of_pos (mul_nonneg hε.1.1.le hσ.le) (hd i)
    have h2σ : 0 < 2 * σsq := by linarith
    have hlt2 : 2 * σsq * ε < 2 * σsq * (1 / 2 - d i / (2 * σsq)) :=
      mul_lt_mul_of_pos_left hε.2 h2σ
    have hsimp : 2 * σsq * (1 / 2 - d i / (2 * σsq)) = σsq - d i := by field_simp [hσ.ne']
    have hnum : d i + (2 * ε - 1) * σsq < 0 := by linarith
    have hpos_pre : 0 < d i * (d i + σsq) := mul_pos (hd i) (add_pos (hd i) hσ)
    have hden_pos : 0 < (1 - ε) ^ 2 * (ε * σsq + d i) ^ 2 :=
      mul_pos (sq_pos_of_pos (sub_pos.mpr hε.1.2)) (sq_pos_of_pos h2)
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpos_pre hnum) hden_pos

private lemma fhAreaVarFactor_strictMonoOn_ge_opt {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq)
    {d : Fin m → ℝ} (hd : ∀ i, 0 < d i) (i : Fin m) :
    StrictMonoOn (fhAreaVarFactor σsq d i)
      (Set.Ico (0 : ℝ) 1 ∩ Set.Ici (1 / 2 - d i / (2 * σsq))) := by
  let D : Set ℝ := Set.Ico (0 : ℝ) 1 ∩ Set.Ici (1 / 2 - d i / (2 * σsq))
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fhAreaVarFactorDeriv σsq d i)
    ((convex_Ico 0 1).inter (convex_Ici _))
    (fun x hx ↦ (hasDerivAt_fhAreaVarFactor σsq d i hx.1.2.ne
      (add_pos_of_nonneg_of_pos (mul_nonneg hx.1.1 hσ.le)
        (hd i)).ne').continuousAt.continuousWithinAt) ?_ ?_
  · intro ε hε
    have hD : ε ∈ D := interior_subset hε
    exact (hasDerivAt_fhAreaVarFactor σsq d i hD.1.2.ne
      (add_pos_of_nonneg_of_pos (mul_nonneg hD.1.1 hσ.le) (hd i)).ne').hasDerivWithinAt
  · intro ε hε
    rw [interior_inter, interior_Ico, interior_Ici] at hε
    have h2 : 0 < ε * σsq + d i := add_pos_of_nonneg_of_pos (mul_nonneg hε.1.1.le hσ.le) (hd i)
    have h2σ : 0 < 2 * σsq := by linarith
    have hgt2 : 2 * σsq * (1 / 2 - d i / (2 * σsq)) < 2 * σsq * ε :=
      mul_lt_mul_of_pos_left hε.2 h2σ
    have hsimp : 2 * σsq * (1 / 2 - d i / (2 * σsq)) = σsq - d i := by field_simp [hσ.ne']
    have hnum : 0 < d i + (2 * ε - 1) * σsq := by linarith
    have hpos_pre : 0 < d i * (d i + σsq) := mul_pos (hd i) (add_pos (hd i) hσ)
    have hden_pos : 0 < (1 - ε) ^ 2 * (ε * σsq + d i) ^ 2 :=
      mul_pos (sq_pos_of_pos (sub_pos.mpr hε.1.2)) (sq_pos_of_pos h2)
    exact div_pos (mul_pos hpos_pre hnum) hden_pos

/-- Strict area-specific minimality at `fhAreaOptEps σsq d i` for any `ε ≠ fhAreaOptEps σsq d i`
in `[0, 1)`. -/
theorem fhAreaVarFactor_sq_strictMin {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ}
    (hd : ∀ j, 0 < d j) (i : Fin m) {ε : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) 1)
    (hne : ε ≠ fhAreaOptEps σsq d i) :
    (fhAreaVarFactor σsq d i (fhAreaOptEps σsq d i)) ^ 2 < (fhAreaVarFactor σsq d i ε) ^ 2 := by
  have hopt_mem := fhAreaOptEps_mem_Ico hσ (hd i)
  have hopt_Ico : fhAreaOptEps σsq d i ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨hopt_mem.1, lt_trans hopt_mem.2 (by norm_num)⟩
  have hf_opt : 0 < fhAreaVarFactor σsq d i (fhAreaOptEps σsq d i) :=
    fhAreaVarFactor_pos hσ (hd i) hopt_Ico.1 hopt_Ico.2
  have hlt : fhAreaVarFactor σsq d i (fhAreaOptEps σsq d i) < fhAreaVarFactor σsq d i ε := by
    by_cases hsign : 1 / 2 - d i / (2 * σsq) ≤ 0
    · have hopt0 : fhAreaOptEps σsq d i = 0 := by rw [fhAreaOptEps_def, max_eq_left hsign]
      rw [hopt0] at hne ⊢
      exact fhAreaVarFactor_strictMonoOn_ge_opt hσ hd i
        ⟨⟨le_rfl, by norm_num⟩, hsign⟩ ⟨hε, hsign.trans hε.1⟩ (lt_of_le_of_ne hε.1 hne.symm)
    · push Not at hsign
      have hopt_eq : fhAreaOptEps σsq d i = 1 / 2 - d i / (2 * σsq) := by
        rw [fhAreaOptEps_def, max_eq_right hsign.le]
      rw [hopt_eq] at hne ⊢
      rcases lt_or_gt_of_ne hne with hlt_opt | hgt_opt
      · exact fhAreaVarFactor_strictAntiOn_le_opt hσ hd i
          ⟨hε, hlt_opt.le⟩ ⟨⟨hsign.le, by linarith [hopt_Ico.2, hopt_eq]⟩, le_rfl⟩ hlt_opt
      · exact fhAreaVarFactor_strictMonoOn_ge_opt hσ hd i
          ⟨⟨hsign.le, by linarith [hopt_Ico.2, hopt_eq]⟩, le_rfl⟩ ⟨hε, hgt_opt.le⟩ hgt_opt
  nlinarith

/-- **Proposition, Area-Specific Minimum:** For every area `i`,
`fhAreaOptEps σsq d i` minimizes `(fhAreaVarFactor σsq d i ε) ^ 2` over `ε ∈ [0, 1)`. -/
theorem fhAreaVarFactor_sq_min {m : ℕ} {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ}
    (hd : ∀ j, 0 < d j) (i : Fin m) {ε : ℝ} (hε : ε ∈ Set.Ico (0 : ℝ) 1) :
    (fhAreaVarFactor σsq d i (fhAreaOptEps σsq d i)) ^ 2 ≤ (fhAreaVarFactor σsq d i ε) ^ 2 := by
  rcases eq_or_ne ε (fhAreaOptEps σsq d i) with rfl | hne
  · exact le_rfl
  · exact (fhAreaVarFactor_sq_strictMin hσ hd i hε hne).le

private lemma fhMSEVarianceFormula_min_unique {m : ℕ} (hm : 0 < m)
    {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    {a b : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) (hb : b ∈ Set.Ico (0 : ℝ) 1)
    (heq_ab : fhMSEVarianceFormula σsq d a = fhMSEVarianceFormula σsq d b)
    (hmin_b :
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1, fhMSEVarianceFormula σsq d b ≤ fhMSEVarianceFormula σsq d ε)
    (hmin_a :
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1, fhMSEVarianceFormula σsq d a ≤ fhMSEVarianceFormula σsq d ε) :
    a = b := by
  by_contra hne
  wlog hab : a < b generalizing a b
  · exact this hb ha heq_ab.symm hmin_a hmin_b (Ne.symm hne)
      (lt_of_le_of_ne (not_lt.mp hab) (Ne.symm hne))
  have hIcc_sub : Set.Icc a b ⊆ Set.Ico (0 : ℝ) 1 :=
    fun x hx ↦ ⟨ha.1.trans hx.1, hx.2.trans_lt hb.2⟩
  let V' : ℝ → ℝ := fun ε ↦ (4 / (m : ℝ) ^ 2) * ∑ i : Fin m, fhAreaVarFactor σsq d i ε *
    (d i * (d i + σsq) * (d i + (2 * ε - 1) * σsq) / ((1 - ε) ^ 2 * (ε * σsq + d i) ^ 2))
  have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt (fhMSEVarianceFormula σsq d) (V' x) x :=
    fun x hx ↦
      hasDerivAt_fhMSEVarianceFormula σsq d (hIcc_sub (Set.Ioo_subset_Icc_self hx)).2.ne
        fun i ↦ (add_pos_of_nonneg_of_pos
          (mul_nonneg (hIcc_sub (Set.Ioo_subset_Icc_self hx)).1 hσ.le) (hd i)).ne'
  obtain ⟨c, hc_mem, hc_zero⟩ := exists_hasDerivAt_eq_zero hab
    ((fhMSEVarianceFormula_continuousOn hσ hd).mono hIcc_sub) heq_ab hderiv
  have hc_Ioo : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt ha.1 hc_mem.1, lt_trans hc_mem.2 hb.2⟩
  have hcb_sub : Set.Icc c b ⊆ Set.Ico (0 : ℝ) 1 :=
    fun x hx ↦ ⟨hc_Ioo.1.le.trans hx.1, hx.2.trans_lt hb.2⟩
  have hmono_cb : StrictMonoOn (fhMSEVarianceFormula σsq d) (Set.Icc c b) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := V') (convex_Icc c b)
      ((fhMSEVarianceFormula_continuousOn hσ hd).mono hcb_sub) ?_ ?_
    · intro x hx
      have hxI := hcb_sub (interior_subset hx)
      exact (hasDerivAt_fhMSEVarianceFormula σsq d hxI.2.ne
        fun i ↦ (add_pos_of_nonneg_of_pos (mul_nonneg hxI.1 hσ.le) (hd i)).ne').hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hpos := fhMSEVarianceFormula_deriv_strictMonoOn hm hσ hd
        ⟨hc_Ioo.1.le, hc_Ioo.2⟩ (hcb_sub (Set.Ioo_subset_Icc_self hx)) hx.1
      linarith
  have hV_lt := hmono_cb ⟨le_rfl, hc_mem.2.le⟩ ⟨hc_mem.2.le, le_rfl⟩ hc_mem.2
  linarith [hmin_b c hc_Ioo]

/-- **Repaired Proposition:** Under the Fay--Herriot model with
known parameters (`m ≥ 1`, `σ^2 > 0`, `d_i > 0`), `fhMSEVarianceFormula` admits a unique global
minimizer over `[0, 1)`, and it always lies in `[0, 1 / 2)`. -/
theorem existsUnique_fhMSEVarianceFormula_min_Ico {m : ℕ} (hm : 0 < m)
    {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ} (hd : ∀ i, 0 < d i) :
    ∃! εStar ∈ Set.Ico (0 : ℝ) (1 / 2),
      ∀ ε ∈ Set.Ico (0 : ℝ) 1,
        fhMSEVarianceFormula σsq d εStar ≤ fhMSEVarianceFormula σsq d ε := by
  have hsub : Set.Icc (0 : ℝ) (1 / 2) ⊆ Set.Ico (0 : ℝ) 1 :=
    fun x hx ↦ ⟨hx.1, lt_of_le_of_lt hx.2 (by norm_num)⟩
  obtain ⟨εStar, hεStar_mem, hεStar_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
    ((fhMSEVarianceFormula_continuousOn hσ hd).mono hsub)
  have hderiv_half := hasDerivAt_fhMSEVarianceFormula σsq d (ε := 1 / 2) (by norm_num)
    fun i ↦ (add_pos (by positivity) (hd i)).ne'
  obtain ⟨t, ht_mem, ht_lt⟩ := exists_lt_right_of_hasDerivAt_pos hderiv_half
    (fhMSEVarianceFormula_deriv_half_pos hm hσ hd) (by norm_num : (0 : ℝ) < 1 / 2)
  have hεStar_ne_half : εStar ≠ 1 / 2 := by
    intro heq
    have hle : fhMSEVarianceFormula σsq d εStar ≤ fhMSEVarianceFormula σsq d t :=
      hεStar_min (Set.Ioo_subset_Icc_self ht_mem)
    rw [heq] at hle
    linarith
  have hεStar_Ico : εStar ∈ Set.Ico (0 : ℝ) (1 / 2) :=
    ⟨hεStar_mem.1, lt_of_le_of_ne hεStar_mem.2 hεStar_ne_half⟩
  have hglobal : ∀ ε ∈ Set.Ico (0 : ℝ) 1,
      fhMSEVarianceFormula σsq d εStar ≤ fhMSEVarianceFormula σsq d ε := by
    intro ε hε
    by_cases hle : ε ≤ 1 / 2
    · exact hεStar_min ⟨hε.1, hle⟩
    · push Not at hle
      have h1 : fhMSEVarianceFormula σsq d εStar ≤ fhMSEVarianceFormula σsq d (1 / 2) :=
        hεStar_min ⟨by norm_num, le_rfl⟩
      have h2 := (fhMSEVarianceFormula_strictMonoOn_half hm hσ hd ⟨le_rfl, by norm_num⟩
        ⟨hle.le, hε.2⟩ hle).le
      exact h1.trans h2
  refine ⟨εStar, ⟨hεStar_Ico, hglobal⟩, fun y hy ↦ ?_⟩
  have hy_Ico : y ∈ Set.Ico (0 : ℝ) 1 := ⟨hy.1.1, lt_trans hy.1.2 (by norm_num)⟩
  have he_Ico : εStar ∈ Set.Ico (0 : ℝ) 1 := ⟨hεStar_Ico.1, lt_trans hεStar_Ico.2 (by norm_num)⟩
  exact fhMSEVarianceFormula_min_unique hm hσ hd hy_Ico he_Ico
    (le_antisymm (hy.2 εStar he_Ico) (hglobal y hy_Ico))
    (fun ε hε ↦ hglobal ε ⟨hε.1.le, hε.2⟩) (fun ε hε ↦ hy.2 ε ⟨hε.1.le, hε.2⟩)

private lemma fhMSEVarianceFormula_deriv_zero_eq {m : ℕ} {σsq : ℝ}
    {d : Fin m → ℝ} (hd : ∀ i, 0 < d i) :
    (4 / (m : ℝ) ^ 2) * ∑ i : Fin m, fhAreaVarFactor σsq d i 0 *
      (d i * (d i + σsq) * (d i + (2 * (0 : ℝ) - 1) * σsq) /
        ((1 - (0 : ℝ)) ^ 2 * ((0 : ℝ) * σsq + d i) ^ 2)) =
      -(4 / (m : ℝ) ^ 2) * ∑ i : Fin m, (d i + σsq) ^ 2 * (σsq - d i) / d i := by
  have hterm : ∀ i : Fin m,
      fhAreaVarFactor σsq d i 0 *
        (d i * (d i + σsq) * (d i + (2 * (0 : ℝ) - 1) * σsq) /
          ((1 - (0 : ℝ)) ^ 2 * ((0 : ℝ) * σsq + d i) ^ 2)) =
        -((d i + σsq) ^ 2 * (σsq - d i) / d i) := fun i ↦ by
    rw [fhAreaVarFactor_def]
    have hdi : d i ≠ 0 := (hd i).ne'
    field_simp [hdi]
    ring
  simp_rw [hterm, Finset.sum_neg_distrib]
  ring

private lemma fhMSEVarianceFormula_strictMonoOn_of_sum_nonpos {m : ℕ} (hm : 0 < m)
    {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    (hS_le : ∑ i : Fin m, (d i + σsq) ^ 2 * (σsq - d i) / d i ≤ 0) :
    StrictMonoOn (fhMSEVarianceFormula σsq d) (Set.Ico (0 : ℝ) 1) := by
  let V' : ℝ → ℝ := fun ε ↦ (4 / (m : ℝ) ^ 2) * ∑ i : Fin m, fhAreaVarFactor σsq d i ε *
    (d i * (d i + σsq) * (d i + (2 * ε - 1) * σsq) / ((1 - ε) ^ 2 * (ε * σsq + d i) ^ 2))
  have hV'0_nn : 0 ≤ V' 0 := by
    dsimp [V']
    rw [fhMSEVarianceFormula_deriv_zero_eq hd]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) hS_le
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := V') (convex_Ico 0 1)
    (fhMSEVarianceFormula_continuousOn hσ hd) ?_ ?_
  · intro x hx
    have hxI : x ∈ Set.Ico (0 : ℝ) 1 := interior_subset hx
    exact (hasDerivAt_fhMSEVarianceFormula σsq d hxI.2.ne
      fun i ↦ (add_pos_of_nonneg_of_pos (mul_nonneg hxI.1 hσ.le) (hd i)).ne').hasDerivWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    have hlt := fhMSEVarianceFormula_deriv_strictMonoOn hm hσ hd
      ⟨le_rfl, by norm_num⟩ ⟨hx.1.le, hx.2⟩ hx.1
    dsimp only at hlt
    change V' 0 < V' x at hlt
    linarith

/-- Sharp characterization of when an interior minimizer exists in `(0, 1 / 2)` for
`fhMSEVarianceFormula`. -/
theorem fhMSEVarianceFormula_interior_min_iff {m : ℕ} (hm : 0 < m)
    {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ} (hd : ∀ i, 0 < d i) :
    (∃ εStar ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        fhMSEVarianceFormula σsq d εStar ≤ fhMSEVarianceFormula σsq d ε) ↔
      0 < ∑ i : Fin m, (d i + σsq) ^ 2 * (σsq - d i) / d i := by
  let S : ℝ := ∑ i : Fin m, (d i + σsq) ^ 2 * (σsq - d i) / d i
  let V' : ℝ → ℝ := fun ε ↦ (4 / (m : ℝ) ^ 2) * ∑ i : Fin m, fhAreaVarFactor σsq d i ε *
    (d i * (d i + σsq) * (d i + (2 * ε - 1) * σsq) / ((1 - ε) ^ 2 * (ε * σsq + d i) ^ 2))
  constructor
  · rintro ⟨εStar, hεStar_mem, hεStar_min⟩
    by_contra hS_le
    push Not at hS_le
    have hmono := fhMSEVarianceFormula_strictMonoOn_of_sum_nonpos hm hσ hd hS_le
    have hhalf_mem : εStar / 2 ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hεStar_mem.1], by linarith [hεStar_mem.2]⟩
    have hlt_val := hmono ⟨hhalf_mem.1.le, hhalf_mem.2⟩
      ⟨hεStar_mem.1.le, lt_trans hεStar_mem.2 (by norm_num)⟩ (by linarith [hεStar_mem.1])
    linarith [hεStar_min (εStar / 2) hhalf_mem]
  · intro hS_pos
    obtain ⟨εStar, ⟨hεStar_mem, hεStar_min⟩, -⟩ :=
      existsUnique_fhMSEVarianceFormula_min_Ico hm hσ hd
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hV'0_neg : V' 0 < 0 := by
      dsimp [V']
      rw [fhMSEVarianceFormula_deriv_zero_eq hd]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hS_pos
    have hderiv0 : HasDerivAt (fhMSEVarianceFormula σsq d) (V' 0) 0 :=
      hasDerivAt_fhMSEVarianceFormula σsq d (by norm_num) fun i ↦ by simpa using (hd i).ne'
    obtain ⟨t, ht_mem, ht_lt⟩ := exists_lt_left_of_hasDerivAt_neg hderiv0 hV'0_neg
      (by norm_num : (0 : ℝ) < 1)
    have hεStar_ne0 : εStar ≠ 0 := by
      intro heq
      have hle := hεStar_min t ⟨ht_mem.1.le, ht_mem.2⟩
      rw [heq] at hle
      linarith
    exact ⟨εStar, ⟨lt_of_le_of_ne hεStar_mem.1 hεStar_ne0.symm, hεStar_mem.2⟩,
      fun ε hε ↦ hεStar_min ε ⟨hε.1.le, hε.2⟩⟩

/-- Sharp characterization of when an interior minimizer exists in `(0, 1 / 2)` directly for
the genuine `fhThinningMeasure` MSE estimator variance. -/
theorem variance_fhMSEEstimator_interior_min_iff {m p : ℕ} (hm : 0 < m)
    (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ)
    {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ} (hd : ∀ i, 0 < d i) :
    (∃ εStar ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        Var[fhMSEEstimator X β d εStar
            (fun y1 ↦ fhKnownPosteriorMean X β σsq d εStar (fun i ↦ y1 i / εStar));
          fhThinningMeasure σsq d εStar] ≤
        Var[fhMSEEstimator X β d ε
            (fun y1 ↦ fhKnownPosteriorMean X β σsq d ε (fun i ↦ y1 i / ε));
          fhThinningMeasure σsq d ε]) ↔
      0 < ∑ i : Fin m, (d i + σsq) ^ 2 * (σsq - d i) / d i := by
  have hiff := fhMSEVarianceFormula_interior_min_iff hm hσ hd
  constructor
  · rintro ⟨εStar, hεStar, hmin⟩
    refine hiff.mp ⟨εStar, hεStar, fun ε hε ↦ ?_⟩
    have hεStar_Ioo : εStar ∈ Set.Ioo (0 : ℝ) 1 := ⟨hεStar.1, lt_trans hεStar.2 (by norm_num)⟩
    have h1 := variance_fhMSEEstimator X β hσ (fun i ↦ (hd i).le) hεStar_Ioo.1 hεStar_Ioo.2
    have h2 := variance_fhMSEEstimator X β hσ (fun i ↦ (hd i).le) hε.1 hε.2
    linarith [hmin ε hε]
  · intro hS
    obtain ⟨εStar, hεStar, hmin⟩ := hiff.mpr hS
    refine ⟨εStar, hεStar, fun ε hε ↦ ?_⟩
    have hεStar_Ioo : εStar ∈ Set.Ioo (0 : ℝ) 1 := ⟨hεStar.1, lt_trans hεStar.2 (by norm_num)⟩
    rw [variance_fhMSEEstimator X β hσ (fun i ↦ (hd i).le) hεStar_Ioo.1 hεStar_Ioo.2,
      variance_fhMSEEstimator X β hσ (fun i ↦ (hd i).le) hε.1 hε.2]
    exact hmin ε hε

/-- Sufficient condition for a unique interior variance minimizer in `(0, 1 / 2)` under
`fhThinningMeasure`: whenever `d_i < σ^2` for every area `i`. -/
theorem existsUnique_variance_fhMSEEstimator_interior_min_of_lt {m p : ℕ} (hm : 0 < m)
    (X : Matrix (Fin m) (Fin p) ℝ) (β : Fin p → ℝ)
    {σsq : ℝ} (hσ : 0 < σsq) {d : Fin m → ℝ} (hd : ∀ i, 0 < d i)
    (hdσ : ∀ i, d i < σsq) :
    ∃! εStar ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        Var[fhMSEEstimator X β d εStar
            (fun y1 ↦ fhKnownPosteriorMean X β σsq d εStar (fun i ↦ y1 i / εStar));
          fhThinningMeasure σsq d εStar] ≤
        Var[fhMSEEstimator X β d ε
            (fun y1 ↦ fhKnownPosteriorMean X β σsq d ε (fun i ↦ y1 i / ε));
          fhThinningMeasure σsq d ε] := by
  have hS : 0 < ∑ i : Fin m, (d i + σsq) ^ 2 * (σsq - d i) / d i :=
    Finset.sum_pos (fun i _ ↦ div_pos (mul_pos (sq_pos_of_pos (add_pos (hd i) hσ))
      (sub_pos.mpr (hdσ i))) (hd i)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨εStar, hεStar, hmin⟩ :=
    (variance_fhMSEEstimator_interior_min_iff hm X β hσ hd).mpr hS
  refine ⟨εStar, ⟨hεStar, hmin⟩, fun y hy ↦ ?_⟩
  have heq_V : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      Var[fhMSEEstimator X β d z
          (fun y1 ↦ fhKnownPosteriorMean X β σsq d z (fun i ↦ y1 i / z));
        fhThinningMeasure σsq d z] = fhMSEVarianceFormula σsq d z :=
    fun z hz ↦ variance_fhMSEEstimator X β hσ (fun i ↦ (hd i).le) hz.1 hz.2
  have hy_Ioo : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy.1.1, lt_trans hy.1.2 (by norm_num)⟩
  have he_Ioo : εStar ∈ Set.Ioo (0 : ℝ) 1 := ⟨hεStar.1, lt_trans hεStar.2 (by norm_num)⟩
  have hmin_y : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      fhMSEVarianceFormula σsq d y ≤ fhMSEVarianceFormula σsq d ε := fun ε hε ↦ by
    rw [← heq_V y hy_Ioo, ← heq_V ε hε]; exact hy.2 ε hε
  have hmin_e : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      fhMSEVarianceFormula σsq d εStar ≤ fhMSEVarianceFormula σsq d ε := fun ε hε ↦ by
    rw [← heq_V εStar he_Ioo, ← heq_V ε hε]; exact hmin ε hε
  exact fhMSEVarianceFormula_min_unique hm hσ hd
    ⟨hy_Ioo.1.le, hy_Ioo.2⟩ ⟨he_Ioo.1.le, he_Ioo.2⟩
    (le_antisymm (hmin_y εStar he_Ioo) (hmin_e y hy_Ioo)) hmin_e hmin_y

/-- Genuine counterexample to the literal `(0, 1 / 2)` existence claim of Proposition
`\label{prop:fh_var_minimize}` (`m = 1, p = 1, X = [1], β = ![0], σ^2 = 1, d = ![2]`): all
standing model hypotheses hold, yet the genuine `fhThinningMeasure` MSE-estimator variance is
strictly increasing on `(0, 1)` and has no minimizer in `(0, 1 / 2)` or `(0, 1)`. -/
theorem prop_fh_var_minimize_counterexample :
    let X : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℝ)
    let β : Fin 1 → ℝ := ![(0 : ℝ)]
    let σsq : ℝ := 1
    let d : Fin 1 → ℝ := ![(2 : ℝ)]
    Function.Injective X.mulVec ∧ 0 < σsq ∧ (∀ i : Fin 1, 0 < d i) ∧
      StrictMonoOn
        (fun ε ↦ Var[fhMSEEstimator X β d ε
            (fun y1 ↦ fhKnownPosteriorMean X β σsq d ε (fun i ↦ y1 i / ε));
          fhThinningMeasure σsq d ε])
        (Set.Ioo (0 : ℝ) 1) ∧
      (¬ ∃ εStar ∈ Set.Ioo (0 : ℝ) (1 / 2),
        ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
          Var[fhMSEEstimator X β d εStar
              (fun y1 ↦ fhKnownPosteriorMean X β σsq d εStar (fun i ↦ y1 i / εStar));
            fhThinningMeasure σsq d εStar] ≤
          Var[fhMSEEstimator X β d ε
              (fun y1 ↦ fhKnownPosteriorMean X β σsq d ε (fun i ↦ y1 i / ε));
            fhThinningMeasure σsq d ε]) ∧
      (¬ ∃ εStar ∈ Set.Ioo (0 : ℝ) 1,
        ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
          Var[fhMSEEstimator X β d εStar
              (fun y1 ↦ fhKnownPosteriorMean X β σsq d εStar (fun i ↦ y1 i / εStar));
            fhThinningMeasure σsq d εStar] ≤
          Var[fhMSEEstimator X β d ε
              (fun y1 ↦ fhKnownPosteriorMean X β σsq d ε (fun i ↦ y1 i / ε));
            fhThinningMeasure σsq d ε]) := by
  intro X β σsq d
  have hX : Function.Injective X.mulVec := by
    intro v₁ v₂ hv; ext i; fin_cases i
    simpa [X, Matrix.mulVec, dotProduct] using congr_fun hv 0
  have hσ : 0 < σsq := by norm_num [σsq]
  have hd : ∀ i : Fin 1, 0 < d i := fun i ↦ by fin_cases i; norm_num [d]
  have hS_le : ∑ i : Fin 1, (d i + σsq) ^ 2 * (σsq - d i) / d i ≤ 0 := by norm_num [d, σsq]
  have hmono_V := fhMSEVarianceFormula_strictMonoOn_of_sum_nonpos (by norm_num : 0 < 1) hσ hd hS_le
  have hmono_var : StrictMonoOn
      (fun ε ↦ Var[fhMSEEstimator X β d ε
          (fun y1 ↦ fhKnownPosteriorMean X β σsq d ε (fun i ↦ y1 i / ε));
        fhThinningMeasure σsq d ε])
      (Set.Ioo (0 : ℝ) 1) := by
    intro ε₁ hε₁ ε₂ hε₂ hlt
    dsimp only
    rw [variance_fhMSEEstimator X β hσ (fun i ↦ (hd i).le) hε₁.1 hε₁.2,
      variance_fhMSEEstimator X β hσ (fun i ↦ (hd i).le) hε₂.1 hε₂.2]
    exact hmono_V ⟨hε₁.1.le, hε₁.2⟩ ⟨hε₂.1.le, hε₂.2⟩ hlt
  have hno_Ioo1 : ¬ ∃ εStar ∈ Set.Ioo (0 : ℝ) 1,
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        Var[fhMSEEstimator X β d εStar
            (fun y1 ↦ fhKnownPosteriorMean X β σsq d εStar (fun i ↦ y1 i / εStar));
          fhThinningMeasure σsq d εStar] ≤
        Var[fhMSEEstimator X β d ε
            (fun y1 ↦ fhKnownPosteriorMean X β σsq d ε (fun i ↦ y1 i / ε));
          fhThinningMeasure σsq d ε] := by
    rintro ⟨εStar, hεStar, hmin⟩
    have hhalf : εStar / 2 ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hεStar.1], by linarith [hεStar.2]⟩
    have hlt := hmono_var hhalf hεStar (by linarith [hεStar.1])
    have hle := hmin (εStar / 2) hhalf
    dsimp only at hlt
    linarith
  have hno_half : ¬ ∃ εStar ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        Var[fhMSEEstimator X β d εStar
            (fun y1 ↦ fhKnownPosteriorMean X β σsq d εStar (fun i ↦ y1 i / εStar));
          fhThinningMeasure σsq d εStar] ≤
        Var[fhMSEEstimator X β d ε
            (fun y1 ↦ fhKnownPosteriorMean X β σsq d ε (fun i ↦ y1 i / ε));
          fhThinningMeasure σsq d ε] := by
    rintro ⟨εStar, hεStar, hmin⟩
    exact hno_Ioo1 ⟨εStar, ⟨hεStar.1, lt_trans hεStar.2 (by norm_num)⟩, hmin⟩
  exact ⟨hX, hσ, hd, hmono_var, hno_half, hno_Ioo1⟩

/-- Joint non-vacuity sanity check: on a two-area intercept-only Fay--Herriot model (`m = 2`,
`σ^2 = 4`, `d = ![1, 2]`), the direct-estimator variance is strictly minimized at `ε = 1 / 2`,
the interior-minimum criterion `∑_i (d_i + σ^2)^2 (σ^2 - d_i) / d_i > 0` holds, and the
known-parameter Fay--Herriot MSE estimator variance has a unique interior minimizer in
`(0, 1 / 2)`. -/
theorem joint_nonvacuity_variance_optimization :
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let β : Fin 1 → ℝ := ![(0 : ℝ)]
    let σsq : ℝ := 4
    let d : Fin 2 → ℝ := ![(1 : ℝ), 2]
    let θ : Fin 2 → ℝ := ![(0 : ℝ), 0]
    Function.Injective X.mulVec ∧ 0 < σsq ∧ (∀ i : Fin 2, 0 < d i) ∧
      0 < ∑ i : Fin 2, (d i + σsq) ^ 2 * (σsq - d i) / d i ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1, ε ≠ 1 / 2 →
        Var[thinnedMSEEstimator d (1 / 2) (directTrainEstimator (1 / 2));
            multiAreaThinningMeasure θ d (1 / 2)] <
          Var[thinnedMSEEstimator d ε (directTrainEstimator ε);
            multiAreaThinningMeasure θ d ε]) ∧
      (∃! εStar ∈ Set.Ioo (0 : ℝ) (1 / 2),
        ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
          Var[fhMSEEstimator X β d εStar
              (fun y1 ↦ fhKnownPosteriorMean X β σsq d εStar (fun i ↦ y1 i / εStar));
            fhThinningMeasure σsq d εStar] ≤
          Var[fhMSEEstimator X β d ε
              (fun y1 ↦ fhKnownPosteriorMean X β σsq d ε (fun i ↦ y1 i / ε));
            fhThinningMeasure σsq d ε]) := by
  intro X β σsq d θ
  have hX : Function.Injective X.mulVec := by
    intro v₁ v₂ hv; ext i; fin_cases i
    simpa [X, Matrix.mulVec, dotProduct] using congr_fun hv 0
  have hσ : 0 < σsq := by norm_num [σsq]
  have hd : ∀ i : Fin 2, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have hdσ : ∀ i : Fin 2, d i < σsq := fun i ↦ by fin_cases i <;> norm_num [d, σsq]
  have hS : 0 < ∑ i : Fin 2, (d i + σsq) ^ 2 * (σsq - d i) / d i := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, d, σsq]
    norm_num
  refine ⟨hX, hσ, hd, hS, ?_, ?_⟩
  · intro ε hε hne
    exact directMSEVariance_strictMin_at_half θ (fun i ↦ (hd i).le) hε hne ⟨0, hd 0⟩
  · exact existsUnique_variance_fhMSEEstimator_interior_min_of_lt (by norm_num : 0 < 2)
      X β hσ hd hdσ

end FayHerriotVarianceOptimization

end Papers.arxiv_2604_04141
