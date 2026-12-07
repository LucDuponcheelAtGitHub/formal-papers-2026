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

public import PaperLib.Statistics.Resampling.DataThinning.Multifold
public import Papers.arxiv_2604_04141.MseValidation

import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Multi-Fold Gaussian Data Thinning, Conditional Dependence, and Data Fission

Formalization of the multi-fold Gaussian data-thinning results in Section 4, Appendix I
(Algorithm `alg:multifold`), and Appendix A (Empirical Simulation Study `alg:esim` vs. Gaussian
Data Fission `alg:dependent_df`) of Sho Kawano, Paul A. Parker, and Zehang Richard Li, *On Data
Thinning for Model Validation in Small Area Estimation* (`arXiv:2604.04141v3`).

## Main declarations

- `Papers.arxiv_2604_04141.multiAreaMultifoldMeasure`,
  `Papers.arxiv_2604_04141.multiAreaMultifoldFull`,
  `Papers.arxiv_2604_04141.multiAreaMultifoldTrain`,
  `Papers.arxiv_2604_04141.multiAreaMultifoldTest`,
  `Papers.arxiv_2604_04141.multiAreaMultifoldResidual`: multi-area `K`-fold Gaussian data
  thinning probability space and canonical observables.
- `Papers.arxiv_2604_04141.hasLaw_multiAreaMultifoldFull`,
  `Papers.arxiv_2604_04141.hasLaw_multiAreaMultifoldFold_coord`,
  `Papers.arxiv_2604_04141.iIndepFun_multiAreaMultifoldFolds_coord`,
  `Papers.arxiv_2604_04141.hasLaw_multiAreaMultifoldTrain_coord`,
  `Papers.arxiv_2604_04141.hasLaw_multiAreaMultifoldPair`: marginal Gaussian laws, mutual
  independence across folds, and exact joint law equivalence of each fold's `(train, test)` pair
  with single-split data thinning at `ε = (K - 1) / K`.
- `Papers.arxiv_2604_04141.erratum_appI_multifoldTrain_law_ne`: counterexample witnessing the
  Appendix I parameter-reversal erratum (`N(ε θ_i, ε d_i)` rather than
  `N((1 - ε) θ_i, (1 - ε) d_i)` when `ε = (K - 1) / K`).
- `Papers.arxiv_2604_04141.multifoldSplitMSEEstimator`,
  `Papers.arxiv_2604_04141.multifoldAvgMSEEstimator`,
  `Papers.arxiv_2604_04141.integral_multifoldSplitMSEEstimator_eq_thinnedOracleMSE`,
  `Papers.arxiv_2604_04141.integral_multifoldAvgMSEEstimator_eq_thinnedOracleMSE`,
  `Papers.arxiv_2604_04141.variance_multifoldAvgMSEEstimator_decomp`: per-fold and averaged
  multi-fold MSE estimators, unbiasedness for `thinnedOracleMSE`, and law of total variance.
- `Papers.arxiv_2604_04141.variance_inv_card_sum_of_pairwise_cov`,
  `Papers.arxiv_2604_04141.variance_inv_card_sum_of_common_corr`,
  `Papers.arxiv_2604_04141.condVar_multifoldAvgMSEEstimator_eq`: exchangeable average variance
  formula and proved conditional exchangeability of `multifoldAvgMSEEstimator` (see
  `Papers.arxiv_2604_04141.MultifoldComparison` for the equal-budget comparison against
  repeated single-fold thinning).
- `Papers.arxiv_2604_04141.hasLaw_multiAreaMultifoldResidual_coord`,
  `Papers.arxiv_2604_04141.indepFun_multiAreaMultifoldFull_multiAreaMultifoldResidual`,
  `Papers.arxiv_2604_04141.condDistrib_multiAreaMultifoldResidual_coord`,
  `Papers.arxiv_2604_04141.condDistrib_multiAreaMultifoldResidual_coord_given_area`,
  `Papers.arxiv_2604_04141.condDistrib_multiAreaMultifoldFolds_coord`,
  `Papers.arxiv_2604_04141.covariance_multiAreaMultifoldResidual`,
  `Papers.arxiv_2604_04141.covariance_sq_multiAreaMultifoldResidual`,
  `Papers.arxiv_2604_04141.covariance_sq_multiAreaMultifoldResidual_pos`: centered residual
  decomposition, conditional multivariate Gaussian law, negative linear residual covariance
  `-d_i / K^2`, and strictly positive squared residual covariance `2 d_i^2 / K^4`.
- `Papers.arxiv_2604_04141.esimMeasure`, `Papers.arxiv_2604_04141.esimTrain`,
  `Papers.arxiv_2604_04141.esimTarget`, `Papers.arxiv_2604_04141.condDistrib_esimTrain`,
  `Papers.arxiv_2604_04141.integral_esimTrain_sub_esimTarget_sq`,
  `Papers.arxiv_2604_04141.integral_esimTrain_sub_true_sq`,
  `Papers.arxiv_2604_04141.condDistrib_dependentDF`,
  `Papers.arxiv_2604_04141.covariance_dependentDF`,
  `Papers.arxiv_2604_04141.map_dependentDF_eq_thinning_half`,
  `Papers.arxiv_2604_04141.covariance_esim`,
  `Papers.arxiv_2604_04141.map_esim_fissionToThinning_eq_thinning_half`: ESIM generative model,
  plug-in MSE discrepancy, and Gaussian Data Fission (`τ = 1`) equivalence to `ε = 1 / 2` data
  thinning.

## Source correspondence

From `main_v2.tex`:

- Section 4 (`\label{sec:repeated}`, lines 577--616):
  `multifoldAvgMSEEstimator`, `variance_multifoldAvgMSEEstimator_decomp`,
  `variance_inv_card_sum_of_pairwise_cov`, `variance_inv_card_sum_of_common_corr`,
  `condVar_multifoldAvgMSEEstimator_eq`, `hasLaw_multiAreaMultifoldResidual_coord`,
  `indepFun_multiAreaMultifoldFull_multiAreaMultifoldResidual`,
  `condDistrib_multiAreaMultifoldResidual_coord`,
  `condDistrib_multiAreaMultifoldResidual_coord_given_area`,
  `covariance_multiAreaMultifoldResidual`, `covariance_sq_multiAreaMultifoldResidual`,
  `covariance_sq_multiAreaMultifoldResidual_pos`.
- Appendix I (`\label{app:multifold}`, lines 1440--1460):
  `multiAreaMultifoldMeasure`, `hasLaw_multiAreaMultifoldFull`,
  `hasLaw_multiAreaMultifoldFold_coord`, `iIndepFun_multiAreaMultifoldFolds_coord`,
  `hasLaw_multiAreaMultifoldTrain_coord`, `hasLaw_multiAreaMultifoldPair`,
  `condDistrib_multiAreaMultifoldFolds_coord`.
- Appendix A (`\label{app:esim}`,
  lines 963--1000): `esimMeasure`, `esimTrain`, `esimTarget`, `condDistrib_esimTrain`,
  `integral_esimTrain_sub_esimTarget_sq`, `integral_esimTrain_sub_true_sq`,
  `hasLaw_esimPair_eq_dataFission`, `condDistrib_dependentDF`, `covariance_dependentDF`,
  `map_dependentDF_eq_thinning_half`, `covariance_esim`,
  `map_esim_fissionToThinning_eq_thinning_half`.

## Formalization Notes

- Appendix I (line 1460 of `main_v2.tex`) states `y_i^{(-k)} ~ N((1 - ε) θ_i, (1 - ε) d_i)`
  with `ε = (K - 1) / K`. The factors `ε` and `1 - ε` are reversed: since `y_i^{(-k)}` sums
  `K - 1` folds out of `K`, its true marginal distribution is `N(ε θ_i, ε d_i)`
  (`hasLaw_multiAreaMultifoldTrain_coord`, refuted for `K = 3, θ = 1, d = 1` by
  `erratum_appI_multifoldTrain_law_ne`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real ProbabilityTheory.DataThinning TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_04141

/-! ### Part 1: Multi-Area Multi-Fold Gaussian Data Thinning (Appendix I) -/

section MultiAreaMultifoldThinning

/-- Multi-area `K`-fold Gaussian data-thinning product probability measure across `m` areas: for
each area `i`, the fold vector `(y_i^{(1)}, ..., y_i^{(K)})` has law
`multifoldThinningMeasure K (θ i) (d i)`. -/
def multiAreaMultifoldMeasure {m : ℕ} (θ d : Fin m → ℝ) (K : ℕ) :
    Measure (Fin m → EuclideanSpace ℝ (Fin K)) :=
  Measure.pi fun i ↦ multifoldThinningMeasure K (θ i) (d i)

lemma multiAreaMultifoldMeasure_def {m : ℕ} (θ d : Fin m → ℝ) (K : ℕ) :
    multiAreaMultifoldMeasure θ d K =
      Measure.pi fun i ↦ multifoldThinningMeasure K (θ i) (d i) := by rfl

instance isProbabilityMeasure_multiAreaMultifoldMeasure {m : ℕ} (θ d : Fin m → ℝ) (K : ℕ) :
    IsProbabilityMeasure (multiAreaMultifoldMeasure θ d K) := by
  rw [multiAreaMultifoldMeasure_def]
  infer_instance

/-- Full-data direct estimate `y_i = ∑ k, y_i^{(k)}` across `m` areas under multi-fold
thinning. -/
def multiAreaMultifoldFull {m K : ℕ} (ω : Fin m → EuclideanSpace ℝ (Fin K)) (i : Fin m) : ℝ :=
  multifoldSum (ω i)

lemma multiAreaMultifoldFull_def {m K : ℕ} :
    multiAreaMultifoldFull (m := m) (K := K) = fun ω i ↦ multifoldSum (ω i) := by rfl

@[simp, grind =]
lemma multiAreaMultifoldFull_apply {m K : ℕ}
    (ω : Fin m → EuclideanSpace ℝ (Fin K)) (i : Fin m) :
    multiAreaMultifoldFull ω i = multifoldSum (ω i) := by rfl

@[fun_prop]
lemma measurable_multiAreaMultifoldFull {m K : ℕ} :
    Measurable (multiAreaMultifoldFull (m := m) (K := K)) := by
  rw [multiAreaMultifoldFull_def, measurable_pi_iff]
  exact fun i ↦ measurable_multifoldSum.comp (measurable_pi_apply i)

/-- Leave-one-fold-out training total `y_i^{(-k)} = y_i - y_i^{(k)}` for held-out fold `k` across
`m` areas. -/
def multiAreaMultifoldTrain {m K : ℕ} (k : Fin K)
    (ω : Fin m → EuclideanSpace ℝ (Fin K)) (i : Fin m) : ℝ :=
  multifoldTrain k (ω i)

lemma multiAreaMultifoldTrain_def {m K : ℕ} (k : Fin K) :
    multiAreaMultifoldTrain (m := m) k = fun ω i ↦ multifoldTrain k (ω i) := by rfl

@[simp, grind =]
lemma multiAreaMultifoldTrain_apply {m K : ℕ} (k : Fin K)
    (ω : Fin m → EuclideanSpace ℝ (Fin K)) (i : Fin m) :
    multiAreaMultifoldTrain k ω i = multifoldTrain k (ω i) := by rfl

@[fun_prop]
lemma measurable_multiAreaMultifoldTrain {m K : ℕ} (k : Fin K) :
    Measurable (multiAreaMultifoldTrain (m := m) k) := by
  rw [multiAreaMultifoldTrain_def, measurable_pi_iff]
  exact fun i ↦ (measurable_multifoldTrain k).comp (measurable_pi_apply i)

/-- Held-out fold test observation `y_i^{(k)}` for fold `k : Fin K` across `m` areas. -/
def multiAreaMultifoldTest {m K : ℕ} (k : Fin K)
    (ω : Fin m → EuclideanSpace ℝ (Fin K)) (i : Fin m) : ℝ :=
  (ω i) k

lemma multiAreaMultifoldTest_def {m K : ℕ} (k : Fin K) :
    multiAreaMultifoldTest (m := m) k = fun ω i ↦ (ω i) k := by rfl

@[simp, grind =]
lemma multiAreaMultifoldTest_apply {m K : ℕ} (k : Fin K)
    (ω : Fin m → EuclideanSpace ℝ (Fin K)) (i : Fin m) :
    multiAreaMultifoldTest k ω i = (ω i) k := by rfl

@[fun_prop]
lemma measurable_multiAreaMultifoldTest {m K : ℕ} (k : Fin K) :
    Measurable (multiAreaMultifoldTest (m := m) k) := by
  rw [multiAreaMultifoldTest_def, measurable_pi_iff]
  exact fun i ↦ (EuclideanSpace.proj k).continuous.measurable.comp (measurable_pi_apply i)

/-- Centered multi-fold residual vector `e_i = y_i^{(1:K)} - (y_i / K) 1` across `m` areas. -/
def multiAreaMultifoldResidual {m K : ℕ} (ω : Fin m → EuclideanSpace ℝ (Fin K))
    (i : Fin m) : EuclideanSpace ℝ (Fin K) :=
  multifoldResidual (ω i)

lemma multiAreaMultifoldResidual_def {m K : ℕ} :
    multiAreaMultifoldResidual (m := m) (K := K) = fun ω i ↦ multifoldResidual (ω i) := by rfl

@[simp, grind =]
lemma multiAreaMultifoldResidual_apply {m K : ℕ}
    (ω : Fin m → EuclideanSpace ℝ (Fin K)) (i : Fin m) :
    multiAreaMultifoldResidual ω i = multifoldResidual (ω i) := by rfl

@[fun_prop]
lemma measurable_multiAreaMultifoldResidual {m K : ℕ} :
    Measurable (multiAreaMultifoldResidual (m := m) (K := K)) := by
  rw [multiAreaMultifoldResidual_def, measurable_pi_iff]
  exact fun i ↦ measurable_multifoldResidual.comp (measurable_pi_apply i)

/-- Reconstruction identity: `y_i^{(-k)} + y_i^{(k)} = y_i`. -/
lemma multiAreaMultifoldTrain_add_test {m K : ℕ} (k : Fin K)
    (ω : Fin m → EuclideanSpace ℝ (Fin K)) (i : Fin m) :
    multiAreaMultifoldTrain k ω i + multiAreaMultifoldTest k ω i =
      multiAreaMultifoldFull ω i := by
  simp only [multiAreaMultifoldTrain_apply, multiAreaMultifoldTest_apply,
    multiAreaMultifoldFull_apply, multifoldTrain_apply]
  ring

/-- Centered residual decomposition (Section 4): `y_i^{(k)} = y_i / K + e_i^{(k)}`. -/
lemma multiAreaMultifoldFull_div_add_residual {m K : ℕ}
    (ω : Fin m → EuclideanSpace ℝ (Fin K)) (i : Fin m) (k : Fin K) :
    multiAreaMultifoldFull ω i / K + multiAreaMultifoldResidual ω i k =
      multiAreaMultifoldTest k ω i := by
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin K) ↦ v k)
    (multifoldSum_div_add_multifoldResidual (ω i))
  simp [multiAreaMultifoldFull_apply, multiAreaMultifoldResidual_apply,
    multiAreaMultifoldTest_apply]

/-- Full observation vector `multiAreaMultifoldFull` has law `multiAreaSamplingMeasure θ d`. -/
theorem hasLaw_multiAreaMultifoldFull {m K : ℕ} (hK : 1 ≤ K) (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 ≤ d i) :
    HasLaw (multiAreaMultifoldFull (m := m) (K := K)) (multiAreaSamplingMeasure θ d)
      (multiAreaMultifoldMeasure θ d K) where
  aemeasurable := measurable_multiAreaMultifoldFull.aemeasurable
  map_eq := by
    rw [multiAreaMultifoldMeasure_def, multiAreaMultifoldFull_def, multiAreaSamplingMeasure_def,
      Measure.pi_map_pi fun _ ↦ measurable_multifoldSum.aemeasurable]
    congr 1
    ext i : 1
    exact (hasLaw_multifoldSum hK (θ i) (hd i)).map_eq

/-- Marginal law of fold `k` in area `i` under `multiAreaMultifoldMeasure`:
`y_i^{(k)} ∼ N(θ_i / K, d_i / K)`. -/
theorem hasLaw_multiAreaMultifoldFold_coord {m K : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 ≤ d i) (k : Fin K) (i : Fin m) :
    HasLaw (fun ω ↦ multiAreaMultifoldTest k ω i)
      (gaussianReal (θ i / K) (d i / K).toNNReal) (multiAreaMultifoldMeasure θ d K) := by
  have hcoord : HasLaw (fun ω : Fin m → EuclideanSpace ℝ (Fin K) ↦ ω i)
      (multifoldThinningMeasure K (θ i) (d i)) (multiAreaMultifoldMeasure θ d K) :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  exact (hasLaw_multifoldFold K (θ i) (hd i) k).comp hcoord

/-- Mutual independence across all `K` folds `y_i^{(1)}, ..., y_i^{(K)}` within area `i`. -/
theorem iIndepFun_multiAreaMultifoldFolds_coord {m K : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 ≤ d i) (i : Fin m) :
    iIndepFun (fun (k : Fin K) (ω : Fin m → EuclideanSpace ℝ (Fin K)) ↦
        multiAreaMultifoldTest k ω i)
      (multiAreaMultifoldMeasure θ d K) := by
  have hind := iIndepFun_multifoldFolds K (θ i) (hd i)
  have hmp : MeasurePreserving (fun ω : Fin m → EuclideanSpace ℝ (Fin K) ↦ ω i)
      (multiAreaMultifoldMeasure θ d K) (multifoldThinningMeasure K (θ i) (d i)) :=
    ⟨measurable_pi_apply i, (measurePreserving_eval _ i).map_eq⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro S sets hsets
  have hsets' : ∀ k ∈ S, MeasurableSet ((fun y : EuclideanSpace ℝ (Fin K) ↦ y k) ⁻¹' sets k) :=
    fun k hk ↦ (hsets k hk).preimage (EuclideanSpace.proj k).continuous.measurable
  have hpre : (⋂ k ∈ S, (fun ω : Fin m → EuclideanSpace ℝ (Fin K) ↦
      multiAreaMultifoldTest k ω i) ⁻¹' sets k) =
      (fun ω : Fin m → EuclideanSpace ℝ (Fin K) ↦ ω i) ⁻¹'
        (⋂ k ∈ S, (fun y : EuclideanSpace ℝ (Fin K) ↦ y k) ⁻¹' sets k) := by
    ext ω
    simp [multiAreaMultifoldTest_apply]
  have hmeas_inter :
      MeasurableSet (⋂ k ∈ S, (fun y : EuclideanSpace ℝ (Fin K) ↦ y k) ⁻¹' sets k) :=
    MeasurableSet.biInter S.countable_toSet hsets'
  rw [hpre, hmp.measure_preimage hmeas_inter.nullMeasurableSet, hind S hsets]
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hpre_k : (fun ω : Fin m → EuclideanSpace ℝ (Fin K) ↦
      multiAreaMultifoldTest k ω i) ⁻¹' sets k =
      (fun ω : Fin m → EuclideanSpace ℝ (Fin K) ↦ ω i) ⁻¹'
        ((fun y : EuclideanSpace ℝ (Fin K) ↦ y k) ⁻¹' sets k) := by
    ext ω
    simp [multiAreaMultifoldTest_apply]
  rw [hpre_k, hmp.measure_preimage (hsets' k hk).nullMeasurableSet]

/-- Marginal law of the leave-one-fold-out training total in area `i`:
`y_i^{(-k)} ∼ N(((K - 1) / K) θ_i, ((K - 1) / K) d_i)`. -/
theorem hasLaw_multiAreaMultifoldTrain_coord {m K : ℕ} (hK : 1 ≤ K) (θ : Fin m → ℝ)
    {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) (k : Fin K) (i : Fin m) :
    HasLaw (fun ω ↦ multiAreaMultifoldTrain k ω i)
      (gaussianReal (((K : ℝ) - 1) / K * θ i) (((K : ℝ) - 1) / K * d i).toNNReal)
      (multiAreaMultifoldMeasure θ d K) := by
  have hcoord : HasLaw (fun ω : Fin m → EuclideanSpace ℝ (Fin K) ↦ ω i)
      (multifoldThinningMeasure K (θ i) (d i)) (multiAreaMultifoldMeasure θ d K) :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  exact (hasLaw_multifoldTrain hK (θ i) (hd i) k).comp hcoord

/-- **Erratum counterexample for Appendix I (line 1460 of `main_v2.tex`):**
Line 1460 states `y_i^{(-k)} ∼ N((1 - ε) θ_i, (1 - ε) d_i)` with `ε = (K - 1) / K`, reversing
`ε` and `1 - ε`. For `K = 3, θ = 1, d = 1` (`ε = 2 / 3`), the true law of `multifoldTrain 0` is
`N(ε * 1, ε * 1) = N(2 / 3, 2 / 3)`, which differs from
`N((1 - ε) * 1, (1 - ε) * 1) = N(1 / 3, 1 / 3)`. -/
theorem erratum_appI_multifoldTrain_law_ne :
    let ε : ℝ := ((3 : ℝ) - 1) / 3
    HasLaw (multifoldTrain (0 : Fin 3))
        (gaussianReal (ε * 1) (ε * 1).toNNReal) (multifoldThinningMeasure 3 1 1) ∧
      (multifoldThinningMeasure 3 1 1).map (multifoldTrain (0 : Fin 3)) ≠
        gaussianReal ((1 - ε) * 1) ((1 - ε) * 1).toNNReal := by
  intro ε
  have hlaw := hasLaw_multifoldTrain (K := 3) (by decide) 1 zero_le_one (0 : Fin 3)
  refine ⟨by simpa [ε] using hlaw, ?_⟩
  rw [hlaw.map_eq]
  intro heq
  have hmean := congrArg (fun μ : Measure ℝ ↦ ∫ x, x ∂μ) heq
  simp only [integral_id_gaussianReal] at hmean
  norm_num [ε] at hmean

/-- Exact joint law equivalence: for any fold `k : Fin K`, the multi-area pair
`(multiAreaMultifoldTrain k, multiAreaMultifoldTest k)` under `multiAreaMultifoldMeasure θ d K`
has the exact same joint distribution as `(multiAreaTrain ε, multiAreaTest ε)` under
`multiAreaThinningMeasure θ d ε` with `ε = ((K : ℝ) - 1) / K`. -/
theorem hasLaw_multiAreaMultifoldPair {m K : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 ≤ d i) (k : Fin K) :
    let ε : ℝ := ((K : ℝ) - 1) / K
    HasLaw (fun ω ↦ (multiAreaMultifoldTrain k ω, multiAreaMultifoldTest k ω))
      ((multiAreaThinningMeasure θ d ε).map fun ω ↦ (multiAreaTrain ε ω, multiAreaTest ε ω))
      (multiAreaMultifoldMeasure θ d K) := by
  intro ε
  have hK : 1 ≤ K := Nat.succ_le_of_lt k.pos
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hε0 : 0 ≤ ε := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hK)) (Nat.cast_nonneg K)
  have hε1 : ε ≤ 1 := (div_le_one (by positivity : (0 : ℝ) < K)).mpr (by linarith)
  have h1ε : 1 - ε = 1 / (K : ℝ) := by
    dsimp [ε]
    field_simp
    ring
  let μ : Fin m → Measure ℝ := fun i ↦ gaussianReal (ε * θ i) (ε * d i).toNNReal
  let ν : Fin m → Measure ℝ := fun i ↦ gaussianReal ((1 - ε) * θ i) ((1 - ε) * d i).toNNReal
  have hν_eq : ∀ i, ν i = gaussianReal (θ i / K) (d i / K).toNNReal := fun i ↦ by
    simp [ν, h1ε, div_eq_inv_mul, mul_comm]
  let g : EuclideanSpace ℝ (Fin K) → ℝ × ℝ := fun y ↦ (multifoldTrain k y, y k)
  have hg_meas : Measurable g :=
    (measurable_multifoldTrain k).prodMk (EuclideanSpace.proj k).continuous.measurable
  have hpair_coord : ∀ i : Fin m,
      HasLaw g ((μ i).prod (ν i)) (multifoldThinningMeasure K (θ i) (d i)) := by
    intro i
    have htr := hasLaw_multifoldTrain hK (θ i) (hd i) k
    have hte := hasLaw_multifoldFold K (θ i) (hd i) k
    rw [← hν_eq i] at hte
    exact (indepFun_iff_hasLaw_prodMk_prod htr hte).mp
      (indepFun_multifoldTrain_fold K (θ i) (hd i) k)
  have hpair_pi_meas : Measurable
      (fun (ω : Fin m → EuclideanSpace ℝ (Fin K)) (i : Fin m) ↦
        (multiAreaMultifoldTrain k ω i, multiAreaMultifoldTest k ω i)) := by
    rw [measurable_pi_iff]
    exact fun i ↦ hg_meas.comp (measurable_pi_apply i)
  have hpair_pi : HasLaw
      (fun (ω : Fin m → EuclideanSpace ℝ (Fin K)) (i : Fin m) ↦
        (multiAreaMultifoldTrain k ω i, multiAreaMultifoldTest k ω i))
      (Measure.pi fun i ↦ (μ i).prod (ν i)) (multiAreaMultifoldMeasure θ d K) := by
    refine ⟨hpair_pi_meas.aemeasurable, ?_⟩
    rw [multiAreaMultifoldMeasure_def]
    change (Measure.pi fun i ↦ multifoldThinningMeasure K (θ i) (d i)).map
      (fun ω i ↦ g (ω i)) = _
    rw [Measure.pi_map_pi fun _ ↦ hg_meas.aemeasurable]
    simp_rw [fun i ↦ (hpair_coord i).map_eq]
  have hmulti : HasLaw (fun ω ↦ (multiAreaMultifoldTrain k ω, multiAreaMultifoldTest k ω))
      ((Measure.pi μ).prod (Measure.pi ν)) (multiAreaMultifoldMeasure θ d K) :=
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m) μ ν).fun_comp_hasLaw hpair_pi
  have htr_meas_th : Measurable (multiAreaTrain (ι := Fin m) ε) := by
    rw [measurable_pi_iff]
    exact fun i ↦ (measurable_thinningTrain ε).comp (measurable_pi_apply i)
  have hte_meas_th : Measurable (multiAreaTest (ι := Fin m) ε) := by
    rw [measurable_pi_iff]
    exact fun i ↦ (measurable_thinningTest ε).comp (measurable_pi_apply i)
  have htr_law_th : HasLaw (multiAreaTrain ε) (Measure.pi μ) (multiAreaThinningMeasure θ d ε) :=
    ⟨htr_meas_th.aemeasurable, by
      rw [multiAreaThinningMeasure_def]
      change (Measure.pi fun i ↦ thinningBaseMeasure (θ i) (d i) (d i) ε).map
        (fun ω i ↦ thinningTrain ε (ω i)) = _
      rw [Measure.pi_map_pi fun _ ↦ (measurable_thinningTrain ε).aemeasurable]
      simp_rw [fun i ↦ (hasLaw_thinningTrain (θ i) (hd i) hε0 hε1).map_eq, μ]⟩
  have hte_law_th : HasLaw (multiAreaTest ε) (Measure.pi ν) (multiAreaThinningMeasure θ d ε) :=
    ⟨hte_meas_th.aemeasurable, by
      rw [multiAreaThinningMeasure_def]
      change (Measure.pi fun i ↦ thinningBaseMeasure (θ i) (d i) (d i) ε).map
        (fun ω i ↦ thinningTest ε (ω i)) = _
      rw [Measure.pi_map_pi fun _ ↦ (measurable_thinningTest ε).aemeasurable]
      simp_rw [fun i ↦ (hasLaw_thinningTest (θ i) (hd i) hε0 hε1).map_eq, ν]⟩
  have hth_pair : HasLaw (fun ω ↦ (multiAreaTrain ε ω, multiAreaTest ε ω))
      ((Measure.pi μ).prod (Measure.pi ν)) (multiAreaThinningMeasure θ d ε) :=
    (indepFun_iff_hasLaw_prodMk_prod htr_law_th hte_law_th).mp
      (indepFun_multiAreaTrain_multiAreaTest θ hd hε0 hε1)
  refine ⟨hmulti.aemeasurable, ?_⟩
  rw [hmulti.map_eq, hth_pair.map_eq]

/-- Marginal independence between the leave-one-fold-out training vector
`multiAreaMultifoldTrain k` and the held-out fold test vector `multiAreaMultifoldTest k`. -/
theorem indepFun_multiAreaMultifoldTrain_test {m K : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 ≤ d i) (k : Fin K) :
    IndepFun (multiAreaMultifoldTrain k) (multiAreaMultifoldTest k)
      (multiAreaMultifoldMeasure θ d K) := by
  have hK : 1 ≤ K := Nat.succ_le_of_lt k.pos
  have hε0 : 0 ≤ ((K : ℝ) - 1) / K :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast hK)) (Nat.cast_nonneg K)
  have hε1 : ((K : ℝ) - 1) / K ≤ 1 :=
    (div_le_one (by positivity : (0 : ℝ) < K)).mpr (by linarith)
  have hpair := hasLaw_multiAreaMultifoldPair θ hd k
  have htr_meas : Measurable (multiAreaTrain (ι := Fin m) (((K : ℝ) - 1) / K)) := by
    rw [measurable_pi_iff]
    exact fun i ↦ (measurable_thinningTrain _).comp (measurable_pi_apply i)
  have hte_meas : Measurable (multiAreaTest (ι := Fin m) (((K : ℝ) - 1) / K)) := by
    rw [measurable_pi_iff]
    exact fun i ↦ (measurable_thinningTest _).comp (measurable_pi_apply i)
  have hind := indepFun_multiAreaTrain_multiAreaTest θ hd hε0 hε1
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_multiAreaMultifoldTrain k).aemeasurable
    (measurable_multiAreaMultifoldTest k).aemeasurable]
  have h1 : (multiAreaMultifoldMeasure θ d K).map (multiAreaMultifoldTrain k) =
      (multiAreaThinningMeasure θ d (((K : ℝ) - 1) / K)).map
        (multiAreaTrain (((K : ℝ) - 1) / K)) := by
    have hm := congrArg (Measure.map Prod.fst) hpair.map_eq
    rw [Measure.map_map measurable_fst ((measurable_multiAreaMultifoldTrain k).prodMk
        (measurable_multiAreaMultifoldTest k)),
      Measure.map_map measurable_fst (htr_meas.prodMk hte_meas)] at hm
    exact hm
  have h2 : (multiAreaMultifoldMeasure θ d K).map (multiAreaMultifoldTest k) =
      (multiAreaThinningMeasure θ d (((K : ℝ) - 1) / K)).map
        (multiAreaTest (((K : ℝ) - 1) / K)) := by
    have hm := congrArg (Measure.map Prod.snd) hpair.map_eq
    rw [Measure.map_map measurable_snd ((measurable_multiAreaMultifoldTrain k).prodMk
        (measurable_multiAreaMultifoldTest k)),
      Measure.map_map measurable_snd (htr_meas.prodMk hte_meas)] at hm
    exact hm
  rw [h1, h2, hpair.map_eq]
  exact (indepFun_iff_map_prod_eq_prod_map_map htr_meas.aemeasurable
    hte_meas.aemeasurable).mp hind

end MultiAreaMultifoldThinning

/-! ### Part 2: Multi-Fold MSE Estimator, Exchangeable Variance, and Residual Covariance -/

section MultifoldMseAndVariance

/-- Per-fold MSE estimator `MSEHat^{(k)}` computed from leaving out fold `k : Fin K`,
corresponding to training fraction `ε = (K - 1) / K` (so `1 - ε = 1 / K`). -/
def multifoldSplitMSEEstimator {m : ℕ} (d : Fin m → ℝ) (K : ℕ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (k : Fin K)
    (ω : Fin m → EuclideanSpace ℝ (Fin K)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m,
    ((thetaHat1 (multiAreaMultifoldTrain k ω) i -
        multiAreaMultifoldTest k ω i / (1 - ((K : ℝ) - 1) / K)) ^ 2 -
      d i / (1 - ((K : ℝ) - 1) / K))

lemma multifoldSplitMSEEstimator_def {m : ℕ} (d : Fin m → ℝ) (K : ℕ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (k : Fin K) :
    multifoldSplitMSEEstimator d K thetaHat1 k = fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m,
      ((thetaHat1 (multiAreaMultifoldTrain k ω) i -
          multiAreaMultifoldTest k ω i / (1 - ((K : ℝ) - 1) / K)) ^ 2 -
        d i / (1 - ((K : ℝ) - 1) / K)) := by rfl

@[simp, grind =]
lemma multifoldSplitMSEEstimator_apply {m : ℕ} (d : Fin m → ℝ) (K : ℕ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (k : Fin K)
    (ω : Fin m → EuclideanSpace ℝ (Fin K)) :
    multifoldSplitMSEEstimator d K thetaHat1 k ω = (m : ℝ)⁻¹ * ∑ i : Fin m,
      ((thetaHat1 (multiAreaMultifoldTrain k ω) i -
          multiAreaMultifoldTest k ω i / (1 - ((K : ℝ) - 1) / K)) ^ 2 -
        d i / (1 - ((K : ℝ) - 1) / K)) := by rfl

@[fun_prop]
lemma measurable_multifoldSplitMSEEstimator {m : ℕ} (d : Fin m → ℝ) (K : ℕ)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta : Measurable thetaHat1) (k : Fin K) :
    Measurable (multifoldSplitMSEEstimator d K thetaHat1 k) := by
  rw [multifoldSplitMSEEstimator_def]
  refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) (m : ℝ)⁻¹
  have h1 : Measurable fun ω : Fin m → EuclideanSpace ℝ (Fin K) ↦
      thetaHat1 (multiAreaMultifoldTrain k ω) i :=
    (measurable_pi_apply i).comp (htheta.comp (measurable_multiAreaMultifoldTrain k))
  have h2 : Measurable fun ω : Fin m → EuclideanSpace ℝ (Fin K) ↦
      multiAreaMultifoldTest k ω i / (1 - ((K : ℝ) - 1) / K) :=
    ((measurable_pi_apply i).comp (measurable_multiAreaMultifoldTest k)).div_const _
  exact ((h1.sub h2).pow_const 2).sub_const _

/-- Multi-fold averaged MSE estimator `MSEBar_multi = K⁻¹ ∑_{k=1}^K MSEHat^{(k)}`. -/
def multifoldAvgMSEEstimator {m : ℕ} (d : Fin m → ℝ) (K : ℕ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (ω : Fin m → EuclideanSpace ℝ (Fin K)) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, multifoldSplitMSEEstimator d K thetaHat1 k ω

lemma multifoldAvgMSEEstimator_def {m : ℕ} (d : Fin m → ℝ) (K : ℕ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) :
    multifoldAvgMSEEstimator d K thetaHat1 = fun ω ↦
      (K : ℝ)⁻¹ * ∑ k : Fin K, multifoldSplitMSEEstimator d K thetaHat1 k ω := by rfl

@[simp, grind =]
lemma multifoldAvgMSEEstimator_apply {m : ℕ} (d : Fin m → ℝ) (K : ℕ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (ω : Fin m → EuclideanSpace ℝ (Fin K)) :
    multifoldAvgMSEEstimator d K thetaHat1 ω =
      (K : ℝ)⁻¹ * ∑ k : Fin K, multifoldSplitMSEEstimator d K thetaHat1 k ω := by rfl

@[fun_prop]
lemma measurable_multifoldAvgMSEEstimator {m : ℕ} (d : Fin m → ℝ) (K : ℕ)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta : Measurable thetaHat1) :
    Measurable (multifoldAvgMSEEstimator d K thetaHat1) := by
  rw [multifoldAvgMSEEstimator_def]
  exact Measurable.const_mul (Finset.measurable_sum Finset.univ
    fun k _ ↦ measurable_multifoldSplitMSEEstimator d K htheta k) (K : ℝ)⁻¹

private def msePairEval {m : ℕ} (d : Fin m → ℝ) (ε : ℝ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (p : (Fin m → ℝ) × (Fin m → ℝ)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, ((thetaHat1 p.1 i - p.2 i / (1 - ε)) ^ 2 - d i / (1 - ε))

private lemma measurable_msePairEval {m : ℕ} (d : Fin m → ℝ) (ε : ℝ)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta : Measurable thetaHat1) :
    Measurable (msePairEval d ε thetaHat1) := by
  refine Measurable.const_mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) (m : ℝ)⁻¹
  have h1 : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ thetaHat1 p.1 i :=
    (measurable_pi_apply i).comp (htheta.comp measurable_fst)
  have h2 : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ p.2 i / (1 - ε) :=
    ((measurable_pi_apply i).comp measurable_snd).div_const _
  exact ((h1.sub h2).pow_const 2).sub_const _

/-- Each per-fold MSE estimator `multifoldSplitMSEEstimator d K thetaHat1 k` has the exact same
distribution as the single-split `thinnedMSEEstimator d ε thetaHat1` at `ε = (K - 1) / K`. -/
theorem hasLaw_multifoldSplitMSEEstimator {m K : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 ≤ d i) {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta : Measurable thetaHat1)
    (k : Fin K) :
    let ε : ℝ := ((K : ℝ) - 1) / K
    HasLaw (multifoldSplitMSEEstimator d K thetaHat1 k)
      ((multiAreaThinningMeasure θ d ε).map (thinnedMSEEstimator d ε thetaHat1))
      (multiAreaMultifoldMeasure θ d K) := by
  intro ε
  have hpair := hasLaw_multiAreaMultifoldPair θ hd k
  have hm : Measurable (msePairEval d ε thetaHat1) := measurable_msePairEval d ε htheta
  have h1 : multifoldSplitMSEEstimator d K thetaHat1 k =
      msePairEval d ε thetaHat1 ∘
        fun ω ↦ (multiAreaMultifoldTrain k ω, multiAreaMultifoldTest k ω) := by
    ext ω
    simp [msePairEval, multifoldSplitMSEEstimator_apply, ε]
  have h2 : thinnedMSEEstimator d ε thetaHat1 =
      msePairEval d ε thetaHat1 ∘ fun ω ↦ (multiAreaTrain ε ω, multiAreaTest ε ω) := by
    ext ω
    simp [msePairEval, thinnedMSEEstimator_apply]
  have htr_meas : Measurable (multiAreaTrain (ι := Fin m) ε) := by
    rw [measurable_pi_iff]
    exact fun i ↦ (measurable_thinningTrain ε).comp (measurable_pi_apply i)
  have hte_meas : Measurable (multiAreaTest (ι := Fin m) ε) := by
    rw [measurable_pi_iff]
    exact fun i ↦ (measurable_thinningTest ε).comp (measurable_pi_apply i)
  refine ⟨(measurable_multifoldSplitMSEEstimator d K htheta k).aemeasurable, ?_⟩
  rw [h1, h2, ← Measure.map_map hm ((measurable_multiAreaMultifoldTrain k).prodMk
    (measurable_multiAreaMultifoldTest k)), hpair.map_eq,
    Measure.map_map hm (htr_meas.prodMk hte_meas)]

/-- Unbiasedness of each per-fold MSE estimator `multifoldSplitMSEEstimator` for
`thinnedOracleMSE` at `ε = (K - 1) / K` (`2 ≤ K`). -/
theorem integral_multifoldSplitMSEEstimator_eq_thinnedOracleMSE {m K : ℕ} (hK : 2 ≤ K)
    (θ : Fin m → ℝ) {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta_meas : Measurable thetaHat1)
    (htheta_mem : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain (((K : ℝ) - 1) / K) ω) i) 2
      (multiAreaThinningMeasure θ d (((K : ℝ) - 1) / K)))
    (k : Fin K) :
    ∫ ω, multifoldSplitMSEEstimator d K thetaHat1 k ω ∂(multiAreaMultifoldMeasure θ d K) =
      thinnedOracleMSE θ d (((K : ℝ) - 1) / K) thetaHat1 := by
  have hε0 : 0 < ((K : ℝ) - 1) / K :=
    div_pos (sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))) (by positivity)
  have hε1 : ((K : ℝ) - 1) / K < 1 :=
    (div_lt_one (by positivity : (0 : ℝ) < K)).mpr (by linarith)
  have hlaw := hasLaw_multifoldSplitMSEEstimator θ hd htheta_meas k
  have hcomp := hlaw.integral_eq
  change ∫ ω, multifoldSplitMSEEstimator d K thetaHat1 k ω ∂(multiAreaMultifoldMeasure θ d K) =
    ∫ y : ℝ, (id : ℝ → ℝ) y ∂((multiAreaThinningMeasure θ d (((K : ℝ) - 1) / K)).map
      (thinnedMSEEstimator d (((K : ℝ) - 1) / K) thetaHat1)) at hcomp
  rw [hcomp, integral_map (measurable_thinnedMSEEstimator d _ htheta_meas).aemeasurable
    aestronglyMeasurable_id]
  exact integral_thinnedMSEEstimator_eq_thinnedOracleMSE θ hd hε0 hε1 htheta_meas htheta_mem

/-- Unbiasedness of the multi-fold averaged MSE estimator `multifoldAvgMSEEstimator` for
`thinnedOracleMSE` at `ε = (K - 1) / K` (`2 ≤ K`). -/
theorem integral_multifoldAvgMSEEstimator_eq_thinnedOracleMSE {m K : ℕ} (hK : 2 ≤ K)
    (θ : Fin m → ℝ) {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta_meas : Measurable thetaHat1)
    (htheta_mem : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain (((K : ℝ) - 1) / K) ω) i) 2
      (multiAreaThinningMeasure θ d (((K : ℝ) - 1) / K))) :
    ∫ ω, multifoldAvgMSEEstimator d K thetaHat1 ω ∂(multiAreaMultifoldMeasure θ d K) =
      thinnedOracleMSE θ d (((K : ℝ) - 1) / K) thetaHat1 := by
  have hε0 : 0 < ((K : ℝ) - 1) / K :=
    div_pos (sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))) (by positivity)
  have hε1 : ((K : ℝ) - 1) / K < 1 :=
    (div_lt_one (by positivity : (0 : ℝ) < K)).mpr (by linarith)
  have hint_single := integrable_thinnedMSEEstimator θ hd hε0 hε1 htheta_mem
  have hint_k : ∀ k : Fin K,
      Integrable (multifoldSplitMSEEstimator d K thetaHat1 k)
        (multiAreaMultifoldMeasure θ d K) := fun k ↦ by
    have hlaw := hasLaw_multifoldSplitMSEEstimator θ hd htheta_meas k
    refine hlaw.integrable_fun_comp (f := (id : ℝ → ℝ)) ?_
    exact (integrable_map_measure aestronglyMeasurable_id
      (measurable_thinnedMSEEstimator d _ htheta_meas).aemeasurable).mpr hint_single
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [multifoldAvgMSEEstimator_def, integral_const_mul,
    integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
  simp_rw [integral_multifoldSplitMSEEstimator_eq_thinnedOracleMSE hK θ hd htheta_meas htheta_mem,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

private lemma memLp_two_multifoldSplitMSEEstimator {m K : ℕ} (hK : 2 ≤ K) (θ : Fin m → ℝ)
    {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ}
    (htheta_meas : Measurable thetaHat1)
    (htheta_mem4 : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain (((K : ℝ) - 1) / K) ω) i) 4
      (multiAreaThinningMeasure θ d (((K : ℝ) - 1) / K)))
    (k : Fin K) :
    MemLp (multifoldSplitMSEEstimator d K thetaHat1 k) 2 (multiAreaMultifoldMeasure θ d K) := by
  have hε0 : 0 < ((K : ℝ) - 1) / K :=
    div_pos (sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))) (by positivity)
  have hε1 : ((K : ℝ) - 1) / K < 1 :=
    (div_lt_one (by positivity : (0 : ℝ) < K)).mpr (by linarith)
  have hsingle := memLp_two_thinnedMSEEstimator θ hd hε0 hε1 htheta_meas htheta_mem4
  have hlaw := hasLaw_multifoldSplitMSEEstimator θ hd htheta_meas k
  refine hlaw.memLp_fun_comp (f := (id : ℝ → ℝ)) ?_
  exact (memLp_map_measure_iff aestronglyMeasurable_id
    (measurable_thinnedMSEEstimator d _ htheta_meas).aemeasurable).mpr hsingle

private lemma memLp_two_multifoldAvgMSEEstimator {m K : ℕ} (hK : 2 ≤ K) (θ : Fin m → ℝ)
    {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ}
    (htheta_meas : Measurable thetaHat1)
    (htheta_mem4 : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain (((K : ℝ) - 1) / K) ω) i) 4
      (multiAreaThinningMeasure θ d (((K : ℝ) - 1) / K))) :
    MemLp (multifoldAvgMSEEstimator d K thetaHat1) 2 (multiAreaMultifoldMeasure θ d K) := by
  have hsum : MemLp (∑ k : Fin K, multifoldSplitMSEEstimator d K thetaHat1 k) 2
      (multiAreaMultifoldMeasure θ d K) :=
    memLp_finsetSum' Finset.univ
      fun k _ ↦ memLp_two_multifoldSplitMSEEstimator hK θ hd htheta_meas htheta_mem4 k
  have hsum' : MemLp (fun ω ↦ ∑ k : Fin K, multifoldSplitMSEEstimator d K thetaHat1 k ω) 2
      (multiAreaMultifoldMeasure θ d K) :=
    hsum.ae_eq (Filter.Eventually.of_forall fun ω ↦ by simp)
  simpa [multifoldAvgMSEEstimator_def] using hsum'.const_mul (K : ℝ)⁻¹

/-- **Irreducible + Reducible Variance Decomposition for Multi-Fold Thinning (Section 4, L587):**
`Var[MSEBar_multi] = Var_y(E[MSEBar_multi | y]) + E_y[Var(MSEBar_multi | y)]`. -/
theorem variance_multifoldAvgMSEEstimator_decomp {m K : ℕ} (hK : 2 ≤ K) (θ : Fin m → ℝ)
    {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ}
    (htheta_meas : Measurable thetaHat1)
    (htheta_mem4 : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain (((K : ℝ) - 1) / K) ω) i) 4
      (multiAreaThinningMeasure θ d (((K : ℝ) - 1) / K))) :
    Var[multifoldAvgMSEEstimator d K thetaHat1; multiAreaMultifoldMeasure θ d K] =
      Var[(multiAreaMultifoldMeasure θ d K)[multifoldAvgMSEEstimator d K thetaHat1 |
          MeasurableSpace.comap multiAreaMultifoldFull inferInstance];
          multiAreaMultifoldMeasure θ d K] +
        ∫ ω, Var[multifoldAvgMSEEstimator d K thetaHat1; multiAreaMultifoldMeasure θ d K |
          MeasurableSpace.comap multiAreaMultifoldFull inferInstance] ω
          ∂(multiAreaMultifoldMeasure θ d K) := by
  have hmem := memLp_two_multifoldAvgMSEEstimator hK θ hd htheta_meas htheta_mem4
  rw [add_comm]
  exact (integral_condVar_add_variance_condExp
    measurable_multiAreaMultifoldFull.comap_le hmem).symm

/-- **Exchangeable Variance Formula (Section 4, L597), Covariance Form:**
For `K ≥ 1` random variables `Z : Fin K → Ω → ℝ` with common variance `v` and common pairwise
covariance `c`, `Var[K⁻¹ ∑ k, Z k] = K⁻¹ (v + (K - 1) c)`. -/
theorem variance_inv_card_sum_of_pairwise_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} (hK : 1 ≤ K) (Z : Fin K → Ω → ℝ)
    (hZ : ∀ k, MemLp (Z k) 2 P) (v c : ℝ)
    (hv : ∀ k, Var[Z k; P] = v) (hc : ∀ k j, k ≠ j → cov[Z k, Z j; P] = c) :
    Var[fun ω ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, Z k ω; P] = (K : ℝ)⁻¹ * (v + ((K : ℝ) - 1) * c) := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard : ∀ k : Fin K, ((Finset.univ.erase k).card : ℝ) = (K : ℝ) - 1 := fun k ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin, Nat.cast_sub hK,
      Nat.cast_one]
  have heq : (fun ω ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, Z k ω) = (K : ℝ)⁻¹ • ∑ k : Fin K, Z k := by
    ext ω
    simp
  rw [heq, variance_smul, variance_sum hZ]
  have hinner : ∀ k : Fin K, (∑ j : Fin K, cov[Z k, Z j; P]) = v + ((K : ℝ) - 1) * c := by
    intro k
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ cov[Z k, Z j; P]) (Finset.mem_univ k),
      covariance_self (hZ k).aemeasurable, hv k]
    have hsum_c : (∑ j ∈ Finset.univ.erase k, cov[Z k, Z j; P]) = ((K : ℝ) - 1) * c := by
      calc
        ∑ j ∈ Finset.univ.erase k, cov[Z k, Z j; P]
          = ∑ _j ∈ Finset.univ.erase k, c :=
              Finset.sum_congr rfl fun j hj ↦ hc k j (Finset.ne_of_mem_erase hj).symm
        _ = ((K : ℝ) - 1) * c := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard k]
    rw [hsum_c]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **Exchangeable Variance Formula (Section 4, L597), Common Correlation Form:**
Under common variance `v` and common correlation `ρ` (i.e. pairwise covariance `ρ * v`),
`Var[K⁻¹ ∑ k, Z k] = K⁻¹ * v * (1 + (K - 1) * ρ)`. -/
theorem variance_inv_card_sum_of_common_corr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} (hK : 1 ≤ K) (Z : Fin K → Ω → ℝ)
    (hZ : ∀ k, MemLp (Z k) 2 P) (v ρ : ℝ)
    (hv : ∀ k, Var[Z k; P] = v) (hc : ∀ k j, k ≠ j → cov[Z k, Z j; P] = ρ * v) :
    Var[fun ω ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, Z k ω; P] =
      (K : ℝ)⁻¹ * v * (1 + ((K : ℝ) - 1) * ρ) := by
  rw [variance_inv_card_sum_of_pairwise_cov hK Z hZ v (ρ * v) hv hc]
  ring

section ConditionalExchangeability

private def permMultifoldSpace {m K : ℕ} (e : Equiv.Perm (Fin K)) :
    (Fin m → EuclideanSpace ℝ (Fin K)) ≃ᵐ (Fin m → EuclideanSpace ℝ (Fin K)) where
  toFun ω i := WithLp.toLp 2 fun r ↦ (ω i) (e r)
  invFun ω i := WithLp.toLp 2 fun r ↦ (ω i) (e.symm r)
  left_inv ω := by
    ext i r
    simp
  right_inv ω := by
    ext i r
    simp
  measurable_toFun := by
    rw [measurable_pi_iff]
    intro i
    refine (MeasurableEquiv.toLp 2 (Fin K → ℝ)).measurable.comp ?_
    rw [measurable_pi_iff]
    exact fun r ↦ (EuclideanSpace.proj (e r)).continuous.measurable.comp (measurable_pi_apply i)
  measurable_invFun := by
    rw [measurable_pi_iff]
    intro i
    refine (MeasurableEquiv.toLp 2 (Fin K → ℝ)).measurable.comp ?_
    rw [measurable_pi_iff]
    exact fun r ↦
      (EuclideanSpace.proj (e.symm r)).continuous.measurable.comp (measurable_pi_apply i)

private lemma permMultifoldSpace_measurePreserving {m K : ℕ} (θ : Fin m → ℝ) {d : Fin m → ℝ}
    (hd : ∀ i, 0 ≤ d i) (e : Equiv.Perm (Fin K)) :
    MeasurePreserving (permMultifoldSpace (m := m) e)
      (multiAreaMultifoldMeasure θ d K) (multiAreaMultifoldMeasure θ d K) := by
  refine ⟨(permMultifoldSpace (m := m) e).measurable, ?_⟩
  let permVec : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) :=
    fun y ↦ WithLp.toLp 2 fun r ↦ y (e r)
  have hpermVec_meas : Measurable permVec :=
    (MeasurableEquiv.toLp 2 (Fin K → ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun r ↦ (EuclideanSpace.proj (e r)).continuous.measurable)
  have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin K → ℝ) → EuclideanSpace ℝ (Fin K)) :=
    (MeasurableEquiv.toLp 2 (Fin K → ℝ)).measurable
  rw [multiAreaMultifoldMeasure_def]
  change (Measure.pi fun i ↦ multifoldThinningMeasure K (θ i) (d i)).map
    (fun ω i ↦ permVec (ω i)) = _
  rw [Measure.pi_map_pi fun _ ↦ hpermVec_meas.aemeasurable]
  congr 1
  ext i : 1
  rw [multifoldThinningMeasure_eq_map_pi K (θ i) (hd i), Measure.map_map hpermVec_meas htoLp_meas]
  have hcomp : permVec ∘ (WithLp.toLp 2 : (Fin K → ℝ) → EuclideanSpace ℝ (Fin K)) =
      (WithLp.toLp 2 : (Fin K → ℝ) → EuclideanSpace ℝ (Fin K)) ∘
        (MeasurableEquiv.piCongrLeft (fun _ : Fin K ↦ ℝ) e.symm) := by
    ext f r
    simp [permVec, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [hcomp, ← Measure.map_map htoLp_meas (MeasurableEquiv.measurable _),
    (measurePreserving_piCongrLeft
      (fun _ : Fin K ↦ gaussianReal (θ i / K) (d i / K).toNNReal) e.symm).map_eq]

private lemma multiAreaMultifoldFull_permMultifoldSpace {m K : ℕ} (e : Equiv.Perm (Fin K))
    (ω : Fin m → EuclideanSpace ℝ (Fin K)) :
    multiAreaMultifoldFull (permMultifoldSpace e ω) = multiAreaMultifoldFull ω := by
  ext i
  simp only [multiAreaMultifoldFull_apply, multifoldSum_apply, permMultifoldSpace,
    MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  exact Equiv.sum_comp e fun r ↦ (ω i) r

private lemma multifoldSplitMSEEstimator_permMultifoldSpace {m K : ℕ} (d : Fin m → ℝ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (e : Equiv.Perm (Fin K)) (k : Fin K)
    (ω : Fin m → EuclideanSpace ℝ (Fin K)) :
    multifoldSplitMSEEstimator d K thetaHat1 k (permMultifoldSpace e ω) =
      multifoldSplitMSEEstimator d K thetaHat1 (e k) ω := by
  have htr : multiAreaMultifoldTrain k (permMultifoldSpace e ω) =
      multiAreaMultifoldTrain (e k) ω := by
    ext i
    have hsum : ∑ r : Fin K, (ω i) (e r) = ∑ r : Fin K, (ω i) r :=
      Equiv.sum_comp e fun r ↦ (ω i) r
    simp [multiAreaMultifoldTrain_apply, multifoldTrain_apply, permMultifoldSpace, hsum]
  have hte : multiAreaMultifoldTest k (permMultifoldSpace e ω) =
      multiAreaMultifoldTest (e k) ω := by
    ext i
    simp [multiAreaMultifoldTest_apply, permMultifoldSpace]
  simp only [multifoldSplitMSEEstimator_apply, htr, hte]

private lemma measurable_comap_comp_eq {Ω α : Type*} [MeasurableSpace α]
    {Y : Ω → α} {φ : Ω → Ω} (hY : ∀ ω, Y (φ ω) = Y ω) {g : Ω → ℝ}
    (hg : Measurable[MeasurableSpace.comap Y inferInstance] g) (ω : Ω) :
    g (φ ω) = g ω := by
  have hs : MeasurableSet[MeasurableSpace.comap Y inferInstance] (g ⁻¹' {g ω}) :=
    hg (measurableSet_singleton (g ω))
  rcases hs with ⟨t, _, ht⟩
  have hω : Y ω ∈ t := by
    have : ω ∈ g ⁻¹' {g ω} := rfl
    rwa [← ht] at this
  have hφ : Y (φ ω) ∈ t := (hY ω).symm ▸ hω
  have hmem : φ ω ∈ g ⁻¹' {g ω} := ht ▸ hφ
  exact Set.mem_singleton_iff.mp hmem

private lemma condExp_comp_of_measurePreserving_comap {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → α}
    (hY_meas : Measurable Y) (φ : Ω ≃ᵐ Ω) (hmp : MeasurePreserving φ P P)
    (hY_inv : ∀ ω, Y (φ ω) = Y ω) {f : Ω → ℝ} (hf : Integrable f P) :
    P[fun ω ↦ f (φ ω) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
      P[f | MeasurableSpace.comap Y inferInstance] := by
  have hfφ : Integrable (fun ω ↦ f (φ ω)) P :=
    (hmp.integrable_comp_emb φ.measurableEmbedding).mpr hf
  refine (ae_eq_condExp_of_forall_setIntegral_eq hY_meas.comap_le hfφ
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun s hs _ ↦ ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  rcases hs with ⟨t, ht, rfl⟩
  have hpre : φ ⁻¹' (Y ⁻¹' t) = Y ⁻¹' t := by
    ext ω
    simp [hY_inv ω]
  calc
    ∫ x in Y ⁻¹' t, P[f | MeasurableSpace.comap Y inferInstance] x ∂P
      = ∫ x in Y ⁻¹' t, f x ∂P :=
          setIntegral_condExp hY_meas.comap_le hf ⟨t, ht, rfl⟩
    _ = ∫ x in φ ⁻¹' (Y ⁻¹' t), f (φ x) ∂P :=
          (hmp.setIntegral_preimage_emb φ.measurableEmbedding f (Y ⁻¹' t)).symm
    _ = ∫ x in Y ⁻¹' t, f (φ x) ∂P := by rw [hpre]

/-- **Conditional Exchangeability of Multi-Fold MSE Estimators (Section 4, L595--597):**
Given the realized full data `y`, the averaged multi-fold MSE estimator has conditional variance
`Var[MSEBar_multi | y] = K⁻¹ (v(y) + (K - 1) c(y))`, where `v(y)` is the common conditional
variance of each fold estimator and `c(y)` is the common pairwise conditional covariance across
distinct folds. -/
theorem condVar_multifoldAvgMSEEstimator_eq {m K : ℕ} (hK : 2 ≤ K) (θ : Fin m → ℝ)
    {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ}
    (htheta_meas : Measurable thetaHat1)
    (htheta_mem4 : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain (((K : ℝ) - 1) / K) ω) i) 4
      (multiAreaThinningMeasure θ d (((K : ℝ) - 1) / K))) :
    let P := multiAreaMultifoldMeasure θ d K
    let Z : Fin K → (Fin m → EuclideanSpace ℝ (Fin K)) → ℝ :=
      multifoldSplitMSEEstimator d K thetaHat1
    let k₀ : Fin K := ⟨0, by omega⟩
    let k₁ : Fin K := ⟨1, by omega⟩
    Var[multifoldAvgMSEEstimator d K thetaHat1; P |
        MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance] =ᵐ[P]
      fun ω ↦ (K : ℝ)⁻¹ *
        (Var[Z k₀; P |
            MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance] ω +
          ((K : ℝ) - 1) * P[(Z k₀ - P[Z k₀ |
              MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance]) *
            (Z k₁ - P[Z k₁ |
              MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance]) |
            MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K))
              inferInstance] ω) := by
  intro P Z k₀ k₁
  have hZ : ∀ k : Fin K, MemLp (Z k) 2 P :=
    fun k ↦ memLp_two_multifoldSplitMSEEstimator hK θ hd htheta_meas htheta_mem4 k
  have hk₀₁ : k₀ ≠ k₁ := by
    intro h
    have := congrArg Fin.val h
    norm_num [k₀, k₁] at this
  have hce_eq : ∀ k : Fin K,
      P[Z k |
          MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance] =ᵐ[P]
        P[Z k₀ |
          MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance] := by
    intro k
    let e := Equiv.swap k₀ k
    have hcomp : Z k = fun ω ↦ Z k₀ (permMultifoldSpace e ω) := by
      ext ω
      dsimp [Z]
      rw [multifoldSplitMSEEstimator_permMultifoldSpace]
      simp [e]
    rw [hcomp]
    exact condExp_comp_of_measurePreserving_comap measurable_multiAreaMultifoldFull
      (permMultifoldSpace e) (permMultifoldSpace_measurePreserving θ hd e)
      (multiAreaMultifoldFull_permMultifoldSpace e) ((hZ k₀).integrable one_le_two)
  have hcv_eq : ∀ k : Fin K,
      Var[Z k; P |
          MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance] =ᵐ[P]
        Var[Z k₀; P |
          MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance] := by
    intro k
    let e := Equiv.swap k₀ k
    have hmp := permMultifoldSpace_measurePreserving θ hd e
    have hcomp : Z k = fun ω ↦ Z k₀ (permMultifoldSpace e ω) := by
      ext ω
      dsimp [Z]
      rw [multifoldSplitMSEEstimator_permMultifoldSpace]
      simp [e]
    have hmem_comp : MemLp (fun ω ↦ Z k₀ (permMultifoldSpace e ω)) 2 P := by
      have h' : MemLp (Z k₀) 2 (P.map (permMultifoldSpace e)) := by
        rw [hmp.map_eq]
        exact hZ k₀
      exact (memLp_map_measure_iff
        (measurable_multifoldSplitMSEEstimator d K htheta_meas k₀).aestronglyMeasurable
        (permMultifoldSpace e).measurable.aemeasurable).mp h'
    have hsq_eq :
        P[(fun ω ↦ Z k₀ (permMultifoldSpace e ω)) ^ 2 |
            MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance] =ᵐ[P]
          P[(Z k₀) ^ 2 |
            MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance] := by
      have hpow : (fun ω ↦ Z k₀ (permMultifoldSpace e ω)) ^ 2 =
          fun ω ↦ ((Z k₀) ^ 2) (permMultifoldSpace e ω) := rfl
      rw [hpow]
      exact condExp_comp_of_measurePreserving_comap measurable_multiAreaMultifoldFull
        (permMultifoldSpace e) hmp (multiAreaMultifoldFull_permMultifoldSpace e)
        (hZ k₀).integrable_sq
    rw [hcomp]
    filter_upwards [condVar_ae_eq_condExp_sq_sub_sq_condExp
        measurable_multiAreaMultifoldFull.comap_le hmem_comp,
      condVar_ae_eq_condExp_sq_sub_sq_condExp measurable_multiAreaMultifoldFull.comap_le (hZ k₀),
      hsq_eq, hcomp ▸ hce_eq k] with ω h1 h2 hsq hlin
    simp only [Pi.sub_apply, Pi.pow_apply] at h1 h2 hsq hlin
    rw [h1, h2, hsq, hlin]
  have hcc_eq : ∀ k j : Fin K, k ≠ j →
      P[(Z k - P[Z k |
            MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance]) *
          (Z j - P[Z j |
            MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance]) |
          MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance] =ᵐ[P]
        P[(Z k₀ - P[Z k₀ |
              MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance]) *
            (Z k₁ - P[Z k₁ |
              MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance]) |
            MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance] := by
    intro k j hkj
    let e₁ := Equiv.swap k₀ k
    let e₂ := Equiv.swap k₁ (e₁.symm j)
    let e := e₁ * e₂
    have he0 : e k₀ = k := by
      have hne1 : k₀ ≠ e₁.symm j := fun h ↦ hkj (by
        have h' := congrArg e₁ h
        simpa [e₁] using h')
      change e₁ (e₂ k₀) = k
      rw [Equiv.swap_apply_of_ne_of_ne hk₀₁ hne1]
      simp [e₁]
    have he1 : e k₁ = j := by
      change e₁ (e₂ k₁) = j
      simp [e₁, e₂]
    have hcomp_k : Z k = fun ω ↦ Z k₀ (permMultifoldSpace e ω) := by
      ext ω
      dsimp [Z]
      rw [multifoldSplitMSEEstimator_permMultifoldSpace, he0]
    have hcomp_j : Z j = fun ω ↦ Z k₁ (permMultifoldSpace e ω) := by
      ext ω
      dsimp [Z]
      rw [multifoldSplitMSEEstimator_permMultifoldSpace, he1]
    have hg0_inv : ∀ ω,
        P[Z k₀ | MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance]
            (permMultifoldSpace e ω) =
          P[Z k₀ | MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance]
            ω :=
      measurable_comap_comp_eq (multiAreaMultifoldFull_permMultifoldSpace e)
        stronglyMeasurable_condExp.measurable
    have hg1_inv : ∀ ω,
        P[Z k₁ | MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance]
            (permMultifoldSpace e ω) =
          P[Z k₁ | MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance]
            ω :=
      measurable_comap_comp_eq (multiAreaMultifoldFull_permMultifoldSpace e)
        stronglyMeasurable_condExp.measurable
    have hprod_ae :
        (Z k - P[Z k |
              MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance]) *
            (Z j - P[Z j |
              MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K))
                inferInstance]) =ᵐ[P]
          fun ω ↦ ((Z k₀ - P[Z k₀ |
              MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance]) *
            (Z k₁ - P[Z k₁ |
              MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance]))
            (permMultifoldSpace e ω) := by
      have hce_j :
          P[Z j |
              MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K))
                inferInstance] =ᵐ[P]
            P[Z k₁ |
              MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance] :=
        (hce_eq j).trans (hce_eq k₁).symm
      filter_upwards [hce_eq k, hce_j] with ω hk hj
      simp only [Pi.mul_apply, Pi.sub_apply]
      rw [hk, hj, hcomp_k, hcomp_j, ← hg0_inv ω, ← hg1_inv ω]
    have hint_prod :
        Integrable ((Z k₀ - P[Z k₀ |
            MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance]) *
          (Z k₁ - P[Z k₁ |
            MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance])) P :=
      memLp_one_iff_integrable.mp
        (((hZ k₀).sub ((hZ k₀).condExp one_le_two)).mul
          ((hZ k₁).sub ((hZ k₁).condExp one_le_two)))
    exact (condExp_congr_ae hprod_ae).trans
      (condExp_comp_of_measurePreserving_comap measurable_multiAreaMultifoldFull
        (permMultifoldSpace e) (permMultifoldSpace_measurePreserving θ hd e)
        (multiAreaMultifoldFull_permMultifoldSpace e) hint_prod)
  have hmain := condVar_inv_card_sum_of_pairwise_cov
    Z hZ (Var[Z k₀; P |
        MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance])
    (P[(Z k₀ - P[Z k₀ |
          MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance]) *
        (Z k₁ - P[Z k₁ |
          MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance]) |
        MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance])
    hcv_eq hcc_eq
  simpa [multifoldAvgMSEEstimator_def, Z] using hmain

end ConditionalExchangeability

/-! ### Residual Decomposition and Positive Squared-Residual Covariance (Section 4, L610--614) -/

section ResidualCovariance

/-- Marginal multivariate Gaussian law of the centered fold residual vector `e_i` in area `i`:
`e_i ∼ N_K(0, (d_i / K)(I_K - K⁻¹ 1 1ᵀ))`. -/
theorem hasLaw_multiAreaMultifoldResidual_coord {m K : ℕ} (hK : 1 ≤ K) (θ : Fin m → ℝ)
    {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) (i : Fin m) :
    HasLaw (fun ω ↦ multiAreaMultifoldResidual ω i)
      (multivariateGaussian 0 (multifoldCovMatrix K (d i)))
      (multiAreaMultifoldMeasure θ d K) := by
  have hcoord : HasLaw (fun ω : Fin m → EuclideanSpace ℝ (Fin K) ↦ ω i)
      (multifoldThinningMeasure K (θ i) (d i)) (multiAreaMultifoldMeasure θ d K) :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  exact (hasLaw_multifoldResidual hK (θ i) (hd i)).comp hcoord

/-- Full observation vector `multiAreaMultifoldFull` and centered residual array
`multiAreaMultifoldResidual` are mutually independent across all `m` areas. -/
theorem indepFun_multiAreaMultifoldFull_multiAreaMultifoldResidual {m K : ℕ} (hK : 1 ≤ K)
    (θ : Fin m → ℝ) {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) :
    IndepFun (multiAreaMultifoldFull (m := m) (K := K))
      (multiAreaMultifoldResidual (m := m) (K := K)) (multiAreaMultifoldMeasure θ d K) := by
  let P := multiAreaMultifoldMeasure θ d K
  let μ : Fin m → Measure ℝ := fun i ↦ gaussianReal (θ i) (d i).toNNReal
  let ν : Fin m → Measure (EuclideanSpace ℝ (Fin K)) :=
    fun i ↦ multivariateGaussian 0 (multifoldCovMatrix K (d i))
  have hfull_law : HasLaw (multiAreaMultifoldFull (m := m) (K := K)) (Measure.pi μ) P := by
    have h := hasLaw_multiAreaMultifoldFull hK θ hd
    rwa [multiAreaSamplingMeasure_def] at h
  have hres_law : HasLaw (multiAreaMultifoldResidual (m := m) (K := K)) (Measure.pi ν) P :=
    ⟨measurable_multiAreaMultifoldResidual.aemeasurable, by
      dsimp [P]
      rw [multiAreaMultifoldMeasure_def, multiAreaMultifoldResidual_def]
      change (Measure.pi fun i ↦ multifoldThinningMeasure K (θ i) (d i)).map
        (fun ω i ↦ multifoldResidual (ω i)) = _
      rw [Measure.pi_map_pi fun _ ↦ measurable_multifoldResidual.aemeasurable]
      simp_rw [fun i ↦ (hasLaw_multifoldResidual hK (θ i) (hd i)).map_eq, ν]⟩
  have hpair_coord : ∀ i : Fin m,
      HasLaw (fun y : EuclideanSpace ℝ (Fin K) ↦ (multifoldSum y, multifoldResidual y))
        ((μ i).prod (ν i)) (multifoldThinningMeasure K (θ i) (d i)) :=
    fun i ↦ (indepFun_iff_hasLaw_prodMk_prod (hasLaw_multifoldSum hK (θ i) (hd i))
      (hasLaw_multifoldResidual hK (θ i) (hd i))).mp
      (indepFun_multifoldSum_multifoldResidual hK (θ i) (hd i))
  have hpair_meas : Measurable
      (fun (ω : Fin m → EuclideanSpace ℝ (Fin K)) (i : Fin m) ↦
        (multiAreaMultifoldFull ω i, multiAreaMultifoldResidual ω i)) := by
    rw [measurable_pi_iff]
    exact fun i ↦
      (measurable_multifoldSum.prodMk measurable_multifoldResidual).comp (measurable_pi_apply i)
  have hpair_pi : HasLaw
      (fun (ω : Fin m → EuclideanSpace ℝ (Fin K)) (i : Fin m) ↦
        (multiAreaMultifoldFull ω i, multiAreaMultifoldResidual ω i))
      (Measure.pi fun i ↦ (μ i).prod (ν i)) P :=
    ⟨hpair_meas.aemeasurable, by
      dsimp [P]
      rw [multiAreaMultifoldMeasure_def]
      change (Measure.pi fun i ↦ multifoldThinningMeasure K (θ i) (d i)).map
        (fun ω i ↦ (multifoldSum (ω i), multifoldResidual (ω i))) = _
      rw [Measure.pi_map_pi fun _ ↦
        (measurable_multifoldSum.prodMk measurable_multifoldResidual).aemeasurable]
      simp_rw [fun i ↦ (hpair_coord i).map_eq]⟩
  have hprod : HasLaw
      (fun ω ↦ (multiAreaMultifoldFull ω, multiAreaMultifoldResidual ω))
      ((Measure.pi μ).prod (Measure.pi ν)) P :=
    (measurePreserving_arrowProdEquivProdArrow ℝ (EuclideanSpace ℝ (Fin K)) (Fin m) μ
      ν).fun_comp_hasLaw hpair_pi
  exact (indepFun_iff_hasLaw_prodMk_prod hfull_law hres_law).mpr hprod

/-- Conditional distribution of the centered residual vector `e_i` given the full data vector `y`:
`e_i | y ∼ N_K(0, (d_i / K)(I_K - K⁻¹ 1 1ᵀ))`. -/
theorem condDistrib_multiAreaMultifoldResidual_coord {m K : ℕ} (hK : 1 ≤ K) (θ : Fin m → ℝ)
    {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) (i : Fin m) :
    condDistrib (fun ω ↦ multiAreaMultifoldResidual ω i)
        (multiAreaMultifoldFull (m := m) (K := K)) (multiAreaMultifoldMeasure θ d K) =ᵐ[
          (multiAreaMultifoldMeasure θ d K).map (multiAreaMultifoldFull (m := m) (K := K))]
      fun _ ↦ multivariateGaussian 0 (multifoldCovMatrix K (d i)) := by
  have hind : IndepFun (multiAreaMultifoldFull (m := m) (K := K))
      (fun ω ↦ multiAreaMultifoldResidual ω i) (multiAreaMultifoldMeasure θ d K) :=
    (indepFun_multiAreaMultifoldFull_multiAreaMultifoldResidual hK θ hd).comp
      measurable_id (measurable_pi_apply i)
  have hres_i_meas : Measurable (fun ω : Fin m → EuclideanSpace ℝ (Fin K) ↦
      multiAreaMultifoldResidual ω i) :=
    (measurable_pi_apply i).comp measurable_multiAreaMultifoldResidual
  have hcd := condDistrib_comp_of_indepFun measurable_multiAreaMultifoldFull hres_i_meas hind
    (f := fun (_ : Fin m → ℝ) (e : EuclideanSpace ℝ (Fin K)) ↦ e) measurable_snd
  filter_upwards [hcd] with y hy
  change condDistrib (fun ω ↦ multiAreaMultifoldResidual ω i) multiAreaMultifoldFull
    (multiAreaMultifoldMeasure θ d K) y = _
  rw [hy, Measure.map_id', (hasLaw_multiAreaMultifoldResidual_coord hK θ hd i).map_eq]

/-- Conditional distribution of area `i`'s centered residual vector `e_i` given area `i`'s direct
estimate `y_i` (Section 4, L612): `e_i | y_i ∼ N_K(0, (d_i / K)(I_K - K⁻¹ 1 1ᵀ))`. -/
theorem condDistrib_multiAreaMultifoldResidual_coord_given_area {m K : ℕ} (hK : 1 ≤ K)
    (θ : Fin m → ℝ) {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) (i : Fin m) :
    condDistrib (fun ω ↦ multiAreaMultifoldResidual ω i)
        (fun ω ↦ multiAreaMultifoldFull ω i) (multiAreaMultifoldMeasure θ d K) =ᵐ[
          (multiAreaMultifoldMeasure θ d K).map (fun ω ↦ multiAreaMultifoldFull ω i)]
      fun _ ↦ multivariateGaussian 0 (multifoldCovMatrix K (d i)) := by
  have hind : IndepFun (fun ω ↦ multiAreaMultifoldFull ω i)
      (fun ω ↦ multiAreaMultifoldResidual ω i) (multiAreaMultifoldMeasure θ d K) :=
    (indepFun_multiAreaMultifoldFull_multiAreaMultifoldResidual hK θ hd).comp
      (measurable_pi_apply i) (measurable_pi_apply i)
  have hfull_i : Measurable (fun ω : Fin m → EuclideanSpace ℝ (Fin K) ↦
      multiAreaMultifoldFull ω i) :=
    (measurable_pi_apply i).comp measurable_multiAreaMultifoldFull
  have hres_i : Measurable (fun ω : Fin m → EuclideanSpace ℝ (Fin K) ↦
      multiAreaMultifoldResidual ω i) :=
    (measurable_pi_apply i).comp measurable_multiAreaMultifoldResidual
  have hcd := condDistrib_comp_of_indepFun hfull_i hres_i hind
    (f := fun (_ : ℝ) (e : EuclideanSpace ℝ (Fin K)) ↦ e) measurable_snd
  filter_upwards [hcd] with y hy
  rw [hy, Measure.map_id', (hasLaw_multiAreaMultifoldResidual_coord hK θ hd i).map_eq]

/-- Conditional multivariate Gaussian law of the `K` folds `(y_i^{(1)}, ..., y_i^{(K)})` in area
`i` given the direct estimate `y_i` (Appendix I, `alg:multifold` line 1450). -/
theorem condDistrib_multiAreaMultifoldFolds_coord {m K : ℕ} (hK : 1 ≤ K) (θ : Fin m → ℝ)
    {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) (i : Fin m) :
    condDistrib (fun ω ↦ ω i) (fun ω ↦ multiAreaMultifoldFull ω i)
        (multiAreaMultifoldMeasure θ d K) =ᵐ[
          (multiAreaMultifoldMeasure θ d K).map (fun ω ↦ multiAreaMultifoldFull ω i)]
      fun s ↦ multivariateGaussian (WithLp.toLp 2 fun _ : Fin K ↦ s / K)
        (multifoldCovMatrix K (d i)) := by
  have hind : IndepFun (fun ω ↦ multiAreaMultifoldFull ω i)
      (fun ω ↦ multiAreaMultifoldResidual ω i) (multiAreaMultifoldMeasure θ d K) :=
    (indepFun_multiAreaMultifoldFull_multiAreaMultifoldResidual hK θ hd).comp
      (measurable_pi_apply i) (measurable_pi_apply i)
  have hfull_i : Measurable (fun ω : Fin m → EuclideanSpace ℝ (Fin K) ↦
      multiAreaMultifoldFull ω i) :=
    (measurable_pi_apply i).comp measurable_multiAreaMultifoldFull
  have hres_i : Measurable (fun ω : Fin m → EuclideanSpace ℝ (Fin K) ↦
      multiAreaMultifoldResidual ω i) :=
    (measurable_pi_apply i).comp measurable_multiAreaMultifoldResidual
  let f : ℝ → EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K) :=
    fun s e ↦ (WithLp.toLp 2 fun _ : Fin K ↦ s / K) + e
  have hf : Measurable (Function.uncurry f) := by
    change Measurable fun p : ℝ × EuclideanSpace ℝ (Fin K) ↦
      (WithLp.toLp 2 fun _ : Fin K ↦ p.1 / K) + p.2
    fun_prop
  have hid_eq : (fun ω : Fin m → EuclideanSpace ℝ (Fin K) ↦ ω i) =
      fun ω ↦ f (multiAreaMultifoldFull ω i) (multiAreaMultifoldResidual ω i) := by
    ext ω k
    simp [f, multiAreaMultifoldFull_apply, multiAreaMultifoldResidual_apply,
      multifoldResidual_apply]
  rw [hid_eq]
  have hcd := condDistrib_comp_of_indepFun hfull_i hres_i hind hf
  filter_upwards [hcd] with s hs
  rw [hs, (hasLaw_multiAreaMultifoldResidual_coord hK θ hd i).map_eq]
  have haff := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin K))
    (multifoldCovMatrix_posSemidef hK (hd i)) (WithLp.toLp 2 fun _ : Fin K ↦ s / K) 1
  simpa [f] using haff

/-- Pairwise linear covariance between distinct centered fold residuals in area `i` (Section 4,
L612): `Cov[e_i^{(k)}, e_i^{(j)}] = -(d_i / K^2)` for `k ≠ j`. -/
theorem covariance_multiAreaMultifoldResidual {m K : ℕ} (hK : 1 ≤ K) (θ : Fin m → ℝ)
    {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) (i : Fin m) {k j : Fin K} (hkj : k ≠ j) :
    cov[fun ω ↦ multiAreaMultifoldResidual ω i k, fun ω ↦ multiAreaMultifoldResidual ω i j;
        multiAreaMultifoldMeasure θ d K] = -(d i / (K : ℝ) ^ 2) := by
  have hcoord : MeasurePreserving (fun ω : Fin m → EuclideanSpace ℝ (Fin K) ↦ ω i)
      (multiAreaMultifoldMeasure θ d K) (multifoldThinningMeasure K (θ i) (d i)) :=
    ⟨measurable_pi_apply i, (measurePreserving_eval _ i).map_eq⟩
  have hk_meas : Measurable (fun y : EuclideanSpace ℝ (Fin K) ↦ multifoldResidual y k) :=
    (EuclideanSpace.proj k).continuous.measurable.comp measurable_multifoldResidual
  have hj_meas : Measurable (fun y : EuclideanSpace ℝ (Fin K) ↦ multifoldResidual y j) :=
    (EuclideanSpace.proj j).continuous.measurable.comp measurable_multifoldResidual
  have hcov_eq :
      cov[fun ω ↦ multiAreaMultifoldResidual ω i k, fun ω ↦ multiAreaMultifoldResidual ω i j;
          multiAreaMultifoldMeasure θ d K] =
        cov[fun y : EuclideanSpace ℝ (Fin K) ↦ multifoldResidual y k,
            fun y : EuclideanSpace ℝ (Fin K) ↦ multifoldResidual y j;
            multifoldThinningMeasure K (θ i) (d i)] := by
    rw [← hcoord.map_eq, covariance_map hk_meas.aestronglyMeasurable hj_meas.aestronglyMeasurable
      hcoord.measurable.aemeasurable]
    rfl
  rw [hcov_eq, covariance_multifoldResidual hK (θ i) (hd i) hkj, neg_div]

/-- Pairwise covariance between squares of distinct centered fold residuals in area `i`
(Section 4, L614): `Cov[(e_i^{(k)})^2, (e_i^{(j)})^2] = 2 d_i^2 / K^4` for `k ≠ j`. -/
theorem covariance_sq_multiAreaMultifoldResidual {m K : ℕ} (hK : 1 ≤ K) (θ : Fin m → ℝ)
    {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) (i : Fin m) {k j : Fin K} (hkj : k ≠ j) :
    cov[fun ω ↦ multiAreaMultifoldResidual ω i k ^ 2,
        fun ω ↦ multiAreaMultifoldResidual ω i j ^ 2;
        multiAreaMultifoldMeasure θ d K] = 2 * (d i) ^ 2 / (K : ℝ) ^ 4 := by
  have hcoord : MeasurePreserving (fun ω : Fin m → EuclideanSpace ℝ (Fin K) ↦ ω i)
      (multiAreaMultifoldMeasure θ d K) (multifoldThinningMeasure K (θ i) (d i)) :=
    ⟨measurable_pi_apply i, (measurePreserving_eval _ i).map_eq⟩
  have hk_meas : Measurable (fun y : EuclideanSpace ℝ (Fin K) ↦ multifoldResidual y k ^ 2) :=
    ((EuclideanSpace.proj k).continuous.measurable.comp measurable_multifoldResidual).pow_const 2
  have hj_meas : Measurable (fun y : EuclideanSpace ℝ (Fin K) ↦ multifoldResidual y j ^ 2) :=
    ((EuclideanSpace.proj j).continuous.measurable.comp measurable_multifoldResidual).pow_const 2
  have hcov_eq :
      cov[fun ω ↦ multiAreaMultifoldResidual ω i k ^ 2,
          fun ω ↦ multiAreaMultifoldResidual ω i j ^ 2;
          multiAreaMultifoldMeasure θ d K] =
        cov[fun y : EuclideanSpace ℝ (Fin K) ↦ multifoldResidual y k ^ 2,
            fun y : EuclideanSpace ℝ (Fin K) ↦ multifoldResidual y j ^ 2;
            multifoldThinningMeasure K (θ i) (d i)] := by
    rw [← hcoord.map_eq, covariance_map hk_meas.aestronglyMeasurable hj_meas.aestronglyMeasurable
      hcoord.measurable.aemeasurable]
    rfl
  rw [hcov_eq, covariance_sq_multifoldResidual hK (θ i) (hd i) hkj]

/-- Strictly positive pairwise covariance between squared centered fold residuals when `d_i > 0`
and `K ≥ 1` (so `k ≠ j` implies `K ≥ 2`). -/
theorem covariance_sq_multiAreaMultifoldResidual_pos {m K : ℕ} (hK : 1 ≤ K) (θ : Fin m → ℝ)
    {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) (i : Fin m) (hdi : 0 < d i) {k j : Fin K}
    (hkj : k ≠ j) :
    0 < cov[fun ω ↦ multiAreaMultifoldResidual ω i k ^ 2,
        fun ω ↦ multiAreaMultifoldResidual ω i j ^ 2;
        multiAreaMultifoldMeasure θ d K] := by
  rw [covariance_sq_multiAreaMultifoldResidual hK θ hd i hkj]
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  positivity

end ResidualCovariance

end MultifoldMseAndVariance

/-! ### Part 3: Appendix A — Empirical Simulation (ESIM) vs. Data Fission -/

section AppendixAEsimAndDataFission

/-- Joint probability measure for the Empirical Simulation (ESIM) procedure (`alg:esim`):
`(y, e) ∼ N(θ, d) ⊗ N(0, d)`. -/
def esimMeasure (θ d : ℝ) : Measure (ℝ × ℝ) :=
  dataFissionMeasure θ d

lemma esimMeasure_def (θ d : ℝ) :
    esimMeasure θ d = (gaussianReal θ d.toNNReal).prod (gaussianReal 0 d.toNNReal) := by
  rfl

lemma esimMeasure_eq_dataFissionMeasure (θ d : ℝ) :
    esimMeasure θ d = dataFissionMeasure θ d := by rfl

instance isProbabilityMeasure_esimMeasure (θ d : ℝ) : IsProbabilityMeasure (esimMeasure θ d) := by
  rw [esimMeasure_def]
  infer_instance

/-- ESIM training observation `y^{(1)} = y + e` generated conditionally as `N(y, d)` given `y`. -/
def esimTrain (p : ℝ × ℝ) : ℝ := p.1 + p.2

lemma esimTrain_def : esimTrain = fun p : ℝ × ℝ ↦ p.1 + p.2 := by rfl

@[simp, grind =]
lemma esimTrain_apply (p : ℝ × ℝ) : esimTrain p = p.1 + p.2 := by rfl

@[fun_prop]
lemma measurable_esimTrain : Measurable esimTrain := by
  rw [esimTrain_def]
  fun_prop

/-- ESIM plug-in validation target `y^{(2)} := y` (treating observed `y` as fixed `θ`). -/
def esimTarget (p : ℝ × ℝ) : ℝ := p.1

lemma esimTarget_def : esimTarget = fun p : ℝ × ℝ ↦ p.1 := by rfl

@[simp, grind =]
lemma esimTarget_apply (p : ℝ × ℝ) : esimTarget p = p.1 := by rfl

@[fun_prop]
lemma measurable_esimTarget : Measurable esimTarget := measurable_fst

/-- Marginal law of the ESIM validation target `y^{(2)} = y`: `y^{(2)} ∼ N(θ, d)`. -/
theorem hasLaw_esimTarget (θ d : ℝ) :
    HasLaw esimTarget (gaussianReal θ d.toNNReal) (esimMeasure θ d) :=
  hasLaw_dataFissionTest θ d

/-- Marginal law of the ESIM training observation `y^{(1)} = y + e`: `y^{(1)} ∼ N(θ, 2 d)`. -/
theorem hasLaw_esimTrain (θ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    HasLaw esimTrain (gaussianReal θ (2 * d).toNNReal) (esimMeasure θ d) :=
  hasLaw_dataFissionTrain θ hd

/-- **Algorithm `alg:esim` Step 2:** Conditionally given `y^{(2)} = y`, the ESIM perturbed
training observation satisfies `y^{(1)} | y ∼ N(y, d)`. -/
theorem condDistrib_esimTrain (θ d : ℝ) :
    condDistrib esimTrain esimTarget (esimMeasure θ d) =ᵐ[(esimMeasure θ d).map esimTarget]
      fun y ↦ gaussianReal y d.toNNReal := by
  have hind : IndepFun esimTarget (fun p : ℝ × ℝ ↦ p.2) (esimMeasure θ d) :=
    indepFun_prod₀ aemeasurable_id aemeasurable_id
  have hf : Measurable (Function.uncurry fun y e : ℝ ↦ y + e) := by fun_prop
  have htr_eq : esimTrain = fun p : ℝ × ℝ ↦ esimTarget p + p.2 := by
    ext p
    simp [esimTrain_apply, esimTarget_apply]
  have hcd := condDistrib_comp_of_indepFun measurable_esimTarget measurable_snd hind hf
  have hsnd : (esimMeasure θ d).map (fun p : ℝ × ℝ ↦ p.2) = gaussianReal 0 d.toNNReal := by
    rw [esimMeasure_def]
    change ((gaussianReal θ d.toNNReal).prod (gaussianReal 0 d.toNNReal)).map Prod.snd = _
    rw [Measure.map_snd_prod]
    simp
  rw [htr_eq]
  filter_upwards [hcd] with y hy
  rw [hy, hsnd, gaussianReal_map_const_add, zero_add]

/-- **ESIM Plug-In MSE Discrepancy (Part 1):** Evaluating `y^{(1)}` against the ESIM target
`y^{(2)} = y` yields expected squared error `E[(y^{(1)} - y)^2] = d`. -/
theorem integral_esimTrain_sub_esimTarget_sq (θ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    ∫ p, (esimTrain p - esimTarget p) ^ 2 ∂(esimMeasure θ d) = d := by
  have hdiff : (fun p : ℝ × ℝ ↦ (esimTrain p - esimTarget p) ^ 2) = fun p ↦ p.2 ^ 2 := by
    ext p
    simp [esimTrain_apply, esimTarget_apply]
  have hsnd : HasLaw (fun p : ℝ × ℝ ↦ p.2) (gaussianReal 0 d.toNNReal) (esimMeasure θ d) :=
    ⟨measurable_snd.aemeasurable, by
      rw [esimMeasure_def]
      change ((gaussianReal θ d.toNNReal).prod (gaussianReal 0 d.toNNReal)).map Prod.snd = _
      rw [Measure.map_snd_prod]
      simp⟩
  have hcomp := hsnd.integral_comp (f := fun x : ℝ ↦ x ^ 2)
    (Measurable.aestronglyMeasurable (by fun_prop))
  change ∫ p : ℝ × ℝ, p.2 ^ 2 ∂(esimMeasure θ d) =
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 d.toNNReal) at hcomp
  rw [hdiff, hcomp]
  exact sq_gaussianReal_mean hd

/-- **ESIM Plug-In MSE Discrepancy (Part 2):** Evaluating `y^{(1)}` against the true mean `θ`
yields true MSE `E[(y^{(1)} - θ)^2] = 2 d`, which is twice the ESIM plug-in target error. -/
theorem integral_esimTrain_sub_true_sq (θ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    ∫ p, (esimTrain p - θ) ^ 2 ∂(esimMeasure θ d) = 2 * d := by
  have htr := hasLaw_esimTrain θ hd
  have hshift : HasLaw (fun p : ℝ × ℝ ↦ esimTrain p - θ) (gaussianReal 0 (2 * d).toNNReal)
      (esimMeasure θ d) := by
    have hfun : (fun p : ℝ × ℝ ↦ esimTrain p - θ) = (fun x : ℝ ↦ (-θ) + x) ∘ esimTrain := by
      ext p
      simp only [Function.comp_apply]
      ring
    refine ⟨(measurable_esimTrain.sub_const θ).aemeasurable, ?_⟩
    rw [hfun, ← Measure.map_map (measurable_const_add (-θ)) measurable_esimTrain, htr.map_eq,
      gaussianReal_map_const_add, add_neg_cancel]
  have hcomp := hshift.integral_comp (f := fun z : ℝ ↦ z ^ 2)
    (Measurable.aestronglyMeasurable (by fun_prop))
  change ∫ p : ℝ × ℝ, (esimTrain p - θ) ^ 2 ∂(esimMeasure θ d) =
    ∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 (2 * d).toNNReal) at hcomp
  rw [hcomp]
  exact sq_gaussianReal_mean (by linarith)

/-- The ESIM plug-in error `E[(y^{(1)} - y)^2] = d` underestimates the true MSE
`E[(y^{(1)} - θ)^2] = 2 d` by the omitted sampling variance `d`. -/
theorem integral_esimTrain_sub_true_sq_sub_esimTarget_sq (θ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    ∫ p, (esimTrain p - θ) ^ 2 ∂(esimMeasure θ d) -
      ∫ p, (esimTrain p - esimTarget p) ^ 2 ∂(esimMeasure θ d) = d := by
  rw [integral_esimTrain_sub_true_sq θ hd, integral_esimTrain_sub_esimTarget_sq θ hd]
  ring

/-- Exact joint law match between ESIM pairs `(esimTrain, esimTarget)` and Gaussian Data Fission
pairs `(dataFissionTrain, dataFissionTest)`. -/
theorem hasLaw_esimPair_eq_dataFission (θ d : ℝ) :
    HasLaw (fun p ↦ (esimTrain p, esimTarget p))
      ((dataFissionMeasure θ d).map fun p ↦ (dataFissionTrain p, dataFissionTest p))
      (esimMeasure θ d) := by
  have heq : (fun p : ℝ × ℝ ↦ (esimTrain p, esimTarget p)) =
      fun p ↦ (dataFissionTrain p, dataFissionTest p) := by
    ext p
    · simp [esimTrain_apply, dataFissionTrain_apply]
    · simp [esimTarget_apply, dataFissionTest_apply]
  refine ⟨(measurable_esimTrain.prodMk measurable_esimTarget).aemeasurable, ?_⟩
  rw [heq, esimMeasure_eq_dataFissionMeasure]

/-- **Algorithm `alg:dependent_df` (`τ = 1`, L994):** Regular conditional distribution of the
retained test observation `y^{(2)} = y` given the perturbed training observation `y^{(1)}`:
`y^{(2)} | y^{(1)} ∼ N((y^{(1)} + θ) / 2, d / 2)`. -/
theorem condDistrib_dependentDF (θ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    condDistrib dataFissionTest dataFissionTrain (dataFissionMeasure θ d) =ᵐ[
        (dataFissionMeasure θ d).map dataFissionTrain]
      fun y₁ ↦ gaussianReal ((y₁ + θ) / 2) (d / 2).toNNReal :=
  condDistrib_dataFission θ hd

/-- Conditional validation law on the ESIM pair `(esimTrain, esimTarget)`:
`esimTarget | esimTrain = y₁ ∼ N((y₁ + θ) / 2, d / 2)`. -/
theorem condDistrib_esimTarget (θ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    condDistrib esimTarget esimTrain (esimMeasure θ d) =ᵐ[(esimMeasure θ d).map esimTrain]
      fun y₁ ↦ gaussianReal ((y₁ + θ) / 2) (d / 2).toNNReal :=
  condDistrib_dataFission θ hd

/-- **Appendix A (L999):** Positive covariance `Cov[y^{(1)}, y^{(2)}] = d` between the correlated
Gaussian Data Fission components. -/
theorem covariance_dependentDF (θ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    cov[dataFissionTrain, dataFissionTest; dataFissionMeasure θ d] = d :=
  covariance_dataFission θ hd

/-- Strict positivity `0 < Cov[y^{(1)}, y^{(2)}]` under Gaussian Data Fission (`0 < d`). -/
theorem covariance_dependentDF_pos (θ : ℝ) {d : ℝ} (hd : 0 < d) :
    0 < cov[dataFissionTrain, dataFissionTest; dataFissionMeasure θ d] := by
  rw [covariance_dependentDF θ hd.le]
  exact hd

/-- **Appendix A (L999):** Rescaling equivalence transforming correlated Gaussian Data Fission
`(y^{(1)}, y^{(2)})` via `fissionToThinning` identically into independent `ε = 1 / 2` Gaussian
data thinning `(y_{thin}^{(1)}, y_{thin}^{(2)})`. -/
theorem map_dependentDF_eq_thinning_half (θ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    ((dataFissionMeasure θ d).map fun p ↦ (dataFissionTrain p, dataFissionTest p)).map
        fissionToThinning =
      (thinningBaseMeasure θ d d (1 / 2)).map
        fun p ↦ (thinningTrain (1 / 2) p, thinningTest (1 / 2) p) :=
  map_dataFission_eq_thinning_half θ hd

/-- Covariance between the ESIM pair `(esimTrain, esimTarget)`: `Cov[y^{(1)}, y^{(2)}] = d`. -/
theorem covariance_esim (θ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    cov[esimTrain, esimTarget; esimMeasure θ d] = d :=
  covariance_dataFission θ hd

/-- Rescaling equivalence transforming the ESIM pair `(esimTrain, esimTarget)` via
`fissionToThinning` identically into `ε = 1 / 2` Gaussian data thinning. -/
theorem map_esim_fissionToThinning_eq_thinning_half (θ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    ((esimMeasure θ d).map fun p ↦ (esimTrain p, esimTarget p)).map fissionToThinning =
      (thinningBaseMeasure θ d d (1 / 2)).map
        fun p ↦ (thinningTrain (1 / 2) p, thinningTest (1 / 2) p) := by
  rw [(hasLaw_esimPair_eq_dataFission θ d).map_eq]
  exact map_dataFission_eq_thinning_half θ hd

end AppendixAEsimAndDataFission

end Papers.arxiv_2604_04141
