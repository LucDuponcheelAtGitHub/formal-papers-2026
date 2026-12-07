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

public import Papers.arxiv_2604_04141.MultifoldThinning
public import Papers.arxiv_2604_04141.RepeatedThinning

import Mathlib.Probability.Independence.Basic

/-!
# Equal-Budget Comparison of Repeated and Multi-Fold Data Thinning

Formalization of the Section 4 equal-budget (`R = K`, `ε = (K - 1) / K`) comparison between
repeated single-fold Gaussian data thinning (`RepeatedThinning`) and `K`-fold Gaussian data
thinning (`MultifoldThinning`) in Sho Kawano, Paul A. Parker, and Zehang Richard Li, *On Data
Thinning for Model Validation in Small Area Estimation* (`arXiv:2604.04141v3`, Section 4,
lines 595--605).

## Main declarations

- `Papers.arxiv_2604_04141.hasLaw_multiAreaMultifoldFull_prod_negResidual`: for every fold
  `k : Fin K`, the pair `(multiAreaMultifoldFull, -multiAreaMultifoldResidual · k)` under
  `multiAreaMultifoldMeasure θ d K` has exact law
  `(multiAreaSamplingMeasure θ d).prod (singleCondNoiseMeasure d (((K : ℝ) - 1) / K))`.
- `Papers.arxiv_2604_04141.condExp_multifoldSplitMSEEstimator_eq_singleCondMSE`,
  `Papers.arxiv_2604_04141.condVar_multifoldSplitMSEEstimator_eq_singleCondMSE`: conditional
  expectation and conditional variance of each multi-fold split estimator given the realized full
  data `y` coincide almost surely with the single-split conditional mean and variance
  `singleCondMSE` under `singleCondNoiseMeasure`.
- `Papers.arxiv_2604_04141.condVar_multifoldAvgMSEEstimator_eq_repeatedCondAvgMSE_add`:
  at equal budget `R = K` and `ε = (K - 1) / K`,
  `Var[MSEBar_multi | y] = Var[MSEBar_repeat | y] + ((K - 1) / K) * cov_fold(y)` almost surely.
- `Papers.arxiv_2604_04141.condVar_repeatedCondAvgMSE_le_multifoldAvgMSEEstimator`,
  `Papers.arxiv_2604_04141.condVar_repeatedCondAvgMSE_lt_multifoldAvgMSEEstimator`:
  non-negative (resp. strictly positive) pairwise conditional covariance across folds implies
  `Var[MSEBar_repeat | y] ≤ Var[MSEBar_multi | y]` (resp. `<`) almost surely.
- `Papers.arxiv_2604_04141.variance_multifoldAvgMSEEstimator_eq_repeated_add`,
  `Papers.arxiv_2604_04141.variance_repeatedAvgMSEEstimator_le_multifoldAvgMSEEstimator`,
  `Papers.arxiv_2604_04141.variance_repeatedAvgMSEEstimator_lt_multifoldAvgMSEEstimator`:
  exact total-variance identity and unconditional variance comparison between
  `repeatedAvgMSEEstimator` and `multifoldAvgMSEEstimator` at equal budget `R = K`.

## Source correspondence

From `main_v2.tex`:

- Section 4 (`\label{sec:repeated}`, lines 595--605):
  `condExp_multifoldSplitMSEEstimator_eq_singleCondMSE`,
  `condVar_multifoldSplitMSEEstimator_eq_singleCondMSE`,
  `condVar_multifoldAvgMSEEstimator_eq_repeatedCondAvgMSE_add`,
  `condVar_repeatedCondAvgMSE_le_multifoldAvgMSEEstimator`,
  `condVar_repeatedCondAvgMSE_lt_multifoldAvgMSEEstimator`,
  `variance_multifoldAvgMSEEstimator_eq_repeated_add`,
  `variance_repeatedAvgMSEEstimator_le_multifoldAvgMSEEstimator`,
  `variance_repeatedAvgMSEEstimator_lt_multifoldAvgMSEEstimator`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real ProbabilityTheory.DataThinning
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_04141

section EqualBudgetBridge

private lemma variance_comp_of_hasLaw_eq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {μ : Measure α} {X : Ω → α} (hX : HasLaw X μ P)
    {f : α → ℝ} (hf : Measurable f) :
    Var[fun ω ↦ f (X ω); P] = Var[f; μ] := by
  have hmap := variance_map (μ := P) hf.aemeasurable hX.aemeasurable
  rw [hX.map_eq] at hmap
  exact hmap.symm

private lemma measurable_neg_multiAreaMultifoldResidual_fold {m K : ℕ} (k : Fin K) :
    Measurable (fun (ω : Fin m → EuclideanSpace ℝ (Fin K)) (i : Fin m) ↦
      -(multiAreaMultifoldResidual ω i k)) := by
  rw [measurable_pi_iff]
  exact fun i ↦ ((EuclideanSpace.proj k).continuous.measurable.comp
    ((measurable_pi_apply i).comp measurable_multiAreaMultifoldResidual)).neg

private lemma multifoldSplitMSEEstimator_eq_singleCondMSE {m K : ℕ} (hK : 2 ≤ K) (d : Fin m → ℝ)
    (thetaHat1 : (Fin m → ℝ) → Fin m → ℝ) (k : Fin K) (ω : Fin m → EuclideanSpace ℝ (Fin K)) :
    let ε : ℝ := ((K : ℝ) - 1) / K
    multifoldSplitMSEEstimator d K thetaHat1 k ω =
      singleCondMSE d ε thetaHat1 (multiAreaMultifoldFull ω)
        (fun i ↦ -(multiAreaMultifoldResidual ω i k)) := by
  intro ε
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1ε : 1 - ε = (K : ℝ)⁻¹ := by
    dsimp [ε]
    field_simp [hK_ne]
    ring
  rw [multifoldSplitMSEEstimator_apply, singleCondMSE_apply]
  have htr : (fun j : Fin m ↦ ε * multiAreaMultifoldFull ω j +
      -(multiAreaMultifoldResidual ω j k)) = multiAreaMultifoldTrain k ω := by
    ext j
    have hadd := multiAreaMultifoldTrain_add_test k ω j
    rw [multiAreaMultifoldTest_apply, multiAreaMultifoldFull_apply, multifoldSum_apply] at hadd
    rw [multiAreaMultifoldResidual_apply, multiAreaMultifoldFull_apply, multifoldResidual_apply]
    dsimp [ε]
    field_simp [hK_ne]
    rw [eq_sub_of_add_eq hadd]
    ring
  rw [htr]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hte : ((1 - ε) * multiAreaMultifoldFull ω i - -(multiAreaMultifoldResidual ω i k)) /
      (1 - ε) = (K : ℝ) * multiAreaMultifoldTest k ω i := by
    rw [h1ε, multiAreaMultifoldTest_apply, multiAreaMultifoldResidual_apply,
      multiAreaMultifoldFull_apply, multifoldResidual_apply]
    field_simp [hK_ne]
    ring
  have hd_eq : d i / (1 - ε) = (K : ℝ) * d i := by
    rw [h1ε, div_inv_eq_mul, mul_comm]
  have hte_lhs : multiAreaMultifoldTest k ω i / (1 - ε) =
      (K : ℝ) * multiAreaMultifoldTest k ω i := by
    rw [h1ε, div_inv_eq_mul, mul_comm]
  dsimp only [ε] at hte hd_eq hte_lhs ⊢
  rw [hte, hd_eq, hte_lhs]

/-- For every fold `k : Fin K`, the pair consisting of the full observation vector
`multiAreaMultifoldFull` and the negated fold residual
`fun ω i ↦ -(multiAreaMultifoldResidual ω i k)` has exact product law
`(multiAreaSamplingMeasure θ d).prod (singleCondNoiseMeasure d ε)` with `ε = (K - 1) / K`. -/
theorem hasLaw_multiAreaMultifoldFull_prod_negResidual {m K : ℕ} (hK : 2 ≤ K)
    (θ : Fin m → ℝ) {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) (k : Fin K) :
    let ε : ℝ := ((K : ℝ) - 1) / K
    HasLaw
      (fun ω : Fin m → EuclideanSpace ℝ (Fin K) ↦
        (multiAreaMultifoldFull ω, fun i ↦ -(multiAreaMultifoldResidual ω i k)))
      ((multiAreaSamplingMeasure θ d).prod (singleCondNoiseMeasure d ε))
      (multiAreaMultifoldMeasure θ d K) := by
  intro ε
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let φ : (Fin m → ℝ) × (Fin m → ℝ) → (Fin m → ℝ) × (Fin m → ℝ) :=
    fun p ↦ (fun i ↦ p.1 i + p.2 i, fun i ↦ p.1 i - ε * (p.1 i + p.2 i))
  have hφ_meas : Measurable φ := by
    refine Measurable.prodMk ?_ ?_
    · rw [measurable_pi_iff]
      exact fun i ↦ ((measurable_pi_apply i).comp measurable_fst).add
        ((measurable_pi_apply i).comp measurable_snd)
    · rw [measurable_pi_iff]
      exact fun i ↦ ((measurable_pi_apply i).comp measurable_fst).sub
        (measurable_const.mul (((measurable_pi_apply i).comp measurable_fst).add
          ((measurable_pi_apply i).comp measurable_snd)))
  have hpair := hasLaw_multiAreaMultifoldPair θ hd k
  have hcomp_mf :
      φ ∘ (fun ω : Fin m → EuclideanSpace ℝ (Fin K) ↦
          (multiAreaMultifoldTrain k ω, multiAreaMultifoldTest k ω)) =
        fun ω ↦ (multiAreaMultifoldFull ω, fun i ↦ -(multiAreaMultifoldResidual ω i k)) := by
    ext ω i
    · simp only [Function.comp_apply, φ]
      exact multiAreaMultifoldTrain_add_test k ω i
    · simp only [Function.comp_apply, φ]
      have hadd := multiAreaMultifoldTrain_add_test k ω i
      rw [multiAreaMultifoldTest_apply, multiAreaMultifoldFull_apply, multifoldSum_apply] at hadd
      rw [multiAreaMultifoldTrain_add_test, multiAreaMultifoldResidual_apply,
        multiAreaMultifoldFull_apply, multifoldResidual_apply]
      dsimp [ε]
      field_simp [hK_ne]
      rw [eq_sub_of_add_eq hadd]
      ring
  have hcomp_th :
      φ ∘ (fun ω : Fin m → ℝ × ℝ ↦ (multiAreaTrain ε ω, multiAreaTest ε ω)) =
        fun ω ↦ (fun i ↦ (ω i).1, fun i ↦ (ω i).2) := by
    ext ω i
    · simp only [Function.comp_apply, φ, multiAreaTrain_apply, multiAreaTest_apply]
      ring
    · simp only [Function.comp_apply, φ, multiAreaTrain_apply, multiAreaTest_apply]
      ring
  have htr_meas : Measurable (multiAreaTrain (ι := Fin m) ε) := by
    rw [measurable_pi_iff]
    exact fun i ↦ (measurable_thinningTrain ε).comp (measurable_pi_apply i)
  have hte_meas : Measurable (multiAreaTest (ι := Fin m) ε) := by
    rw [measurable_pi_iff]
    exact fun i ↦ (measurable_thinningTest ε).comp (measurable_pi_apply i)
  have hmap_th :
      ((multiAreaThinningMeasure θ d ε).map fun ω ↦ (multiAreaTrain ε ω, multiAreaTest ε ω)).map
          φ =
        (multiAreaSamplingMeasure θ d).prod (singleCondNoiseMeasure d ε) := by
    rw [Measure.map_map hφ_meas (htr_meas.prodMk hte_meas), hcomp_th]
    rw [multiAreaThinningMeasure_def, multiAreaSamplingMeasure_def, singleCondNoiseMeasure_def]
    simp_rw [thinningBaseMeasure_def]
    have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m)
      (fun i ↦ gaussianReal (θ i) (d i).toNNReal)
      (fun i ↦ gaussianReal 0 (ε * (1 - ε) * d i).toNNReal)
    exact hmp.map_eq
  have hφ_law : HasLaw φ ((multiAreaSamplingMeasure θ d).prod (singleCondNoiseMeasure d ε))
      ((multiAreaThinningMeasure θ d ε).map fun ω ↦ (multiAreaTrain ε ω, multiAreaTest ε ω)) :=
    ⟨hφ_meas.aemeasurable, hmap_th⟩
  have hres := hφ_law.comp hpair
  rwa [hcomp_mf] at hres

private lemma memLp_two_multifoldSplitMSEEstimator' {m K : ℕ} (hK : 2 ≤ K) (θ : Fin m → ℝ)
    {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ}
    (htheta_meas : Measurable thetaHat1)
    (htheta_mem4 : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain (((K : ℝ) - 1) / K) ω) i) 4
      (multiAreaThinningMeasure θ d (((K : ℝ) - 1) / K))) (k : Fin K) :
    MemLp (multifoldSplitMSEEstimator d K thetaHat1 k) 2 (multiAreaMultifoldMeasure θ d K) := by
  let ε : ℝ := ((K : ℝ) - 1) / K
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hε0 : 0 < ε := div_pos (sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))) hK_pos
  have hε1 : ε < 1 := (div_lt_one hK_pos).mpr (by linarith)
  have hlaw := hasLaw_multifoldSplitMSEEstimator (θ := θ) hd htheta_meas k
  have hmem_th := memLp_two_thinnedMSEEstimator θ hd hε0 hε1 htheta_meas htheta_mem4
  have hmeas_th : Measurable (thinnedMSEEstimator d ε thetaHat1) :=
    measurable_thinnedMSEEstimator d ε htheta_meas
  have hmem_id : MemLp id 2 ((multiAreaThinningMeasure θ d ε).map
      (thinnedMSEEstimator d ε thetaHat1)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hmeas_th.aemeasurable).mpr hmem_th
  rw [← hlaw.map_eq] at hmem_id
  exact (memLp_map_measure_iff aestronglyMeasurable_id hlaw.aemeasurable).mp hmem_id

private lemma memLp_two_singleCondMSE_prod {m K : ℕ} (hK : 2 ≤ K) (θ : Fin m → ℝ)
    {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ}
    (htheta_meas : Measurable thetaHat1)
    (htheta_mem4 : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain (((K : ℝ) - 1) / K) ω) i) 4
      (multiAreaThinningMeasure θ d (((K : ℝ) - 1) / K))) :
    let ε : ℝ := ((K : ℝ) - 1) / K
    MemLp (Function.uncurry (singleCondMSE d ε thetaHat1)) 2
      ((multiAreaSamplingMeasure θ d).prod (singleCondNoiseMeasure d ε)) := by
  intro ε
  let k₀ : Fin K := ⟨0, by omega⟩
  have hlaw := hasLaw_multiAreaMultifoldFull_prod_negResidual hK θ hd k₀
  have hmem := memLp_two_multifoldSplitMSEEstimator' hK θ hd htheta_meas htheta_mem4 k₀
  have hmeas_g : Measurable (Function.uncurry (singleCondMSE d ε thetaHat1)) :=
    measurable_singleCondMSE_uncurry d ε htheta_meas
  rw [← hlaw.map_eq]
  refine (memLp_map_measure_iff hmeas_g.aestronglyMeasurable hlaw.aemeasurable).mpr ?_
  refine hmem.ae_eq (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact multifoldSplitMSEEstimator_eq_singleCondMSE hK d thetaHat1 k₀ ω

/-- Conditional expectation of any single multi-fold split MSE estimator given the full data
`multiAreaMultifoldFull` equals almost surely the single-split conditional expectation of
`singleCondMSE` under `singleCondNoiseMeasure` at `ε = (K - 1) / K`. -/
theorem condExp_multifoldSplitMSEEstimator_eq_singleCondMSE {m K : ℕ} (hK : 2 ≤ K)
    (θ : Fin m → ℝ) {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta_meas : Measurable thetaHat1)
    (htheta_mem4 : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain (((K : ℝ) - 1) / K) ω) i) 4
      (multiAreaThinningMeasure θ d (((K : ℝ) - 1) / K))) (k : Fin K) :
    let ε : ℝ := ((K : ℝ) - 1) / K
    let P := multiAreaMultifoldMeasure θ d K
    P[multifoldSplitMSEEstimator d K thetaHat1 k |
        MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance] =ᵐ[P]
      fun ω ↦ ∫ w, singleCondMSE d ε thetaHat1 (multiAreaMultifoldFull ω) w
        ∂(singleCondNoiseMeasure d ε) := by
  intro ε P
  let W : (Fin m → EuclideanSpace ℝ (Fin K)) → Fin m → ℝ :=
    fun ω i ↦ -(multiAreaMultifoldResidual ω i k)
  have hW_meas : Measurable W := measurable_neg_multiAreaMultifoldResidual_fold k
  have hpair := hasLaw_multiAreaMultifoldFull_prod_negResidual hK θ hd k
  have hY_law : HasLaw (multiAreaMultifoldFull (m := m) (K := K))
      (multiAreaSamplingMeasure θ d) P :=
    hasLaw_multiAreaMultifoldFull (by omega) θ hd
  have hW_law : HasLaw W (singleCondNoiseMeasure d ε) P := by
    refine ⟨hW_meas.aemeasurable, ?_⟩
    have h1 := (Measure.map_snd_prod (μ := multiAreaSamplingMeasure θ d)
      (ν := singleCondNoiseMeasure d ε)).symm
    rw [measure_univ, one_smul] at h1
    rw [h1, ← hpair.map_eq, Measure.map_map measurable_snd
      (measurable_multiAreaMultifoldFull.prodMk hW_meas)]
    rfl
  have hind : IndepFun (multiAreaMultifoldFull (m := m) (K := K)) W P :=
    (indepFun_iff_hasLaw_prodMk_prod hY_law hW_law).mpr hpair
  have hmem_g : MemLp (Function.uncurry (singleCondMSE d ε thetaHat1)) 2
      ((P.map (multiAreaMultifoldFull (m := m) (K := K))).prod (P.map W)) := by
    rw [hY_law.map_eq, hW_law.map_eq]
    exact memLp_two_singleCondMSE_prod hK θ hd htheta_meas htheta_mem4
  have hce := condExp_comp_of_indepFun measurable_multiAreaMultifoldFull hW_meas hind
    (hmem_g.integrable one_le_two)
  have hfun_eq : multifoldSplitMSEEstimator d K thetaHat1 k =
      fun ω ↦ singleCondMSE d ε thetaHat1 (multiAreaMultifoldFull ω) (W ω) := by
    ext ω
    exact multifoldSplitMSEEstimator_eq_singleCondMSE hK d thetaHat1 k ω
  rw [hfun_eq]
  filter_upwards [hce] with ω hω
  rw [hω, hW_law.map_eq]

/-- Conditional variance of any single multi-fold split MSE estimator given the full data
`multiAreaMultifoldFull` equals almost surely the single-split conditional variance of
`singleCondMSE` under `singleCondNoiseMeasure` at `ε = (K - 1) / K`. -/
theorem condVar_multifoldSplitMSEEstimator_eq_singleCondMSE {m K : ℕ} (hK : 2 ≤ K)
    (θ : Fin m → ℝ) {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta_meas : Measurable thetaHat1)
    (htheta_mem4 : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain (((K : ℝ) - 1) / K) ω) i) 4
      (multiAreaThinningMeasure θ d (((K : ℝ) - 1) / K))) (k : Fin K) :
    let ε : ℝ := ((K : ℝ) - 1) / K
    let P := multiAreaMultifoldMeasure θ d K
    Var[multifoldSplitMSEEstimator d K thetaHat1 k; P |
        MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance] =ᵐ[P]
      fun ω ↦ Var[singleCondMSE d ε thetaHat1 (multiAreaMultifoldFull ω);
        singleCondNoiseMeasure d ε] := by
  intro ε P
  let W : (Fin m → EuclideanSpace ℝ (Fin K)) → Fin m → ℝ :=
    fun ω i ↦ -(multiAreaMultifoldResidual ω i k)
  have hW_meas : Measurable W := measurable_neg_multiAreaMultifoldResidual_fold k
  have hpair := hasLaw_multiAreaMultifoldFull_prod_negResidual hK θ hd k
  have hY_law : HasLaw (multiAreaMultifoldFull (m := m) (K := K))
      (multiAreaSamplingMeasure θ d) P :=
    hasLaw_multiAreaMultifoldFull (by omega) θ hd
  have hW_law : HasLaw W (singleCondNoiseMeasure d ε) P := by
    refine ⟨hW_meas.aemeasurable, ?_⟩
    have h1 := (Measure.map_snd_prod (μ := multiAreaSamplingMeasure θ d)
      (ν := singleCondNoiseMeasure d ε)).symm
    rw [measure_univ, one_smul] at h1
    rw [h1, ← hpair.map_eq, Measure.map_map measurable_snd
      (measurable_multiAreaMultifoldFull.prodMk hW_meas)]
    rfl
  have hind : IndepFun (multiAreaMultifoldFull (m := m) (K := K)) W P :=
    (indepFun_iff_hasLaw_prodMk_prod hY_law hW_law).mpr hpair
  have hmem_g : MemLp (Function.uncurry (singleCondMSE d ε thetaHat1)) 2
      ((P.map (multiAreaMultifoldFull (m := m) (K := K))).prod (P.map W)) := by
    rw [hY_law.map_eq, hW_law.map_eq]
    exact memLp_two_singleCondMSE_prod hK θ hd htheta_meas htheta_mem4
  have hcv := condVar_comp_of_indepFun measurable_multiAreaMultifoldFull hW_meas hind hmem_g
  have hfun_eq : multifoldSplitMSEEstimator d K thetaHat1 k =
      fun ω ↦ singleCondMSE d ε thetaHat1 (multiAreaMultifoldFull ω) (W ω) := by
    ext ω
    exact multifoldSplitMSEEstimator_eq_singleCondMSE hK d thetaHat1 k ω
  rw [hfun_eq]
  filter_upwards [hcv] with ω hω
  rw [hω, hW_law.map_eq]

/-- **Equal-Budget Conditional Variance Identity (Section 4, L595--602):**
At equal computational budget `R = K ≥ 2` and `ε = (K - 1) / K`, the conditional variance of the
averaged multi-fold MSE estimator equals the conditional variance of `K`-repeat single-fold
thinning plus `((K - 1) / K)` times the pairwise conditional covariance across distinct folds. -/
theorem condVar_multifoldAvgMSEEstimator_eq_repeatedCondAvgMSE_add {m K : ℕ} (hK : 2 ≤ K)
    (θ : Fin m → ℝ) {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta_meas : Measurable thetaHat1)
    (htheta_mem4 : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain (((K : ℝ) - 1) / K) ω) i) 4
      (multiAreaThinningMeasure θ d (((K : ℝ) - 1) / K))) :
    let ε : ℝ := ((K : ℝ) - 1) / K
    let P := multiAreaMultifoldMeasure θ d K
    let Z : Fin K → (Fin m → EuclideanSpace ℝ (Fin K)) → ℝ :=
      multifoldSplitMSEEstimator d K thetaHat1
    let k₀ : Fin K := ⟨0, by omega⟩
    let k₁ : Fin K := ⟨1, by omega⟩
    let mY := MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance
    Var[multifoldAvgMSEEstimator d K thetaHat1; P | mY] =ᵐ[P]
      fun ω ↦
        Var[repeatedCondAvgMSE d ε K thetaHat1 (multiAreaMultifoldFull ω);
            repeatedCondNoiseMeasure d ε K] +
          ((K : ℝ) - 1) / K * P[(Z k₀ - P[Z k₀ | mY]) * (Z k₁ - P[Z k₁ | mY]) | mY] ω := by
  intro ε P Z k₀ k₁ mY
  have hmf := condVar_multifoldAvgMSEEstimator_eq hK θ hd htheta_meas htheta_mem4
  have hsingle := condVar_multifoldSplitMSEEstimator_eq_singleCondMSE hK θ hd htheta_meas
    htheta_mem4 k₀
  filter_upwards [hmf, hsingle] with ω hω_mf hω_s
  rw [hω_mf, hω_s, variance_repeatedCondAvgMSE (by omega : 1 ≤ K) d ε htheta_meas]
  ring

/-- **Equal-Budget Conditional Variance Comparison (Section 4, L602), Weak Form:**
When the pairwise conditional covariance across distinct multi-fold splits is almost surely
non-negative, `K`-repeat single-fold thinning has conditional variance less than or equal to
`K`-fold data thinning almost surely. -/
theorem condVar_repeatedCondAvgMSE_le_multifoldAvgMSEEstimator {m K : ℕ} (hK : 2 ≤ K)
    (θ : Fin m → ℝ) {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta_meas : Measurable thetaHat1)
    (htheta_mem4 : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain (((K : ℝ) - 1) / K) ω) i) 4
      (multiAreaThinningMeasure θ d (((K : ℝ) - 1) / K)))
    (hcov_nonneg :
      let P := multiAreaMultifoldMeasure θ d K
      let Z := multifoldSplitMSEEstimator d K thetaHat1
      let k₀ : Fin K := ⟨0, by omega⟩
      let k₁ : Fin K := ⟨1, by omega⟩
      let mY := MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance
      ∀ᵐ ω ∂P, 0 ≤ P[(Z k₀ - P[Z k₀ | mY]) * (Z k₁ - P[Z k₁ | mY]) | mY] ω) :
    let ε : ℝ := ((K : ℝ) - 1) / K
    let P := multiAreaMultifoldMeasure θ d K
    let mY := MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance
    ∀ᵐ ω ∂P,
      Var[repeatedCondAvgMSE d ε K thetaHat1 (multiAreaMultifoldFull ω);
          repeatedCondNoiseMeasure d ε K] ≤
        Var[multifoldAvgMSEEstimator d K thetaHat1; P | mY] ω := by
  intro ε P mY
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hfrac_nn : 0 ≤ ((K : ℝ) - 1) / K :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ K))) hK_pos.le
  filter_upwards [condVar_multifoldAvgMSEEstimator_eq_repeatedCondAvgMSE_add hK θ hd htheta_meas
    htheta_mem4, hcov_nonneg] with ω hω hc
  rw [hω]
  linarith [mul_nonneg hfrac_nn hc]

/-- **Equal-Budget Conditional Variance Comparison (Section 4, L602), Strict Form:**
When `K ≥ 2` and the pairwise conditional covariance across distinct multi-fold splits is almost
surely strictly positive, `K`-repeat single-fold thinning has strictly smaller conditional variance
than `K`-fold data thinning almost surely. -/
theorem condVar_repeatedCondAvgMSE_lt_multifoldAvgMSEEstimator {m K : ℕ} (hK : 2 ≤ K)
    (θ : Fin m → ℝ) {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta_meas : Measurable thetaHat1)
    (htheta_mem4 : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain (((K : ℝ) - 1) / K) ω) i) 4
      (multiAreaThinningMeasure θ d (((K : ℝ) - 1) / K)))
    (hcov_pos :
      let P := multiAreaMultifoldMeasure θ d K
      let Z := multifoldSplitMSEEstimator d K thetaHat1
      let k₀ : Fin K := ⟨0, by omega⟩
      let k₁ : Fin K := ⟨1, by omega⟩
      let mY := MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance
      ∀ᵐ ω ∂P, 0 < P[(Z k₀ - P[Z k₀ | mY]) * (Z k₁ - P[Z k₁ | mY]) | mY] ω) :
    let ε : ℝ := ((K : ℝ) - 1) / K
    let P := multiAreaMultifoldMeasure θ d K
    let mY := MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance
    ∀ᵐ ω ∂P,
      Var[repeatedCondAvgMSE d ε K thetaHat1 (multiAreaMultifoldFull ω);
          repeatedCondNoiseMeasure d ε K] <
        Var[multifoldAvgMSEEstimator d K thetaHat1; P | mY] ω := by
  intro ε P mY
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hfrac_pos : 0 < ((K : ℝ) - 1) / K :=
    div_pos (sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))) hK_pos
  filter_upwards [condVar_multifoldAvgMSEEstimator_eq_repeatedCondAvgMSE_add hK θ hd htheta_meas
    htheta_mem4, hcov_pos] with ω hω hc
  rw [hω]
  linarith [mul_pos hfrac_pos hc]

/-- **Equal-Budget Total Variance Identity (Section 4, L595--602):**
At equal computational budget `R = K ≥ 2` and `ε = (K - 1) / K`, repeated single-fold thinning and
multi-fold thinning share the exact same irreducible sampling variance, and their total variances
differ by `((K - 1) / K)` times the expected pairwise conditional covariance across distinct folds.
-/
theorem variance_multifoldAvgMSEEstimator_eq_repeated_add {m K : ℕ} (hK : 2 ≤ K)
    (θ : Fin m → ℝ) {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta_meas : Measurable thetaHat1)
    (htheta_mem4 : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain (((K : ℝ) - 1) / K) ω) i) 4
      (multiAreaThinningMeasure θ d (((K : ℝ) - 1) / K))) :
    let ε : ℝ := ((K : ℝ) - 1) / K
    let P := multiAreaMultifoldMeasure θ d K
    let Z := multifoldSplitMSEEstimator d K thetaHat1
    let k₀ : Fin K := ⟨0, by omega⟩
    let k₁ : Fin K := ⟨1, by omega⟩
    let mY := MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance
    Var[multifoldAvgMSEEstimator d K thetaHat1; P] =
      Var[repeatedAvgMSEEstimator d ε K thetaHat1; repeatedThinningMeasure θ d ε K] +
        ((K : ℝ) - 1) / K *
          ∫ ω, P[(Z k₀ - P[Z k₀ | mY]) * (Z k₁ - P[Z k₁ | mY]) | mY] ω ∂P := by
  intro ε P Z k₀ k₁ mY
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  have hε0 : 0 < ε := div_pos (sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))) hK_pos
  have hε1 : ε < 1 := (div_lt_one hK_pos).mpr (by linarith)
  have hZ : ∀ k : Fin K, MemLp (Z k) 2 P :=
    fun k ↦ memLp_two_multifoldSplitMSEEstimator' hK θ hd htheta_meas htheta_mem4 k
  have hY_law : HasLaw (multiAreaMultifoldFull (m := m) (K := K))
      (multiAreaSamplingMeasure θ d) P :=
    hasLaw_multiAreaMultifoldFull (by omega) θ hd
  have hce_avg : P[multifoldAvgMSEEstimator d K thetaHat1 | mY] =ᵐ[P]
      fun ω ↦ ∫ w, singleCondMSE d ε thetaHat1 (multiAreaMultifoldFull ω) w
        ∂(singleCondNoiseMeasure d ε) := by
    have havg_eq : multifoldAvgMSEEstimator d K thetaHat1 =
        fun ω ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, Z k ω := by
      ext ω
      rw [multifoldAvgMSEEstimator_apply]
    rw [havg_eq]
    have h1 : P[fun ω ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, Z k ω | mY] =ᵐ[P]
        (K : ℝ)⁻¹ • P[fun ω ↦ ∑ k : Fin K, Z k ω | mY] :=
      condExp_smul (K : ℝ)⁻¹ (fun ω ↦ ∑ k : Fin K, Z k ω) mY
    have h0 : P[fun ω ↦ ∑ k : Fin K, Z k ω | mY] =ᵐ[P] P[∑ k : Fin K, Z k | mY] :=
      condExp_congr_ae (Filter.Eventually.of_forall fun ω ↦ by simp)
    have h2 : P[fun ω ↦ ∑ k : Fin K, Z k ω | mY] =ᵐ[P] fun ω ↦ ∑ k : Fin K, P[Z k | mY] ω :=
      h0.trans ((condExp_finsetSum (s := Finset.univ)
        (fun k _ ↦ (hZ k).integrable one_le_two) mY).mono
          fun ω hω ↦ by simpa [Finset.sum_apply] using hω)
    have hall : ∀ᵐ ω ∂P, ∀ k : Fin K,
        P[Z k | mY] ω = ∫ w, singleCondMSE d ε thetaHat1 (multiAreaMultifoldFull ω) w
          ∂(singleCondNoiseMeasure d ε) :=
      ae_all_iff.mpr fun k ↦
        condExp_multifoldSplitMSEEstimator_eq_singleCondMSE hK θ hd htheta_meas htheta_mem4 k
    filter_upwards [h1, h2, hall] with ω ha hb hk
    rw [ha, Pi.smul_apply, smul_eq_mul, hb]
    simp_rw [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hK_ne]
  have hmean_meas : Measurable
      (fun y : Fin m → ℝ ↦ ∫ w, singleCondMSE d ε thetaHat1 y w ∂(singleCondNoiseMeasure d ε)) :=
    (measurable_singleCondMSE_uncurry d ε
      htheta_meas).stronglyMeasurable.integral_prod_right'.measurable
  have hirred :
      Var[P[multifoldAvgMSEEstimator d K thetaHat1 | mY]; P] =
        Var[fun y ↦ ∫ w, singleCondMSE d ε thetaHat1 y w ∂(singleCondNoiseMeasure d ε);
            multiAreaSamplingMeasure θ d] := by
    rw [variance_congr hce_avg]
    exact @variance_comp_of_hasLaw_eq _ _ MeasurableSpace.pi _ _ _ _ hY_law _ hmean_meas
  have hvar_meas : Measurable
      (fun y : Fin m → ℝ ↦ Var[singleCondMSE d ε thetaHat1 y; singleCondNoiseMeasure d ε]) := by
    have heq_v :
        (fun y : Fin m → ℝ ↦ Var[singleCondMSE d ε thetaHat1 y; singleCondNoiseMeasure d ε]) =
          fun y ↦ ∫ w₀, (singleCondMSE d ε thetaHat1 y w₀ -
            ∫ w₁, singleCondMSE d ε thetaHat1 y w₁ ∂(singleCondNoiseMeasure d ε)) ^ 2
              ∂(singleCondNoiseMeasure d ε) := by
      ext y
      exact variance_eq_integral (measurable_singleCondMSE d ε htheta_meas y).aemeasurable
    rw [heq_v]
    have hm1 : StronglyMeasurable
        (fun y : Fin m → ℝ ↦ ∫ w₁, singleCondMSE d ε thetaHat1 y w₁
          ∂(singleCondNoiseMeasure d ε)) :=
      (measurable_singleCondMSE_uncurry d ε htheta_meas).stronglyMeasurable.integral_prod_right'
    have hm2 : StronglyMeasurable
        (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦
          (singleCondMSE d ε thetaHat1 p.1 p.2 -
            ∫ w₁, singleCondMSE d ε thetaHat1 p.1 w₁ ∂(singleCondNoiseMeasure d ε)) ^ 2) :=
      ((measurable_singleCondMSE_uncurry d ε htheta_meas).stronglyMeasurable.sub
        (hm1.comp_measurable measurable_fst)).pow 2
    exact hm2.integral_prod_right'.measurable
  have hint_cv0 : Integrable (Var[Z k₀; P | mY]) P := integrable_condExp
  have hint_rep : Integrable
      (fun ω ↦ Var[repeatedCondAvgMSE d ε K thetaHat1 (multiAreaMultifoldFull ω);
        repeatedCondNoiseMeasure d ε K]) P := by
    refine (hint_cv0.const_mul (K : ℝ)⁻¹).congr ?_
    filter_upwards [condVar_multifoldSplitMSEEstimator_eq_singleCondMSE hK θ hd htheta_meas
      htheta_mem4 k₀] with ω hω
    rw [variance_repeatedCondAvgMSE (by omega : 1 ≤ K) d ε htheta_meas, hω]
  have hint_cov : Integrable
      (fun ω ↦ ((K : ℝ) - 1) / K *
        P[(Z k₀ - P[Z k₀ | mY]) * (Z k₁ - P[Z k₁ | mY]) | mY] ω) P :=
    integrable_condExp.const_mul (((K : ℝ) - 1) / K)
  have hred_int :
      ∫ ω, Var[repeatedCondAvgMSE d ε K thetaHat1 (multiAreaMultifoldFull ω);
          repeatedCondNoiseMeasure d ε K] ∂P =
        (K : ℝ)⁻¹ * ∫ y, Var[singleCondMSE d ε thetaHat1 y; singleCondNoiseMeasure d ε]
          ∂(multiAreaSamplingMeasure θ d) := by
    simp_rw [variance_repeatedCondAvgMSE (by omega : 1 ≤ K) d ε htheta_meas]
    rw [integral_const_mul]
    congr 1
    exact hY_law.integral_comp hvar_meas.aestronglyMeasurable
  rw [variance_multifoldAvgMSEEstimator_decomp hK θ hd htheta_meas htheta_mem4,
    variance_repeatedAvgMSEEstimator_eq_irreducible_add_inv_mul_reducible (by omega : 1 ≤ K)
      θ hd hε0 hε1 htheta_meas htheta_mem4,
    hirred,
    integral_congr_ae (condVar_multifoldAvgMSEEstimator_eq_repeatedCondAvgMSE_add hK θ hd
      htheta_meas htheta_mem4),
    integral_add hint_rep hint_cov, hred_int, integral_const_mul]
  ring

/-- **Equal-Budget Total Variance Comparison (Section 4, L602), Weak Form:**
If the pairwise conditional covariance across distinct multi-fold splits has non-negative
expectation (in particular, if it is almost surely non-negative), then `K`-repeat single-fold
thinning has total variance less than or equal to `K`-fold data thinning at `ε = (K - 1) / K`. -/
theorem variance_repeatedAvgMSEEstimator_le_multifoldAvgMSEEstimator {m K : ℕ} (hK : 2 ≤ K)
    (θ : Fin m → ℝ) {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta_meas : Measurable thetaHat1)
    (htheta_mem4 : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain (((K : ℝ) - 1) / K) ω) i) 4
      (multiAreaThinningMeasure θ d (((K : ℝ) - 1) / K)))
    (hcov_nonneg :
      let P := multiAreaMultifoldMeasure θ d K
      let Z := multifoldSplitMSEEstimator d K thetaHat1
      let k₀ : Fin K := ⟨0, by omega⟩
      let k₁ : Fin K := ⟨1, by omega⟩
      let mY := MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance
      0 ≤ ∫ ω, P[(Z k₀ - P[Z k₀ | mY]) * (Z k₁ - P[Z k₁ | mY]) | mY] ω ∂P) :
    let ε : ℝ := ((K : ℝ) - 1) / K
    Var[repeatedAvgMSEEstimator d ε K thetaHat1; repeatedThinningMeasure θ d ε K] ≤
      Var[multifoldAvgMSEEstimator d K thetaHat1; multiAreaMultifoldMeasure θ d K] := by
  intro ε
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hfrac_nn : 0 ≤ ((K : ℝ) - 1) / K :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ K))) hK_pos.le
  rw [variance_multifoldAvgMSEEstimator_eq_repeated_add hK θ hd htheta_meas htheta_mem4]
  linarith [mul_nonneg hfrac_nn hcov_nonneg]

/-- **Equal-Budget Total Variance Comparison (Section 4, L602), Strict Form:**
If `K ≥ 2` and the pairwise conditional covariance across distinct multi-fold splits has strictly
positive expectation (for example, when it is almost surely strictly positive), then `K`-repeat
single-fold thinning has strictly smaller total variance than `K`-fold data thinning at
`ε = (K - 1) / K`. -/
theorem variance_repeatedAvgMSEEstimator_lt_multifoldAvgMSEEstimator {m K : ℕ} (hK : 2 ≤ K)
    (θ : Fin m → ℝ) {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i)
    {thetaHat1 : (Fin m → ℝ) → Fin m → ℝ} (htheta_meas : Measurable thetaHat1)
    (htheta_mem4 : ∀ i, MemLp (fun ω ↦ thetaHat1 (multiAreaTrain (((K : ℝ) - 1) / K) ω) i) 4
      (multiAreaThinningMeasure θ d (((K : ℝ) - 1) / K)))
    (hcov_pos :
      let P := multiAreaMultifoldMeasure θ d K
      let Z := multifoldSplitMSEEstimator d K thetaHat1
      let k₀ : Fin K := ⟨0, by omega⟩
      let k₁ : Fin K := ⟨1, by omega⟩
      let mY := MeasurableSpace.comap (multiAreaMultifoldFull (m := m) (K := K)) inferInstance
      0 < ∫ ω, P[(Z k₀ - P[Z k₀ | mY]) * (Z k₁ - P[Z k₁ | mY]) | mY] ω ∂P) :
    let ε : ℝ := ((K : ℝ) - 1) / K
    Var[repeatedAvgMSEEstimator d ε K thetaHat1; repeatedThinningMeasure θ d ε K] <
      Var[multifoldAvgMSEEstimator d K thetaHat1; multiAreaMultifoldMeasure θ d K] := by
  intro ε
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hfrac_pos : 0 < ((K : ℝ) - 1) / K :=
    div_pos (sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))) hK_pos
  rw [variance_multifoldAvgMSEEstimator_eq_repeated_add hK θ hd htheta_meas htheta_mem4]
  linarith [mul_pos hfrac_pos hcov_pos]

end EqualBudgetBridge

end Papers.arxiv_2604_04141
