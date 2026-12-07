module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afrah Al-Harby, Ezzedine Mliki, "Exact
   finite-sample inference for multi-mixed fractional Brownian motion with drift",
   arXiv:2609.16976v1, https://arxiv.org/abs/2609.16976v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16976.Nondegeneracy

import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Increment Process Stationarity, Non-Self-Similarity, and Exact Log-Likelihood

Gaussianity, stationary increments, Toeplitz increment covariance, non-self-similarity,
parametric multivariate Gaussian observation law, and exact Gaussian log-likelihood for the
drifted multi-mixed fractional Brownian motion (`arXiv:2609.16976`).

## Main declarations

* `Papers.arxiv_2609_16976.mmfbmProcess_measurable`, `mmfbmProcess_isGaussianProcess`,
  `mmfbmProcess_integral_eval`, `mmfbmProcess_eval_zero_ae_eq_zero`,
  `mmfbmProcess_covariance_eval`, `mmfbmProcess_variance_eval`,
  `mmfbmProcess_hasStationaryIncrements`, `cov_gridIncr_mmfbmProcess`: increment and process
  properties of `U(t) = ∑ r, B^{H_r}(t)`.
* `Papers.arxiv_2609_16976.not_selfSimilar_mmfbmProcess`: `U` is not self-similar when the
  Hurst parameters are not all equal.
* `Papers.arxiv_2609_16976.hasLaw_gridSampleLp_modelLaw`,
  `logLik_eq_log_multivariateGaussianPDFReal`: observation vector law and exact log-likelihood.

## Source correspondence

* Lemma 2.4 (`manuscript.tex:312`): `mmfbmProcess_isGaussianProcess`,
  `mmfbmProcess_integral_eval`, `mmfbmProcess_covariance_eval`,
  `mmfbmProcess_hasStationaryIncrements`, `cov_gridIncr_mmfbmProcess`.
* Remark 2.5 (`manuscript.tex:360`): `not_selfSimilar_mmfbmProcess`.
* Theorem 2.6 (`manuscript.tex:370`): `hasLaw_gridSampleLp_modelLaw`,
  `logLik_eq_log_multivariateGaussianPDFReal`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2609_16976

section ProcessAndLogLik

/-- The superposition `U` is a measurable process (`manuscript.tex:273`). -/
theorem mmfbmProcess_measurable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {H : Fin m → ℝ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) (t : ℝ≥0) :
    Measurable (mmfbmProcess B t) := by
  rw [mmfbmProcess_def]
  exact Finset.measurable_sum _ fun r _ ↦ hB.measurable r t

/-- **Lemma 2.4 (Gaussianity)**: `U` is a Gaussian process on `(Ω, P)`. -/
theorem mmfbmProcess_isGaussianProcess {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {H : Fin m → ℝ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hm : 0 < m) (hB : IsMultiMixedFbmFamily H B P) :
    IsGaussianProcess (mmfbmProcess B) P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure hm
  refine ⟨fun I ↦ ?_⟩
  rw [show (fun ω ↦ I.restrict (mmfbmProcess B · ω)) =
      fun ω ↦ ∑ r : Fin m, I.restrict (B r · ω) from funext fun ω ↦ by
    ext i; simp [Finset.restrict_def, mmfbmProcess_apply]]
  have hgauss : ∀ r : Fin m, HasGaussianLaw (fun ω ↦ I.restrict (B r · ω)) P := fun r ↦
    (hB.isFbm r).isGaussianProcess.hasGaussianLaw I
  have hind : iIndepFun (fun r ω ↦ I.restrict (B r · ω)) P :=
    hB.indep.comp (fun _ f ↦ I.restrict f) (fun _ ↦ Finset.measurable_restrict I)
  exact hind.hasGaussianLaw_fun_sum hgauss

/-- **Lemma 2.4 (Zero mean)**: `E[U(t)] = 0` for all `t ≥ 0`. -/
theorem mmfbmProcess_integral_eval {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {H : Fin m → ℝ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) (t : ℝ≥0) :
    ∫ ω, mmfbmProcess B t ω ∂P = 0 := by
  simp_rw [mmfbmProcess_apply]
  have hint : ∀ r ∈ (Finset.univ : Finset (Fin m)), Integrable (B r t) P := fun r _ ↦
    (hB.isFbm r).integrable_eval t
  rw [integral_finsetSum _ hint]
  exact Finset.sum_eq_zero fun r _ ↦ (hB.isFbm r).integral_eval t

/-- **Lemma 2.4 (`U(0) = 0` a.s.)**: under `H_r > 0`, `U(0) = 0` `P`-almost surely. -/
theorem mmfbmProcess_eval_zero_ae_eq_zero {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {H : Fin m → ℝ} (hH : ∀ r, 0 < H r) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) :
    ∀ᵐ ω ∂P, mmfbmProcess B 0 ω = 0 := by
  have hall : ∀ᵐ ω ∂P, ∀ r : Fin m, B r 0 ω = 0 :=
    ae_all_iff.mpr fun r ↦ (hB.isFbm r).eval_zero_ae_eq_zero (hH r)
  filter_upwards [hall] with ω hω
  simp [mmfbmProcess_apply, hω]

/-- **Lemma 2.4 (Covariance Eq. (2.3))**: `cov[U(s), U(t)] = ∑ r, fbmCov (H r) s t`. -/
theorem mmfbmProcess_covariance_eval {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {H : Fin m → ℝ} {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) (s t : ℝ≥0) :
    cov[mmfbmProcess B s, mmfbmProcess B t; P] = mmfbmCovKernel H s t := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hzs : mmfbmProcess B s = 0 := funext fun _ ↦ by simp [mmfbmProcess_apply]
    have hzt : mmfbmProcess B t = 0 := funext fun _ ↦ by simp [mmfbmProcess_apply]
    rw [hzs, hzt, covariance_zero_left, mmfbmCovKernel_def]
    simp
  · have : IsProbabilityMeasure P := hB.isProbabilityMeasure hm_pos
    rw [mmfbmCovKernel_def,
      show mmfbmProcess B s = fun ω ↦ ∑ r : Fin m, B r s ω from
        funext (mmfbmProcess_apply B s),
      show mmfbmProcess B t = fun ω ↦ ∑ r : Fin m, B r t ω from
        funext (mmfbmProcess_apply B t)]
    have hmem (u : ℝ≥0) (r : Fin m) : MemLp (B r u) 2 P :=
      ((hB.isFbm r).isGaussianProcess.hasGaussianLaw_eval u).memLp_two
    rw [covariance_fun_sum_fun_sum (hmem s) (hmem t)]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.sum_eq_single r₁]
    · exact (hB.isFbm r₁).covariance_eval s t
    · intro r₂ _ hr
      have hind : IndepFun (B r₁ s) (B r₂ t) P :=
        (hB.indep.indepFun hr.symm).comp (measurable_pi_apply s) (measurable_pi_apply t)
      exact hind.covariance_eq_zero (hmem s r₁) (hmem t r₂)
    · simp

/-- **Lemma 2.4 (Variance)**: `Var[U(t)] = ∑ r, t^(2 H_r)` for `H_r ≠ 0`. -/
theorem mmfbmProcess_variance_eval {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {H : Fin m → ℝ} (hH : ∀ r, H r ≠ 0) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) (t : ℝ≥0) :
    Var[mmfbmProcess B t; P] = ∑ r : Fin m, (t : ℝ) ^ (2 * H r) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hz : mmfbmProcess B t = 0 := funext fun _ ↦ by simp [mmfbmProcess_apply]
    rw [hz, variance_zero]
    simp
  · have : IsProbabilityMeasure P := hB.isProbabilityMeasure hm_pos
    rw [← covariance_self (mmfbmProcess_measurable hB t).aemeasurable,
      mmfbmProcess_covariance_eval hB t t, mmfbmCovKernel_def]
    exact Finset.sum_congr rfl fun r _ ↦ fbmCov_self (hH r) t

/-- **Lemma 2.4 (Stationary increments)**: `{U(t+s) - U(s), t ≥ 0} =^d {U(t), t ≥ 0}`
as path-space distributions on `ℝ≥0 → ℝ`. -/
theorem mmfbmProcess_hasStationaryIncrements {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (hm : 0 < m) {H : Fin m → ℝ} (hH : IsValidHurstVector H)
    {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsMultiMixedFbmFamily H B P) (s : ℝ≥0) :
    P.map (fun ω t ↦ mmfbmProcess B (t + s) ω - mmfbmProcess B s ω) =
      P.map (fun ω t ↦ mmfbmProcess B t ω) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure hm
  let U := mmfbmProcess B
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ U (t + s) ω - U s ω
  have hU_meas : ∀ t, Measurable (U t) := mmfbmProcess_measurable hB
  have hY_meas : ∀ t, Measurable (Y t) := fun t ↦ (hU_meas (t + s)).sub (hU_meas s)
  have hU_gp : IsGaussianProcess U P := mmfbmProcess_isGaussianProcess hm hB
  have hY_gp : IsGaussianProcess Y P := by
    have hY_eq : Y = fun t ω ↦ U (s + t) ω - U s ω := by
      ext t ω; simp only [Y, add_comm t s]
    rw [hY_eq]
    exact hU_gp.shift s
  have hU_mean : ∀ t, ∫ ω, U t ω ∂P = 0 := mmfbmProcess_integral_eval hB
  have hU_int (t : ℝ≥0) : Integrable (U t) P := (hU_gp.hasGaussianLaw_eval t).integrable
  have hY_mean : ∀ t, ∫ ω, Y t ω ∂P = 0 := fun t ↦ by
    change ∫ ω, (U (t + s) ω - U s ω) ∂P = 0
    rw [integral_sub (hU_int (t + s)) (hU_int s), hU_mean (t + s), hU_mean s, sub_self]
  have hU_mem (t : ℝ≥0) : MemLp (U t) 2 P := (hU_gp.hasGaussianLaw_eval t).memLp_two
  have hY_cov (u v : ℝ≥0) : cov[Y u, Y v; P] = mmfbmCovKernel H u v := by
    change cov[fun ω ↦ U (u + s) ω - U s ω, fun ω ↦ U (v + s) ω - U s ω; P] = _
    have hVs : MemLp (fun ω ↦ U (v + s) ω - U s ω) 2 P := (hU_mem (v + s)).sub (hU_mem s)
    rw [covariance_fun_sub_left (hU_mem (u + s)) (hU_mem s) hVs,
      covariance_fun_sub_right (hU_mem (u + s)) (hU_mem (v + s)) (hU_mem s),
      covariance_fun_sub_right (hU_mem s) (hU_mem (v + s)) (hU_mem s)]
    simp only [U, mmfbmProcess_covariance_eval hB, mmfbmCovKernel_def]
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hdiff_abs : |((v + s : ℝ≥0) : ℝ) - ((u + s : ℝ≥0) : ℝ)| = |(v : ℝ) - (u : ℝ)| := by
      simp only [NNReal.coe_add]; congr 1; ring
    have hu_abs : |((s : ℝ≥0) : ℝ) - ((u + s : ℝ≥0) : ℝ)| = (u : ℝ) := by
      simp only [NNReal.coe_add, show (s : ℝ) - ((u : ℝ) + (s : ℝ)) = -(u : ℝ) by ring, abs_neg,
        abs_of_nonneg u.coe_nonneg]
    have hv_abs : |((v + s : ℝ≥0) : ℝ) - ((s : ℝ≥0) : ℝ)| = (v : ℝ) := by
      simp only [NNReal.coe_add, add_sub_cancel_right, abs_of_nonneg v.coe_nonneg]
    simp only [fbmCov_apply, hdiff_abs, hu_abs, hv_abs, sub_self, abs_zero,
      Real.zero_rpow (mul_ne_zero two_ne_zero (isValidHurstVector_iff.mp hH r).1.ne')]
    ring
  obtain ⟨_, heq1⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess hY_meas hY_gp hY_mean hY_cov
  obtain ⟨_, heq2⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess hU_meas hU_gp hU_mean
    (mmfbmProcess_covariance_eval hB)
  rw [heq1, heq2]

/-- **Lemma 2.4 (Increment covariance)**: `cov[Δ_i, Δ_j] = C_N(i, j)` (Eq. (2.4)). -/
theorem cov_gridIncr_mmfbmProcess {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (hm : 0 < m) {H : Fin m → ℝ} (hH : ∀ r, 0 < H r)
    {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsMultiMixedFbmFamily H B P)
    {h : ℝ} (hh : 0 ≤ h) (N : ℕ) (i j : Fin N) :
    cov[fun ω ↦ gridIncr h N (mmfbmProcess B) ω i,
        fun ω ↦ gridIncr h N (mmfbmProcess B) ω j; P] =
      incrCovMatrix h H N i j := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure hm
  have hU_gp : IsGaussianProcess (mmfbmProcess B) P := mmfbmProcess_isGaussianProcess hm hB
  have hmem (t : ℝ≥0) : MemLp (mmfbmProcess B t) 2 P :=
    (hU_gp.hasGaussianLaw_eval t).memLp_two
  let a := obsTimeNN h (i.1 + 1)
  let a' := obsTimeNN h i.1
  let b := obsTimeNN h (j.1 + 1)
  let b' := obsTimeNN h j.1
  simp_rw [gridIncr_apply]
  change cov[fun ω ↦ mmfbmProcess B a ω - mmfbmProcess B a' ω,
      fun ω ↦ mmfbmProcess B b ω - mmfbmProcess B b' ω; P] = _
  have hmem_diff : MemLp (fun ω ↦ mmfbmProcess B b ω - mmfbmProcess B b' ω) 2 P :=
    (hmem b).sub (hmem b')
  rw [covariance_fun_sub_left (hmem a) (hmem a') hmem_diff,
    covariance_fun_sub_right (hmem a) (hmem b) (hmem b'),
    covariance_fun_sub_right (hmem a') (hmem b) (hmem b')]
  simp_rw [mmfbmProcess_covariance_eval hB, mmfbmCovKernel_def]
  have hinv := incrCovMatrix_eq_firstDiff_mul_mmfbmCov hh hH N
  rw [hinv, Matrix.mul_apply]
  have hdiff_row (u v : Fin N) :
      (firstDiffMatrix N * mmfbmCovMatrix h H N) u v =
        ∑ r : Fin m, (fbmCov (H r) (obsTimeNN h (u.1 + 1)) (obsTimeNN h (v.1 + 1)) -
          fbmCov (H r) (obsTimeNN h u.1) (obsTimeNN h (v.1 + 1))) := by
    rw [Matrix.mul_apply]
    have hterm (k : Fin N) :
        firstDiffMatrix N u k * mmfbmCovMatrix h H N k v =
          (if u = k then mmfbmCovMatrix h H N u v else 0) +
            (if u.1 = k.1 + 1 then -mmfbmCovMatrix h H N k v else 0) := by
      simp only [firstDiffMatrix_apply]
      by_cases huk : u = k
      · subst huk; simp
      · by_cases hpred : u.1 = k.1 + 1
        · simp [huk, hpred]
        · simp [huk, hpred]
    simp_rw [hterm, Finset.sum_add_distrib]
    have h1 : (∑ k : Fin N, if u = k then mmfbmCovMatrix h H N u v else 0) =
        mmfbmCovMatrix h H N u v := by
      rw [Finset.sum_eq_single u (fun k _ hk ↦ by simp [hk.symm]) (by simp)]; simp
    rw [h1, mmfbmCovMatrix_apply]
    simp_rw [singleFbmCovMatrix_eq_fbmCov hh]
    by_cases hu0 : u.1 = 0
    · have h2 : (∑ k : Fin N, if u.1 = k.1 + 1 then -mmfbmCovMatrix h H N k v else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [hu0]
      rw [h2, add_zero]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [hu0, fbmCov_zero_left (hH r).ne']
    · obtain ⟨p, hp⟩ : ∃ p : Fin N, u.1 = p.1 + 1 := ⟨⟨u.1 - 1, by omega⟩, by simp; omega⟩
      have h2 : (∑ k : Fin N, if u.1 = k.1 + 1 then -mmfbmCovMatrix h H N k v else 0) =
          -mmfbmCovMatrix h H N p v := by
        rw [Finset.sum_eq_single p]
        · simp [hp]
        · intro k _ hkp; rw [ite_eq_right_iff.mpr (fun heq ↦ absurd (Fin.ext (by omega)) hkp)]
        · simp
      rw [h2, mmfbmCovMatrix_apply]
      simp_rw [singleFbmCovMatrix_eq_fbmCov hh]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [hp, sub_eq_add_neg]
  have hdiff_col (k : Fin N) :
      (firstDiffMatrix N * mmfbmCovMatrix h H N) i k * (firstDiffMatrix N)ᵀ k j =
        (if j = k then (firstDiffMatrix N * mmfbmCovMatrix h H N) i j else 0) +
          (if j.1 = k.1 + 1 then -(firstDiffMatrix N * mmfbmCovMatrix h H N) i k else 0) := by
    rw [Matrix.transpose_apply, firstDiffMatrix_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · by_cases hpred : j.1 = k.1 + 1
      · simp [hjk, hpred]
      · simp [hjk, hpred]
  simp_rw [hdiff_col, Finset.sum_add_distrib]
  have hR1 : (∑ k : Fin N, if j = k then (firstDiffMatrix N * mmfbmCovMatrix h H N) i j else 0) =
      (firstDiffMatrix N * mmfbmCovMatrix h H N) i j := by
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk.symm]) (by simp)]; simp
  rw [hR1, hdiff_row i j]
  by_cases hj0 : j.1 = 0
  · have hR2 : (∑ k : Fin N,
        if j.1 = k.1 + 1 then -(firstDiffMatrix N * mmfbmCovMatrix h H N) i k else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [hj0]
    rw [hR2, add_zero]
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [a, a', b, b', hj0, fbmCov_zero_right (hH r).ne']
  · obtain ⟨q, hq⟩ : ∃ q : Fin N, j.1 = q.1 + 1 := ⟨⟨j.1 - 1, by omega⟩, by simp; omega⟩
    have hR2 : (∑ k : Fin N,
        if j.1 = k.1 + 1 then -(firstDiffMatrix N * mmfbmCovMatrix h H N) i k else 0) =
        -(firstDiffMatrix N * mmfbmCovMatrix h H N) i q := by
      rw [Finset.sum_eq_single q]
      · simp [hq]
      · intro k _ hkq; rw [ite_eq_right_iff.mpr (fun heq ↦ absurd (Fin.ext (by omega)) hkq)]
      · simp
    rw [hR2, hdiff_row i q]
    simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [a, a', b, b', hq]; ring

/-- **Remark 2.5**: When the Hurst parameters are not all equal (`∃ r₁ r₂, H r₁ ≠ H r₂`),
`Var[U(t)] = ∑ r, t^(2 H_r)` is not of the single-exponent power-law form `c * t^γ`. -/
theorem not_selfSimilar_mmfbmProcess {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {H : Fin m → ℝ} (hH : ∀ r, 0 < H r) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) (hdiff : ∃ r₁ r₂ : Fin m, H r₁ ≠ H r₂) :
    ¬ ∃ (c γ : ℝ), ∀ t : ℝ≥0, 0 < t → Var[mmfbmProcess B t; P] = c * (t : ℝ) ^ γ := by
  rintro ⟨c, γ, hpow⟩
  have hm : 0 < m := by obtain ⟨r₁, _⟩ := hdiff; exact Nat.lt_of_le_of_lt (Nat.zero_le _) r₁.isLt
  have h1 := hpow 1 zero_lt_one
  have h2 := hpow 2 zero_lt_two
  have h4 := hpow 4 (by norm_num)
  have hne0 : ∀ r, H r ≠ 0 := fun r ↦ (hH r).ne'
  rw [mmfbmProcess_variance_eval hne0 hB 1] at h1
  rw [mmfbmProcess_variance_eval hne0 hB 2] at h2
  rw [mmfbmProcess_variance_eval hne0 hB 4] at h4
  simp only [NNReal.coe_one, Real.one_rpow, mul_one, NNReal.coe_ofNat] at h1 h2 h4
  have hc : c = (m : ℝ) := by simpa using h1.symm
  have h2_sq_eq : (∑ r : Fin m, (2 : ℝ) ^ (2 * H r)) ^ 2 =
      (m : ℝ) * ∑ r : Fin m, (4 : ℝ) ^ (2 * H r) := by
    rw [h2, h4, hc]
    have h4pow : (4 : ℝ) ^ γ = ((2 : ℝ) ^ γ) ^ 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul zero_le_two, mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]
    rw [h4pow]; ring
  have h4_eq : ∀ r : Fin m, (4 : ℝ) ^ (2 * H r) = ((2 : ℝ) ^ (2 * H r)) ^ 2 := fun r ↦ by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two, mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]
  simp_rw [h4_eq] at h2_sq_eq
  obtain ⟨r₁, r₂, hr12⟩ := hdiff
  let f : Fin m → ℝ := fun r ↦ (2 : ℝ) ^ (2 * H r)
  have hgap :
      (m : ℝ) * ∑ r : Fin m, f r ^ 2 - (∑ r : Fin m, f r) ^ 2 =
        (1 / 2 : ℝ) * ∑ r : Fin m, ∑ s : Fin m, (f r - f s) ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hpos_sum : 0 < ∑ r : Fin m, ∑ s : Fin m, (f r - f s) ^ 2 := by
    have hterm : 0 < (f r₁ - f r₂) ^ 2 := by
      refine sq_pos_of_ne_zero (sub_ne_zero.mpr fun heq ↦ hr12 ?_)
      have hinj : Function.Injective (fun x : ℝ ↦ (2 : ℝ) ^ (2 * x)) := fun x y hxy ↦ by
        have h := StrictMono.injective (Real.strictMono_rpow_of_base_gt_one
          (by norm_num : (1 : ℝ) < 2)) hxy
        linarith
      exact hinj heq
    have hle1 : (f r₁ - f r₂) ^ 2 ≤ ∑ s : Fin m, (f r₁ - f s) ^ 2 :=
      Finset.single_le_sum (f := fun s ↦ (f r₁ - f s) ^ 2) (fun s _ ↦ sq_nonneg _)
        (Finset.mem_univ r₂)
    have hle2 : ∑ s : Fin m, (f r₁ - f s) ^ 2 ≤
        ∑ r : Fin m, ∑ s : Fin m, (f r - f s) ^ 2 :=
      Finset.single_le_sum (f := fun r ↦ ∑ s : Fin m, (f r - f s) ^ 2)
        (fun r _ ↦ Finset.sum_nonneg fun s _ ↦ sq_nonneg _) (Finset.mem_univ r₁)
    exact hterm.trans_le (hle1.trans hle2)
  linarith

/-- Equation (2.2): the observation vector `Z` has law `modelLaw h H N θ α = N(θ T, α² Γ_H)`. -/
theorem hasLaw_gridSampleLp_modelLaw {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (hm : 0 < m) {H : Fin m → ℝ} (hH : IsValidHurstVector H)
    {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hB : IsMultiMixedFbmFamily H B P)
    {h : ℝ} (hh : 0 ≤ h) (N : ℕ) (θ α : ℝ) :
    HasLaw (gridSampleLp h N (driftedMmfbmProcess θ α B)) (modelLaw h H N θ α) P := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure hm
  have hU_gp : IsGaussianProcess (mmfbmProcess B) P := mmfbmProcess_isGaussianProcess hm hB
  let U_vec : Ω → EuclideanSpace ℝ (Fin N) := gridSampleLp h N (mmfbmProcess B)
  have hU_meas : Measurable U_vec := by
    change Measurable (gridSampleLp h N (mmfbmProcess B))
    rw [gridSampleLp_def, gridSample_def]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun i ↦ mmfbmProcess_measurable hB _)
  have hU_gauss : HasGaussianLaw U_vec P := by
    let I : Finset ℝ≥0 := Finset.univ.image fun i : Fin N ↦ obsTimeNN h (i.1 + 1)
    let L₀ : (I → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
      { toFun := fun x i ↦ x ⟨obsTimeNN h (i.1 + 1), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let L : (I → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.toContinuousLinearMap.comp
        L₀.toContinuousLinearMap
    have hcomp : U_vec = L ∘ (fun ω ↦ I.restrict (mmfbmProcess B · ω)) := by
      ext ω i; simp [U_vec, L, L₀, gridSampleLp_apply, Finset.restrict_def]
    rw [hcomp]
    exact (hU_gp.hasGaussianLaw I).map L
  have hZ_eq : gridSampleLp h N (driftedMmfbmProcess θ α B) =
      fun ω ↦ θ • obsTimeLp h N + α • U_vec ω := by
    ext ω i
    simp [U_vec, driftedMmfbmProcess_apply, coe_obsTimeNN hh]
  have hZ_meas : Measurable (gridSampleLp h N (driftedMmfbmProcess θ α B)) := by
    rw [hZ_eq]; exact measurable_const.add (hU_meas.const_smul α)
  have hZ_gauss : HasGaussianLaw (gridSampleLp h N (driftedMmfbmProcess θ α B)) P := by
    let T_aff : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      α • ContinuousLinearMap.id ℝ _
    have h1 : HasGaussianLaw (fun ω ↦ T_aff (U_vec ω)) P := hU_gauss.map T_aff
    have hY_meas : Measurable (fun ω ↦ T_aff (U_vec ω)) :=
      T_aff.continuous.measurable.comp hU_meas
    have hc_eq : (fun ω ↦ θ • obsTimeLp h N + α • U_vec ω) =
        fun ω ↦ θ • obsTimeLp h N + T_aff (U_vec ω) := by
      ext ω i; simp [T_aff]
    rw [hZ_eq, hc_eq]
    have hc_meas : Measurable (fun ω ↦ θ • obsTimeLp h N + T_aff (U_vec ω)) :=
      measurable_const.add hY_meas
    refine (hasGaussianLaw_iff_charFunDual_map_eq hc_meas.aemeasurable).mpr fun L ↦ ?_
    rw [charFunDual_apply, integral_map hc_meas.aemeasurable (by fun_prop)]
    have hL1 : charFunDual (P.map (fun ω ↦ T_aff (U_vec ω))) L =
        Complex.exp ((∫ ω, L (T_aff (U_vec ω)) ∂P : ℝ) * Complex.I -
          (Var[fun ω ↦ L (T_aff (U_vec ω)); P] : ℂ) / 2) := h1.charFunDual_map_eq_fun L
    rw [charFunDual_apply, integral_map hY_meas.aemeasurable (by fun_prop)] at hL1
    have hadd : (fun ω ↦ Complex.exp ((L (θ • obsTimeLp h N + T_aff (U_vec ω)) : ℂ) *
        Complex.I)) = fun ω ↦ Complex.exp ((L (θ • obsTimeLp h N) : ℂ) * Complex.I) *
        Complex.exp ((L (T_aff (U_vec ω)) : ℂ) * Complex.I) := by
      ext ω
      rw [map_add, Complex.ofReal_add, add_mul, Complex.exp_add]
    have hmean : (∫ ω, L (θ • obsTimeLp h N + T_aff (U_vec ω)) ∂P) =
        L (θ • obsTimeLp h N) + ∫ ω, L (T_aff (U_vec ω)) ∂P := by
      have hL_int : Integrable (fun ω ↦ L (T_aff (U_vec ω))) P :=
        L.integrable_comp h1.integrable
      simp_rw [map_add]
      rw [integral_add (integrable_const _) hL_int, integral_const, probReal_univ, one_smul]
    have hvar : Var[fun ω ↦ L (θ • obsTimeLp h N + T_aff (U_vec ω)); P] =
        Var[fun ω ↦ L (T_aff (U_vec ω)); P] := by
      simp_rw [map_add]
      exact variance_const_add (L.continuous.measurable.comp hY_meas).aestronglyMeasurable _
    rw [hadd, integral_const_mul, hL1, ← Complex.exp_add]
    change Complex.exp ((L (θ • obsTimeLp h N) : ℂ) * Complex.I +
        ((↑(∫ ω, L (T_aff (U_vec ω)) ∂P) : ℂ) * Complex.I -
          (↑Var[fun ω ↦ L (T_aff (U_vec ω)); P] : ℂ) / 2)) =
      Complex.exp ((↑(∫ ω, L (θ • obsTimeLp h N + T_aff (U_vec ω)) ∂P) : ℂ) * Complex.I -
        (↑Var[fun ω ↦ L (θ • obsTimeLp h N + T_aff (U_vec ω)); P] : ℂ) / 2)
    rw [hmean, hvar]
    congr 1
    push_cast
    ring
  refine ⟨hZ_meas.aemeasurable, ?_⟩
  rw [modelLaw_def]
  have : IsGaussian (P.map (gridSampleLp h N (driftedMmfbmProcess θ α B))) :=
    hZ_gauss.isGaussian_map
  apply IsGaussian.ext
  · simp only [id_eq]
    rw [integral_map hZ_meas.aemeasurable (by fun_prop), integral_id_multivariateGaussian, hZ_eq]
    have hU_int : Integrable U_vec P := hU_gauss.integrable
    have hU_smul : Integrable (fun ω ↦ α • U_vec ω) P := hU_int.smul α
    rw [integral_add (integrable_const _) hU_smul, integral_const, probReal_univ,
      one_smul, integral_smul]
    have hU0 : ∫ ω, U_vec ω ∂P = 0 := by
      ext i
      let ev : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).toContinuousLinearMap
      change ev (∫ ω, U_vec ω ∂P) = 0
      rw [← ev.integral_comp_comm hU_int,
        show (fun x ↦ ev (U_vec x)) = mmfbmProcess B (obsTimeNN h (i.1 + 1)) from
          funext fun ω ↦ by simp [ev, U_vec]]
      exact mmfbmProcess_integral_eval hB _
    simp [hU0]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
      fun i j ↦ ?_
    have hH_mem := isValidHurstVector_iff.mp hH
    have hcov_psd : (α ^ 2 • mmfbmCovMatrix h H N).PosSemidef := by
      have hpos : (mmfbmCovMatrix h H N).PosSemidef := by
        rw [mmfbmCovMatrix_def]
        refine Finset.sum_induction _ (fun (M : Matrix (Fin N) (Fin N) ℝ) ↦ M.PosSemidef)
          (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun r _ ↦ ?_
        have hM := ((isCovarianceKernel_fbmCov (hH_mem r).1 (hH_mem r).2.le).comp
          (fun k : Fin N ↦ obsTimeNN h (k.1 + 1)) Finset.univ).submatrix
          (fun k : Fin N ↦ (⟨k, Finset.mem_univ k⟩ : (Finset.univ : Finset (Fin N))))
        have heq : singleFbmCovMatrix h (H r) N =
            (Matrix.of fun (a b : (Finset.univ : Finset (Fin N))) ↦
              fbmCov (H r) (obsTimeNN h (a.1.1 + 1))
                (obsTimeNN h (b.1.1 + 1))).submatrix
              (fun k : Fin N ↦ ⟨k, Finset.mem_univ k⟩)
              (fun k : Fin N ↦ ⟨k, Finset.mem_univ k⟩) := by
          ext a b
          rw [singleFbmCovMatrix_eq_fbmCov hh]
          rfl
        rw [heq]
        exact hM
      exact hpos.smul (sq_nonneg α)
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hcov_psd,
      covariance_map (by fun_prop) (by fun_prop) hZ_meas.aemeasurable]
    have hproj (k : Fin N) :
        (fun x : EuclideanSpace ℝ (Fin N) ↦
            ⟪(EuclideanSpace.basisFun (Fin N) ℝ).toBasis k, x⟫) ∘
          gridSampleLp h N (driftedMmfbmProcess θ α B) =
        fun ω ↦ θ * obsTime h (k.1 + 1) + α * mmfbmProcess B (obsTimeNN h (k.1 + 1)) ω := by
      ext ω
      simp [PiLp.inner_apply, driftedMmfbmProcess_apply, coe_obsTimeNN hh]
    rw [hproj i, hproj j]
    have hU_mem (k : Fin N) : MemLp (mmfbmProcess B (obsTimeNN h (k.1 + 1))) 2 P :=
      (hU_gp.hasGaussianLaw_eval _).memLp_two
    rw [covariance_const_add_left ((hU_mem i).const_mul α |>.integrable one_le_two),
      covariance_const_add_right ((hU_mem j).const_mul α |>.integrable one_le_two),
      covariance_const_mul_left, covariance_const_mul_right, mmfbmProcess_covariance_eval hB]
    have hbi (k : Fin N) :
        ((EuclideanSpace.basisFun (Fin N) ℝ).toBasis k).ofLp = Pi.single k 1 := by
      ext a; simp [Pi.single_apply, eq_comm]
    rw [hbi i, hbi j, Matrix.mulVec_single, single_dotProduct]
    simp only [op_smul_eq_smul, one_smul, Matrix.col_apply, Matrix.smul_apply, smul_eq_mul,
      mmfbmCovKernel_def, mmfbmCovMatrix_apply]
    simp_rw [singleFbmCovMatrix_eq_fbmCov hh]
    ring

/-- **Theorem 2.6 (Eq. (2.5))**: under `h > 0`, `m > 0`, `H_r ∈ (0, 1)`, `N ≥ 1`, and
`α > 0`, `logLik h H N z θ (α^2)` equals `log (multivariateGaussianPDFReal (θ T) (α^2 Γ_H) z)`. -/
theorem logLik_eq_log_multivariateGaussianPDFReal {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) (z : EuclideanSpace ℝ (Fin N))
    (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    logLik h H N z.ofLp θ (α ^ 2) =
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal (θ • obsTimeLp h N)
        (α ^ 2 • mmfbmCovMatrix h H N) z) := by
  have hΓ_posDef : (mmfbmCovMatrix h H N).PosDef := posDef_mmfbmCovMatrix hh hm hH N
  have hΓ_det_pos : 0 < (mmfbmCovMatrix h H N).det := hΓ_posDef.det_pos
  have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα
  have hdet_eq : (α ^ 2 • mmfbmCovMatrix h H N).det =
      (α ^ 2) ^ N * (mmfbmCovMatrix h H N).det := by
    simp [Fintype.card_fin]
  have hinv_eq : (α ^ 2 • mmfbmCovMatrix h H N)⁻¹ = (α ^ 2)⁻¹ • (mmfbmCovMatrix h H N)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hα2_pos.ne', one_smul,
      Matrix.nonsing_inv_mul _ hΓ_det_pos.ne'.isUnit]
  have hinner_eq :
      ⟪z - θ • obsTimeLp h N,
          (α ^ 2 • mmfbmCovMatrix h H N)⁻¹.toEuclideanLin (z - θ • obsTimeLp h N)⟫ =
        (α ^ 2)⁻¹ * quadResidual h H N z.ofLp θ := by
    have hlin (M : Matrix (Fin N) (Fin N) ℝ) (v : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
        M.toEuclideanLin v i = ∑ j, M i j * v j := by
      rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.toEuclideanCLM_apply_apply]
    have hpt (j : Fin N) : (z - θ • obsTimeLp h N) j = z.ofLp j - θ * obsTimeVec h N j := by
      simp
    rw [hinv_eq, PiLp.inner_apply, quadResidual_def]
    simp_rw [RCLike.inner_apply, conj_trivial, hlin, hpt]
    simp only [Matrix.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Pi.sub_apply,
      Pi.smul_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin]
  have hp1 : 0 < (2 * Real.pi) ^ (-(N : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hp2 : 0 < ((α ^ 2 • mmfbmCovMatrix h H N).det) ^ (-(1 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by rw [hdet_eq]; positivity) _
  have hp3 : 0 < Real.exp (-⟪z - θ • obsTimeLp h N,
      (α ^ 2 • mmfbmCovMatrix h H N)⁻¹.toEuclideanLin (z - θ • obsTimeLp h N)⟫ / 2) :=
    Real.exp_pos _
  rw [Real.log_mul (mul_pos hp1 hp2).ne' hp3.ne', Real.log_mul hp1.ne' hp2.ne',
    Real.log_exp, Real.log_rpow (by positivity), Real.log_rpow (by rw [hdet_eq]; positivity),
    hdet_eq, Real.log_mul (pow_pos hα2_pos N).ne' hΓ_det_pos.ne', Real.log_pow, hinner_eq,
    logLik_def]
  ring

end ProcessAndLogLik

end Papers.arxiv_2609_16976
