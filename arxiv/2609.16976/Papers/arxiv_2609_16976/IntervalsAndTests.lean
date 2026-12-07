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

public import PaperLib.Probability.Decision.NeymanPearson
public import PaperLib.Statistics.HypothesisTesting.Basic
public import PaperLib.Statistics.LinearModel.StudentTCritical
public import Papers.arxiv_2609_16976.FiniteSample

import PaperLib.Statistics.Asymptotic.SalicruTest
import PaperLib.Statistics.HypothesisTesting.StudentT
import TauCeti.Probability.Distributions.StudentT.ChiSquared

/-!
# Exact Confidence Intervals, Toeplitz Reduction, and Exact Hypothesis Tests

Exact `(1 - β)` confidence intervals for `α²` and `θ`, exact Student-`t` pivot, Toeplitz increment
reduction of the studentized half-width, and exact size `β` of the two-sided `t`-test and chi-square
variance test (`arXiv:2609.16976`).

## Main declarations

* `Papers.arxiv_2609_16976.measureReal_alphaSq_mem_confInterval_modelLaw`,
  `measureReal_alphaSq_mem_confInterval`: exact `(1 - β)` chi-square confidence interval for `α²`
  (Corollary 3.12, Equation (3.11)).
* `Papers.arxiv_2609_16976.hasLaw_studentPivot_modelLaw`, `hasLaw_studentPivot`,
  `measureReal_theta_mem_abs_confInterval_modelLaw`, `measureReal_theta_mem_abs_confInterval`,
  `measureReal_theta_mem_pivotalConfInterval`: exact `t_{N-1}` pivot and `(1 - β)` confidence
  interval for `θ` (Corollary 3.12, Equation (3.12)), linked to
  `Statistics.pivotalConfInterval`.
* `Papers.arxiv_2609_16976.infoScalar_incr_relation`, `studentCIHalfWidth_eq_incr`:
  Toeplitz increment form of the studentized CI scalar (Remark 3.14).
* `Papers.arxiv_2609_16976.twoSidedTTest`, `testPower_twoSidedTTest_null_modelLaw`,
  `measureReal_twoSidedTTest_reject_null`, `measureReal_chiSqTest_reject_null_modelLaw`,
  `measureReal_chiSqTest_reject_null`: exact size `β` of the two-sided `t`-test and chi-square
  variance test (Corollary 3.13).

## Source correspondence

* Corollary 3.12 (`manuscript.tex:730–754`): `measureReal_alphaSq_mem_confInterval`,
  `hasLaw_studentPivot`, `measureReal_theta_mem_abs_confInterval`,
  `measureReal_theta_mem_pivotalConfInterval`.
* Corollary 3.13 (`manuscript.tex:756–778`): `testPower_twoSidedTTest_null_modelLaw`,
  `measureReal_twoSidedTTest_reject_null`, `measureReal_chiSqTest_reject_null`.
* Remark 3.14 (`manuscript.tex:780–787`): `infoScalar_incr_relation`,
  `studentCIHalfWidth_eq_incr`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal MatrixOrder NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2609_16976

section ConfidenceIntervals

private lemma nat_sub_one_pos {N : ℕ} (hN : 2 ≤ N) : (0 : ℝ) < (N : ℝ) - 1 := by
  have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  linarith

private lemma isProbabilityMeasure_modelLaw (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ)
    (θ α : ℝ) : IsProbabilityMeasure (modelLaw h H N θ α) := by
  rw [modelLaw_def]; infer_instance

private lemma chiSquared_quantile_pos {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    0 < (chiSquaredMeasure ((N : ℝ) - 1)).quantile (β / 2) ∧
      (chiSquaredMeasure ((N : ℝ) - 1)).quantile (β / 2) ≤
        (chiSquaredMeasure ((N : ℝ) - 1)).quantile (1 - β / 2) := by
  have hN1 := nat_sub_one_pos hN
  have hpos : 0 < (chiSquaredMeasure ((N : ℝ) - 1)).quantile (β / 2) :=
    ProbabilityTheory.chiSquaredMeasure_quantile_pos hN1 (by linarith [hβ.1]) (by linarith [hβ.2])
  have hmono : (chiSquaredMeasure ((N : ℝ) - 1)).quantile (β / 2) ≤
      (chiSquaredMeasure ((N : ℝ) - 1)).quantile (1 - β / 2) :=
    Measure.monotoneOn_quantile (chiSquaredMeasure ((N : ℝ) - 1))
      ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
      ⟨by linarith [hβ.2], by linarith [hβ.1]⟩ (by linarith [hβ.2])
  exact ⟨hpos, hmono⟩

private lemma chiSquared_confInterval_event_eq {N : ℕ} (hN : 2 ≤ N) {β : ℝ}
    (hβ : β ∈ Set.Ioo 0 1) {α : ℝ} (hα : 0 < α) (x : ℝ) :
    ((N : ℝ) * x / (chiSquaredMeasure ((N : ℝ) - 1)).quantile (1 - β / 2) ≤ α ^ 2 ∧
        α ^ 2 ≤ (N : ℝ) * x / (chiSquaredMeasure ((N : ℝ) - 1)).quantile (β / 2)) ↔
      (N : ℝ) * x / α ^ 2 ∈
        Set.Icc ((chiSquaredMeasure ((N : ℝ) - 1)).quantile (β / 2))
          ((chiSquaredMeasure ((N : ℝ) - 1)).quantile (1 - β / 2)) := by
  obtain ⟨hc1, hc12⟩ := chiSquared_quantile_pos hN hβ
  have hc2 : 0 < (chiSquaredMeasure ((N : ℝ) - 1)).quantile (1 - β / 2) := hc1.trans_le hc12
  have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
  rw [Set.mem_Icc, div_le_iff₀ hc2, le_div_iff₀ hc1, le_div_iff₀ hα2, div_le_iff₀ hα2]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by nlinarith, by nlinarith⟩

private lemma chiSquaredMeasure_real_quantile_Icc {N : ℕ} (hN : 2 ≤ N) {β : ℝ}
    (hβ : β ∈ Set.Ioo 0 1) :
    (chiSquaredMeasure ((N : ℝ) - 1)).real
        (Set.Icc ((chiSquaredMeasure ((N : ℝ) - 1)).quantile (β / 2))
          ((chiSquaredMeasure ((N : ℝ) - 1)).quantile (1 - β / 2))) = 1 - β := by
  have hN1 := nat_sub_one_pos hN
  have : IsProbabilityMeasure (chiSquaredMeasure ((N : ℝ) - 1)) :=
    isProbabilityMeasure_chiSquaredMeasure hN1.le
  have : NullSingletonClass (chiSquaredMeasure ((N : ℝ) - 1)) :=
    nullSingletonClass_chiSquaredMeasure hN1
  have hle := (chiSquared_quantile_pos hN hβ).2
  rw [← measureReal_congr Ioc_ae_eq_Icc, Measure.measureReal_Ioc_eq_cdf_sub _ hle,
    (chiSquaredMeasure ((N : ℝ) - 1)).cdf_quantile_of_noAtoms
      (by linarith [hβ.2]) (by linarith [hβ.1]),
    (chiSquaredMeasure ((N : ℝ) - 1)).cdf_quantile_of_noAtoms
      (by linarith [hβ.1]) (by linarith [hβ.2])]
  ring

/-- **Corollary 3.12 (Eq. (3.11), canonical law)**: exact `(1 - β)` confidence interval for
`α²` under `modelLaw h H N θ α`. -/
theorem measureReal_alphaSq_mem_confInterval_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    (modelLaw h H N θ α).real {z : EuclideanSpace ℝ (Fin N) |
        (N : ℝ) * alphaSqHat h H N z.ofLp /
            (chiSquaredMeasure ((N : ℝ) - 1)).quantile (1 - β / 2) ≤ α ^ 2 ∧
          α ^ 2 ≤ (N : ℝ) * alphaSqHat h H N z.ofLp /
            (chiSquaredMeasure ((N : ℝ) - 1)).quantile (β / 2)} = 1 - β := by
  have hN_one : 1 ≤ N := by omega
  have hlaw := hasLaw_alphaSqHat_scaled_modelLaw hh hm hH hN_one θ hα
  have hev : {z : EuclideanSpace ℝ (Fin N) |
        (N : ℝ) * alphaSqHat h H N z.ofLp /
            (chiSquaredMeasure ((N : ℝ) - 1)).quantile (1 - β / 2) ≤ α ^ 2 ∧
          α ^ 2 ≤ (N : ℝ) * alphaSqHat h H N z.ofLp /
            (chiSquaredMeasure ((N : ℝ) - 1)).quantile (β / 2)} =
      {z : EuclideanSpace ℝ (Fin N) | (N : ℝ) * alphaSqHat h H N z.ofLp / α ^ 2 ∈
        Set.Icc ((chiSquaredMeasure ((N : ℝ) - 1)).quantile (β / 2))
          ((chiSquaredMeasure ((N : ℝ) - 1)).quantile (1 - β / 2))} :=
    Set.ext fun z ↦ chiSquared_confInterval_event_eq hN hβ hα _
  rw [hev, hlaw.measureReal_eq (p := fun q ↦ q ∈ Set.Icc _ _) measurableSet_Icc]
  exact chiSquaredMeasure_real_quantile_Icc hN hβ

/-- **Corollary 3.12 (Eq. (3.11), process form)**: exact `(1 - β)` confidence interval for
`α²` on `(Ω, P)`. -/
theorem measureReal_alphaSq_mem_confInterval {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 2 ≤ N)
    (θ : ℝ) {α : ℝ} (hα : 0 < α) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    P.real {ω |
        let Z := gridSample h N (driftedMmfbmProcess θ α B) ω
        (N : ℝ) * alphaSqHat h H N Z /
            (chiSquaredMeasure ((N : ℝ) - 1)).quantile (1 - β / 2) ≤ α ^ 2 ∧
          α ^ 2 ≤ (N : ℝ) * alphaSqHat h H N Z /
            (chiSquaredMeasure ((N : ℝ) - 1)).quantile (β / 2)} = 1 - β := by
  have hN_one : 1 ≤ N := by omega
  have hlaw := hasLaw_alphaSqHat_scaled hm hH hB hh hN_one θ hα
  have hev : {ω |
        let Z := gridSample h N (driftedMmfbmProcess θ α B) ω
        (N : ℝ) * alphaSqHat h H N Z /
            (chiSquaredMeasure ((N : ℝ) - 1)).quantile (1 - β / 2) ≤ α ^ 2 ∧
          α ^ 2 ≤ (N : ℝ) * alphaSqHat h H N Z /
            (chiSquaredMeasure ((N : ℝ) - 1)).quantile (β / 2)} =
      {ω | (N : ℝ) * alphaSqHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) / α ^ 2 ∈
        Set.Icc ((chiSquaredMeasure ((N : ℝ) - 1)).quantile (β / 2))
          ((chiSquaredMeasure ((N : ℝ) - 1)).quantile (1 - β / 2))} :=
    Set.ext fun ω ↦ chiSquared_confInterval_event_eq hN hβ hα _
  rw [hev, hlaw.measureReal_eq (p := fun q ↦ q ∈ Set.Icc _ _) measurableSet_Icc]
  exact chiSquaredMeasure_real_quantile_Icc hN hβ

/-- **Corollary 3.12 (Eq. (3.12) pivot, canonical law)**: under `modelLaw h H N θ α`
(`2 ≤ N`, `α > 0`), `√d_N (θ̂ - θ) / α̃ ~ t_{N-1}`. -/
theorem hasLaw_studentPivot_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) :
    HasLaw (fun z : EuclideanSpace ℝ (Fin N) ↦
        Real.sqrt (infoScalar h H N) * (thetaHat h H N z.ofLp - θ) /
          Real.sqrt (alphaSqTilde h H N z.ofLp))
      (studentTMeasure ((N : ℝ) - 1)) (modelLaw h H N θ α) := by
  have hN1 := nat_sub_one_pos hN
  have hN_one : 1 ≤ N := by omega
  have hZ := hasLaw_thetaHat_std_modelLaw hh hm hH hN_one θ hα
  have hV := hasLaw_alphaSqHat_scaled_modelLaw hh hm hH hN_one θ hα
  have hind := indepFun_thetaHat_alphaSqHat_modelLaw hh hm hH hN_one θ hα
  have hf1 : Measurable (fun t : ℝ ↦ Real.sqrt (infoScalar h H N) * (t - θ) / α) := by fun_prop
  have hf2 : Measurable (fun s : ℝ ↦ (N : ℝ) * s / α ^ 2) := by fun_prop
  have hT := TauCeti.Probability.hasLaw_studentT_of_gaussian_chiSquared hN1
    (hind.comp hf1 hf2) hZ hV
  have hfun : (fun z : EuclideanSpace ℝ (Fin N) ↦
      (Real.sqrt (infoScalar h H N) * (thetaHat h H N z.ofLp - θ) / α) /
        Real.sqrt (((N : ℝ) * alphaSqHat h H N z.ofLp / α ^ 2) / ((N : ℝ) - 1))) =
      fun z ↦ Real.sqrt (infoScalar h H N) * (thetaHat h H N z.ofLp - θ) /
        Real.sqrt (alphaSqTilde h H N z.ofLp) := by
    ext z
    have hnn : 0 ≤ alphaSqTilde h H N z.ofLp := by
      rw [alphaSqTilde_def]
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg N) hN1.le)
        (alphaSqHat_nonneg hh hm hH hN_one z.ofLp)
    have hdiv : ((N : ℝ) * alphaSqHat h H N z.ofLp / α ^ 2) / ((N : ℝ) - 1) =
        alphaSqTilde h H N z.ofLp / α ^ 2 := by rw [alphaSqTilde_def]; ring
    rw [hdiv, Real.sqrt_div hnn, Real.sqrt_sq hα.le, div_div_div_cancel_right₀ hα.ne']
  dsimp only [Function.comp_apply] at hT
  rwa [hfun] at hT

/-- **Corollary 3.12 (Eq. (3.12) pivot, process form)**: `√d_N (θ̂(Z) - θ) / α̃(Z) ~ t_{N-1}`
on `(Ω, P)`. -/
theorem hasLaw_studentPivot {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 2 ≤ N)
    (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    HasLaw (fun ω ↦
        let Z := gridSample h N (driftedMmfbmProcess θ α B) ω
        Real.sqrt (infoScalar h H N) * (thetaHat h H N Z - θ) /
          Real.sqrt (alphaSqTilde h H N Z))
      (studentTMeasure ((N : ℝ) - 1)) P := by
  have hZ := hasLaw_gridSampleLp_modelLaw hm hH hB hh.le N θ α
  have hmod := (hasLaw_studentPivot_modelLaw hh hm hH hN θ hα).comp hZ
  have hfn : ((fun z : EuclideanSpace ℝ (Fin N) ↦
        Real.sqrt (infoScalar h H N) * (thetaHat h H N z.ofLp - θ) /
          Real.sqrt (alphaSqTilde h H N z.ofLp)) ∘
      gridSampleLp h N (driftedMmfbmProcess θ α B)) =
      fun ω ↦
        Real.sqrt (infoScalar h H N) *
          (thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω) - θ) /
          Real.sqrt (alphaSqTilde h H N (gridSample h N (driftedMmfbmProcess θ α B) ω)) := by
    ext ω; simp only [Function.comp_apply, gridSampleLp_def]
  rwa [hfn] at hmod

private lemma abs_studentPivot_le_iff {d_pos s_pos c thhat th : ℝ} (hd : 0 < d_pos)
    (hs : 0 < s_pos) :
    |Real.sqrt d_pos * (thhat - th) / s_pos| ≤ c ↔
      |thhat - th| ≤ c * (s_pos / Real.sqrt d_pos) := by
  have hsqrt_d : 0 < Real.sqrt d_pos := Real.sqrt_pos.mpr hd
  rw [abs_div, abs_mul, abs_of_pos hsqrt_d, abs_of_pos hs, div_le_iff₀ hs,
    mul_comm (Real.sqrt d_pos) |thhat - th|, ← le_div_iff₀ hsqrt_d]
  simp only [mul_div_assoc]

/-- **Corollary 3.12 (Eq. (3.12), canonical law)**: exact `(1 - β)` confidence interval for
`θ` under `modelLaw h H N θ α`. -/
theorem measureReal_theta_mem_abs_confInterval_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    (modelLaw h H N θ α).real {z : EuclideanSpace ℝ (Fin N) |
        |thetaHat h H N z.ofLp - θ| ≤
          studentTCritical β ((N : ℝ) - 1) *
            (Real.sqrt (alphaSqTilde h H N z.ofLp) / Real.sqrt (infoScalar h H N))} = 1 - β := by
  have hN1 := nat_sub_one_pos hN
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hd : 0 < infoScalar h H N := infoScalar_pos hh hm hH (by omega)
  have hcov := (hasLaw_studentPivot_modelLaw hh hm hH hN θ hα).measureReal_abs_le_studentTCritical
    hN1 hβ
  have hae : {z : EuclideanSpace ℝ (Fin N) |
        |thetaHat h H N z.ofLp - θ| ≤
          studentTCritical β ((N : ℝ) - 1) *
            (Real.sqrt (alphaSqTilde h H N z.ofLp) / Real.sqrt (infoScalar h H N))} =ᵐ[
      modelLaw h H N θ α]
      {z : EuclideanSpace ℝ (Fin N) |
        |Real.sqrt (infoScalar h H N) * (thetaHat h H N z.ofLp - θ) /
          Real.sqrt (alphaSqTilde h H N z.ofLp)| ≤ studentTCritical β ((N : ℝ) - 1)} := by
    filter_upwards [ae_pos_alphaSqHat_modelLaw hh hm hH hN θ hα] with z hz
    have hs : 0 < Real.sqrt (alphaSqTilde h H N z.ofLp) := by
      refine Real.sqrt_pos.mpr ?_; rw [alphaSqTilde_def]; exact mul_pos (div_pos hN0 hN1) hz
    exact (abs_studentPivot_le_iff hd hs).symm
  rw [measureReal_congr hae, hcov]

/-- **Corollary 3.12 (Eq. (3.12), process form)**: exact `(1 - β)` confidence interval for
`θ` on `(Ω, P)`. -/
theorem measureReal_theta_mem_abs_confInterval {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (hm : 0 < m) {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) {N : ℕ}
    (hN : 2 ≤ N) (θ : ℝ) {α : ℝ} (hα : 0 < α) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    P.real {ω |
        let Z := gridSample h N (driftedMmfbmProcess θ α B) ω
        |thetaHat h H N Z - θ| ≤
          studentTCritical β ((N : ℝ) - 1) *
            (Real.sqrt (alphaSqTilde h H N Z) / Real.sqrt (infoScalar h H N))} = 1 - β := by
  have hN1 := nat_sub_one_pos hN
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hd : 0 < infoScalar h H N := infoScalar_pos hh hm hH (by omega)
  have hcov := (hasLaw_studentPivot hm hH hB hh hN θ hα).measureReal_abs_le_studentTCritical
    hN1 hβ
  have hae : {ω |
        let Z := gridSample h N (driftedMmfbmProcess θ α B) ω
        |thetaHat h H N Z - θ| ≤
          studentTCritical β ((N : ℝ) - 1) *
            (Real.sqrt (alphaSqTilde h H N Z) / Real.sqrt (infoScalar h H N))} =ᵐ[P]
      {ω |
        let Z := gridSample h N (driftedMmfbmProcess θ α B) ω
        |Real.sqrt (infoScalar h H N) * (thetaHat h H N Z - θ) /
          Real.sqrt (alphaSqTilde h H N Z)| ≤ studentTCritical β ((N : ℝ) - 1)} := by
    filter_upwards [ae_pos_alphaSqHat hm hH hB hh hN θ hα] with ω hω
    have hs : 0 < Real.sqrt (alphaSqTilde h H N
        (gridSample h N (driftedMmfbmProcess θ α B) ω)) := by
      refine Real.sqrt_pos.mpr ?_; rw [alphaSqTilde_def]; exact mul_pos (div_pos hN0 hN1) hω
    exact (abs_studentPivot_le_iff hd hs).symm
  rw [measureReal_congr hae, hcov]

/-- Membership equivalence linking `Statistics.pivotalConfInterval (studentTMeasure (N - 1))`
to the symmetric Student-`t` confidence interval `|θ̂ - θ| ≤ t_{N-1, 1-β/2} * se`. -/
theorem mem_studentPivotalConfInterval_iff {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (thhat se θ : ℝ) :
    θ ∈ Statistics.pivotalConfInterval (studentTMeasure ((N : ℝ) - 1)) thhat se β ↔
      |thhat - θ| ≤ studentTCritical β ((N : ℝ) - 1) * se := by
  have hN1 := nat_sub_one_pos hN
  have : IsProbabilityMeasure (studentTMeasure ((N : ℝ) - 1)) :=
    isProbabilityMeasure_studentTMeasure hN1
  have : NullSingletonClass (studentTMeasure ((N : ℝ) - 1)) :=
    nullSingletonClass_studentTMeasure _
  rw [Statistics.mem_pivotalConfInterval_iff, Statistics.pivotalConfLower_def,
    Statistics.pivotalConfUpper_of_isNegInvariant (studentTMeasure ((N : ℝ) - 1))
      (strictMono_cdf_studentTMeasure hN1) thhat se ⟨hβ.1, by linarith [hβ.2]⟩,
    ← studentTCritical_def, abs_sub_le_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- **Corollary 3.12 (Eq. (3.12) via `Statistics.pivotalConfInterval`, canonical law)**:
exact `(1 - β)` coverage under `modelLaw h H N θ α`. -/
theorem measureReal_theta_mem_pivotalConfInterval_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ}
    (hm : 0 < m) {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    (modelLaw h H N θ α).real {z : EuclideanSpace ℝ (Fin N) |
        θ ∈ Statistics.pivotalConfInterval (studentTMeasure ((N : ℝ) - 1))
          (thetaHat h H N z.ofLp)
          (Real.sqrt (alphaSqTilde h H N z.ofLp) / Real.sqrt (infoScalar h H N)) β} =
      1 - β := by
  simp_rw [mem_studentPivotalConfInterval_iff hN hβ]
  exact measureReal_theta_mem_abs_confInterval_modelLaw hh hm hH hN θ hα hβ

/-- **Corollary 3.12 (Eq. (3.12) via `Statistics.pivotalConfInterval`, process form)**:
exact `(1 - β)` coverage on `(Ω, P)`. -/
theorem measureReal_theta_mem_pivotalConfInterval {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (hm : 0 < m) {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) {N : ℕ}
    (hN : 2 ≤ N) (θ : ℝ) {α : ℝ} (hα : 0 < α) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    P.real {ω |
        let Z := gridSample h N (driftedMmfbmProcess θ α B) ω
        θ ∈ Statistics.pivotalConfInterval (studentTMeasure ((N : ℝ) - 1))
          (thetaHat h H N Z)
          (Real.sqrt (alphaSqTilde h H N Z) / Real.sqrt (infoScalar h H N)) β} = 1 - β := by
  simp_rw [mem_studentPivotalConfInterval_iff hN hβ]
  exact measureReal_theta_mem_abs_confInterval hm hH hB hh hN θ hα hβ

end ConfidenceIntervals

section RemarkCiComment

/-- **Remark 3.14**: `√d_N = h √(1ᵀ C_N⁻¹ 1)` (`infoScalar_eq_incr`). -/
theorem infoScalar_incr_relation {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) :
    Real.sqrt (infoScalar h H N) =
      h * Real.sqrt (obsUnitVec N ⬝ᵥ ((incrCovMatrix h H N)⁻¹ *ᵥ obsUnitVec N)) := by
  have hnonneg : 0 ≤ obsUnitVec N ⬝ᵥ ((incrCovMatrix h H N)⁻¹ *ᵥ obsUnitVec N) :=
    (posDef_incrCovMatrix hh hm hH N).inv.posSemidef.dotProduct_mulVec_nonneg _
  rw [infoScalar_eq_incr hh hm hH N, Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh.le]

/-- **Remark 3.14**: explicit Toeplitz increment form of the studentized `(1 - β)`
confidence interval half-width for `θ`. -/
theorem studentCIHalfWidth_eq_incr {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) (β : ℝ) (z : Fin N → ℝ) :
    studentTCritical β ((N : ℝ) - 1) *
        (Real.sqrt (alphaSqTilde h H N z) / Real.sqrt (infoScalar h H N)) =
      studentTCritical β ((N : ℝ) - 1) *
        (Real.sqrt (alphaSqTilde h H N z) /
          (h * Real.sqrt (obsUnitVec N ⬝ᵥ ((incrCovMatrix h H N)⁻¹ *ᵥ obsUnitVec N)))) := by
  rw [infoScalar_incr_relation hh hm hH N]

end RemarkCiComment

section HypothesisTests

/-- Two-sided Student-`t` test for `H₀ : θ = θ₀` against `H₁ : θ ≠ θ₀` at level `β`
(Corollary 3.13(i)). -/
noncomputable def twoSidedTTest (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (θ₀ β : ℝ)
    (z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  if studentTCritical β ((N : ℝ) - 1) <
      |Real.sqrt (infoScalar h H N) * (thetaHat h H N z.ofLp - θ₀) /
        Real.sqrt (alphaSqTilde h H N z.ofLp)| then
    1
  else 0

lemma twoSidedTTest_def (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (θ₀ β : ℝ) :
    twoSidedTTest h H N θ₀ β = fun z ↦
      if studentTCritical β ((N : ℝ) - 1) <
          |Real.sqrt (infoScalar h H N) * (thetaHat h H N z.ofLp - θ₀) /
            Real.sqrt (alphaSqTilde h H N z.ofLp)| then
        1
      else 0 := by rfl

@[simp]
lemma twoSidedTTest_apply (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (θ₀ β : ℝ)
    (z : EuclideanSpace ℝ (Fin N)) :
    twoSidedTTest h H N θ₀ β z =
      if studentTCritical β ((N : ℝ) - 1) <
          |Real.sqrt (infoScalar h H N) * (thetaHat h H N z.ofLp - θ₀) /
            Real.sqrt (alphaSqTilde h H N z.ofLp)| then
        1
      else 0 := by rfl

private lemma measurable_studentPivot (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (θ₀ : ℝ) :
    Measurable fun z : EuclideanSpace ℝ (Fin N) ↦
      Real.sqrt (infoScalar h H N) * (thetaHat h H N z.ofLp - θ₀) /
        Real.sqrt (alphaSqTilde h H N z.ofLp) := by
  have hm1 : Measurable fun z : EuclideanSpace ℝ (Fin N) ↦ thetaHat h H N z.ofLp := by
    simp only [thetaHat_def, dotProduct, Matrix.mulVec]; fun_prop
  have hm2 : Measurable fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqTilde h H N z.ofLp := by
    simp only [alphaSqTilde_def, alphaSqHat_def, dotProduct, Matrix.mulVec]; fun_prop
  exact (measurable_const.mul (hm1.sub measurable_const)).div hm2.sqrt

/-- Rejection by `twoSidedTTest` coincides with `Statistics.twoSidedReject`. -/
theorem twoSidedTTest_eq_one_iff_twoSidedReject (h : ℝ) {m : ℕ} (H : Fin m → ℝ) {N : ℕ}
    (hN : 2 ≤ N) (θ₀ : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) (z : EuclideanSpace ℝ (Fin N)) :
    twoSidedTTest h H N θ₀ β z = 1 ↔
      Statistics.twoSidedReject (studentTMeasure ((N : ℝ) - 1)) β
        (Real.sqrt (infoScalar h H N) * (thetaHat h H N z.ofLp - θ₀) /
          Real.sqrt (alphaSqTilde h H N z.ofLp)) := by
  have hN1 := nat_sub_one_pos hN
  have : IsProbabilityMeasure (studentTMeasure ((N : ℝ) - 1)) :=
    isProbabilityMeasure_studentTMeasure hN1
  have : NullSingletonClass (studentTMeasure ((N : ℝ) - 1)) :=
    nullSingletonClass_studentTMeasure _
  rw [twoSidedTTest_apply,
    Statistics.twoSidedReject_iff_abs_gt (studentTMeasure ((N : ℝ) - 1))
      (strictMono_cdf_studentTMeasure hN1) hβ,
    ← studentTCritical_def]
  split_ifs with hgt
  · exact iff_of_true rfl hgt
  · exact iff_of_false zero_ne_one hgt

theorem isRandomizedTest_twoSidedTTest (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (θ₀ β : ℝ) :
    IsRandomizedTest (twoSidedTTest h H N θ₀ β) := by
  let s : Set (EuclideanSpace ℝ (Fin N)) :=
    {z | studentTCritical β ((N : ℝ) - 1) <
      |Real.sqrt (infoScalar h H N) * (thetaHat h H N z.ofLp - θ₀) /
        Real.sqrt (alphaSqTilde h H N z.ofLp)|}
  have hs : MeasurableSet s :=
    measurableSet_Ioi.preimage (continuous_abs.measurable.comp (measurable_studentPivot h H N θ₀))
  have heq : twoSidedTTest h H N θ₀ β = s.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) := by
    ext z; rw [twoSidedTTest_apply, Set.indicator_apply]; split_ifs <;> simp_all [s]; linarith
  rw [heq]
  exact isRandomizedTest_indicator_one hs

/-- **Corollary 3.13 (part i, exact size on `modelLaw`)**: under `θ = θ₀`, for EVERY
`α > 0`, `twoSidedTTest` has exact size `β`. -/
theorem testPower_twoSidedTTest_null_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N) (θ₀ : ℝ)
    {α : ℝ} (hα : 0 < α) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    testPower (twoSidedTTest h H N θ₀ β) (modelLaw h H N θ₀ α) = β := by
  have hN1 := nat_sub_one_pos hN
  let s : Set (EuclideanSpace ℝ (Fin N)) :=
    {z | studentTCritical β ((N : ℝ) - 1) <
      |Real.sqrt (infoScalar h H N) * (thetaHat h H N z.ofLp - θ₀) /
        Real.sqrt (alphaSqTilde h H N z.ofLp)|}
  have hs : MeasurableSet s :=
    measurableSet_Ioi.preimage (continuous_abs.measurable.comp (measurable_studentPivot h H N θ₀))
  have heq : twoSidedTTest h H N θ₀ β = s.indicator (1 : EuclideanSpace ℝ (Fin N) → ℝ) := by
    ext z; rw [twoSidedTTest_apply, Set.indicator_apply]; split_ifs <;> simp_all [s]; linarith
  rw [heq, testPower_indicator_one hs]
  exact (hasLaw_studentPivot_modelLaw hh hm hH hN θ₀ hα).measureReal_studentTCritical_lt_abs
    hN1 hβ

/-- **Corollary 3.13 (part i, exact size on `(Ω, P)`)**: under `θ = θ₀`, for EVERY `α > 0`,
the two-sided `t`-test has exact rejection probability `β`. -/
theorem measureReal_twoSidedTTest_reject_null {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (hm : 0 < m) {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) {N : ℕ}
    (hN : 2 ≤ N) (θ₀ : ℝ) {α : ℝ} (hα : 0 < α) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    P.real {ω |
        let Z := gridSample h N (driftedMmfbmProcess θ₀ α B) ω
        studentTCritical β ((N : ℝ) - 1) <
          |Real.sqrt (infoScalar h H N) * (thetaHat h H N Z - θ₀) /
            Real.sqrt (alphaSqTilde h H N Z)|} = β :=
  (hasLaw_studentPivot hm hH hB hh hN θ₀ hα).measureReal_studentTCritical_lt_abs
    (nat_sub_one_pos hN) hβ

/-- **Corollary 3.13 (part ii, canonical law)**: for every `θ : ℝ`, the chi-square test of
`H₀ : α² = α₀²` has exact size `β` under `modelLaw h H N θ α₀`. -/
theorem measureReal_chiSqTest_reject_null_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N) (θ : ℝ)
    {α₀ : ℝ} (hα₀ : 0 < α₀) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    (modelLaw h H N θ α₀).real {z : EuclideanSpace ℝ (Fin N) |
        (N : ℝ) * alphaSqHat h H N z.ofLp / α₀ ^ 2 ∉
          Set.Icc ((chiSquaredMeasure ((N : ℝ) - 1)).quantile (β / 2))
            ((chiSquaredMeasure ((N : ℝ) - 1)).quantile (1 - β / 2))} = β := by
  have : IsProbabilityMeasure (modelLaw h H N θ α₀) := isProbabilityMeasure_modelLaw h H N θ α₀
  have hacc_meas : MeasurableSet {z : EuclideanSpace ℝ (Fin N) |
      (N : ℝ) * alphaSqHat h H N z.ofLp / α₀ ^ 2 ∈
        Set.Icc ((chiSquaredMeasure ((N : ℝ) - 1)).quantile (β / 2))
          ((chiSquaredMeasure ((N : ℝ) - 1)).quantile (1 - β / 2))} := by
    refine measurableSet_Icc.preimage ?_
    simp only [alphaSqHat_def, dotProduct, Matrix.mulVec]; fun_prop
  have hcompl : {z : EuclideanSpace ℝ (Fin N) |
        (N : ℝ) * alphaSqHat h H N z.ofLp / α₀ ^ 2 ∉
          Set.Icc ((chiSquaredMeasure ((N : ℝ) - 1)).quantile (β / 2))
            ((chiSquaredMeasure ((N : ℝ) - 1)).quantile (1 - β / 2))} =
      {z : EuclideanSpace ℝ (Fin N) |
        (N : ℝ) * alphaSqHat h H N z.ofLp / α₀ ^ 2 ∈
          Set.Icc ((chiSquaredMeasure ((N : ℝ) - 1)).quantile (β / 2))
            ((chiSquaredMeasure ((N : ℝ) - 1)).quantile (1 - β / 2))}ᶜ := rfl
  have hev : {z : EuclideanSpace ℝ (Fin N) |
        (N : ℝ) * alphaSqHat h H N z.ofLp /
            (chiSquaredMeasure ((N : ℝ) - 1)).quantile (1 - β / 2) ≤ α₀ ^ 2 ∧
          α₀ ^ 2 ≤ (N : ℝ) * alphaSqHat h H N z.ofLp /
            (chiSquaredMeasure ((N : ℝ) - 1)).quantile (β / 2)} =
      {z : EuclideanSpace ℝ (Fin N) |
        (N : ℝ) * alphaSqHat h H N z.ofLp / α₀ ^ 2 ∈
          Set.Icc ((chiSquaredMeasure ((N : ℝ) - 1)).quantile (β / 2))
            ((chiSquaredMeasure ((N : ℝ) - 1)).quantile (1 - β / 2))} :=
    Set.ext fun z ↦ chiSquared_confInterval_event_eq hN hβ hα₀ _
  rw [hcompl, probReal_compl_eq_one_sub hacc_meas, ← hev,
    measureReal_alphaSq_mem_confInterval_modelLaw hh hm hH hN θ hα₀ hβ]
  ring

/-- **Corollary 3.13 (part ii, process form)**: for every `θ : ℝ`, the chi-square test of
`H₀ : α² = α₀²` has exact rejection probability `β` on `(Ω, P)`. -/
theorem measureReal_chiSqTest_reject_null {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 2 ≤ N)
    (θ : ℝ) {α₀ : ℝ} (hα₀ : 0 < α₀) {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    P.real {ω |
        (N : ℝ) * alphaSqHat h H N
            (gridSample h N (driftedMmfbmProcess θ α₀ B) ω) / α₀ ^ 2 ∉
          Set.Icc ((chiSquaredMeasure ((N : ℝ) - 1)).quantile (β / 2))
            ((chiSquaredMeasure ((N : ℝ) - 1)).quantile (1 - β / 2))} = β := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure hm
  have hZ := hasLaw_gridSampleLp_modelLaw hm hH hB hh.le N θ α₀
  have hmZ : Measurable (fun z : EuclideanSpace ℝ (Fin N) ↦
      (N : ℝ) * alphaSqHat h H N z.ofLp / α₀ ^ 2) := by
    simp only [alphaSqHat_def, dotProduct, Matrix.mulVec]; fun_prop
  let s : Set ℝ := (Set.Icc ((chiSquaredMeasure ((N : ℝ) - 1)).quantile (β / 2))
    ((chiSquaredMeasure ((N : ℝ) - 1)).quantile (1 - β / 2)))ᶜ
  have hev : {ω | (N : ℝ) * alphaSqHat h H N
        (gridSample h N (driftedMmfbmProcess θ α₀ B) ω) / α₀ ^ 2 ∉
      Set.Icc ((chiSquaredMeasure ((N : ℝ) - 1)).quantile (β / 2))
        ((chiSquaredMeasure ((N : ℝ) - 1)).quantile (1 - β / 2))} =
      (gridSampleLp h N (driftedMmfbmProcess θ α₀ B)) ⁻¹'
        ((fun z : EuclideanSpace ℝ (Fin N) ↦
          (N : ℝ) * alphaSqHat h H N z.ofLp / α₀ ^ 2) ⁻¹' s) := by
    ext ω; simp [s, gridSampleLp_def]
  rw [hev, ← map_measureReal_apply_of_aemeasurable hZ.aemeasurable (hmZ measurableSet_Icc.compl),
    hZ.map_eq]
  exact measureReal_chiSqTest_reject_null_modelLaw hh hm hH hN θ hα₀ hβ

end HypothesisTests

end Papers.arxiv_2609_16976
