module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Kouridakis, Anay Mehrotra, Alkis
   Kalavasis, Constantine Caramanis, "Linear Regression with Unknown Truncation Beyond Gaussian
   Features", arXiv:2602.12534 (v1), https://arxiv.org/abs/2602.12534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12534.TruncatedGaussian
public import TauCeti.Probability.Moments.SubGaussian

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Truncated Gaussian Sub-Gaussianity and Empirical Average Concentration

Sub-Gaussian Orlicz norm, exponential moment bounds, centered sub-Gaussian MGF, and i.i.d.
sample-average concentration for one-dimensional truncated Gaussians $\mathcal{N}(\mu, 1, S)$
from Appendices D and E of *Linear Regression with Unknown Truncation Beyond Gaussian Features*
(`arXiv:2602.12534v2`):

1. **Truncated Gaussian sub-Gaussianity (`lem:truncatedNormalSubgaussianity`)**:
   - `integral_exp_sq_div_four_truncatedNormalMeasure_le`,
     `lintegral_exp_sq_div_four_truncatedNormalMeasure_le`,
     `psiOrliczNorm_two_sub_loc_truncatedNormalMeasure_le`,
     `psiOrliczNorm_two_sub_mean_truncatedNormalMeasure_le`,
     `integral_exp_sq_div_sixteen_sub_mean_truncatedNormalMeasure_le`.
2. **Sample-average concentration (`prop:truncatedGaussianConcentration`)**:
   - `hasSubgaussianMGF_sub_mean_truncatedNormalMeasure`,
     `measureReal_abs_avg_sub_mean_truncatedNormalMeasure_le`,
     `measureReal_abs_avg_sub_mean_truncatedNormalMeasure_le_delta`.

## Main declarations

- `Papers.«arxiv-2602.12534».integral_exp_sq_div_four_truncatedNormalMeasure_le`
- `Papers.«arxiv-2602.12534».lintegral_exp_sq_div_four_truncatedNormalMeasure_le`
- `Papers.«arxiv-2602.12534».psiOrliczNorm_two_sub_mean_truncatedNormalMeasure_le`
- `Papers.«arxiv-2602.12534».hasSubgaussianMGF_sub_mean_truncatedNormalMeasure`
- `Papers.«arxiv-2602.12534».measureReal_abs_avg_sub_mean_truncatedNormalMeasure_le`
- `Papers.«arxiv-2602.12534».measureReal_abs_avg_sub_mean_truncatedNormalMeasure_le_delta`

## Source correspondence

- `lem:truncatedNormalSubgaussianity`: `integral_exp_sq_div_four_truncatedNormalMeasure_le`,
  `lintegral_exp_sq_div_four_truncatedNormalMeasure_le`,
  `psiOrliczNorm_two_sub_loc_truncatedNormalMeasure_le`,
  `psiOrliczNorm_two_sub_mean_truncatedNormalMeasure_le`,
  `integral_exp_sq_div_sixteen_sub_mean_truncatedNormalMeasure_le`
- `prop:truncatedGaussianConcentration`: `hasSubgaussianMGF_sub_mean_truncatedNormalMeasure`,
  `measureReal_abs_avg_sub_mean_truncatedNormalMeasure_le`,
  `measureReal_abs_avg_sub_mean_truncatedNormalMeasure_le_delta`

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_12534

/-! ### Section 1: Truncated Gaussian sub-Gaussianity (Lemma D.11) -/

section TruncatedNormalSubgaussianity

private lemma exp_sq_div_four_mul_gaussianPDFReal (μ z : ℝ) :
    Real.exp ((z - μ) ^ 2 / 4) * gaussianPDFReal μ 1 z =
      Real.sqrt 2 * gaussianPDFReal μ 2 z := by
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, NNReal.coe_ofNat]
  have hsqrt : Real.sqrt (2 * π * 2) = Real.sqrt 2 * Real.sqrt (2 * π) := by
    rw [show 2 * π * 2 = 2 * (2 * π) by ring, Real.sqrt_mul zero_le_two]
  have hexp : (z - μ) ^ 2 / 4 + -(z - μ) ^ 2 / 2 = -(z - μ) ^ 2 / (2 * 2) := by ring
  have h2_ne : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  rw [hsqrt, mul_inv]
  calc Real.exp ((z - μ) ^ 2 / 4) * ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(z - μ) ^ 2 / 2))
      = (Real.sqrt (2 * π))⁻¹ * (Real.exp ((z - μ) ^ 2 / 4) * Real.exp (-(z - μ) ^ 2 / 2)) := by
        ring
    _ = (Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * (Real.sqrt (2 * π))⁻¹)) *
          Real.exp ((z - μ) ^ 2 / 4 + -(z - μ) ^ 2 / 2) := by
        rw [← mul_assoc (Real.sqrt 2), mul_inv_cancel₀ h2_ne, one_mul, ← Real.exp_add]
    _ = Real.sqrt 2 * ((Real.sqrt 2)⁻¹ * (Real.sqrt (2 * π))⁻¹ *
          Real.exp (-(z - μ) ^ 2 / (2 * 2))) := by
        rw [hexp]; ring

/-- Quadratic exponential moment bound around the untruncated location $\mu$:
for $z \sim \mathcal{N}(\mu, 1, S)$ with $a = \mathcal{N}(S; \mu, 1) > 0$,
$$\mathbb{E}_{z \sim \mathcal{N}(\mu, 1, S)}\left[\exp\left(\frac{(z - \mu)^2}{4}\right)\right]
  \le \frac{\sqrt{2}}{a}.$$ -/
theorem integral_exp_sq_div_four_truncatedNormalMeasure_le (μ : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) (ha : 0 < (gaussianReal μ 1).real S) :
    ∫ z, Real.exp ((z - μ) ^ 2 / 4) ∂(truncatedNormalMeasure μ 1 S) ≤
      Real.sqrt 2 / (gaussianReal μ 1).real S := by
  rw [integral_truncatedNormalMeasure_eq_indicator μ hS, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ha.le)
  have hpt : ∀ z : ℝ,
      S.indicator (fun z ↦ Real.exp ((z - μ) ^ 2 / 4) * gaussianPDFReal μ 1 z) z ≤
        Real.sqrt 2 * gaussianPDFReal μ 2 z := by
    intro z
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz, exp_sq_div_four_mul_gaussianPDFReal]
    · rw [Set.indicator_of_notMem hz]
      exact mul_nonneg (Real.sqrt_nonneg _) (gaussianPDFReal_nonneg μ 2 z)
  have hint_rhs : Integrable (fun z ↦ Real.sqrt 2 * gaussianPDFReal μ 2 z) :=
    (integrable_gaussianPDFReal μ 2).const_mul (Real.sqrt 2)
  calc ∫ z, S.indicator (fun z ↦ Real.exp ((z - μ) ^ 2 / 4) * gaussianPDFReal μ 1 z) z
      ≤ ∫ z, Real.sqrt 2 * gaussianPDFReal μ 2 z :=
        integral_mono_of_nonneg
          (ae_of_all _ fun z ↦ Set.indicator_nonneg
            (fun y _ ↦ mul_nonneg (Real.exp_nonneg _) (gaussianPDFReal_nonneg μ 1 y)) z)
          hint_rhs (ae_of_all _ hpt)
    _ = Real.sqrt 2 * ∫ z, gaussianPDFReal μ 2 z := integral_const_mul _ _
    _ = Real.sqrt 2 := by
        rw [integral_gaussianPDFReal_eq_one μ (by norm_num : (2 : ℝ≥0) ≠ 0), mul_one]

/-- `lintegral` form of `integral_exp_sq_div_four_truncatedNormalMeasure_le`:
for $z \sim \mathcal{N}(\mu, 1, S)$ with $a = \mathcal{N}(S; \mu, 1) > 0$,
$$\int^- z, \mathrm{ENNReal.ofReal}\left(\exp\left(\frac{(z - \mu)^2}{4}\right)\right)
  \,\partial\mathcal{N}(\mu, 1, S) \le \mathrm{ENNReal.ofReal}\left(\frac{2}{a}\right).$$ -/
theorem lintegral_exp_sq_div_four_truncatedNormalMeasure_le (μ : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) (ha : 0 < (gaussianReal μ 1).real S) :
    ∫⁻ z, ENNReal.ofReal (Real.exp ((z - μ) ^ 2 / 4))
      ∂(truncatedNormalMeasure μ 1 S) ≤
      ENNReal.ofReal (2 / (gaussianReal μ 1).real S) := by
  set a := (gaussianReal μ 1).real S
  have hint_fn : Integrable (fun z ↦ Real.exp ((z - μ) ^ 2 / 4))
      (truncatedNormalMeasure μ 1 S) := by
    rw [truncatedNormalMeasure_eq_withDensity μ one_ne_zero hS]
    have hm : Measurable (truncatedNormalPDF μ 1 S) := measurable_truncatedNormalPDF μ 1 hS
    rw [integrable_withDensity_iff_integrable_smul' hm
      (ae_of_all _ fun _ ↦ by simp [truncatedNormalPDF_eq_ofReal])]
    have hdom : Integrable (fun z ↦ (Real.sqrt 2 / a) * gaussianPDFReal μ 2 z) :=
      (integrable_gaussianPDFReal μ 2).const_mul (Real.sqrt 2 / a)
    refine hdom.mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · have hexp_c : Continuous (fun z : ℝ ↦ Real.exp ((z - μ) ^ 2 / 4)) := by fun_prop
      exact (hm.ennreal_toReal.aestronglyMeasurable).smul hexp_c.aestronglyMeasurable
    · rw [toReal_truncatedNormalPDF, smul_eq_mul, Real.norm_eq_abs, truncatedNormalPDFReal_def]
      by_cases hz : z ∈ S
      · rw [Set.indicator_of_mem hz, div_mul_eq_mul_div, mul_comm (gaussianPDFReal μ 1 z),
          exp_sq_div_four_mul_gaussianPDFReal, mul_div_right_comm,
          abs_of_nonneg (mul_nonneg (div_nonneg (Real.sqrt_nonneg _) ha.le)
            (gaussianPDFReal_nonneg μ 2 z))]
      · rw [Set.indicator_of_notMem hz, zero_div, zero_mul, abs_zero]
        exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) ha.le) (gaussianPDFReal_nonneg μ 2 z)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_fn (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
  refine ENNReal.ofReal_le_ofReal
    ((integral_exp_sq_div_four_truncatedNormalMeasure_le μ hS ha).trans ?_)
  refine div_le_div_of_nonneg_right ?_ ha.le
  rw [← Real.sqrt_sq zero_le_two]
  exact Real.sqrt_le_sqrt (by norm_num)

/-- Sub-Gaussian $\psi_2$ Orlicz norm bound for $z - \mu$ under $\mathcal{N}(\mu, 1, S)$:
$$\|z - \mu\|_{\psi_2(\mathcal{N}(\mu, 1, S))}
  \le \frac{2}{\sqrt{\log 2}} \sqrt{1 + \log\frac{1}{a}}.$$ -/
theorem psiOrliczNorm_two_sub_loc_truncatedNormalMeasure_le (μ : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) (ha : 0 < (gaussianReal μ 1).real S) :
    let ν := truncatedNormalMeasure μ 1 S
    MemOrliczPsi 2 (fun z ↦ z - μ) ν ∧
      psiOrliczNorm 2 (fun z ↦ z - μ) ν ≤
        (2 / Real.sqrt (Real.log 2)) *
          Real.sqrt (1 + Real.log (1 / (gaussianReal μ 1).real S)) := by
  intro ν
  set a := (gaussianReal μ 1).real S
  have ha_ne : gaussianReal μ 1 S ≠ 0 := by
    intro h0
    have : a = 0 := by simp [a, measureReal_def, h0]
    linarith
  have hprob : IsProbabilityMeasure ν := isProbabilityMeasure_truncatedNormalMeasure ha_ne
  have ha_le1 : a ≤ 1 := measureReal_le_one
  have hB : 2 ≤ 2 / a := (le_div_iff₀ ha).mpr (by linarith)
  have hmeas : AEStronglyMeasurable (fun z : ℝ ↦ z - μ) ν :=
    (continuous_id.sub continuous_const).aestronglyMeasurable
  have hlint : ∫⁻ z, ENNReal.ofReal (Real.exp ((|z - μ| / 2) ^ (2 : ℝ))) ∂ν ≤
      ENNReal.ofReal (2 / a) := by
    have hpt : (fun z : ℝ ↦ ENNReal.ofReal (Real.exp ((|z - μ| / 2) ^ (2 : ℝ)))) =
        fun z ↦ ENNReal.ofReal (Real.exp ((z - μ) ^ 2 / 4)) := by
      ext z
      rw [Real.rpow_two, div_pow, sq_abs]
      norm_num
    rw [hpt]
    exact lintegral_exp_sq_div_four_truncatedNormalMeasure_le μ hS ha
  obtain ⟨hmem, hle⟩ :=
    psiOrliczNorm_le_of_lintegral_exp_le zero_lt_two zero_lt_two hB hmeas hlint
  refine ⟨hmem, hle.trans ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (x := 2) zero_lt_two]
  have hlog_eq : Real.log (2 / a) = Real.log 2 + Real.log (1 / a) := by
    rw [show 2 / a = 2 * (1 / a) by ring, Real.log_mul two_ne_zero (one_div_pos.mpr ha).ne']
  have hlog1a_nn : 0 ≤ Real.log (1 / a) := Real.log_nonneg ((one_le_div ha).mpr ha_le1)
  have hlog_le : Real.log (2 / a) ≤ 1 + Real.log (1 / a) := by linarith
  have hsqrt_eq : (Real.log (2 / a) / Real.log 2) ^ (1 / (2 : ℝ)) =
      Real.sqrt (Real.log (2 / a)) / Real.sqrt (Real.log 2) := by
    have hlog2a_nn : 0 ≤ Real.log (2 / a) := Real.log_nonneg (by linarith)
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div hlog2a_nn]
  rw [hsqrt_eq, ← mul_div_assoc, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlog_le)
    (div_nonneg zero_le_two (Real.sqrt_nonneg _))

/-- **Lemma D.11 (`lem:truncatedNormalSubgaussianity`)**: For any $\mu \in \mathbb{R}$ and
measurable $S \subseteq \mathbb{R}$ with $a = \mathcal{N}(S; \mu, 1) > 0$, let
$\xi \sim \mathcal{N}(\mu, 1, S)$ and $\mu_S = \mathbb{E}[\xi]$. Then
$\xi - \mu_S \in L^{\psi_2}(\mathcal{N}(\mu, 1, S))$ and
$$\|\xi - \mu_S\|_{\psi_2} \le \frac{4}{\sqrt{\log 2}} \sqrt{1 + \log\frac{1}{a}}.$$ -/
theorem psiOrliczNorm_two_sub_mean_truncatedNormalMeasure_le (μ : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) (ha : 0 < (gaussianReal μ 1).real S) :
    let ν := truncatedNormalMeasure μ 1 S
    let μS := ∫ z, z ∂ν
    MemOrliczPsi 2 (fun z ↦ z - μS) ν ∧
      psiOrliczNorm 2 (fun z ↦ z - μS) ν ≤
        (4 / Real.sqrt (Real.log 2)) *
          Real.sqrt (1 + Real.log (1 / (gaussianReal μ 1).real S)) := by
  intro ν μS
  set a := (gaussianReal μ 1).real S
  have ha_ne : gaussianReal μ 1 S ≠ 0 := by
    intro h0
    have : a = 0 := by simp [a, measureReal_def, h0]
    linarith
  have hprob : IsProbabilityMeasure ν := isProbabilityMeasure_truncatedNormalMeasure ha_ne
  obtain ⟨hmem_loc, hle_loc⟩ := psiOrliczNorm_two_sub_loc_truncatedNormalMeasure_le μ hS ha
  have hmeas_loc : AEStronglyMeasurable (fun z : ℝ ↦ z - μ) ν :=
    (continuous_id.sub continuous_const).aestronglyMeasurable
  obtain ⟨hmem_c, hle_c⟩ :=
    psiOrliczNorm_centered_le (by norm_num : (1 : ℝ) ≤ 2) hmeas_loc hmem_loc
  have hint_id : Integrable id ν := (memLp_id_truncatedNormalMeasure μ 1 S 1).integrable le_rfl
  have hint_sub : ∫ z, (z - μ) ∂ν = μS - μ := by
    have h := integral_sub hint_id (integrable_const μ)
    simpa [μS, id_eq, integral_const, probReal_univ] using h
  have hfun : (fun z : ℝ ↦ (z - μ) - ∫ x, (x - μ) ∂ν) = fun z ↦ z - μS := by
    ext z
    rw [hint_sub]
    ring
  rw [hfun] at hmem_c hle_c
  refine ⟨hmem_c, hle_c.trans ?_⟩
  calc 2 * psiOrliczNorm 2 (fun z ↦ z - μ) ν
      ≤ 2 * ((2 / Real.sqrt (Real.log 2)) * Real.sqrt (1 + Real.log (1 / a))) :=
        mul_le_mul_of_nonneg_left hle_loc zero_le_two
    _ = (4 / Real.sqrt (Real.log 2)) * Real.sqrt (1 + Real.log (1 / a)) := by ring

/-- Centered quadratic exponential moment bound for $z \sim \mathcal{N}(\mu, 1, S)$ around its
truncated mean $\mu_S = \mathbb{E}[z]$:
$$\mathbb{E}_{z \sim \mathcal{N}(\mu, 1, S)}\left[\exp\left(\frac{(z - \mu_S)^2}{16}\right)\right]
  \le \frac{4}{a}.$$ -/
theorem integral_exp_sq_div_sixteen_sub_mean_truncatedNormalMeasure_le (μ : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) (ha : 0 < (gaussianReal μ 1).real S) :
    let ν := truncatedNormalMeasure μ 1 S
    ∫ z, Real.exp ((z - ∫ y, y ∂ν) ^ 2 / 16) ∂ν ≤ 4 / (gaussianReal μ 1).real S := by
  intro ν
  set a := (gaussianReal μ 1).real S
  set μS := ∫ y, y ∂ν
  have ha_ne : gaussianReal μ 1 S ≠ 0 := by
    intro h0
    have : a = 0 := by simp [a, measureReal_def, h0]
    linarith
  have hprob : IsProbabilityMeasure ν := isProbabilityMeasure_truncatedNormalMeasure ha_ne
  have ha_le1 : a ≤ 1 := measureReal_le_one
  have h1a : 1 ≤ 1 / a := (one_le_div ha).mpr ha_le1
  have hlog_nn : 0 ≤ 2 * Real.log (1 / a) := by
    have := Real.log_nonneg h1a; positivity
  have hmean := abs_mean_sub_truncatedNormalMeasure_le μ hS ha
  have hmean_sq : (μ - μS) ^ 2 / 4 ≤ Real.log (1 / a) + 1 / 2 := by
    have h1 : (μ - μS) ^ 2 ≤ (Real.sqrt (2 * Real.log (1 / a)) + 1) ^ 2 := by
      rw [← sq_abs (μ - μS)]
      exact pow_le_pow_left₀ (abs_nonneg _) hmean 2
    have h2 : (Real.sqrt (2 * Real.log (1 / a)) + 1) ^ 2 ≤
        2 * (Real.sqrt (2 * Real.log (1 / a))) ^ 2 + 2 * 1 ^ 2 := by
      have : 0 ≤ (Real.sqrt (2 * Real.log (1 / a)) - 1) ^ 2 := sq_nonneg _
      linarith
    rw [Real.sq_sqrt hlog_nn] at h2
    linarith
  have hexp_mean : Real.exp ((μ - μS) ^ 2 / 4) ≤ Real.exp (1 / 2) / a := by
    calc Real.exp ((μ - μS) ^ 2 / 4)
        ≤ Real.exp (Real.log (1 / a) + 1 / 2) := Real.exp_le_exp.mpr hmean_sq
      _ = (1 / a) * Real.exp (1 / 2) := by
          rw [Real.exp_add, Real.exp_log (one_div_pos.mpr ha)]
      _ = Real.exp (1 / 2) / a := by ring
  have hpt : ∀ z : ℝ,
      Real.exp ((z - μS) ^ 2 / 16) ≤
        Real.exp ((z - μ) ^ 2 / 4) + Real.exp (1 / 2) / a := by
    intro z
    by_cases hcmp : |z - μ| ≤ |μ - μS|
    · have habs : |z - μS| ≤ 2 * |μ - μS| := by
        have htri := abs_sub_le z μ μS
        linarith
      have hsq : (z - μS) ^ 2 / 16 ≤ (μ - μS) ^ 2 / 4 := by
        have := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [sq_abs, mul_pow, sq_abs] at this
        linarith
      have := (Real.exp_le_exp.mpr hsq).trans hexp_mean
      linarith [Real.exp_nonneg ((z - μ) ^ 2 / 4)]
    · push Not at hcmp
      have habs : |z - μS| ≤ 2 * |z - μ| := by
        have htri := abs_sub_le z μ μS
        linarith
      have hsq : (z - μS) ^ 2 / 16 ≤ (z - μ) ^ 2 / 4 := by
        have := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [sq_abs, mul_pow, sq_abs] at this
        linarith
      have := Real.exp_le_exp.mpr hsq
      have : 0 ≤ Real.exp (1 / 2) / a := by positivity
      linarith
  have hint_exp4 : Integrable (fun z ↦ Real.exp ((z - μ) ^ 2 / 4)) ν := by
    have hlint := lintegral_exp_sq_div_four_truncatedNormalMeasure_le μ hS ha
    exact ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mpr
      (hlint.trans_lt ENNReal.ofReal_lt_top)⟩
  have hbound4 : ∫ z, Real.exp ((z - μ) ^ 2 / 4) ∂ν ≤ Real.sqrt 2 / a := by
    dsimp only [ν]
    exact integral_exp_sq_div_four_truncatedNormalMeasure_le μ hS ha
  calc ∫ z, Real.exp ((z - μS) ^ 2 / 16) ∂ν
      ≤ ∫ z, (Real.exp ((z - μ) ^ 2 / 4) + Real.exp (1 / 2) / a) ∂ν :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
          (hint_exp4.add (integrable_const _)) (ae_of_all _ hpt)
    _ = (∫ z, Real.exp ((z - μ) ^ 2 / 4) ∂ν) + Real.exp (1 / 2) / a := by
        rw [integral_add hint_exp4 (integrable_const _), integral_const, probReal_univ, one_smul]
    _ ≤ Real.sqrt 2 / a + Real.exp (1 / 2) / a := add_le_add hbound4 le_rfl
    _ ≤ 4 / a := by
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ ha.le
        have hsqrt2 : Real.sqrt 2 ≤ 2 := by
          rw [← Real.sqrt_sq zero_le_two]
          exact Real.sqrt_le_sqrt (by norm_num)
        have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        linarith

end TruncatedNormalSubgaussianity

/-! ### Section 2: Truncated Gaussian sample-average concentration (Proposition E.7) -/

section TruncatedGaussianConcentration

private lemma exp_sub_one_sub_le_sq_mul_exp_sq (u : ℝ) :
    Real.exp u - 1 - u ≤ u ^ 2 * Real.exp (u ^ 2) := by
  by_cases h1 : |u| ≤ 1
  · have h := abs_le.mp (Real.exp_bound (x := u) h1 (n := 2) (by norm_num))
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one] at h
    rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial_succ], sq_abs] at h
    nlinarith [Real.one_le_exp (sq_nonneg u), sq_nonneg u]
  · push Not at h1
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu] at h1
      have hu_sq : u ≤ u ^ 2 := by nlinarith
      have h1_sq : 1 ≤ u ^ 2 := by nlinarith
      have hexp : Real.exp u ≤ Real.exp (u ^ 2) := Real.exp_le_exp.mpr hu_sq
      nlinarith [Real.exp_nonneg (u ^ 2)]
    · rw [abs_of_nonpos hu] at h1
      have hexp1 : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu
      have h_neg_sq : -u ≤ u ^ 2 := by nlinarith
      nlinarith [Real.one_le_exp (sq_nonneg u), sq_nonneg u]

private lemma hasSubgaussianMGF_of_memOrliczPsi_two_centered {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (hZ : AEStronglyMeasurable Z μ) (hmem : MemOrliczPsi 2 Z μ)
    (hmean : ∫ ω, Z ω ∂μ = 0) {σ : ℝ} (hσ : 0 < σ) (hle : psiOrliczNorm 2 Z μ ≤ σ) :
    HasSubgaussianMGF Z ⟨8 * σ ^ 2, by positivity⟩ μ := by
  have hintZ : Integrable Z μ := hmem.integrable zero_lt_two hZ
  set cNN : ℝ≥0 := ⟨σ, hσ.le⟩
  have hcNN_pos : 0 < cNN := NNReal.coe_pos.mp hσ
  have he_le : eOrliczPsiNorm 2 Z μ ≤ (cNN : ℝ≥0∞) := by
    calc eOrliczPsiNorm 2 Z μ
        = ENNReal.ofReal (psiOrliczNorm 2 Z μ) := by
          rw [psiOrliczNorm_def, ENNReal.ofReal_toReal hmem]
      _ ≤ ENNReal.ofReal σ := ENNReal.ofReal_le_ofReal hle
      _ = (cNN : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal (p := cNN)
  have hlint2 : ∫⁻ ω, ENNReal.ofReal (Real.exp ((|Z ω| / (cNN : ℝ)) ^ (2 : ℝ))) ∂μ ≤ 2 :=
    (eOrliczPsiNorm_le_coe_iff_lintegral_exp_le_two zero_lt_two hZ hcNN_pos).mp he_le
  have hlint_sq : ∫⁻ ω, ENNReal.ofReal (Real.exp (Z ω ^ 2 / σ ^ 2)) ∂μ ≤ 2 := by
    refine (lintegral_mono fun ω ↦ ?_).trans hlint2
    rw [Real.rpow_two, div_pow, sq_abs]
    rfl
  have hmeas_exp : AEStronglyMeasurable (fun ω ↦ Real.exp (Z ω ^ 2 / σ ^ 2)) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable
      ((continuous_pow 2 |>.div_const (σ ^ 2)).comp_aestronglyMeasurable hZ)
  have hint_exp_sq : Integrable (fun ω ↦ Real.exp (Z ω ^ 2 / σ ^ 2)) μ :=
    ⟨hmeas_exp,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mpr
        (hlint_sq.trans_lt ENNReal.ofNat_lt_top)⟩
  have hint_sq_le2 : ∫ ω, Real.exp (Z ω ^ 2 / σ ^ 2) ∂μ ≤ 2 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
      hint_exp_sq.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_two (by simpa using hlint_sq)
  have hpt_dom : ∀ (t : ℝ) (ω : Ω),
      Real.exp (t * Z ω) ≤ Real.exp (σ ^ 2 * t ^ 2 / 4) * Real.exp (Z ω ^ 2 / σ ^ 2) := by
    intro t ω
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ (Z ω / σ - σ * t / 2) ^ 2 := sq_nonneg _
    have hexpand : (Z ω / σ - σ * t / 2) ^ 2 =
        Z ω ^ 2 / σ ^ 2 + σ ^ 2 * t ^ 2 / 4 - t * Z ω := by
      field_simp [hσ.ne']; ring
    linarith
  have hint_exp_mul : ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * Z ω)) μ := by
    intro t
    refine (hint_exp_sq.const_mul (Real.exp (σ ^ 2 * t ^ 2 / 4))).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable (hZ.const_mul t))
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact hpt_dom t ω
  refine ⟨hint_exp_mul, fun t ↦ ?_⟩
  rw [mgf]
  dsimp only
  by_cases ht : σ ^ 2 * t ^ 2 ≤ 1 / 2
  · have hpt_small : ∀ ω : Ω,
        Real.exp (t * Z ω) ≤
          1 + t * Z ω + 2 * σ ^ 2 * t ^ 2 * Real.exp (Z ω ^ 2 / σ ^ 2) := by
      intro ω
      set y := Z ω ^ 2 / σ ^ 2
      have htz_sq : (t * Z ω) ^ 2 = (σ ^ 2 * t ^ 2) * y := by
        dsimp [y]; field_simp [hσ.ne']
      have htz_le : (t * Z ω) ^ 2 ≤ y / 2 := by
        rw [htz_sq]; nlinarith [div_nonneg (sq_nonneg (Z ω)) (sq_nonneg σ)]
      have hy_exp : y ≤ 2 * Real.exp (y / 2) := by
        linarith [Real.add_one_le_exp (y / 2)]
      have hprod : (t * Z ω) ^ 2 * Real.exp ((t * Z ω) ^ 2) ≤
          2 * σ ^ 2 * t ^ 2 * Real.exp y := by
        calc (t * Z ω) ^ 2 * Real.exp ((t * Z ω) ^ 2)
            ≤ ((σ ^ 2 * t ^ 2) * y) * Real.exp (y / 2) := by
              rw [← htz_sq]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htz_le) (sq_nonneg _)
          _ ≤ (σ ^ 2 * t ^ 2) * (2 * Real.exp (y / 2)) * Real.exp (y / 2) := by
              have : 0 ≤ (σ ^ 2 * t ^ 2) * Real.exp (y / 2) := by positivity
              nlinarith
          _ = 2 * σ ^ 2 * t ^ 2 * Real.exp (y / 2 + y / 2) := by
              rw [Real.exp_add]; ring
          _ = 2 * σ ^ 2 * t ^ 2 * Real.exp y := by
              rw [add_halves]
      linarith [exp_sub_one_sub_le_sq_mul_exp_sq (t * Z ω)]
    have hint_1t : Integrable (fun ω ↦ 1 + t * Z ω) μ :=
      (integrable_const (1 : ℝ)).add (hintZ.const_mul t)
    calc ∫ ω, Real.exp (t * Z ω) ∂μ
        ≤ ∫ ω, ((1 + t * Z ω) + 2 * σ ^ 2 * t ^ 2 * Real.exp (Z ω ^ 2 / σ ^ 2)) ∂μ :=
          integral_mono (hint_exp_mul t) (hint_1t.add (hint_exp_sq.const_mul _)) hpt_small
      _ = 1 + t * (∫ ω, Z ω ∂μ) +
            2 * σ ^ 2 * t ^ 2 * ∫ ω, Real.exp (Z ω ^ 2 / σ ^ 2) ∂μ := by
          rw [integral_add hint_1t (hint_exp_sq.const_mul _),
            integral_add (integrable_const (1 : ℝ)) (hintZ.const_mul t),
            integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
      _ ≤ 1 + 4 * σ ^ 2 * t ^ 2 := by
          rw [hmean, mul_zero, add_zero]
          have : 0 ≤ 2 * σ ^ 2 * t ^ 2 := by positivity
          nlinarith
      _ ≤ Real.exp (8 * σ ^ 2 * t ^ 2 / 2) := by
          rw [show 8 * σ ^ 2 * t ^ 2 / 2 = 4 * σ ^ 2 * t ^ 2 by ring]
          linarith [Real.add_one_le_exp (4 * σ ^ 2 * t ^ 2)]
  · push Not at ht
    calc ∫ ω, Real.exp (t * Z ω) ∂μ
        ≤ ∫ ω, Real.exp (σ ^ 2 * t ^ 2 / 4) * Real.exp (Z ω ^ 2 / σ ^ 2) ∂μ :=
          integral_mono (hint_exp_mul t) (hint_exp_sq.const_mul _) (hpt_dom t)
      _ = Real.exp (σ ^ 2 * t ^ 2 / 4) * ∫ ω, Real.exp (Z ω ^ 2 / σ ^ 2) ∂μ :=
          integral_const_mul _ _
      _ ≤ Real.exp (σ ^ 2 * t ^ 2 / 4) * 2 :=
          mul_le_mul_of_nonneg_left hint_sq_le2 (Real.exp_nonneg _)
      _ ≤ Real.exp (σ ^ 2 * t ^ 2 / 4) * Real.exp 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
          linarith [Real.add_one_le_exp (1 : ℝ)]
      _ = Real.exp (σ ^ 2 * t ^ 2 / 4 + 1) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (8 * σ ^ 2 * t ^ 2 / 2) :=
          Real.exp_le_exp.mpr (by linarith)

/-- Centered sub-Gaussian MGF property of a one-dimensional truncated Gaussian random variable
$Y \sim \mathcal{N}(\nu, 1, T)$ with $a = \mathcal{N}(T; \nu, 1) > 0$. -/
theorem hasSubgaussianMGF_sub_mean_truncatedNormalMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν : ℝ} {T : Set ℝ}
    (hT : MeasurableSet T) (ha : 0 < (gaussianReal ν 1).real T)
    {Y : Ω → ℝ} (hY : HasLaw Y (truncatedNormalMeasure ν 1 T) P) :
    let μT := truncatedNormalMeasure ν 1 T
    let mT := ∫ z, z ∂μT
    let a := (gaussianReal ν 1).real T
    HasSubgaussianMGF (fun ω ↦ Y ω - mT)
      ⟨(128 / Real.log 2) * (1 + Real.log (1 / a)), by
        have h1a : 0 ≤ Real.log (1 / a) :=
          Real.log_nonneg ((one_le_div ha).mpr measureReal_le_one)
        exact mul_pos (div_pos (by norm_num) (Real.log_pos one_lt_two)) (by linarith) |>.le⟩ P := by
  intro μT mT a
  have ha_ne : gaussianReal ν 1 T ≠ 0 := by
    intro h0
    have : a = 0 := by simp [a, measureReal_def, h0]
    linarith
  have hprob : IsProbabilityMeasure μT := isProbabilityMeasure_truncatedNormalMeasure ha_ne
  obtain ⟨hmem, hle⟩ := psiOrliczNorm_two_sub_mean_truncatedNormalMeasure_le ν hT ha
  have ha_le1 : a ≤ 1 := measureReal_le_one
  have h1a_nn : 0 ≤ Real.log (1 / a) := Real.log_nonneg ((one_le_div ha).mpr ha_le1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set σ := (4 / Real.sqrt (Real.log 2)) * Real.sqrt (1 + Real.log (1 / a))
  have hσ_pos : 0 < σ := by positivity
  have hint_id : Integrable id μT := (memLp_id_truncatedNormalMeasure ν 1 T 1).integrable le_rfl
  have hmean0 : ∫ z, (z - mT) ∂μT = 0 := by
    have h := integral_sub hint_id (integrable_const mT)
    simpa [mT, id_eq, integral_const, probReal_univ] using h
  have hsg_μT : HasSubgaussianMGF (fun z ↦ z - mT) ⟨8 * σ ^ 2, by positivity⟩ μT :=
    hasSubgaussianMGF_of_memOrliczPsi_two_centered
      (continuous_id.sub continuous_const).aestronglyMeasurable hmem hmean0 hσ_pos hle
  have hσ_sq : 8 * σ ^ 2 = (128 / Real.log 2) * (1 + Real.log (1 / a)) := by
    dsimp [σ]
    rw [mul_pow, div_pow, Real.sq_sqrt hlog2_pos.le, Real.sq_sqrt (by positivity)]
    ring
  have hsg_eq : (⟨8 * σ ^ 2, by positivity⟩ : ℝ≥0) =
      ⟨(128 / Real.log 2) * (1 + Real.log (1 / a)), by positivity⟩ :=
    Subtype.ext hσ_sq
  rw [hsg_eq] at hsg_μT
  dsimp only [μT] at hsg_μT
  rw [← hY.map_eq] at hsg_μT
  exact HasSubgaussianMGF.of_map hY.aemeasurable hsg_μT

/-- **Proposition E.7 (`prop:truncatedGaussianConcentration`, exponential tail bound)**:
Let $Y_1, \dots, Y_n$ ($n \ge 1$) be i.i.d. samples from the truncated Gaussian
$\mathcal{N}(\nu, 1, T)$ for measurable $T \subseteq \mathbb{R}$ with
$a = \mathcal{N}(T; \nu, 1) > 0$, and let $m_T = \mathbb{E}_{z \sim \mathcal{N}(\nu, 1, T)}[z]$.
Then for any $\zeta \ge 0$,
$$\Pr\left(\left|\frac{1}{n} \sum_{i < n} Y_i - m_T\right| \ge \zeta\right)
  \le 2 \exp\left(- \frac{(\log 2) n \zeta^2}{256 (1 + \log(1 / a))}\right).$$ -/
theorem measureReal_abs_avg_sub_mean_truncatedNormalMeasure_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν : ℝ} {T : Set ℝ}
    (hT : MeasurableSet T) (ha : 0 < (gaussianReal ν 1).real T)
    {n : ℕ} (hn : 0 < n) {Y : Fin n → Ω → ℝ}
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) (truncatedNormalMeasure ν 1 T) P)
    {ζ : ℝ} (hζ : 0 ≤ ζ) :
    let mT := ∫ z, z ∂(truncatedNormalMeasure ν 1 T)
    let a := (gaussianReal ν 1).real T
    P.real {ω | ζ ≤ |(1 / (n : ℝ)) * (∑ i : Fin n, Y i ω) - mT|} ≤
      2 * Real.exp (-((Real.log 2 / 256) * (n : ℝ) * ζ ^ 2 / (1 + Real.log (1 / a)))) := by
  intro mT a
  have ha_le1 : a ≤ 1 := measureReal_le_one
  have h1a_nn : 0 ≤ Real.log (1 / a) := Real.log_nonneg ((one_le_div ha).mpr ha_le1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let c : ℝ≥0 := ⟨(128 / Real.log 2) * (1 + Real.log (1 / a)), by positivity⟩
  have hsg : ∀ i : Fin n, HasSubgaussianMGF (fun ω ↦ Y i ω - mT) c P :=
    fun i ↦ hasSubgaussianMGF_sub_mean_truncatedNormalMeasure hT ha (hlaw i)
  have hindep_c : iIndepFun (fun i ω ↦ Y i ω - mT) P :=
    hindep.comp (fun _ z ↦ z - mT) (fun _ ↦ measurable_id.sub measurable_const)
  have htail := hindep_c.measureReal_abs_sum_mul_ge_le_of_iIndepFun_const
    hsg (fun _ : Fin n ↦ 1 / (n : ℝ)) hζ
  have hsum_eq : ∀ ω : Ω,
      (∑ i : Fin n, (1 / (n : ℝ)) * (Y i ω - mT)) =
        (1 / (n : ℝ)) * (∑ i : Fin n, Y i ω) - mT := by
    intro ω
    rw [← Finset.mul_sum]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hn_pos.ne']
  simp_rw [hsum_eq] at htail
  have hsum_w : (∑ _i : Fin n, (1 / (n : ℝ)) ^ 2) = 1 / (n : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hden : 1 + Real.log (1 / a) ≠ 0 := by linarith
  have hexp_eq : -ζ ^ 2 / (2 * ((c : ℝ) * ∑ _i : Fin n, (1 / (n : ℝ)) ^ 2)) =
      -((Real.log 2 / 256) * (n : ℝ) * ζ ^ 2 / (1 + Real.log (1 / a))) := by
    rw [hsum_w]
    change -ζ ^ 2 / (2 * (((128 / Real.log 2) * (1 + Real.log (1 / a))) * (1 / (n : ℝ)))) =
      -((Real.log 2 / 256) * (n : ℝ) * ζ ^ 2 / (1 + Real.log (1 / a)))
    field_simp [hlog2_pos.ne', hn_pos.ne', hden]
    ring
  rwa [hexp_eq] at htail

/-- **Proposition E.7 (`prop:truncatedGaussianConcentration`, sample-complexity form)**:
Under the hypotheses of `measureReal_abs_avg_sub_mean_truncatedNormalMeasure_le`, if
$\zeta > 0$, $\delta > 0$, and
$$n \ge \frac{256}{\log 2} \cdot \frac{1 + \log(1 / a)}{\zeta^2} \cdot \log\frac{2}{\delta},$$
then
$$\Pr\left(\left|\frac{1}{n} \sum_{i < n} Y_i - m_T\right| \ge \zeta\right) \le \delta.$$ -/
theorem measureReal_abs_avg_sub_mean_truncatedNormalMeasure_le_delta {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {ν : ℝ} {T : Set ℝ}
    (hT : MeasurableSet T) (ha : 0 < (gaussianReal ν 1).real T)
    {n : ℕ} (hn : 0 < n) {Y : Fin n → Ω → ℝ}
    (hindep : iIndepFun Y P) (hlaw : ∀ i, HasLaw (Y i) (truncatedNormalMeasure ν 1 T) P)
    {ζ δ : ℝ} (hζ : 0 < ζ) (hδ : 0 < δ)
    (hsample : (256 / Real.log 2) * ((1 + Real.log (1 / (gaussianReal ν 1).real T)) / ζ ^ 2) *
      Real.log (2 / δ) ≤ (n : ℝ)) :
    let mT := ∫ z, z ∂(truncatedNormalMeasure ν 1 T)
    P.real {ω | ζ ≤ |(1 / (n : ℝ)) * (∑ i : Fin n, Y i ω) - mT|} ≤ δ := by
  intro mT
  set a := (gaussianReal ν 1).real T
  have ha_le1 : a ≤ 1 := measureReal_le_one
  have h1a_nn : 0 ≤ Real.log (1 / a) := Real.log_nonneg ((one_le_div ha).mpr ha_le1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hden_pos : 0 < 1 + Real.log (1 / a) := by linarith
  refine (measureReal_abs_avg_sub_mean_truncatedNormalMeasure_le
    hT ha hn hindep hlaw hζ.le).trans ?_
  have hexp_le : Real.exp (-((Real.log 2 / 256) * (n : ℝ) * ζ ^ 2 / (1 + Real.log (1 / a)))) ≤
      δ / 2 := by
    rw [← Real.exp_log (div_pos hδ zero_lt_two)]
    refine Real.exp_le_exp.mpr ?_
    have hlog_neg : Real.log (δ / 2) = -Real.log (2 / δ) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog_neg, neg_le_neg_iff, le_div_iff₀ hden_pos]
    have hmul := mul_le_mul_of_nonneg_right hsample
      (show 0 ≤ (Real.log 2 / 256) * ζ ^ 2 by positivity)
    have hsimpl : (256 / Real.log 2) * ((1 + Real.log (1 / a)) / ζ ^ 2) * Real.log (2 / δ) *
        ((Real.log 2 / 256) * ζ ^ 2) = Real.log (2 / δ) * (1 + Real.log (1 / a)) := by
      field_simp [hlog2_pos.ne', hζ.ne']
    linarith
  linarith

end TruncatedGaussianConcentration

end Papers.arxiv_2602_12534

end
