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

public import Papers.arxiv_2602_12534.TruncatedGaussianSubgaussian

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Truncated Gaussian Change-of-Measure and Nested Mean Comparison

Change-of-measure inequalities and expectation comparison bounds between nested one-dimensional
truncated Gaussian distributions $\mathcal{N}(\nu, 1, S)$ and $\mathcal{N}(\nu, 1, T)$ for
$S \subseteq T$ from Appendix E of *Linear Regression with Unknown Truncation Beyond Gaussian
Features* (`arXiv:2602.12534v2`):

1. **Change of measure (`prop:changeOfMeasure`)**:
   - `truncatedNormalMeasure_real_le_mul_of_subset`,
     `integral_truncatedNormalMeasure_le_mul_of_subset`.
2. **Variance upper bound and nested expectation difference (`lem:expectationDifferenceBound`)**:
   - `variance_id_truncatedNormalMeasure_le`,
     `abs_mean_truncatedNormalMeasure_sub_le_of_subset`.

## Main declarations

- `Papers.«arxiv-2602.12534».truncatedNormalMeasure_real_le_mul_of_subset`
- `Papers.«arxiv-2602.12534».integral_truncatedNormalMeasure_le_mul_of_subset`
- `Papers.«arxiv-2602.12534».variance_id_truncatedNormalMeasure_le`
- `Papers.«arxiv-2602.12534».abs_mean_truncatedNormalMeasure_sub_le_of_subset`

## Source correspondence

- `prop:changeOfMeasure`: `truncatedNormalMeasure_real_le_mul_of_subset`,
  `integral_truncatedNormalMeasure_le_mul_of_subset`
- `lem:expectationDifferenceBound`: `variance_id_truncatedNormalMeasure_le`,
  `abs_mean_truncatedNormalMeasure_sub_le_of_subset`

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_12534

/-! ### Section 1: Change of measure between truncated Gaussians (Proposition E.8) -/

section ChangeOfMeasure

/-- **Proposition E.8 (`prop:changeOfMeasure`)**: For any $\nu \in \mathbb{R}$, sets
$S \subseteq T \subseteq \mathbb{R}$, and event $E \subseteq \mathbb{R}$,
$$\Pr_{z \sim \mathcal{N}(\nu, 1, S)}(E) \le
  \frac{\mathcal{N}(T; \nu, 1)}{\mathcal{N}(S; \nu, 1)} \cdot
  \Pr_{z \sim \mathcal{N}(\nu, 1, T)}(E).$$ -/
theorem truncatedNormalMeasure_real_le_mul_of_subset (ν : ℝ) {S T : Set ℝ} (hST : S ⊆ T)
    (E : Set ℝ) :
    (truncatedNormalMeasure ν 1 S).real E ≤
      ((gaussianReal ν 1).real T / (gaussianReal ν 1).real S) *
        (truncatedNormalMeasure ν 1 T).real E := by
  set γ := gaussianReal ν 1
  by_cases hS0 : γ.real S = 0
  · have hμ0 : γ S = 0 := (measureReal_eq_zero_iff (μ := γ)).mp hS0
    rw [truncatedNormalMeasure_eq_zero_iff.mpr hμ0, measureReal_zero_apply]
    positivity
  · have hS_pos : 0 < γ.real S := lt_of_le_of_ne measureReal_nonneg (Ne.symm hS0)
    have hT_pos : 0 < γ.real T := hS_pos.trans_le (measureReal_mono hST (measure_ne_top _ _))
    have hS_eq : (truncatedNormalMeasure ν 1 S).real E =
        (γ.real S)⁻¹ * (γ.restrict S).real E := by
      simp [truncatedNormalMeasure_def, ProbabilityTheory.cond, measureReal_def,
        smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]; rfl
    have hT_eq : (truncatedNormalMeasure ν 1 T).real E =
        (γ.real T)⁻¹ * (γ.restrict T).real E := by
      simp [truncatedNormalMeasure_def, ProbabilityTheory.cond, measureReal_def,
        smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]; rfl
    rw [hS_eq, hT_eq]
    have hle : (γ.restrict S).real E ≤ (γ.restrict T).real E := by
      rw [measureReal_def, measureReal_def]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_mono hST le_rfl E)
    calc (γ.real S)⁻¹ * (γ.restrict S).real E
        ≤ (γ.real S)⁻¹ * (γ.restrict T).real E :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hS_pos.le)
      _ = (γ.real T / γ.real S) * ((γ.real T)⁻¹ * (γ.restrict T).real E) := by
          field_simp [hS_pos.ne', hT_pos.ne']

/-- Expectation form of **Proposition E.8 (`prop:changeOfMeasure`)** for any nonnegative function
$f : \mathbb{R} \to \mathbb{R}_{\ge 0}$ integrable under $\mathcal{N}(\nu, 1, T)$ with
$S \subseteq T \subseteq \mathbb{R}$:
$$\mathbb{E}_{z \sim \mathcal{N}(\nu, 1, S)}[f(z)] \le
  \frac{\mathcal{N}(T; \nu, 1)}{\mathcal{N}(S; \nu, 1)} \cdot
  \mathbb{E}_{z \sim \mathcal{N}(\nu, 1, T)}[f(z)].$$ -/
theorem integral_truncatedNormalMeasure_le_mul_of_subset (ν : ℝ) {S T : Set ℝ} (hST : S ⊆ T)
    {f : ℝ → ℝ} (hf : ∀ z, 0 ≤ f z)
    (hint : Integrable f (truncatedNormalMeasure ν 1 T)) :
    ∫ z, f z ∂(truncatedNormalMeasure ν 1 S) ≤
      ((gaussianReal ν 1).real T / (gaussianReal ν 1).real S) *
        ∫ z, f z ∂(truncatedNormalMeasure ν 1 T) := by
  set γ := gaussianReal ν 1
  by_cases hS0 : γ.real S = 0
  · have hμ0 : γ S = 0 := (measureReal_eq_zero_iff (μ := γ)).mp hS0
    rw [truncatedNormalMeasure_eq_zero_iff.mpr hμ0, integral_zero_measure]
    exact mul_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg) (integral_nonneg hf)
  · have hS_pos : 0 < γ.real S := lt_of_le_of_ne measureReal_nonneg (Ne.symm hS0)
    have hT_pos : 0 < γ.real T := hS_pos.trans_le (measureReal_mono hST (measure_ne_top _ _))
    have hT_ne : γ T ≠ 0 := by
      intro h0
      have : γ.real T = 0 := by simp [γ, measureReal_def, h0]
      linarith
    have hint_T : Integrable f (γ.restrict T) := by
      rw [truncatedNormalMeasure_def, ProbabilityTheory.cond] at hint
      have hsmul := hint.smul_measure (measure_ne_top γ T)
      rwa [smul_smul, ENNReal.mul_inv_cancel hT_ne (measure_ne_top γ T), one_smul] at hsmul
    rw [truncatedNormalMeasure_def, truncatedNormalMeasure_def, ProbabilityTheory.cond,
      ProbabilityTheory.cond, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_inv, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, smul_eq_mul,
      smul_eq_mul]
    have hle : ∫ z, f z ∂(γ.restrict S) ≤ ∫ z, f z ∂(γ.restrict T) :=
      integral_mono_measure (Measure.restrict_mono hST le_rfl) (ae_of_all _ hf) hint_T
    calc (γ.real S)⁻¹ * ∫ z, f z ∂(γ.restrict S)
        ≤ (γ.real S)⁻¹ * ∫ z, f z ∂(γ.restrict T) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hS_pos.le)
      _ = (γ.real T / γ.real S) * ((γ.real T)⁻¹ * ∫ z, f z ∂(γ.restrict T)) := by
          field_simp [hS_pos.ne', hT_pos.ne']

end ChangeOfMeasure

/-! ### Section 2: Distance between expectations of nested truncated Gaussians (Lemma E.9) -/

section ExpectationDifferenceBound

/-- Upper bound on the variance and second moment around $\nu$ of a one-dimensional truncated
Gaussian $\mathcal{N}(\nu, 1, T)$ with $p_T = \mathcal{N}(T; \nu, 1) > 0$:
$$\mathrm{Var}_{z \sim \mathcal{N}(\nu, 1, T)}[z]
  \le \mathbb{E}_{z \sim \mathcal{N}(\nu, 1, T)}[(z - \nu)^2]
  \le 4 \left(1 + \log\frac{1}{p_T}\right).$$ -/
theorem variance_id_truncatedNormalMeasure_le (ν : ℝ) {T : Set ℝ} (hT : MeasurableSet T)
    (hpT : 0 < (gaussianReal ν 1).real T) :
    let μT := truncatedNormalMeasure ν 1 T
    variance id μT ≤ ∫ z, (z - ν) ^ 2 ∂μT ∧
      ∫ z, (z - ν) ^ 2 ∂μT ≤ 4 * (1 + Real.log (1 / (gaussianReal ν 1).real T)) := by
  intro μT
  set pT := (gaussianReal ν 1).real T
  have hpT_ne : gaussianReal ν 1 T ≠ 0 := by
    intro h0
    have : pT = 0 := by simp [pT, measureReal_def, h0]
    linarith
  have hprob : IsProbabilityMeasure μT := isProbabilityMeasure_truncatedNormalMeasure hpT_ne
  have hmem2 : MemLp id 2 μT := memLp_id_truncatedNormalMeasure ν 1 T 2
  have hint_id : Integrable (fun z : ℝ ↦ z) μT :=
    (memLp_id_truncatedNormalMeasure ν 1 T 1).integrable le_rfl
  set mT := ∫ z, z ∂μT
  have hvar_eq : variance id μT = ∫ z, (z - mT) ^ 2 ∂μT := by
    rw [variance_eq_integral hmem2.aemeasurable]
    simp [mT]
  have hint_sq_mT : Integrable (fun z ↦ (z - mT) ^ 2) μT :=
    (hmem2.sub (memLp_const mT)).integrable_sq
  have hint_sq_ν : Integrable (fun z ↦ (z - ν) ^ 2) μT :=
    (hmem2.sub (memLp_const ν)).integrable_sq
  have hint_lin : Integrable (fun z ↦ 2 * (mT - ν) * (z - mT)) μT :=
    (hint_id.sub (integrable_const mT)).const_mul (2 * (mT - ν))
  have hlin0 : ∫ z, 2 * (mT - ν) * (z - mT) ∂μT = 0 := by
    rw [integral_const_mul, integral_sub hint_id (integrable_const mT),
      integral_const, probReal_univ, one_smul]
    simp [mT]
  have hvar_le : variance id μT ≤ ∫ z, (z - ν) ^ 2 ∂μT := by
    rw [hvar_eq, ← add_zero (∫ z, (z - mT) ^ 2 ∂μT), ← hlin0,
      ← integral_add hint_sq_mT hint_lin]
    refine integral_mono (hint_sq_mT.add hint_lin) hint_sq_ν fun z ↦ ?_
    dsimp only [Pi.add_apply]
    have : 0 ≤ (mT - ν) ^ 2 := sq_nonneg (mT - ν)
    linarith
  refine ⟨hvar_le, ?_⟩
  set L := ∫ z, (z - ν) ^ 2 / 4 ∂μT
  have hint_L : Integrable (fun z ↦ (z - ν) ^ 2 / 4) μT := hint_sq_ν.div_const 4
  have hint_exp4 : Integrable (fun z ↦ Real.exp ((z - ν) ^ 2 / 4)) μT := by
    have hlint := lintegral_exp_sq_div_four_truncatedNormalMeasure_le ν hT hpT
    exact ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Real.exp_nonneg _)).mpr
      (hlint.trans_lt ENNReal.ofReal_lt_top)⟩
  have hpt_jensen : ∀ z : ℝ,
      Real.exp L * (1 + (z - ν) ^ 2 / 4 - L) ≤ Real.exp ((z - ν) ^ 2 / 4) := by
    intro z
    have h1 := Real.add_one_le_exp ((z - ν) ^ 2 / 4 - L)
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg L)
    have h3 : Real.exp L * (Real.exp ((z - ν) ^ 2 / 4 - L)) = Real.exp ((z - ν) ^ 2 / 4) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linarith
  have hint_lhs : Integrable (fun z ↦ Real.exp L * (1 + (z - ν) ^ 2 / 4 - L)) μT :=
    ((integrable_const (1 : ℝ)).add hint_L |>.sub (integrable_const L)).const_mul (Real.exp L)
  have hjensen : Real.exp L ≤ ∫ z, Real.exp ((z - ν) ^ 2 / 4) ∂μT := by
    calc Real.exp L
        = Real.exp L * ((1 : ℝ) + L - L) := by ring
      _ = Real.exp L * (∫ z, ((1 : ℝ) + (z - ν) ^ 2 / 4 - L) ∂μT) := by
          have hint_1L : Integrable (fun z ↦ (1 : ℝ) + (z - ν) ^ 2 / 4) μT :=
            (integrable_const (1 : ℝ)).add hint_L
          rw [integral_sub hint_1L (integrable_const L),
            integral_add (integrable_const (1 : ℝ)) hint_L,
            integral_const, integral_const, probReal_univ, one_smul, one_smul]
      _ = ∫ z, Real.exp L * (1 + (z - ν) ^ 2 / 4 - L) ∂μT := (integral_const_mul _ _).symm
      _ ≤ ∫ z, Real.exp ((z - ν) ^ 2 / 4) ∂μT := integral_mono hint_lhs hint_exp4 hpt_jensen
  have hexp_bound : ∫ z, Real.exp ((z - ν) ^ 2 / 4) ∂μT ≤ Real.sqrt 2 / pT := by
    dsimp only [μT, pT]
    exact integral_exp_sq_div_four_truncatedNormalMeasure_le ν hT hpT
  have hexp_le : Real.exp L ≤ Real.exp (1 + Real.log (1 / pT)) := by
    refine (hjensen.trans hexp_bound).trans ?_
    rw [Real.exp_add, Real.exp_log (one_div_pos.mpr hpT), mul_one_div]
    refine div_le_div_of_nonneg_right ?_ hpT.le
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      rw [← Real.sqrt_sq zero_le_two]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hL_le : L ≤ 1 + Real.log (1 / pT) := Real.exp_le_exp.mp hexp_le
  have h4L : ∫ z, (z - ν) ^ 2 ∂μT = 4 * L := by
    dsimp [L]
    rw [integral_div]
    ring
  linarith

/-- **Lemma E.9 (`lem:expectationDifferenceBound`)**: Let $\nu \in \mathbb{R}$ and let
$S \subseteq T \subseteq \mathbb{R}$ be measurable sets with
$p_S = \mathcal{N}(S; \nu, 1) > 0$ and $p_T = \mathcal{N}(T; \nu, 1)$. Then
$$\left|\mathbb{E}_{y \sim \mathcal{N}(\nu, 1, S)}[y] -
  \mathbb{E}_{z \sim \mathcal{N}(\nu, 1, T)}[z]\right|
  \le 12 \sqrt{\left(1 + \log\frac{1}{p_T}\right) \log\frac{p_T}{p_S}}.$$ -/
theorem abs_mean_truncatedNormalMeasure_sub_le_of_subset (ν : ℝ) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : S ⊆ T)
    (hpS : 0 < (gaussianReal ν 1).real S) :
    let pS := (gaussianReal ν 1).real S
    let pT := (gaussianReal ν 1).real T
    |(∫ y, y ∂(truncatedNormalMeasure ν 1 S)) -
        ∫ z, z ∂(truncatedNormalMeasure ν 1 T)| ≤
      12 * Real.sqrt ((1 + Real.log (1 / pT)) * Real.log (pT / pS)) := by
  intro pS pT
  set μS := truncatedNormalMeasure ν 1 S
  set μT := truncatedNormalMeasure ν 1 T
  set mS := ∫ y, y ∂μS
  set mT := ∫ z, z ∂μT
  have hpS_le_pT : pS ≤ pT := measureReal_mono hST (measure_ne_top _ _)
  have hpT_pos : 0 < pT := hpS.trans_le hpS_le_pT
  have hpT_le1 : pT ≤ 1 := measureReal_le_one
  have h1pT : 1 ≤ 1 / pT := (one_le_div hpT_pos).mpr hpT_le1
  have hlog_pT_nn : 0 ≤ Real.log (1 / pT) := Real.log_nonneg h1pT
  have hA_ge1 : 1 ≤ 1 + Real.log (1 / pT) := by linarith
  have h1_ratio : 1 ≤ pT / pS := (one_le_div hpS).mpr hpS_le_pT
  have hB_nn : 0 ≤ Real.log (pT / pS) := Real.log_nonneg h1_ratio
  set A := 1 + Real.log (1 / pT)
  set B := Real.log (pT / pS)
  have hAB_nn : 0 ≤ A * B := mul_nonneg (by linarith) hB_nn
  have hsqrt_nn : 0 ≤ Real.sqrt (A * B) := Real.sqrt_nonneg _
  by_cases hB_half : 1 / 2 ≤ B
  · have hmS_ν := abs_mean_sub_truncatedNormalMeasure_le ν hS hpS
    have hmT_ν := abs_mean_sub_truncatedNormalMeasure_le ν hT hpT_pos
    have htri : |mS - mT| ≤ |ν - mS| + |ν - mT| := by
      rw [abs_sub_comm ν mS]; exact abs_sub_le mS ν mT
    have hlog_pS_eq : Real.log (1 / pS) = Real.log (1 / pT) + B := by
      dsimp [B]
      rw [← Real.log_mul (one_div_pos.mpr hpT_pos).ne' (div_pos hpT_pos hpS).ne',
        show (1 / pT) * (pT / pS) = 1 / pS by field_simp [hpT_pos.ne', hpS.ne']]
    have hsqrt9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq zero_le_three]
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have h3_sqrt : 3 * Real.sqrt (A * B) = Real.sqrt (9 * (A * B)) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9), hsqrt9]
    have h2_sqrt : 2 * Real.sqrt (A * B) = Real.sqrt (4 * (A * B)) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
    have h1_le : (2 : ℝ) ≤ 3 * Real.sqrt (A * B) := by
      rw [← Real.sqrt_sq zero_le_two, h3_sqrt]; exact Real.sqrt_le_sqrt (by nlinarith)
    have h2_le : Real.sqrt (2 * Real.log (1 / pT)) ≤ 2 * Real.sqrt (A * B) := by
      rw [h2_sqrt]; exact Real.sqrt_le_sqrt (by nlinarith)
    have h3_le : Real.sqrt (2 * Real.log (1 / pS)) ≤ 3 * Real.sqrt (A * B) := by
      rw [h3_sqrt, hlog_pS_eq]; exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  · push Not at hB_half
    have hpT_ne : gaussianReal ν 1 T ≠ 0 := fun h0 ↦ by
      have : pT = 0 := by simp [pT, measureReal_def, h0]
      linarith
    have hprobT : IsProbabilityMeasure μT := isProbabilityMeasure_truncatedNormalMeasure hpT_ne
    have hprobS : IsProbabilityMeasure μS := isProbabilityMeasure_truncatedNormalMeasure (fun h0 ↦
      by
        have : pS = 0 := by simp [pS, measureReal_def, h0]
        linarith)
    have hint_idS : Integrable id μS := (memLp_id_truncatedNormalMeasure ν 1 S 1).integrable le_rfl
    have hint_idT : Integrable id μT := (memLp_id_truncatedNormalMeasure ν 1 T 1).integrable le_rfl
    have hmem2T : MemLp id 2 μT := memLp_id_truncatedNormalMeasure ν 1 T 2
    have hvar_T : ∫ z, (z - mT) ^ 2 ∂μT ≤ 4 * A := by
      obtain ⟨h1, h2⟩ := variance_id_truncatedNormalMeasure_le ν hT hpT_pos
      have hvar_eq : variance id μT = ∫ z, (z - mT) ^ 2 ∂μT := by
        rw [variance_eq_integral hmem2T.aemeasurable]; simp [mT]
      linarith
    have hdiff_int : pS * (mS - mT) =
        (∫ z, S.indicator (fun z ↦ (z - mT) * gaussianPDFReal ν 1 z) z) -
          ∫ z, T.indicator (fun z ↦ (z - mT) * gaussianPDFReal ν 1 z) z := by
      have hS_sub : ∫ y, (y - mT) ∂μS = mS - mT := by
        simpa [mS, id_eq, integral_const, probReal_univ] using
          integral_sub hint_idS (integrable_const mT)
      have hT_sub : ∫ z, (z - mT) ∂μT = 0 := by
        simpa [mT, id_eq, integral_const, probReal_univ] using
          integral_sub hint_idT (integrable_const mT)
      rw [integral_truncatedNormalMeasure_eq_indicator ν hS] at hS_sub
      rw [integral_truncatedNormalMeasure_eq_indicator ν hT] at hT_sub
      change pS⁻¹ * ∫ z, S.indicator (fun z ↦ (z - mT) * gaussianPDFReal ν 1 z) z =
        mS - mT at hS_sub
      change pT⁻¹ * ∫ z, T.indicator (fun z ↦ (z - mT) * gaussianPDFReal ν 1 z) z = 0 at hT_sub
      have h1 : ∫ z, S.indicator (fun z ↦ (z - mT) * gaussianPDFReal ν 1 z) z = pS * (mS - mT) := by
        rw [← hS_sub, mul_inv_cancel_left₀ hpS.ne']
      have h2 : ∫ z, T.indicator (fun z ↦ (z - mT) * gaussianPDFReal ν 1 z) z = 0 := by
        rw [← mul_zero pT, ← hT_sub, mul_inv_cancel_left₀ hpT_pos.ne']
      calc pS * (mS - mT) = pS * (mS - mT) - 0 := (sub_zero _).symm
        _ = (∫ z, S.indicator (fun z ↦ (z - mT) * gaussianPDFReal ν 1 z) z) -
              ∫ z, T.indicator (fun z ↦ (z - mT) * gaussianPDFReal ν 1 z) z := by
            rw [h1, h2]
    have hint_lin_pdf : Integrable (fun z ↦ (z - mT) * gaussianPDFReal ν 1 z) := by
      have hint : Integrable (fun z ↦ z - mT) (gaussianReal ν 1) :=
        ((memLp_id_gaussianReal 1).integrable le_rfl).sub (integrable_const mT)
      rw [integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero] at hint
      simpa only [smul_eq_mul, mul_comm] using hint
    have hint_sq_pdf : Integrable (fun z ↦ (z - mT) ^ 2 * gaussianPDFReal ν 1 z) := by
      have hmem : MemLp (fun z ↦ z - mT) 2 (gaussianReal ν 1) :=
        (memLp_id_gaussianReal 2).sub (memLp_const mT)
      have hint := hmem.integrable_sq
      rw [integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero] at hint
      simpa only [smul_eq_mul, mul_comm] using hint
    have hquad_ts : ∀ t : ℝ, 0 ≤ t →
        2 * t * (pS * |mS - mT|) ≤ t ^ 2 * (pT * (4 * A)) + (pT - pS) := by
      intro t ht
      have hpt : ∀ z : ℝ,
          2 * t * |S.indicator (fun z ↦ (z - mT) * gaussianPDFReal ν 1 z) z -
              T.indicator (fun z ↦ (z - mT) * gaussianPDFReal ν 1 z) z| ≤
            t ^ 2 * T.indicator (fun z ↦ (z - mT) ^ 2 * gaussianPDFReal ν 1 z) z +
              (T.indicator (gaussianPDFReal ν 1) z - S.indicator (gaussianPDFReal ν 1) z) := by
        intro z
        have hpdf_nn : 0 ≤ gaussianPDFReal ν 1 z := gaussianPDFReal_nonneg ν 1 z
        by_cases hzS : z ∈ S
        · have hzT : z ∈ T := hST hzS
          simp only [Set.indicator_of_mem hzS, Set.indicator_of_mem hzT, sub_self, abs_zero,
            mul_zero, add_zero]
          exact mul_nonneg (sq_nonneg t) (mul_nonneg (sq_nonneg _) hpdf_nn)
        · by_cases hzT : z ∈ T
          · simp only [Set.indicator_of_notMem hzS, Set.indicator_of_mem hzT, zero_sub, abs_neg,
              abs_mul, abs_of_nonneg hpdf_nn, sub_zero]
            have hsq : 0 ≤ (t * |z - mT| - 1) ^ 2 * gaussianPDFReal ν 1 z :=
              mul_nonneg (sq_nonneg _) hpdf_nn
            have hexp_sq : (t * |z - mT| - 1) ^ 2 * gaussianPDFReal ν 1 z =
                t ^ 2 * (z - mT) ^ 2 * gaussianPDFReal ν 1 z + gaussianPDFReal ν 1 z -
                  2 * t * (|z - mT| * gaussianPDFReal ν 1 z) := by
              calc (t * |z - mT| - 1) ^ 2 * gaussianPDFReal ν 1 z
                  = t ^ 2 * |z - mT| ^ 2 * gaussianPDFReal ν 1 z + gaussianPDFReal ν 1 z -
                      2 * t * (|z - mT| * gaussianPDFReal ν 1 z) := by ring
                _ = t ^ 2 * (z - mT) ^ 2 * gaussianPDFReal ν 1 z + gaussianPDFReal ν 1 z -
                      2 * t * (|z - mT| * gaussianPDFReal ν 1 z) := by rw [sq_abs]
            linarith
          · simp [hzS, hzT]
      have hint_S1 : Integrable (S.indicator (fun z ↦ (z - mT) * gaussianPDFReal ν 1 z)) :=
        hint_lin_pdf.indicator hS
      have hint_T1 : Integrable (T.indicator (fun z ↦ (z - mT) * gaussianPDFReal ν 1 z)) :=
        hint_lin_pdf.indicator hT
      have hint_T2 : Integrable (T.indicator (fun z ↦ (z - mT) ^ 2 * gaussianPDFReal ν 1 z)) :=
        hint_sq_pdf.indicator hT
      have hint_Sp : Integrable (S.indicator (gaussianPDFReal ν 1)) :=
        (integrable_gaussianPDFReal ν 1).indicator hS
      have hint_Tp : Integrable (T.indicator (gaussianPDFReal ν 1)) :=
        (integrable_gaussianPDFReal ν 1).indicator hT
      have hsub_ind := integral_sub hint_S1 hint_T1
      have h1_base : pS * |mS - mT| ≤
          ∫ z, |S.indicator (fun z ↦ (z - mT) * gaussianPDFReal ν 1 z) z -
            T.indicator (fun z ↦ (z - mT) * gaussianPDFReal ν 1 z) z| := by
        calc pS * |mS - mT|
            = |pS * (mS - mT)| := by rw [abs_mul, abs_of_pos hpS]
          _ = |(∫ z, S.indicator (fun z ↦ (z - mT) * gaussianPDFReal ν 1 z) z) -
                ∫ z, T.indicator (fun z ↦ (z - mT) * gaussianPDFReal ν 1 z) z| := by
              rw [hdiff_int]
          _ = |∫ z, (S.indicator (fun z ↦ (z - mT) * gaussianPDFReal ν 1 z) z -
                T.indicator (fun z ↦ (z - mT) * gaussianPDFReal ν 1 z) z)| := by
              rw [← hsub_ind]
          _ ≤ ∫ z, |S.indicator (fun z ↦ (z - mT) * gaussianPDFReal ν 1 z) z -
                T.indicator (fun z ↦ (z - mT) * gaussianPDFReal ν 1 z) z| :=
              abs_integral_le_integral_abs
      have h1 : 2 * t * (pS * |mS - mT|) ≤
          ∫ z, 2 * t * |S.indicator (fun z ↦ (z - mT) * gaussianPDFReal ν 1 z) z -
            T.indicator (fun z ↦ (z - mT) * gaussianPDFReal ν 1 z) z| := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left h1_base (by positivity)
      have h2_int :
          ∫ z, (t ^ 2 * T.indicator (fun z ↦ (z - mT) ^ 2 * gaussianPDFReal ν 1 z) z +
              (T.indicator (gaussianPDFReal ν 1) z - S.indicator (gaussianPDFReal ν 1) z)) =
            t ^ 2 * (∫ z, T.indicator (fun z ↦ (z - mT) ^ 2 * gaussianPDFReal ν 1 z) z) +
              (pT - pS) := by
        have hadd := integral_add (hint_T2.const_mul (t ^ 2)) (hint_Tp.sub hint_Sp)
        have hsub := integral_sub hint_Tp hint_Sp
        change ∫ z, (t ^ 2 * T.indicator (fun z ↦ (z - mT) ^ 2 * gaussianPDFReal ν 1 z) z +
            (T.indicator (gaussianPDFReal ν 1) z - S.indicator (gaussianPDFReal ν 1) z)) =
          (∫ z, t ^ 2 * T.indicator (fun z ↦ (z - mT) ^ 2 * gaussianPDFReal ν 1 z) z) +
            ∫ z, (T.indicator (gaussianPDFReal ν 1) z - S.indicator (gaussianPDFReal ν 1) z) at hadd
        change ∫ z, (T.indicator (gaussianPDFReal ν 1) z - S.indicator (gaussianPDFReal ν 1) z) =
          (∫ z, T.indicator (gaussianPDFReal ν 1) z) -
            ∫ z, S.indicator (gaussianPDFReal ν 1) z at hsub
        rw [hadd, integral_const_mul, hsub, ← gaussianReal_real_eq_integral_indicator ν hT,
          ← gaussianReal_real_eq_integral_indicator ν hS]
      have h2 : ∫ z, 2 * t * |S.indicator (fun z ↦ (z - mT) * gaussianPDFReal ν 1 z) z -
            T.indicator (fun z ↦ (z - mT) * gaussianPDFReal ν 1 z) z| ≤
          t ^ 2 * (∫ z, T.indicator (fun z ↦ (z - mT) ^ 2 * gaussianPDFReal ν 1 z) z) +
            (pT - pS) := by
        rw [← h2_int]
        exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ by positivity)
          ((hint_T2.const_mul (t ^ 2)).add (hint_Tp.sub hint_Sp)) (ae_of_all _ hpt)
      have hT_sq_eq : ∫ z, T.indicator (fun z ↦ (z - mT) ^ 2 * gaussianPDFReal ν 1 z) z =
          pT * ∫ z, (z - mT) ^ 2 ∂μT := by
        have h := integral_truncatedNormalMeasure_eq_indicator ν hT (fun z ↦ (z - mT) ^ 2)
        change ∫ z, (z - mT) ^ 2 ∂μT =
          pT⁻¹ * ∫ z, T.indicator (fun z ↦ (z - mT) ^ 2 * gaussianPDFReal ν 1 z) z at h
        rw [h, mul_inv_cancel_left₀ hpT_pos.ne']
      rw [hT_sq_eq] at h2
      have h3 : t ^ 2 * (pT * ∫ z, (z - mT) ^ 2 ∂μT) ≤ t ^ 2 * (pT * (4 * A)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvar_T hpT_pos.le) (sq_nonneg t)
      linarith
    have hpT_sub_pS : pT - pS ≤ pT * B := by
      have hexp_negB : Real.exp (-B) = pS / pT := by
        dsimp [B]; rw [Real.exp_neg, Real.exp_log (div_pos hpT_pos hpS), inv_div]
      have h1 := Real.add_one_le_exp (-B)
      rw [hexp_negB] at h1
      have h3 := mul_le_mul_of_nonneg_left (show 1 - pS / pT ≤ B by linarith) hpT_pos.le
      rwa [show pT * (1 - pS / pT) = pT - pS by field_simp [hpT_pos.ne']] at h3
    have hV_pos : 0 < pT * (4 * A) := by positivity
    set t₀ := (pS * |mS - mT|) / (pT * (4 * A))
    have ht₀_nn : 0 ≤ t₀ := by positivity
    have hq1 := hquad_ts t₀ ht₀_nn
    have hq : 2 * t₀ * (pS * |mS - mT|) ≤ t₀ ^ 2 * (pT * (4 * A)) + pT * B := by linarith
    have hsq_le : (pS * |mS - mT|) ^ 2 ≤ (2 * pT * Real.sqrt (A * B)) ^ 2 := by
      have hsimpl : 2 * t₀ * (pS * |mS - mT|) - t₀ ^ 2 * (pT * (4 * A)) =
          (pS * |mS - mT|) ^ 2 / (pT * (4 * A)) := by
        dsimp [t₀]; field_simp [hV_pos.ne']; ring
      have hmul_le := (div_le_iff₀ hV_pos).mp (show (pS * |mS - mT|) ^ 2 / (pT * (4 * A)) ≤
        pT * B by linarith)
      calc (pS * |mS - mT|) ^ 2
          ≤ (pT * B) * (pT * (4 * A)) := hmul_le
        _ = (2 * pT) ^ 2 * (A * B) := by ring
        _ = (2 * pT) ^ 2 * (Real.sqrt (A * B)) ^ 2 := by rw [Real.sq_sqrt hAB_nn]
        _ = (2 * pT * Real.sqrt (A * B)) ^ 2 := by ring
    have hpS_abs_le : pS * |mS - mT| ≤ 2 * pT * Real.sqrt (A * B) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ pS * |mS - mT|),
        ← Real.sqrt_sq (by positivity : 0 ≤ 2 * pT * Real.sqrt (A * B))]
      exact Real.sqrt_le_sqrt hsq_le
    have hratio_le2 : pT / pS ≤ 2 := by
      rw [← Real.exp_log (div_pos hpT_pos hpS)]
      calc Real.exp B
          ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr hB_half.le
        _ ≤ 2 := by
            have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
              rw [← Real.exp_nat_mul]; norm_num
            nlinarith [Real.exp_one_lt_three, Real.exp_pos (1 / 2 : ℝ)]
    have habs_le : |mS - mT| ≤ 4 * Real.sqrt (A * B) := by
      calc |mS - mT|
          ≤ (2 * pT * Real.sqrt (A * B)) / pS := (le_div_iff₀' hpS).mpr hpS_abs_le
        _ = 2 * (pT / pS) * Real.sqrt (A * B) := by ring
        _ ≤ 2 * 2 * Real.sqrt (A * B) := by nlinarith
        _ = 4 * Real.sqrt (A * B) := by ring
    linarith

end ExpectationDifferenceBound

end Papers.arxiv_2602_12534

end
