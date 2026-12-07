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

public import Papers.arxiv_2602_12534.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# One-Dimensional Truncated Gaussian Mean Shift, Variance, and Survival Bounds

Moment, variance, survival-shift, and observed residual cross-moment inequalities for
one-dimensional truncated Gaussian distributions $\mathcal{N}(\mu, 1, S)$
(`TauCeti.Probability.truncatedNormalMeasure μ 1 S`) from Appendix D of *Linear Regression with
Unknown Truncation Beyond Gaussian Features* (`arXiv:2602.12534v2`):

1. **Mean shift (`lem:gaussianMeanDistanceBound`)**:
   - `abs_mean_sub_truncatedNormalMeasure_le`: $|\mu - \mu_S| \le \sqrt{2 \log(1 / a)} + 1$ for
     $a = \mathcal{N}(S; \mu, 1) > 0$.
2. **Variance lower bound (`lem:truncatedVarianceLB`)**:
   - `variance_id_truncatedNormalMeasure_ge`:
     $\mathrm{Var}_{z \sim \mathcal{N}(\mu, 1, S)}[z] \ge a^2 / 12$.
3. **Survival probability shift bounds (`lem:survivalProbabilityBounds`)**:
   - `gaussianReal_real_ge_sq_mul_exp`, `survivalProb_ge_sq_mul_exp_w_sharp`,
     `survivalProb_ge_sq_mul_exp_w`, `survivalProb_ge_sq_mul_exp_x_sharp`,
     `survivalProb_ge_sq_mul_exp_x`.
4. **Observed residual cross-moment bound (`lem:productMeanDistanceBound`)**:
   - `mul_sqrt_two_log_inv_add_one_le`, `abs_integral_inner_truncatedResidual_le`.

## Main declarations

- `Papers.«arxiv-2602.12534».integral_truncatedNormalMeasure_eq_indicator`
- `Papers.«arxiv-2602.12534».abs_mean_sub_truncatedNormalMeasure_le`
- `Papers.«arxiv-2602.12534».variance_id_truncatedNormalMeasure_ge`
- `Papers.«arxiv-2602.12534».gaussianReal_real_ge_sq_mul_exp`
- `Papers.«arxiv-2602.12534».survivalProb_ge_sq_mul_exp_w`
- `Papers.«arxiv-2602.12534».survivalProb_ge_sq_mul_exp_x`
- `Papers.«arxiv-2602.12534».abs_integral_inner_truncatedResidual_le`

## Source correspondence

- `lem:gaussianMeanDistanceBound`: `abs_mean_sub_truncatedNormalMeasure_le`,
  `abs_truncatedNormalMeasure_mean_sub_le`
- `lem:truncatedVarianceLB`: `variance_id_truncatedNormalMeasure_ge`
- `lem:survivalProbabilityBounds`: `gaussianReal_real_ge_sq_mul_exp`,
  `survivalProb_ge_sq_mul_exp_w_sharp`, `survivalProb_ge_sq_mul_exp_w`,
  `survivalProb_ge_sq_mul_exp_x_sharp`, `survivalProb_ge_sq_mul_exp_x`
- `lem:productMeanDistanceBound`: `mul_sqrt_two_log_inv_add_one_le`,
  `abs_integral_inner_truncatedResidual_le`

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2602_12534

/-! ### Section 1: Mean shift of a one-dimensional truncated Gaussian (Lemma D.1) -/

section MeanShift

/-- Expressing a Bochner integral against `truncatedNormalMeasure μ 1 S` as a normalized
indicator-weighted Lebesgue integral against `gaussianPDFReal μ 1`. -/
theorem integral_truncatedNormalMeasure_eq_indicator (μ : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) (f : ℝ → ℝ) :
    ∫ z, f z ∂(truncatedNormalMeasure μ 1 S) =
      ((gaussianReal μ 1).real S)⁻¹ *
        ∫ z, S.indicator (fun z ↦ f z * gaussianPDFReal μ 1 z) z := by
  rw [truncatedNormalMeasure_eq_withDensity μ one_ne_zero hS]
  have hm : Measurable (truncatedNormalPDF μ 1 S) := measurable_truncatedNormalPDF μ 1 hS
  have hlt : ∀ᵐ z ∂(volume : Measure ℝ), truncatedNormalPDF μ 1 S z < ⊤ :=
    ae_of_all _ fun z ↦ by simp [truncatedNormalPDF_eq_ofReal]
  rw [integral_withDensity_eq_integral_toReal_smul hm hlt, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [toReal_truncatedNormalPDF, smul_eq_mul, truncatedNormalPDFReal_def]
  by_cases hz : z ∈ S
  · simp only [hz, Set.indicator_of_mem, div_eq_inv_mul]
    ring
  · simp [hz]

private lemma integrable_sub_mul_gaussianPDFReal (μ : ℝ) :
    Integrable (fun z : ℝ ↦ (z - μ) * gaussianPDFReal μ 1 z) := by
  have hint : Integrable (fun z : ℝ ↦ z - μ) (gaussianReal μ 1) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl).sub (integrable_const μ)
  rw [integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero] at hint
  simpa only [smul_eq_mul, mul_comm] using hint

private lemma integrable_abs_sub_mul_gaussianPDFReal (μ : ℝ) :
    Integrable (fun z : ℝ ↦ |z - μ| * gaussianPDFReal μ 1 z) := by
  refine (integrable_sub_mul_gaussianPDFReal μ).norm.congr (ae_of_all _ fun z ↦ ?_)
  simp [abs_of_nonneg (gaussianPDFReal_nonneg μ 1 z)]

private lemma integral_Ioi_mul_gaussianPDFReal_zero_one (t : ℝ) :
    ∫ u in Ioi t, u * gaussianPDFReal 0 1 u = gaussianPDFReal 0 1 t := by
  have hderiv : ∀ u ∈ Ici t,
      HasDerivAt (fun x : ℝ ↦ -gaussianPDFReal 0 1 x) (u * gaussianPDFReal 0 1 u) u := by
    intro u _
    convert (hasDerivAt_gaussianPDFReal 0 1 u).neg using 1
    simp
  have htend : Tendsto (fun x : ℝ ↦ -gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ -(x ^ 2 / 2)) atTop atBot := by
      have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      exact tendsto_neg_atTop_atBot.comp (hsq.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have hexp : Tendsto (fun x : ℝ ↦ -((Real.sqrt (2 * π))⁻¹ * Real.exp (-(x ^ 2 / 2))))
        atTop (𝓝 (-((Real.sqrt (2 * π))⁻¹ * 0))) :=
      ((Real.tendsto_exp_atBot.comp h0).const_mul _).neg
    rw [mul_zero, neg_zero] at hexp
    exact hexp.congr fun x ↦ by rw [gaussianPDFReal_zero_one]
  have hint : IntegrableOn (fun u : ℝ ↦ u * gaussianPDFReal 0 1 u) (Ioi t) := by
    have h1 := integrable_sub_mul_gaussianPDFReal 0
    simp only [sub_zero] at h1
    exact h1.integrableOn
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  linarith

private lemma integral_abs_gt_mul_gaussianPDFReal_le (μ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ z, {z : ℝ | t < |z - μ|}.indicator
      (fun z ↦ |z - μ| * gaussianPDFReal μ 1 z) z ≤ Real.exp (-(t ^ 2 / 2)) := by
  let g : ℝ → ℝ := fun u ↦ {u : ℝ | t < |u|}.indicator (fun u ↦ |u| * gaussianPDFReal 0 1 u) u
  have hshift : (fun z : ℝ ↦ {z : ℝ | t < |z - μ|}.indicator
      (fun z ↦ |z - μ| * gaussianPDFReal μ 1 z) z) = fun z ↦ g (z - μ) := by
    ext z
    simp only [g]
    have hpdf : gaussianPDFReal μ 1 z = gaussianPDFReal 0 1 (z - μ) := by
      simpa only [zero_add] using (gaussianPDFReal_sub (μ := 0) (v := 1) z μ).symm
    by_cases hz : t < |z - μ|
    · have hz1 : z ∈ {z : ℝ | t < |z - μ|} := hz
      have hz2 : z - μ ∈ {u : ℝ | t < |u|} := hz
      rw [Set.indicator_of_mem hz1, Set.indicator_of_mem hz2, hpdf]
    · have hz1 : z ∉ {z : ℝ | t < |z - μ|} := hz
      have hz2 : z - μ ∉ {u : ℝ | t < |u|} := hz
      rw [Set.indicator_of_notMem hz1, Set.indicator_of_notMem hz2]
  rw [hshift, integral_sub_right_eq_self g μ]
  have hsplit : g = fun u ↦
      (Ioi t).indicator (fun u ↦ u * gaussianPDFReal 0 1 u) u +
        (Ioi t).indicator (fun u ↦ u * gaussianPDFReal 0 1 u) (-u) := by
    ext u
    dsimp [g]
    by_cases h1 : t < u
    · have hu_pos : 0 < u := ht.trans_lt h1
      have hnot : ¬ (t < -u) := by linarith
      have habs : u ∈ {u : ℝ | t < |u|} := by simpa [abs_of_pos hu_pos] using h1
      rw [Set.indicator_of_mem habs, Set.indicator_of_mem h1, Set.indicator_of_notMem hnot,
        abs_of_pos hu_pos, add_zero]
    · by_cases h2 : t < -u
      · have hu_neg : u < 0 := by linarith
        have habs : u ∈ {u : ℝ | t < |u|} := by simpa [abs_of_neg hu_neg] using h2
        rw [Set.indicator_of_mem habs, Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
          abs_of_neg hu_neg, zero_add, gaussianPDFReal_zero_neg]
      · have habs : u ∉ {u : ℝ | t < |u|} := by
          intro h
          rcases lt_abs.mp (show t < |u| from h) with h | h
          · exact h1 h
          · exact h2 h
        rw [Set.indicator_of_notMem habs, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
          add_zero]
  have hint_Ioi : Integrable (fun u : ℝ ↦
      (Ioi t).indicator (fun u ↦ u * gaussianPDFReal 0 1 u) u) := by
    have h1 := integrable_sub_mul_gaussianPDFReal 0
    simp only [sub_zero] at h1
    exact h1.indicator measurableSet_Ioi
  have hint_neg : Integrable (fun u : ℝ ↦
      (Ioi t).indicator (fun u ↦ u * gaussianPDFReal 0 1 u) (-u)) :=
    hint_Ioi.comp_neg
  rw [hsplit, integral_add hint_Ioi hint_neg,
    integral_neg_eq_self (fun u ↦ (Ioi t).indicator (fun u ↦ u * gaussianPDFReal 0 1 u) u),
    integral_indicator measurableSet_Ioi, integral_Ioi_mul_gaussianPDFReal_zero_one t,
    gaussianPDFReal_zero_one t]
  have hpi : (2 : ℝ) ≤ Real.sqrt (2 * π) := by
    calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq zero_le_two).symm
      _ ≤ Real.sqrt (2 * π) := Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have hinv : (Real.sqrt (2 * π))⁻¹ ≤ 2⁻¹ := inv_anti₀ zero_lt_two hpi
  have hexp_nn : 0 ≤ Real.exp (-(t ^ 2 / 2)) := Real.exp_nonneg _
  linarith [mul_le_mul_of_nonneg_right hinv hexp_nn]

/-- **Lemma D.1 (`lem:gaussianMeanDistanceBound`)**: Let $\mu_S$ be the mean of the
one-dimensional truncated Gaussian $\mathcal{N}(\mu, 1, S)$
(`TauCeti.Probability.truncatedNormalMeasure μ 1 S`), and let
$a = \mathcal{N}(S; \mu, 1) > 0$. Then
$$|\mu - \mu_S| \le \sqrt{2 \log(1 / a)} + 1.$$ -/
theorem abs_mean_sub_truncatedNormalMeasure_le (μ : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (ha : 0 < (gaussianReal μ 1).real S) :
    |μ - ∫ z, z ∂(truncatedNormalMeasure μ 1 S)| ≤
      Real.sqrt (2 * Real.log (1 / (gaussianReal μ 1).real S)) + 1 := by
  set a := (gaussianReal μ 1).real S
  set ν := truncatedNormalMeasure μ 1 S
  have ha_ne : gaussianReal μ 1 S ≠ 0 := by
    intro h0
    have : a = 0 := by simp [a, measureReal_def, h0]
    linarith
  have hprob : IsProbabilityMeasure ν := isProbabilityMeasure_truncatedNormalMeasure ha_ne
  have hint_id : Integrable id ν := (memLp_id_truncatedNormalMeasure μ 1 S 1).integrable le_rfl
  have hsub_eq : (∫ z, z ∂ν) - μ = ∫ z, (z - μ) ∂ν := by
    have h := integral_sub hint_id (integrable_const μ)
    simpa [id_eq, integral_const, probReal_univ] using h.symm
  rw [abs_sub_comm, hsub_eq, integral_truncatedNormalMeasure_eq_indicator μ hS (fun z ↦ z - μ),
    abs_mul, abs_of_pos (inv_pos.mpr ha)]
  set t := Real.sqrt (2 * Real.log (1 / a))
  have ha_le1 : a ≤ 1 := measureReal_le_one
  have h1a : 1 ≤ 1 / a := (one_le_div ha).mpr ha_le1
  have hlog_nn : 0 ≤ Real.log (1 / a) := Real.log_nonneg h1a
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have hexp_t : Real.exp (-(t ^ 2 / 2)) = a := by
    rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.log (1 / a)),
      show -(2 * Real.log (1 / a) / 2) = -Real.log (1 / a) by ring,
      Real.exp_neg, Real.exp_log (one_div_pos.mpr ha), one_div, inv_inv]
  have hmeas_gt : MeasurableSet {z : ℝ | t < |z - μ|} :=
    measurableSet_lt measurable_const
      (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
  have hint_ind1 : Integrable (S.indicator (gaussianPDFReal μ 1)) :=
    (integrable_gaussianPDFReal μ 1).indicator hS
  have hint_ind2 : Integrable ({z : ℝ | t < |z - μ|}.indicator
      (fun z ↦ |z - μ| * gaussianPDFReal μ 1 z)) :=
    (integrable_abs_sub_mul_gaussianPDFReal μ).indicator hmeas_gt
  have hpt : ∀ z : ℝ,
      |S.indicator (fun z ↦ (z - μ) * gaussianPDFReal μ 1 z) z| ≤
        t * S.indicator (gaussianPDFReal μ 1) z +
          {z : ℝ | t < |z - μ|}.indicator (fun z ↦ |z - μ| * gaussianPDFReal μ 1 z) z := by
    intro z
    have hpdf_nn : 0 ≤ gaussianPDFReal μ 1 z := gaussianPDFReal_nonneg μ 1 z
    have hind2_nn : 0 ≤ {z : ℝ | t < |z - μ|}.indicator
        (fun z ↦ |z - μ| * gaussianPDFReal μ 1 z) z :=
      Set.indicator_nonneg (fun y _ ↦ mul_nonneg (abs_nonneg _) (gaussianPDFReal_nonneg μ 1 y)) z
    by_cases hzS : z ∈ S
    · rw [Set.indicator_of_mem hzS, Set.indicator_of_mem hzS, abs_mul, abs_of_nonneg hpdf_nn]
      by_cases hzt : t < |z - μ|
      · rw [Set.indicator_of_mem hzt]
        linarith [mul_nonneg ht_nn hpdf_nn]
      · rw [Set.indicator_of_notMem hzt, add_zero]
        exact mul_le_mul_of_nonneg_right (not_lt.mp hzt) hpdf_nn
    · rw [Set.indicator_of_notMem hzS, Set.indicator_of_notMem hzS, abs_zero, mul_zero, zero_add]
      exact hind2_nn
  have hint_bound :
      |∫ z, S.indicator (fun z ↦ (z - μ) * gaussianPDFReal μ 1 z) z| ≤ (t + 1) * a := by
    calc |∫ z, S.indicator (fun z ↦ (z - μ) * gaussianPDFReal μ 1 z) z|
        ≤ ∫ z, |S.indicator (fun z ↦ (z - μ) * gaussianPDFReal μ 1 z) z| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z, (t * S.indicator (gaussianPDFReal μ 1) z +
            {z : ℝ | t < |z - μ|}.indicator (fun z ↦ |z - μ| * gaussianPDFReal μ 1 z) z) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            ((hint_ind1.const_mul t).add hint_ind2) (ae_of_all _ hpt)
      _ = t * (∫ z, S.indicator (gaussianPDFReal μ 1) z) +
            ∫ z, {z : ℝ | t < |z - μ|}.indicator (fun z ↦ |z - μ| * gaussianPDFReal μ 1 z) z := by
          rw [integral_add (hint_ind1.const_mul t) hint_ind2, integral_const_mul]
      _ ≤ t * a + a := by
          rw [← gaussianReal_real_eq_integral_indicator μ hS]
          have htail := (integral_abs_gt_mul_gaussianPDFReal_le μ ht_nn).trans_eq hexp_t
          linarith
      _ = (t + 1) * a := by ring
  calc a⁻¹ * |∫ z, S.indicator (fun z ↦ (z - μ) * gaussianPDFReal μ 1 z) z|
      ≤ a⁻¹ * ((t + 1) * a) := mul_le_mul_of_nonneg_left hint_bound (inv_nonneg.mpr ha.le)
    _ = t + 1 := by field_simp [ha.ne']

/-- Symmetric form of `abs_mean_sub_truncatedNormalMeasure_le` for $|\mu_S - \mu|$. -/
theorem abs_truncatedNormalMeasure_mean_sub_le (μ : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (ha : 0 < (gaussianReal μ 1).real S) :
    |(∫ z, z ∂(truncatedNormalMeasure μ 1 S)) - μ| ≤
      Real.sqrt (2 * Real.log (1 / (gaussianReal μ 1).real S)) + 1 := by
  rw [abs_sub_comm]
  exact abs_mean_sub_truncatedNormalMeasure_le μ hS ha

end MeanShift

/-! ### Section 2: Variance lower bound for truncated Gaussians (Lemma D.2) -/

section VarianceLowerBound

/-- **Lemma D.2 (`lem:truncatedVarianceLB`)**: For any $\mu \in \mathbb{R}$ and measurable set
$S \subseteq \mathbb{R}$ with $a = \mathcal{N}(S; \mu, 1)$,
$$\mathrm{Var}_{z \sim \mathcal{N}(\mu, 1, S)}[z] \ge \frac{a^2}{12}.$$ -/
theorem variance_id_truncatedNormalMeasure_ge (μ : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    ((gaussianReal μ 1).real S) ^ 2 / 12 ≤
      variance id (truncatedNormalMeasure μ 1 S) := by
  set a := (gaussianReal μ 1).real S
  set ν := truncatedNormalMeasure μ 1 S
  have ha_nn : 0 ≤ a := measureReal_nonneg
  rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
  · rw [← ha0]
    simp [variance_nonneg id ν]
  · have ha_ne : gaussianReal μ 1 S ≠ 0 := by
      intro h0
      have : a = 0 := by simp [a, measureReal_def, h0]
      linarith
    have hprob : IsProbabilityMeasure ν := isProbabilityMeasure_truncatedNormalMeasure ha_ne
    have hmem2 : MemLp id 2 ν := memLp_id_truncatedNormalMeasure μ 1 S 2
    set m := ∫ z, z ∂ν
    set δ := a * Real.sqrt (2 * π) / 4
    have h2pi_pos : 0 < 2 * π := by positivity
    have hsqrt_pos : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr h2pi_pos
    have hδ_pos : 0 < δ := by positivity
    set I := Set.Icc (m - δ) (m + δ)
    have hI_meas : MeasurableSet I := measurableSet_Icc
    have hpdf_le : ∀ z : ℝ, gaussianPDFReal μ 1 z ≤ (Real.sqrt (2 * π))⁻¹ := by
      intro z
      rw [gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one]
      have hexp : Real.exp (-(z - μ) ^ 2 / 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ (z - μ) ^ 2 := sq_nonneg (z - μ)
        linarith
      exact mul_le_of_le_one_right (by positivity) hexp
    have hI_real : ν.real I ≤ 1 / 2 := by
      have hind_eq : ν.real I = ∫ z, I.indicator (fun _ ↦ (1 : ℝ)) z ∂ν :=
        (integral_indicator_one hI_meas).symm
      rw [hind_eq, integral_truncatedNormalMeasure_eq_indicator μ hS]
      have hpt : ∀ z : ℝ,
          S.indicator (fun z ↦ I.indicator (fun _ ↦ (1 : ℝ)) z * gaussianPDFReal μ 1 z) z ≤
            I.indicator (fun _ ↦ (Real.sqrt (2 * π))⁻¹) z := by
        intro z
        by_cases hzI : z ∈ I
        · rw [Set.indicator_of_mem hzI]
          by_cases hzS : z ∈ S
          · rw [Set.indicator_of_mem hzS, Set.indicator_of_mem hzI, one_mul]
            exact hpdf_le z
          · rw [Set.indicator_of_notMem hzS]
            positivity
        · by_cases hzS : z ∈ S <;> simp [hzI, hzS]
      have hint_I : Integrable (I.indicator (fun _ ↦ (Real.sqrt (2 * π))⁻¹)) :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator hI_meas
      have hle_int : ∫ z, S.indicator
          (fun z ↦ I.indicator (fun _ ↦ (1 : ℝ)) z * gaussianPDFReal μ 1 z) z ≤
          ∫ z, I.indicator (fun _ ↦ (Real.sqrt (2 * π))⁻¹) z := by
        refine integral_mono_of_nonneg (ae_of_all _ fun z ↦ ?_) hint_I (ae_of_all _ hpt)
        by_cases hzS : z ∈ S <;> by_cases hzI : z ∈ I <;>
          simp [hzS, hzI, gaussianPDFReal_nonneg μ 1 z]
      have heval_I : ∫ z, I.indicator (fun _ ↦ (Real.sqrt (2 * π))⁻¹) z =
          2 * δ * (Real.sqrt (2 * π))⁻¹ := by
        rw [integral_indicator hI_meas, setIntegral_const, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
        ring
      calc a⁻¹ * ∫ z, S.indicator
            (fun z ↦ I.indicator (fun _ ↦ (1 : ℝ)) z * gaussianPDFReal μ 1 z) z
          ≤ a⁻¹ * (2 * δ * (Real.sqrt (2 * π))⁻¹) :=
            mul_le_mul_of_nonneg_left (hle_int.trans_eq heval_I) (inv_nonneg.mpr ha_pos.le)
        _ = 1 / 2 := by
            dsimp [δ]
            field_simp [ha_pos.ne', hsqrt_pos.ne']
            ring
    have hIc_real : 1 / 2 ≤ ν.real Iᶜ := by
      rw [probReal_compl_eq_one_sub hI_meas]
      linarith
    have hvar_eq : variance id ν = ∫ z, (z - m) ^ 2 ∂ν := by
      rw [variance_eq_integral hmem2.aemeasurable]
      simp [m]
    have hint_sq : Integrable (fun z ↦ (z - m) ^ 2) ν := by
      have hsub : MemLp (fun z ↦ z - m) 2 ν := hmem2.sub (memLp_const m)
      exact hsub.integrable_sq
    have hpt_var : ∀ z : ℝ, δ ^ 2 * Iᶜ.indicator (fun _ ↦ (1 : ℝ)) z ≤ (z - m) ^ 2 := by
      intro z
      by_cases hz : z ∈ Iᶜ
      · rw [Set.indicator_of_mem hz, mul_one]
        have hnot : ¬ (m - δ ≤ z ∧ z ≤ m + δ) := hz
        have hle_abs : δ ≤ |z - m| := by
          rcases not_and_or.mp hnot with h1 | h2
          · rw [abs_of_neg (by linarith)]
            linarith
          · rw [abs_of_pos (by linarith)]
            linarith
        calc δ ^ 2 ≤ |z - m| ^ 2 := pow_le_pow_left₀ hδ_pos.le hle_abs 2
          _ = (z - m) ^ 2 := sq_abs (z - m)
      · rw [Set.indicator_of_notMem hz, mul_zero]
        exact sq_nonneg (z - m)
    have hvar_ge : δ ^ 2 * ν.real Iᶜ ≤ variance id ν := by
      rw [hvar_eq, ← integral_indicator_one hI_meas.compl, ← integral_const_mul]
      exact integral_mono_of_nonneg
        (ae_of_all _ fun z ↦ mul_nonneg (sq_nonneg δ)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z))
        hint_sq (ae_of_all _ hpt_var)
    have hδ_sq : δ ^ 2 = a ^ 2 * (2 * π) / 16 := by
      dsimp [δ]
      rw [div_pow, mul_pow, Real.sq_sqrt h2pi_pos.le]
      ring
    have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
    nlinarith

end VarianceLowerBound

/-! ### Section 3: Survival probability shift bounds (Lemma D.3) -/

section SurvivalProbabilityBounds

/-- **One-dimensional Gaussian mass shift inequality**: for any $\mu_1, \mu_2 \in \mathbb{R}$ and
measurable $S \subseteq \mathbb{R}$,
$$\mathcal{N}(S; \mu_1, 1) \ge \mathcal{N}(S; \mu_2, 1)^2 \cdot \exp(-(\mu_1 - \mu_2)^2).$$ -/
theorem gaussianReal_real_ge_sq_mul_exp (μ₁ μ₂ : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    ((gaussianReal μ₂ 1).real S) ^ 2 * Real.exp (-(μ₁ - μ₂) ^ 2) ≤
      (gaussianReal μ₁ 1).real S := by
  set μ₃ := 2 * μ₂ - μ₁
  set A := (gaussianReal μ₁ 1).real S
  set C := (gaussianReal μ₂ 1).real S
  set B := (gaussianReal μ₃ 1).real S
  set E := Real.exp (-((μ₁ - μ₂) ^ 2 / 2))
  have hA_nn : 0 ≤ A := measureReal_nonneg
  have hB_le1 : B ≤ 1 := measureReal_le_one
  have hpdf_prod : ∀ z : ℝ,
      gaussianPDFReal μ₁ 1 z * gaussianPDFReal μ₃ 1 z =
        (E * gaussianPDFReal μ₂ 1 z) ^ 2 := by
    intro z
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, E]
    have hexp_eq : -(z - μ₁) ^ 2 / 2 + -(z - μ₃) ^ 2 / 2 =
        2 * (-((μ₁ - μ₂) ^ 2 / 2) + -(z - μ₂) ^ 2 / 2) := by
      dsimp [μ₃]; ring
    calc ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(z - μ₁) ^ 2 / 2)) *
          ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(z - μ₃) ^ 2 / 2))
        = ((Real.sqrt (2 * π))⁻¹) ^ 2 *
            (Real.exp (-(z - μ₁) ^ 2 / 2) * Real.exp (-(z - μ₃) ^ 2 / 2)) := by ring
      _ = ((Real.sqrt (2 * π))⁻¹) ^ 2 *
            Real.exp (-(z - μ₁) ^ 2 / 2 + -(z - μ₃) ^ 2 / 2) := by rw [← Real.exp_add]
      _ = ((Real.sqrt (2 * π))⁻¹) ^ 2 *
            (Real.exp (-((μ₁ - μ₂) ^ 2 / 2) + -(z - μ₂) ^ 2 / 2)) ^ 2 := by
          rw [hexp_eq, ← Real.exp_nat_mul, Nat.cast_ofNat]
      _ = (Real.exp (-((μ₁ - μ₂) ^ 2 / 2)) *
            ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(z - μ₂) ^ 2 / 2))) ^ 2 := by
          rw [Real.exp_add]; ring
  have hpdf_sqrt : ∀ z : ℝ,
      Real.sqrt (S.indicator (gaussianPDFReal μ₁ 1) z) *
        Real.sqrt (S.indicator (gaussianPDFReal μ₃ 1) z) =
        E * S.indicator (gaussianPDFReal μ₂ 1) z := by
    intro z
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, Set.indicator_of_mem hz,
        ← Real.sqrt_mul (gaussianPDFReal_nonneg μ₁ 1 z), hpdf_prod z,
        Real.sqrt_sq (mul_nonneg (Real.exp_nonneg _) (gaussianPDFReal_nonneg μ₂ 1 z))]
    · simp [hz]
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * (E * C) + B := by
    intro t
    have hint1 : Integrable (S.indicator (gaussianPDFReal μ₁ 1)) :=
      (integrable_gaussianPDFReal μ₁ 1).indicator hS
    have hint2 : Integrable (S.indicator (gaussianPDFReal μ₂ 1)) :=
      (integrable_gaussianPDFReal μ₂ 1).indicator hS
    have hint3 : Integrable (S.indicator (gaussianPDFReal μ₃ 1)) :=
      (integrable_gaussianPDFReal μ₃ 1).indicator hS
    have hpt : ∀ z : ℝ, 0 ≤
        t ^ 2 * S.indicator (gaussianPDFReal μ₁ 1) z -
          2 * t * E * S.indicator (gaussianPDFReal μ₂ 1) z +
          S.indicator (gaussianPDFReal μ₃ 1) z := by
      intro z
      have h1 : 0 ≤ S.indicator (gaussianPDFReal μ₁ 1) z :=
        Set.indicator_nonneg (fun y _ ↦ gaussianPDFReal_nonneg μ₁ 1 y) z
      have h3 : 0 ≤ S.indicator (gaussianPDFReal μ₃ 1) z :=
        Set.indicator_nonneg (fun y _ ↦ gaussianPDFReal_nonneg μ₃ 1 y) z
      have hsq : 0 ≤ (t * Real.sqrt (S.indicator (gaussianPDFReal μ₁ 1) z) -
          Real.sqrt (S.indicator (gaussianPDFReal μ₃ 1) z)) ^ 2 := sq_nonneg _
      have hexp_sq : (t * Real.sqrt (S.indicator (gaussianPDFReal μ₁ 1) z) -
          Real.sqrt (S.indicator (gaussianPDFReal μ₃ 1) z)) ^ 2 =
          t ^ 2 * S.indicator (gaussianPDFReal μ₁ 1) z -
            2 * t * E * S.indicator (gaussianPDFReal μ₂ 1) z +
            S.indicator (gaussianPDFReal μ₃ 1) z := by
        have hmul := hpdf_sqrt z
        calc (t * Real.sqrt (S.indicator (gaussianPDFReal μ₁ 1) z) -
              Real.sqrt (S.indicator (gaussianPDFReal μ₃ 1) z)) ^ 2
            = t ^ 2 * (Real.sqrt (S.indicator (gaussianPDFReal μ₁ 1) z)) ^ 2 -
                2 * t * (Real.sqrt (S.indicator (gaussianPDFReal μ₁ 1) z) *
                  Real.sqrt (S.indicator (gaussianPDFReal μ₃ 1) z)) +
                (Real.sqrt (S.indicator (gaussianPDFReal μ₃ 1) z)) ^ 2 := by ring
          _ = t ^ 2 * S.indicator (gaussianPDFReal μ₁ 1) z -
                2 * t * E * S.indicator (gaussianPDFReal μ₂ 1) z +
                S.indicator (gaussianPDFReal μ₃ 1) z := by
              rw [Real.sq_sqrt h1, Real.sq_sqrt h3, hmul]; ring
      linarith
    have hadd := integral_add ((hint1.const_mul (t ^ 2)).sub (hint2.const_mul (2 * t * E))) hint3
    have hsub := integral_sub (hint1.const_mul (t ^ 2)) (hint2.const_mul (2 * t * E))
    have hint_nn : 0 ≤ ∫ z : ℝ,
        t ^ 2 * S.indicator (gaussianPDFReal μ₁ 1) z -
          2 * t * E * S.indicator (gaussianPDFReal μ₂ 1) z +
          S.indicator (gaussianPDFReal μ₃ 1) z :=
      integral_nonneg_of_ae (ae_of_all _ hpt)
    change ∫ z, (t ^ 2 * S.indicator (gaussianPDFReal μ₁ 1) z -
        2 * t * E * S.indicator (gaussianPDFReal μ₂ 1) z) +
        S.indicator (gaussianPDFReal μ₃ 1) z =
      (∫ z, t ^ 2 * S.indicator (gaussianPDFReal μ₁ 1) z -
        2 * t * E * S.indicator (gaussianPDFReal μ₂ 1) z) +
        ∫ z, S.indicator (gaussianPDFReal μ₃ 1) z at hadd
    change ∫ z, t ^ 2 * S.indicator (gaussianPDFReal μ₁ 1) z -
        2 * t * E * S.indicator (gaussianPDFReal μ₂ 1) z =
      (∫ z, t ^ 2 * S.indicator (gaussianPDFReal μ₁ 1) z) -
        ∫ z, 2 * t * E * S.indicator (gaussianPDFReal μ₂ 1) z at hsub
    rw [hadd, hsub, integral_const_mul, integral_const_mul,
      ← gaussianReal_real_eq_integral_indicator μ₁ hS,
      ← gaussianReal_real_eq_integral_indicator μ₂ hS,
      ← gaussianReal_real_eq_integral_indicator μ₃ hS] at hint_nn
    linarith
  have hEC_sq : (E * C) ^ 2 = C ^ 2 * Real.exp (-(μ₁ - μ₂) ^ 2) := by
    dsimp [E]
    rw [mul_pow, ← Real.exp_nat_mul]
    ring_nf
  rw [← hEC_sq]
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hEC_nn : 0 ≤ E * C := mul_nonneg (Real.exp_nonneg _) measureReal_nonneg
    have hEC0 : E * C = 0 := by
      by_contra hne
      have hpos : 0 < E * C := lt_of_le_of_ne hEC_nn (Ne.symm hne)
      have hq := hquad ((B + 1) / (2 * (E * C)))
      rw [← hA0, mul_zero, zero_sub] at hq
      have hmul : 2 * ((B + 1) / (2 * (E * C))) * (E * C) = B + 1 := by
        calc 2 * ((B + 1) / (2 * (E * C))) * (E * C)
            = ((B + 1) / (2 * (E * C))) * (2 * (E * C)) := by ring
          _ = B + 1 := div_mul_cancel₀ _ (by positivity)
      linarith
    rw [hEC0, ← hA0]
    norm_num
  · have hq := hquad ((E * C) / A)
    have hsimpl : ((E * C) / A) ^ 2 * A - 2 * ((E * C) / A) * (E * C) + B =
        B - (E * C) ^ 2 / A := by
      field_simp [hA_pos.ne']; ring
    rw [hsimpl] at hq
    have hle_AB : (E * C) ^ 2 ≤ A * B := by
      have := (div_le_iff₀ hA_pos).mp (sub_nonneg.mp hq)
      linarith
    nlinarith

/-- Sharp parameter-shift lower bound on `survivalProb` without the $-2$ slack in the exponent:
$$p(x, w; S) \ge p(x, w'; S)^2 \cdot \exp(-\langle w - w', x \rangle^2).$$ -/
theorem survivalProb_ge_sq_mul_exp_w_sharp {d : ℕ} (x w w' : EuclideanSpace ℝ (Fin d))
    {S : Set ℝ} (hS : MeasurableSet S) :
    (survivalProb x w' S) ^ 2 * Real.exp (-⟪w - w', x⟫_ℝ ^ 2) ≤ survivalProb x w S := by
  simp only [survivalProb_def]
  have h := gaussianReal_real_ge_sq_mul_exp ⟪w, x⟫_ℝ ⟪w', x⟫_ℝ hS
  rwa [← inner_sub_left] at h

/-- **Lemma D.3 (`lem:survivalProbabilityBounds`, part 1)**: For any $x, w, w' \in \mathbb{R}^d$
and measurable $S \subseteq \mathbb{R}$,
$$p(x, w; S) \ge p(x, w'; S)^2 \cdot \exp(-\langle w - w', x \rangle^2 - 2).$$ -/
theorem survivalProb_ge_sq_mul_exp_w {d : ℕ} (x w w' : EuclideanSpace ℝ (Fin d))
    {S : Set ℝ} (hS : MeasurableSet S) :
    (survivalProb x w' S) ^ 2 * Real.exp (-⟪w - w', x⟫_ℝ ^ 2 - 2) ≤ survivalProb x w S := by
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
    (sq_nonneg _)).trans (survivalProb_ge_sq_mul_exp_w_sharp x w w' hS)

/-- Sharp feature-shift lower bound on `survivalProb` without the $-2$ slack in the exponent:
$$p(x, w; S) \ge p(x', w; S)^2 \cdot \exp(-\langle w, x - x' \rangle^2).$$ -/
theorem survivalProb_ge_sq_mul_exp_x_sharp {d : ℕ} (x x' w : EuclideanSpace ℝ (Fin d))
    {S : Set ℝ} (hS : MeasurableSet S) :
    (survivalProb x' w S) ^ 2 * Real.exp (-⟪w, x - x'⟫_ℝ ^ 2) ≤ survivalProb x w S := by
  simp only [survivalProb_def]
  have h := gaussianReal_real_ge_sq_mul_exp ⟪w, x⟫_ℝ ⟪w, x'⟫_ℝ hS
  rwa [← inner_sub_right] at h

/-- **Lemma D.3 (`lem:survivalProbabilityBounds`, part 2)**: For any $x, x', w \in \mathbb{R}^d$
and measurable $S \subseteq \mathbb{R}$,
$$p(x, w; S) \ge p(x', w; S)^2 \cdot \exp(-\langle w, x - x' \rangle^2 - 2).$$ -/
theorem survivalProb_ge_sq_mul_exp_x {d : ℕ} (x x' w : EuclideanSpace ℝ (Fin d))
    {S : Set ℝ} (hS : MeasurableSet S) :
    (survivalProb x' w S) ^ 2 * Real.exp (-⟪w, x - x'⟫_ℝ ^ 2 - 2) ≤ survivalProb x w S := by
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
    (sq_nonneg _)).trans (survivalProb_ge_sq_mul_exp_x_sharp x x' w hS)

end SurvivalProbabilityBounds

/-! ### Section 4: Observed residual cross-moment bound (Lemma D.7) -/

section ResidualCrossMoment

/-- Elementary scalar inequality used in `lem:productMeanDistanceBound`: for all $t \in [0, 1]$,
$$t \cdot \left(\sqrt{2 \log(1 / t)} + 1\right) \le \frac{3}{2}.$$ -/
theorem mul_sqrt_two_log_inv_add_one_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * (Real.sqrt (2 * Real.log (1 / t)) + 1) ≤ 3 / 2 := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · norm_num
  · set u := Real.sqrt (2 * Real.log (1 / t))
    have h1t : 1 ≤ 1 / t := (one_le_div ht_pos).mpr ht1
    have hlog_nn : 0 ≤ 2 * Real.log (1 / t) := by
      have := Real.log_nonneg h1t; positivity
    have hu_sq : u ^ 2 / 2 = Real.log (1 / t) := by
      dsimp [u]
      rw [Real.sq_sqrt hlog_nn]
      ring
    have hexp : Real.exp (u ^ 2 / 2) = 1 / t := by
      rw [hu_sq, Real.exp_log (one_div_pos.mpr ht_pos)]
    have h1_le : 1 + u ^ 2 / 2 ≤ 1 / t := by
      linarith [Real.add_one_le_exp (u ^ 2 / 2), hexp]
    have hquad : u + 1 ≤ (3 / 2) * (1 + u ^ 2 / 2) := by
      have : 0 ≤ (3 / 4) * (u - 2 / 3) ^ 2 + 1 / 6 := by positivity
      linarith
    have hdiv : u + 1 ≤ (3 / 2) * (1 / t) := hquad.trans (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hdiv ht_pos.le
    rwa [show t * ((3 / 2) * (1 / t)) = 3 / 2 by field_simp [ht_pos.ne']] at hmul

/-- **Lemma D.7 (`lem:productMeanDistanceBound`)**: Under Assumptions 1 (`HasSurvivalMass`) and 4
(`HasFeatureMomentBounds`), for any unit vector $v \in \mathbb{R}^d$,
$$\left|\mathbb{E}_{x \sim \mathcal{D}_{\mathrm{obs}}}\left[
  \left(\mathbb{E}_{y \sim \mathcal{N}(\langle w^\star, x \rangle, 1, S^\star)}[y] -
    \langle w^\star, x \rangle\right) \langle v, x \rangle\right]\right|
  \le \frac{3 \Lambda}{2 \alpha}.$$ -/
theorem abs_integral_inner_truncatedResidual_le {d : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α Λ M : ℝ}
    (hS : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    |∫ x, ((∫ y, y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar)) -
        ⟪wStar, x⟫_ℝ) * ⟪v, x⟫_ℝ ∂(obsFeatureMeasure D wStar SStar)| ≤
      (3 * Λ) / (2 * α) := by
  set Z := expectedSurvivalProb D wStar SStar
  have hZ_pos : 0 < Z := hmass.expectedSurvivalProb_pos
  have hα_pos : 0 < α := hmass.1
  have hmem2 : MemLp (fun x ↦ ⟪v, x⟫_ℝ) 2 D := by
    simpa [real_inner_comm] using hmom.2.2.1 v
  have hinner_D : Integrable (fun x ↦ ⟪v, x⟫_ℝ) D := hmem2.integrable one_le_two
  have hcs : (∫ x, |⟪v, x⟫_ℝ| ∂D) ^ 2 ≤ ∫ x, ⟪v, x⟫_ℝ ^ 2 ∂D := by
    set m1 := ∫ x, |⟪v, x⟫_ℝ| ∂D
    have hsq_int : Integrable (fun x ↦ ⟪v, x⟫_ℝ ^ 2) D := hmem2.integrable_sq
    have hnonneg : 0 ≤ ∫ x, (|⟪v, x⟫_ℝ| - m1) ^ 2 ∂D := integral_nonneg fun _ ↦ sq_nonneg _
    have hexpand : (fun x : EuclideanSpace ℝ (Fin d) ↦ (|⟪v, x⟫_ℝ| - m1) ^ 2) =
        fun x ↦ (⟪v, x⟫_ℝ ^ 2 + m1 ^ 2) - 2 * m1 * |⟪v, x⟫_ℝ| := by
      ext x
      have : |⟪v, x⟫_ℝ| ^ 2 = ⟪v, x⟫_ℝ ^ 2 := sq_abs _
      linarith
    have h1 := integral_sub (hsq_int.add (integrable_const (m1 ^ 2)))
      (hinner_D.abs.const_mul (2 * m1))
    have h2 := integral_add hsq_int (integrable_const (m1 ^ 2))
    have h3 : ∫ x : EuclideanSpace ℝ (Fin d), 2 * m1 * |⟪v, x⟫_ℝ| ∂D = 2 * m1 * m1 :=
      integral_const_mul (2 * m1) (fun x ↦ |⟪v, x⟫_ℝ|)
    have h4 : ∫ _ : EuclideanSpace ℝ (Fin d), m1 ^ 2 ∂D = m1 ^ 2 := by simp
    rw [hexpand] at hnonneg
    dsimp only [Pi.sub_apply, Pi.add_apply] at h1 h2
    linarith
  have h2_le : ∫ x, ⟪v, x⟫_ℝ ^ 2 ∂D ≤ Λ ^ 2 := by
    simpa [real_inner_comm] using (hmom.2.2.2.2 v hv).1
  have habs_le : ∫ x, |⟪v, x⟫_ℝ| ∂D ≤ Λ := by
    rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _), ← Real.sqrt_sq hmom.1]
    exact Real.sqrt_le_sqrt (hcs.trans h2_le)
  rw [integral_obsFeatureMeasure_real D wStar hS, abs_div, abs_of_pos hZ_pos]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      |survivalProb x wStar SStar *
        (((∫ y, y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar)) - ⟪wStar, x⟫_ℝ) *
          ⟪v, x⟫_ℝ)| ≤ (3 / 2) * |⟪v, x⟫_ℝ| := by
    intro x
    have hp_nn : 0 ≤ survivalProb x wStar SStar := survivalProb_nonneg x wStar SStar
    have hp_le1 : survivalProb x wStar SStar ≤ 1 := survivalProb_le_one x wStar SStar
    rcases eq_or_lt_of_le hp_nn with hp0 | hp_pos
    · rw [← hp0, zero_mul, abs_zero]
      positivity
    · rw [abs_mul, abs_mul, abs_of_pos hp_pos, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hmean := abs_truncatedNormalMeasure_mean_sub_le ⟪wStar, x⟫_ℝ hS hp_pos
      calc survivalProb x wStar SStar *
            |(∫ y, y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar)) - ⟪wStar, x⟫_ℝ|
          ≤ survivalProb x wStar SStar *
              (Real.sqrt (2 * Real.log (1 / survivalProb x wStar SStar)) + 1) :=
            mul_le_mul_of_nonneg_left hmean hp_pos.le
        _ ≤ 3 / 2 := mul_sqrt_two_log_inv_add_one_le hp_pos.le hp_le1
  have hint_le :
      |∫ x, survivalProb x wStar SStar *
        (((∫ y, y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar)) - ⟪wStar, x⟫_ℝ) *
          ⟪v, x⟫_ℝ) ∂D| ≤ (3 / 2) * Λ := by
    calc |∫ x, survivalProb x wStar SStar *
          (((∫ y, y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar)) - ⟪wStar, x⟫_ℝ) *
            ⟪v, x⟫_ℝ) ∂D|
        ≤ ∫ x, |survivalProb x wStar SStar *
            (((∫ y, y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar)) - ⟪wStar, x⟫_ℝ) *
              ⟪v, x⟫_ℝ)| ∂D := abs_integral_le_integral_abs
      _ ≤ ∫ x, (3 / 2) * |⟪v, x⟫_ℝ| ∂D :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (hinner_D.abs.const_mul (3 / 2)) (ae_of_all _ hpt)
      _ = (3 / 2) * ∫ x, |⟪v, x⟫_ℝ| ∂D := integral_const_mul _ _
      _ ≤ (3 / 2) * Λ := mul_le_mul_of_nonneg_left habs_le (by norm_num)
  calc |∫ x, survivalProb x wStar SStar *
          (((∫ y, y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 SStar)) - ⟪wStar, x⟫_ℝ) *
            ⟪v, x⟫_ℝ) ∂D| / Z
      ≤ ((3 / 2) * Λ) / Z := div_le_div_of_nonneg_right hint_le hZ_pos.le
    _ ≤ ((3 / 2) * Λ) / α :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hmom.1) hα_pos hmass.2.2
    _ = (3 * Λ) / (2 * α) := by ring

end ResidualCrossMoment

end Papers.arxiv_2602_12534

end
