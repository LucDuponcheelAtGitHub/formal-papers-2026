module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Chakraborty, Subha Maity, "The
   Statistical Cost of Adaptation in Multi-Source Transfer Learning", arXiv:2605.09471 (v1),
   https://arxiv.org/abs/2605.09471v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09471.OrderedBias
public import Papers.arxiv_2605_09471.RestrictedTwoSourceDefs

import PaperLib.Probability.Moments.SubgaussianTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Basic.Real.Basic
import Papers.arxiv_2605_09471.OracleRate

/-!
# Sufficiency and Polylogarithmic Adaptation Cost on the Structured Two-Source Class

Completes Section 3.1.1 (`JMLR-sections/adapt-temp.tex`, lines
423–530) and the supporting proof chain in
`JMLR-supp/restricted-config-prev.tex` (lines 150–311, 476–756)
under standard Lean axioms:

1. **Difference-of-squared-distances statistic `T` and concentration
   (Lemma 28, `restricted-config-prev.tex:277-288`)**:
   `twoSourceDiffStat`, `measurable_twoSourceDiffStat`, `diffStatConcConst`,
   `twoSourceDiffStat_concentration_log_two_div` (all `δ ∈ (0, 1)`), and
   `twoSourceDiffStat_concentration` (`0 < δ ≤ 1 / 2` with verbatim `Real.log (1 / δ)`).
2. **Bias bounds on the concentration event (Lemma 29,
   `restricted-config-prev.tex:476-502`)**:
   `bias_bounds_uncalibrated_threshold_counterexample` and `bias_bounds_uncalibrated_refutes_case1`
   (witnessing the uncalibrated `1 * (τ² / n₀) * log(1 / δ)` threshold discrepancy in Case 1 for
   every `C ≥ 2`, including `diffStatConcConst Cτ`), `twoSourceThreshold`, and
   `bias_bounds_calibrated` (Cases 1 and 2).
3. See `Papers.arxiv_2605_09471.RestrictedTwoSourceCost` for the two-source adaptive
   estimator, three-regime MSE bound,
   and `O((log n)^2)` adaptation cost on
   `repairedStructuredTwoSourceClass`.

## Main declarations

- `twoSourceDiffStat`, `measurable_twoSourceDiffStat`, `diffStatConcConst`,
  `two_le_diffStatConcConst`, `diffStatConcConst_pos`,
  `twoSourceDiffStat_concentration_log_two_div`, `twoSourceDiffStat_concentration`
- `twoSourceThreshold`, `twoSourceThreshold_apply`,
  `bias_bounds_uncalibrated_threshold_counterexample`,
  `bias_bounds_uncalibrated_refutes_case1`, `bias_bounds_calibrated`

## Source correspondence

- `JMLR-sections/adapt-temp.tex` (`arXiv:2605.09471v1`):
  - Eq. (3.4) threshold cutoff: `twoSourceDiffStat`, `twoSourceThreshold`
    (with the adaptive estimator and Lemma 7 in
    `Papers.arxiv_2605_09471.RestrictedTwoSourceCost`).
- `JMLR-supp/restricted-config-prev.tex` (`arXiv:2605.09471v1`):
  - Lemma 28 (lines 277–311): `diffStatConcConst`,
    `twoSourceDiffStat_concentration_log_two_div`, `twoSourceDiffStat_concentration`.
  - Lemma 29 (lines 476–652):
    `bias_bounds_uncalibrated_threshold_counterexample`,
    `bias_bounds_uncalibrated_refutes_case1`, `bias_bounds_calibrated`.

## Formalization notes

1. In Lemma 29 (`restricted-config-prev.tex:484-492`, `arXiv:2605.09471v1`),
   Case 1 tests the uncalibrated threshold `T > (\tau^2 / n_0) \log(1/\delta)` while the linear
   concentration error in Lemma 28 has prefactor `C`. On line 556, the
   quadratic `- \nu_2^2 + 4 C \tau \nu_2 \sqrt{\log(1/\delta)/n_0} + (\nu_1^2 -
   \tau^2\log(1/\delta)/(2 n_0))` attains maximum `(4 C^2 - 1/2) \tau^2 \log(1/\delta)/n_0 +
   \nu_1^2 > 0` even at `\nu_1 = 0`. `bias_bounds_uncalibrated_threshold_counterexample` constructs
   explicit vectors in `EuclideanSpace ℝ (Fin 1)` satisfying all hypotheses of Case 1 (including
   the proof's stronger `16 C^2` sample-size condition on line 524) for every `C ≥ 2` (in
   particular `diffStatConcConst Cτ`) with `\nu_1^2 = 0 < \tau^2 \log(1/\delta) / (2 n_0)`.
   Scaling the threshold to `10 C^2 (\tau^2 / n_0) \log(1/\delta)` (`twoSourceThreshold`) repairs
   both Case 1 and Case 2 (`bias_bounds_calibrated`).
2. As witnessed in `Papers.arxiv_2605_09471.RestrictedTwoSourceDefs`,
   Lemma 7 holds on `repairedStructuredTwoSourceClass`
   (requiring `\tau / \sqrt{n_0} < g_1 \le g_2 \le 1` in Piece 3) rather than un-repaired
   `paperStructuredTwoSourceClass`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory

namespace Papers.arxiv_2605_09471

/-! ### 1. Statistic `T` and Concentration -/

section DiffStatConcentration

/-- Difference-of-squared-distances statistic
`T(ω) := ‖ω 1 - ω 0‖₂² - ‖ω 2 - ω 0‖₂²`. -/
def twoSourceDiffStat {d : ℕ} (ω : Fin 3 → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖ω 1 - ω 0‖ ^ 2 - ‖ω 2 - ω 0‖ ^ 2

lemma twoSourceDiffStat_def {d : ℕ} (ω : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    twoSourceDiffStat ω = ‖ω 1 - ω 0‖ ^ 2 - ‖ω 2 - ω 0‖ ^ 2 := by rfl

@[simp, grind =]
theorem twoSourceDiffStat_apply {d : ℕ} (ω : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    twoSourceDiffStat ω = ‖ω 1 - ω 0‖ ^ 2 - ‖ω 2 - ω 0‖ ^ 2 := by rfl

/-- Measurability of `twoSourceDiffStat`. -/
@[fun_prop]
theorem measurable_twoSourceDiffStat {d : ℕ} :
    Measurable (twoSourceDiffStat (d := d)) := by
  have hcont : Continuous (twoSourceDiffStat (d := d)) := by
    rw [funext twoSourceDiffStat_def]; fun_prop
  exact hcont.measurable

private def diffStatLinFactor (Cτ : ℝ) : ℝ :=
  2 * Real.sqrt (Real.log (6 * (1 + |Cτ|)) + 1)

private def diffStatNormFactor (Cτ : ℝ) : ℝ :=
  2 * (Real.log (6 * (1 + |Cτ|)) + 1)

/-- Explicit `Cτ`-dependent concentration constant `C > 0` in Lemma 28
(satisfying `2 ≤ diffStatConcConst Cτ` for all `Cτ : ℝ`). -/
def diffStatConcConst (Cτ : ℝ) : ℝ :=
  64 * (Real.log (6 * (1 + |Cτ|)) + 1)

lemma diffStatConcConst_def (Cτ : ℝ) :
    diffStatConcConst Cτ = 64 * (Real.log (6 * (1 + |Cτ|)) + 1) := by rfl

/-- `2 ≤ diffStatConcConst Cτ` for every `Cτ : ℝ` (in particular `0 < diffStatConcConst Cτ` and
`1 ≤ diffStatConcConst Cτ`). -/
theorem two_le_diffStatConcConst (Cτ : ℝ) : 2 ≤ diffStatConcConst Cτ := by
  have hlog_nn : 0 ≤ Real.log (6 * (1 + |Cτ|)) :=
    Real.log_nonneg (by linarith [abs_nonneg Cτ])
  rw [diffStatConcConst_def]; linarith

/-- Positivity of `diffStatConcConst Cτ`. -/
theorem diffStatConcConst_pos (Cτ : ℝ) : 0 < diffStatConcConst Cτ :=
  lt_of_lt_of_le zero_lt_two (two_le_diffStatConcConst Cτ)

private lemma twoSourceDiffStat_decomp {d : ℕ}
    (θ ω : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    let μ₁ := θ 1 - θ 0
    let μ₂ := θ 2 - θ 0
    let ε : Fin 3 → EuclideanSpace ℝ (Fin d) := fun k ↦ ω k - θ k
    twoSourceDiffStat ω - (‖μ₁‖ ^ 2 - ‖μ₂‖ ^ 2) =
      2 * ⟪μ₁, ε 1⟫_ℝ - 2 * ⟪μ₂, ε 2⟫_ℝ - 2 * ⟪μ₁ - μ₂, ε 0⟫_ℝ +
        (‖ε 1‖ ^ 2 - ‖ε 2‖ ^ 2) - 2 * ⟪ε 1 - ε 2, ε 0⟫_ℝ := by
  intro μ₁ μ₂ ε
  have h1 : ω 1 - ω 0 = μ₁ + (ε 1 - ε 0) := by dsimp [μ₁, ε]; abel
  have h2 : ω 2 - ω 0 = μ₂ + (ε 2 - ε 0) := by dsimp [μ₂, ε]; abel
  simp only [twoSourceDiffStat_def, h1, h2, norm_add_sq_real, norm_sub_sq_real,
    inner_sub_left, inner_sub_right]
  ring

private lemma measureReal_abs_inner_gt_le_sixth {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {Z : Ω → EuclideanSpace ℝ (Fin d)} {Cτ σ δ : ℝ}
    (hCτ : 0 < Cτ) (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (htail : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun ω ↦ ⟪a, Z ω⟫_ℝ) Cτ σ μ)
    (v : EuclideanSpace ℝ (Fin d)) :
    μ.real {ω | diffStatLinFactor Cτ * σ * Real.sqrt (Real.log (2 / δ)) * ‖v‖ <
        |⟪v, Z ω⟫_ℝ|} ≤ δ / 6 := by
  let L₂ : ℝ := Real.log (2 / δ)
  have h2δ : 2 ≤ 2 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
  have hL₂_ge : 1 / 2 ≤ L₂ := log_div_ge_half_of_two_le h2δ
  have hL₂_pos : 0 < L₂ := lt_of_lt_of_le (by norm_num) hL₂_ge
  have hB_pos : 0 < diffStatLinFactor Cτ := by
    dsimp [diffStatLinFactor]
    have : 0 ≤ Real.log (6 * (1 + |Cτ|)) := Real.log_nonneg (by linarith [abs_nonneg Cτ])
    positivity
  by_cases hv : v = 0
  · subst hv
    have hempty : {ω : Ω | diffStatLinFactor Cτ * σ * Real.sqrt L₂ * ‖(0 : EuclideanSpace ℝ
        (Fin d))‖ < |⟪(0 : EuclideanSpace ℝ (Fin d)), Z ω⟫_ℝ|} = ∅ := by
      ext ω; simp
    change μ.real _ ≤ δ / 6
    rw [hempty, measureReal_empty]; positivity
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let a : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
    have ha : ‖a‖ = 1 := by
      dsimp [a]; rw [norm_smul, norm_inv, Real.norm_of_nonneg hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
    let s : ℝ := diffStatLinFactor Cτ * σ * Real.sqrt L₂
    have hs_pos : 0 < s := by dsimp [s]; positivity
    have hset : {ω | s * ‖v‖ < |⟪v, Z ω⟫_ℝ|} = {ω | s < |⟪a, Z ω⟫_ℝ|} := by
      ext ω; simp only [Set.mem_ofPred_eq, a, real_inner_smul_left, abs_mul,
        abs_inv, abs_norm]
      exact ⟨fun h ↦ (lt_inv_mul_iff₀ hv_pos).mpr (by linarith),
        fun h ↦ by linarith [(lt_inv_mul_iff₀ hv_pos).mp h]⟩
    change μ.real {ω | s * ‖v‖ < |⟪v, Z ω⟫_ℝ|} ≤ δ / 6
    rw [hset]
    have hbd := (htail a ha).measureReal_abs_gt_le hs_pos
    refine hbd.trans ?_
    have habs : |Cτ| = Cτ := abs_of_pos hCτ
    have hlog_pos : 0 ≤ Real.log (6 * (1 + |Cτ|)) :=
      Real.log_nonneg (by linarith [abs_nonneg Cτ])
    have hs_sq : s ^ 2 / (2 * σ ^ 2) = 2 * (Real.log (6 * (1 + Cτ)) + 1) * L₂ := by
      dsimp [s, diffStatLinFactor]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hL₂_pos.le, habs]
      field_simp [hσ.ne']
    have harg_ge : Real.log (6 * (1 + Cτ) * (2 / δ)) ≤ s ^ 2 / (2 * σ ^ 2) := by
      rw [hs_sq, Real.log_mul (by positivity) (by positivity)]
      have hlogC_nn : 0 ≤ Real.log (6 * (1 + Cτ)) := by rwa [← habs]
      nlinarith
    have hexp_le : Real.exp (-s ^ 2 / (2 * σ ^ 2)) ≤ δ / (12 * (1 + Cτ)) := by
      rw [neg_div]
      calc Real.exp (-(s ^ 2 / (2 * σ ^ 2)))
          ≤ Real.exp (-Real.log (6 * (1 + Cτ) * (2 / δ))) :=
            Real.exp_le_exp.mpr (neg_le_neg harg_ge)
        _ = (6 * (1 + Cτ) * (2 / δ))⁻¹ := by
            rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = δ / (12 * (1 + Cτ)) := by
            field_simp [hδ0.ne', (by positivity : (0 : ℝ) < 1 + Cτ).ne']; ring
    calc 2 * Cτ * Real.exp (-s ^ 2 / (2 * σ ^ 2))
        ≤ 2 * (1 + Cτ) * (δ / (12 * (1 + Cτ))) :=
          mul_le_mul (by linarith) hexp_le (Real.exp_nonneg _) (by positivity)
      _ = δ / 6 := by field_simp [(by positivity : (0 : ℝ) < 1 + Cτ).ne']; ring

private lemma measureReal_norm_sub_gt_le_sixth {d : ℕ} (hd : 1 ≤ d) {h : Fin 2 → ℝ}
    {n : Fin 3 → ℕ} {τ Cτ δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {P : Measure (Fin 3 → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d 2 h n τ Cτ) (k : Fin 3) :
    let σ_k : ℝ := τ / Real.sqrt (n k)
    let r_k : ℝ := Real.sqrt (8 * diffStatNormFactor Cτ) * σ_k *
      Real.sqrt ((d : ℝ) + Real.log (2 / δ))
    P.real {ω | r_k < ‖ω k - ∫ ω', ω' k ∂P‖} ≤ δ / 6 := by
  intro σ_k r_k
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_transferClass hP
  have hτ : 0 < τ := hP.2.1
  have hCτ : 0 < Cτ := hP.2.2.1
  have hnk_pos : (0 : ℝ) < n k := by exact_mod_cast hP.2.2.2.1 k
  have hσ_pos : 0 < σ_k := div_pos hτ (Real.sqrt_pos.mpr hnk_pos)
  let L₂ : ℝ := Real.log (2 / δ)
  have hL₂_ge : 1 / 2 ≤ L₂ := log_div_ge_half_of_two_le ((le_div_iff₀ hδ0).mpr (by linarith))
  have hL₂_pos : 0 < L₂ := lt_of_lt_of_le (by norm_num) hL₂_ge
  have hM_ge2 : 2 ≤ diffStatNormFactor Cτ := by
    dsimp [diffStatNormFactor]
    linarith [Real.log_nonneg (by linarith [abs_nonneg Cτ] : 1 ≤ 6 * (1 + |Cτ|))]
  have hr_pos : 0 < r_k := by dsimp [r_k]; positivity
  have htail_k : ∀ a : EuclideanSpace ℝ (Fin d), ‖a‖ = 1 → ∀ t : ℝ, 0 < t →
      P.real {ω | t < ⟪a, ω k - ∫ ω', ω' k ∂P⟫_ℝ} ≤
        Cτ * Real.exp (-t ^ 2 / (2 * σ_k ^ 2)) :=
    fun a ha t ht ↦
      (hasCenteredSubgaussianTail_inner_of_mem_transferClass hP k ha).measureReal_gt_le ht
  have hnet := measureReal_norm_gt_le_euclideanSpace hd hCτ htail_k
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hr_pos
  have h5 : (1 + 2 / (1 / 2 : ℝ)) ^ d = (5 : ℝ) ^ d := by norm_num
  rw [h5] at hnet
  refine hnet.trans ?_
  have habs : |Cτ| = Cτ := abs_of_pos hCτ
  have hexp_eq : -(1 - (1 / 2 : ℝ)) ^ 2 * r_k ^ 2 / (2 * σ_k ^ 2) =
      -diffStatNormFactor Cτ * ((d : ℝ) + L₂) := by
    dsimp [r_k]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hσ_pos.ne']; ring
  rw [hexp_eq]
  have hexp_le : -diffStatNormFactor Cτ * ((d : ℝ) + L₂) ≤
      -2 * (d : ℝ) - Real.log (6 * (1 + Cτ) * (2 / δ)) := by
    rw [Real.log_mul (by positivity) (by positivity)]
    dsimp [diffStatNormFactor]
    rw [habs]
    have hlogC_nn : 0 ≤ Real.log (6 * (1 + Cτ)) := Real.log_nonneg (by linarith)
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have h5_le : (5 : ℝ) * Real.exp (-2 : ℝ) ≤ 1 := by
    have h5_e2 : (5 : ℝ) ≤ Real.exp 2 := calc (5 : ℝ) ≤ (2.7 : ℝ) ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 2
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos 2)]; exact h5_e2
  have hpow_le : (5 : ℝ) ^ d * Real.exp (-2 * (d : ℝ)) ≤ 1 := by
    rw [show Real.exp (-2 * (d : ℝ)) = (Real.exp (-2 : ℝ)) ^ d by
      rw [← Real.exp_nat_mul]; congr 1; ring, ← mul_pow]
    exact pow_le_one₀ (by positivity) h5_le
  have hexp_tail : Real.exp (-Real.log (6 * (1 + Cτ) * (2 / δ))) = δ / (12 * (1 + Cτ)) := by
    rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp [hδ0.ne', (by positivity : (0 : ℝ) < 1 + Cτ).ne']; ring
  calc Cτ * (5 : ℝ) ^ d * Real.exp (-diffStatNormFactor Cτ * ((d : ℝ) + L₂))
      ≤ Cτ * (5 : ℝ) ^ d * Real.exp (-2 * (d : ℝ) - Real.log (6 * (1 + Cτ) * (2 / δ))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
    _ = Cτ * ((5 : ℝ) ^ d * Real.exp (-2 * (d : ℝ))) *
          Real.exp (-Real.log (6 * (1 + Cτ) * (2 / δ))) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring
    _ ≤ (1 + Cτ) * 1 * (δ / (12 * (1 + Cτ))) := by
        rw [hexp_tail]
        exact mul_le_mul (mul_le_mul (by linarith) hpow_le (by positivity) (by positivity))
          le_rfl (by positivity) (by positivity)
    _ ≤ δ / 6 := by
        have : (1 + Cτ) * 1 * (δ / (12 * (1 + Cτ))) = δ / 12 := by
          field_simp [(by positivity : (0 : ℝ) < 1 + Cτ).ne']
        linarith

private lemma measureReal_cross_inner_gt_le_sixth {d : ℕ} {h : Fin 2 → ℝ}
    {n : Fin 3 → ℕ} {τ Cτ δ R : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {P : Measure (Fin 3 → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d 2 h n τ Cτ) :
    let θ : Fin 3 → EuclideanSpace ℝ (Fin d) := fun k ↦ ∫ ω, ω k ∂P
    let σ₀ : ℝ := τ / Real.sqrt (n 0)
    let t_cross : ℝ := diffStatLinFactor Cτ * σ₀ * Real.sqrt (Real.log (2 / δ)) * R
    P.real {ω | ‖(ω 1 - θ 1) - (ω 2 - θ 2)‖ ≤ R ∧
        t_cross < |⟪(ω 1 - θ 1) - (ω 2 - θ 2), ω 0 - θ 0⟫_ℝ|} ≤ δ / 6 := by
  intro θ σ₀ t_cross
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_transferClass hP
  have hτ : 0 < τ := hP.2.1
  have hCτ : 0 < Cτ := hP.2.2.1
  have hn0_pos : (0 : ℝ) < n 0 := by exact_mod_cast hP.2.2.2.1 0
  have hσ₀_pos : 0 < σ₀ := div_pos hτ (Real.sqrt_pos.mpr hn0_pos)
  let E := EuclideanSpace ℝ (Fin d)
  let X : (Fin 3 → E) → E := fun ω ↦ ω 0
  let Y : (Fin 3 → E) → E × E := fun ω ↦ (ω 1, ω 2)
  have hX_meas : Measurable X := measurable_pi_apply 0
  have hY_meas : Measurable Y := (measurable_pi_apply 1).prodMk (measurable_pi_apply 2)
  have hindep_XY : IndepFun X Y P := by
    have hind := (iIndepFun_of_mem_transferClass hP).indepFun_finset
      ({0} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3)) (by decide)
      (fun k ↦ measurable_pi_apply k)
    let f₀ : (({0} : Finset (Fin 3)) → E) → E := fun u ↦ u ⟨0, by simp⟩
    let f₁₂ : (({1, 2} : Finset (Fin 3)) → E) → E × E :=
      fun u ↦ (u ⟨1, by simp⟩, u ⟨2, by simp⟩)
    exact hind.comp (by fun_prop : Measurable f₀) (by fun_prop : Measurable f₁₂)
  have hmap_prod : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable hY_meas.aemeasurable).mp hindep_XY
  have _ : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply hX_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply hY_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let S : Set (E × (E × E)) :=
    {p | ‖(p.2.1 - θ 1) - (p.2.2 - θ 2)‖ ≤ R ∧
      t_cross < |⟪(p.2.1 - θ 1) - (p.2.2 - θ 2), p.1 - θ 0⟫_ℝ|}
  have hcont_norm : Continuous (fun p : E × (E × E) ↦ ‖(p.2.1 - θ 1) - (p.2.2 - θ 2)‖) := by
    fun_prop
  have hcont_in : Continuous (fun p : E × (E × E) ↦
      |⟪(p.2.1 - θ 1) - (p.2.2 - θ 2), p.1 - θ 0⟫_ℝ|) := by fun_prop
  have hS_meas : MeasurableSet S :=
    (measurableSet_le hcont_norm.measurable measurable_const).inter
      (measurableSet_lt measurable_const hcont_in.measurable)
  have hpre_eq : {ω | ‖(ω 1 - θ 1) - (ω 2 - θ 2)‖ ≤ R ∧
      t_cross < |⟪(ω 1 - θ 1) - (ω 2 - θ 2), ω 0 - θ 0⟫_ℝ|} =
      (fun ω ↦ (X ω, Y ω)) ⁻¹' S := rfl
  have hslice : ∀ y : E × E, (P.map X) {x | (x, y) ∈ S} ≤ ENNReal.ofReal (δ / 6) := fun y ↦ by
    let v : E := (y.1 - θ 1) - (y.2 - θ 2)
    by_cases hvR : ‖v‖ ≤ R
    · have hs_nn : 0 ≤ diffStatLinFactor Cτ * σ₀ * Real.sqrt (Real.log (2 / δ)) := by
        have h2δ : 2 ≤ 2 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
        have hL : 0 ≤ Real.log (2 / δ) := (log_div_ge_half_of_two_le h2δ).trans' (by norm_num)
        dsimp [diffStatLinFactor]; positivity
      have hsub_x : {x : E | (x, y) ∈ S} ⊆
          {x : E | diffStatLinFactor Cτ * σ₀ * Real.sqrt (Real.log (2 / δ)) * ‖v‖ <
            |⟪v, x - θ 0⟫_ℝ|} := fun x hx ↦
        (mul_le_mul_of_nonneg_left hvR hs_nn).trans_lt hx.2
      have hcont_rhs : Continuous (fun x : E ↦ |⟪v, x - θ 0⟫_ℝ|) := by fun_prop
      have hm_rhs : MeasurableSet {x : E |
          diffStatLinFactor Cτ * σ₀ * Real.sqrt (Real.log (2 / δ)) * ‖v‖ <
            |⟪v, x - θ 0⟫_ℝ|} := measurableSet_lt measurable_const hcont_rhs.measurable
      calc (P.map X) {x | (x, y) ∈ S}
          ≤ (P.map X) {x | diffStatLinFactor Cτ * σ₀ * Real.sqrt (Real.log (2 / δ)) * ‖v‖ <
              |⟪v, x - θ 0⟫_ℝ|} := measure_mono hsub_x
        _ = P {ω | diffStatLinFactor Cτ * σ₀ * Real.sqrt (Real.log (2 / δ)) * ‖v‖ <
              |⟪v, ω 0 - θ 0⟫_ℝ|} := Measure.map_apply hX_meas hm_rhs
        _ ≤ ENNReal.ofReal (δ / 6) := by
            refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) (by positivity)).mpr ?_
            exact measureReal_abs_inner_gt_le_sixth hCτ hσ₀_pos hδ0 hδ1
              (fun a ha ↦ hasCenteredSubgaussianTail_inner_of_mem_transferClass hP 0 ha) v
    · have hempty : {x : E | (x, y) ∈ S} = ∅ := by
        ext x; simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ hvR h.1
      rw [hempty, measure_empty]; simp
  have hmeas_enn : P {ω | ‖(ω 1 - θ 1) - (ω 2 - θ 2)‖ ≤ R ∧
      t_cross < |⟪(ω 1 - θ 1) - (ω 2 - θ 2), ω 0 - θ 0⟫_ℝ|} ≤ ENNReal.ofReal (δ / 6) := by
    rw [hpre_eq, ← Measure.map_apply (hX_meas.prodMk hY_meas) hS_meas, hmap_prod,
      Measure.prod_apply_symm hS_meas]
    calc ∫⁻ y, (P.map X) ((fun x ↦ (x, y)) ⁻¹' S) ∂(P.map Y)
        ≤ ∫⁻ _y, ENNReal.ofReal (δ / 6) ∂(P.map Y) := lintegral_mono hslice
      _ = ENNReal.ofReal (δ / 6) := by simp
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) (by positivity)).mp hmeas_enn

/-- **Concentration of `twoSourceDiffStat` for all `δ ∈ (0, 1)` (`log (2 / δ)` form)**:
under any `P ∈ transferClass d 2 h ![n₀, n_src, n_src] τ Cτ` with `1 ≤ d`, `1 ≤ n₀`, `1 ≤ n_src`,
and `0 < δ < 1`, `|twoSourceDiffStat ω - (‖μ₁‖² - ‖μ₂‖²)|` exceeds the sub-Gaussian linear plus
quadratic deviation scale (with `Real.log (2 / δ)`) with probability at most `δ`. -/
theorem twoSourceDiffStat_concentration_log_two_div {d n₀ n_src : ℕ} (hd : 1 ≤ d)
    (hn₀ : 1 ≤ n₀) (hn_src : 1 ≤ n_src) {h : Fin 2 → ℝ} {τ Cτ δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {P : Measure (Fin 3 → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d 2 h ![n₀, n_src, n_src] τ Cτ) :
    let θ : Fin 3 → EuclideanSpace ℝ (Fin d) := fun k ↦ ∫ ω, ω k ∂P
    let μ₁ := θ 1 - θ 0
    let μ₂ := θ 2 - θ 0
    let C := (1 / 2 : ℝ) * diffStatConcConst Cτ
    let L₂ := Real.log (2 / δ)
    P.real {ω |
      C * τ * Real.sqrt L₂ * (‖μ₁‖ + ‖μ₂‖) * (1 / Real.sqrt n_src + 1 / Real.sqrt n₀) +
        C * τ ^ 2 * (((d : ℝ) + L₂) / (n_src : ℝ) +
          Real.sqrt (((d : ℝ) + L₂) / (n_src : ℝ)) * Real.sqrt (L₂ / (n₀ : ℝ))) <
      |twoSourceDiffStat ω - (‖μ₁‖ ^ 2 - ‖μ₂‖ ^ 2)|} ≤ δ := by
  intro θ μ₁ μ₂ C L₂
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_transferClass hP
  have hτ : 0 < τ := hP.2.1
  have hCτ : 0 < Cτ := hP.2.2.1
  have hn0_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hns_pos : (0 : ℝ) < n_src := by exact_mod_cast hn_src
  have hL₂_nn : 0 ≤ L₂ :=
    (log_div_ge_half_of_two_le ((le_div_iff₀ hδ0).mpr (by linarith))).trans' (by norm_num)
  let σ₀ : ℝ := τ / Real.sqrt n₀
  let σs : ℝ := τ / Real.sqrt n_src
  have hσ₀_pos : 0 < σ₀ := div_pos hτ (Real.sqrt_pos.mpr hn0_pos)
  have hσs_pos : 0 < σs := div_pos hτ (Real.sqrt_pos.mpr hns_pos)
  let u : ℝ := Real.log (6 * (1 + |Cτ|)) + 1
  have hu_ge1 : 1 ≤ u := by
    dsimp [u]; linarith [Real.log_nonneg (by linarith [abs_nonneg Cτ] : 1 ≤ 6 * (1 + |Cτ|))]
  let B₁ := diffStatLinFactor Cτ
  let M_norm := diffStatNormFactor Cτ
  let r_s : ℝ := Real.sqrt (8 * M_norm) * σs * Real.sqrt ((d : ℝ) + L₂)
  have hr_s_nn : 0 ≤ r_s := by
    have hM : 0 ≤ M_norm := by dsimp [M_norm, diffStatNormFactor]; linarith
    dsimp [r_s]; positivity
  let E₁ := {ω : Fin 3 → EuclideanSpace ℝ (Fin d) |
    B₁ * σs * Real.sqrt L₂ * ‖μ₁‖ < |⟪μ₁, ω 1 - θ 1⟫_ℝ|}
  let E₂ := {ω : Fin 3 → EuclideanSpace ℝ (Fin d) |
    B₁ * σs * Real.sqrt L₂ * ‖μ₂‖ < |⟪μ₂, ω 2 - θ 2⟫_ℝ|}
  let E₃ := {ω : Fin 3 → EuclideanSpace ℝ (Fin d) |
    B₁ * σ₀ * Real.sqrt L₂ * ‖μ₁ - μ₂‖ < |⟪μ₁ - μ₂, ω 0 - θ 0⟫_ℝ|}
  let E₄ := {ω : Fin 3 → EuclideanSpace ℝ (Fin d) | r_s < ‖ω 1 - θ 1‖}
  let E₅ := {ω : Fin 3 → EuclideanSpace ℝ (Fin d) | r_s < ‖ω 2 - θ 2‖}
  let E₆ := {ω : Fin 3 → EuclideanSpace ℝ (Fin d) |
    ‖(ω 1 - θ 1) - (ω 2 - θ 2)‖ ≤ 2 * r_s ∧
      B₁ * σ₀ * Real.sqrt L₂ * (2 * r_s) < |⟪(ω 1 - θ 1) - (ω 2 - θ 2), ω 0 - θ 0⟫_ℝ|}
  have hC_eq : C = 32 * u := by dsimp [C, u]; rw [diffStatConcConst_def]; ring
  have hC_ge1 : 2 * B₁ ≤ C := by
    have hrt_le : Real.sqrt u ≤ u := by
      have h1 : 1 ≤ Real.sqrt u := Real.one_le_sqrt.mpr hu_ge1
      nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ u)]
    rw [hC_eq]; dsimp [B₁, diffStatLinFactor, u] at hrt_le ⊢; linarith
  have hC_ge2 : 8 * M_norm ≤ C := by
    rw [hC_eq]; dsimp [M_norm, diffStatNormFactor, u]; linarith
  have hC_ge3 : 4 * B₁ * Real.sqrt (8 * M_norm) ≤ C := by
    rw [hC_eq]
    have heq : 4 * B₁ * Real.sqrt (8 * M_norm) = 32 * u := by
      dsimp [B₁, M_norm, diffStatLinFactor, diffStatNormFactor]
      have h16 : (8 * (2 * u) : ℝ) = 4 ^ 2 * u := by ring
      change 4 * (2 * Real.sqrt u) * Real.sqrt (8 * (2 * u)) = 32 * u
      rw [h16, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ u)]
    linarith
  have hsub : {ω |
      C * τ * Real.sqrt L₂ * (‖μ₁‖ + ‖μ₂‖) * (1 / Real.sqrt n_src + 1 / Real.sqrt n₀) +
        C * τ ^ 2 * (((d : ℝ) + L₂) / (n_src : ℝ) +
          Real.sqrt (((d : ℝ) + L₂) / (n_src : ℝ)) * Real.sqrt (L₂ / (n₀ : ℝ))) <
      |twoSourceDiffStat ω - (‖μ₁‖ ^ 2 - ‖μ₂‖ ^ 2)|} ⊆
      E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆ := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or, E₁, E₂, E₃, E₄, E₅, E₆, Set.mem_ofPred_eq, not_lt,
      not_and] at hnot
    rcases hnot with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    have hv_le : ‖(ω 1 - θ 1) - (ω 2 - θ 2)‖ ≤ 2 * r_s :=
      (norm_sub_le _ _).trans (by linarith)
    have h6' := h6 hv_le
    have hdecomp := twoSourceDiffStat_decomp θ ω
    dsimp only at hdecomp
    have habs_tot : |twoSourceDiffStat ω - (‖μ₁‖ ^ 2 - ‖μ₂‖ ^ 2)| ≤
        2 * |⟪μ₁, ω 1 - θ 1⟫_ℝ| + 2 * |⟪μ₂, ω 2 - θ 2⟫_ℝ| +
          2 * |⟪μ₁ - μ₂, ω 0 - θ 0⟫_ℝ| + |‖ω 1 - θ 1‖ ^ 2 - ‖ω 2 - θ 2‖ ^ 2| +
          2 * |⟪(ω 1 - θ 1) - (ω 2 - θ 2), ω 0 - θ 0⟫_ℝ| := by
      rw [hdecomp]
      set a1 := ⟪μ₁, ω 1 - θ 1⟫_ℝ; set a2 := ⟪μ₂, ω 2 - θ 2⟫_ℝ
      set a3 := ⟪μ₁ - μ₂, ω 0 - θ 0⟫_ℝ; set a4 := ‖ω 1 - θ 1‖ ^ 2 - ‖ω 2 - θ 2‖ ^ 2
      set a5 := ⟪(ω 1 - θ 1) - (ω 2 - θ 2), ω 0 - θ 0⟫_ℝ
      rw [abs_le]
      constructor <;> linarith [le_abs_self a1, neg_le_abs a1, le_abs_self a2, neg_le_abs a2,
        le_abs_self a3, neg_le_abs a3, le_abs_self a4, neg_le_abs a4, le_abs_self a5,
        neg_le_abs a5]
    have hsq_diff : |‖ω 1 - θ 1‖ ^ 2 - ‖ω 2 - θ 2‖ ^ 2| ≤ r_s ^ 2 := by
      have hs1 : ‖ω 1 - θ 1‖ ^ 2 ≤ r_s ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      have hs2 : ‖ω 2 - θ 2‖ ^ 2 ≤ r_s ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
      rw [abs_le]; constructor <;> linarith [sq_nonneg ‖ω 1 - θ 1‖, sq_nonneg ‖ω 2 - θ 2‖]
    have hB₁_nn : 0 ≤ B₁ := by dsimp [B₁, diffStatLinFactor]; positivity
    have hlin_bd : 2 * |⟪μ₁, ω 1 - θ 1⟫_ℝ| + 2 * |⟪μ₂, ω 2 - θ 2⟫_ℝ| +
        2 * |⟪μ₁ - μ₂, ω 0 - θ 0⟫_ℝ| ≤
        C * τ * Real.sqrt L₂ * (‖μ₁‖ + ‖μ₂‖) * (1 / Real.sqrt n_src + 1 / Real.sqrt n₀) := by
      have hμ12 : ‖μ₁ - μ₂‖ ≤ ‖μ₁‖ + ‖μ₂‖ := norm_sub_le μ₁ μ₂
      have h3' : |⟪μ₁ - μ₂, ω 0 - θ 0⟫_ℝ| ≤ B₁ * σ₀ * Real.sqrt L₂ * (‖μ₁‖ + ‖μ₂‖) :=
        h3.trans (mul_le_mul_of_nonneg_left hμ12 (by positivity))
      calc 2 * |⟪μ₁, ω 1 - θ 1⟫_ℝ| + 2 * |⟪μ₂, ω 2 - θ 2⟫_ℝ| + 2 * |⟪μ₁ - μ₂, ω 0 - θ 0⟫_ℝ|
          ≤ 2 * (B₁ * σs * Real.sqrt L₂ * ‖μ₁‖) + 2 * (B₁ * σs * Real.sqrt L₂ * ‖μ₂‖) +
              2 * (B₁ * σ₀ * Real.sqrt L₂ * (‖μ₁‖ + ‖μ₂‖)) := by linarith
        _ ≤ 2 * B₁ * τ * Real.sqrt L₂ * (‖μ₁‖ + ‖μ₂‖) *
              (1 / Real.sqrt n_src + 1 / Real.sqrt n₀) := by
            dsimp [σs, σ₀]
            have hdrop : 0 ≤ 2 * B₁ * (τ / Real.sqrt n₀) * Real.sqrt L₂ * (‖μ₁‖ + ‖μ₂‖) := by
              positivity
            have hid : 2 * (B₁ * (τ / Real.sqrt n_src) * Real.sqrt L₂ * ‖μ₁‖) +
                2 * (B₁ * (τ / Real.sqrt n_src) * Real.sqrt L₂ * ‖μ₂‖) +
                2 * (B₁ * (τ / Real.sqrt n₀) * Real.sqrt L₂ * (‖μ₁‖ + ‖μ₂‖)) =
                2 * B₁ * τ * Real.sqrt L₂ * (‖μ₁‖ + ‖μ₂‖) *
                  (1 / Real.sqrt n_src + 1 / Real.sqrt n₀) := by ring
            linarith
        _ ≤ C * τ * Real.sqrt L₂ * (‖μ₁‖ + ‖μ₂‖) *
              (1 / Real.sqrt n_src + 1 / Real.sqrt n₀) := by
            have hfac_nn : 0 ≤ τ * Real.sqrt L₂ * (‖μ₁‖ + ‖μ₂‖) *
                (1 / Real.sqrt n_src + 1 / Real.sqrt n₀) := by positivity
            have hm := mul_le_mul_of_nonneg_right hC_ge1 hfac_nn
            linarith only [hm]
    have hrs_sq_eq : r_s ^ 2 = 8 * M_norm * τ ^ 2 * (((d : ℝ) + L₂) / (n_src : ℝ)) := by
      have hM_nn : 0 ≤ M_norm := by dsimp [M_norm, diffStatNormFactor]; linarith only [hu_ge1]
      dsimp [r_s, σs]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt hns_pos.le,
        Real.sq_sqrt (by positivity)]
      ring
    have hcross_eq : 2 * (B₁ * σ₀ * Real.sqrt L₂ * (2 * r_s)) =
        (4 * B₁ * Real.sqrt (8 * M_norm)) * τ ^ 2 *
          (Real.sqrt (((d : ℝ) + L₂) / (n_src : ℝ)) * Real.sqrt (L₂ / (n₀ : ℝ))) := by
      dsimp [r_s, σ₀, σs]
      rw [Real.sqrt_div (by positivity : 0 ≤ (d : ℝ) + L₂), Real.sqrt_div hL₂_nn]
      ring
    have hquad_bd : |‖ω 1 - θ 1‖ ^ 2 - ‖ω 2 - θ 2‖ ^ 2| +
        2 * |⟪(ω 1 - θ 1) - (ω 2 - θ 2), ω 0 - θ 0⟫_ℝ| ≤
        C * τ ^ 2 * (((d : ℝ) + L₂) / (n_src : ℝ) +
          Real.sqrt (((d : ℝ) + L₂) / (n_src : ℝ)) * Real.sqrt (L₂ / (n₀ : ℝ))) := by
      have hq1 : r_s ^ 2 ≤ C * τ ^ 2 * (((d : ℝ) + L₂) / (n_src : ℝ)) := by
        rw [hrs_sq_eq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC_ge2 (sq_nonneg τ)) (by positivity)
      have hq2 : 2 * (B₁ * σ₀ * Real.sqrt L₂ * (2 * r_s)) ≤
          C * τ ^ 2 * (Real.sqrt (((d : ℝ) + L₂) / (n_src : ℝ)) * Real.sqrt (L₂ / (n₀ : ℝ))) := by
        rw [hcross_eq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC_ge3 (sq_nonneg τ)) (by positivity)
      have h6_two : 2 * |⟪(ω 1 - θ 1) - (ω 2 - θ 2), ω 0 - θ 0⟫_ℝ| ≤
          2 * (B₁ * σ₀ * Real.sqrt L₂ * (2 * r_s)) := by linarith only [h6']
      have hadd := add_le_add (hsq_diff.trans hq1) (h6_two.trans hq2)
      linarith only [hadd]
    have htot : |twoSourceDiffStat ω - (‖μ₁‖ ^ 2 - ‖μ₂‖ ^ 2)| ≤
        C * τ * Real.sqrt L₂ * (‖μ₁‖ + ‖μ₂‖) * (1 / Real.sqrt n_src + 1 / Real.sqrt n₀) +
          C * τ ^ 2 * (((d : ℝ) + L₂) / (n_src : ℝ) +
            Real.sqrt (((d : ℝ) + L₂) / (n_src : ℝ)) * Real.sqrt (L₂ / (n₀ : ℝ))) := by
      linarith only [habs_tot, hlin_bd, hquad_bd]
    exact hω.not_ge htot
  have hp1 : P.real E₁ ≤ δ / 6 := by
    simpa [E₁, B₁, σs, θ, L₂] using measureReal_abs_inner_gt_le_sixth hCτ hσs_pos hδ0 hδ1
      (fun a ha ↦ hasCenteredSubgaussianTail_inner_of_mem_transferClass hP 1 ha) μ₁
  have hp2 : P.real E₂ ≤ δ / 6 := by
    simpa [E₂, B₁, σs, θ, L₂] using measureReal_abs_inner_gt_le_sixth hCτ hσs_pos hδ0 hδ1
      (fun a ha ↦ hasCenteredSubgaussianTail_inner_of_mem_transferClass hP 2 ha) μ₂
  have hp3 : P.real E₃ ≤ δ / 6 := by
    simpa [E₃, B₁, σ₀, θ, L₂] using measureReal_abs_inner_gt_le_sixth hCτ hσ₀_pos hδ0 hδ1
      (fun a ha ↦ hasCenteredSubgaussianTail_inner_of_mem_transferClass hP 0 ha) (μ₁ - μ₂)
  have hp4 : P.real E₄ ≤ δ / 6 := by
    simpa [E₄, r_s, M_norm, σs, θ, L₂] using measureReal_norm_sub_gt_le_sixth hd hδ0 hδ1 hP 1
  have hp5 : P.real E₅ ≤ δ / 6 := by
    simpa [E₅, r_s, M_norm, σs, θ, L₂] using measureReal_norm_sub_gt_le_sixth hd hδ0 hδ1 hP 2
  have hp6 : P.real E₆ ≤ δ / 6 := by
    simpa [E₆, B₁, σ₀, θ, L₂] using
      measureReal_cross_inner_gt_le_sixth hδ0 hδ1 hP
  calc P.real _
      ≤ P.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ ∪ E₆) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ P.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅) + P.real E₆ := measureReal_union_le _ _
    _ ≤ P.real (E₁ ∪ E₂ ∪ E₃ ∪ E₄) + P.real E₅ + P.real E₆ := by
        linarith only [measureReal_union_le (μ := P) (E₁ ∪ E₂ ∪ E₃ ∪ E₄) E₅]
    _ ≤ P.real (E₁ ∪ E₂ ∪ E₃) + P.real E₄ + P.real E₅ + P.real E₆ := by
        linarith only [measureReal_union_le (μ := P) (E₁ ∪ E₂ ∪ E₃) E₄]
    _ ≤ P.real (E₁ ∪ E₂) + P.real E₃ + P.real E₄ + P.real E₅ + P.real E₆ := by
        linarith only [measureReal_union_le (μ := P) (E₁ ∪ E₂) E₃]
    _ ≤ P.real E₁ + P.real E₂ + P.real E₃ + P.real E₄ + P.real E₅ + P.real E₆ := by
        linarith only [measureReal_union_le (μ := P) E₁ E₂]
    _ ≤ δ := by linarith only [hp1, hp2, hp3, hp4, hp5, hp6]

/-- **Concentration of `twoSourceDiffStat` (Lemma 28,
`restricted-config-prev.tex:277-288`)**: for `1 ≤ d`, `1 ≤ n₀`, `1 ≤ n_src`, `0 < δ ≤ 1 / 2`, and
`P ∈ transferClass d 2 h ![n₀, n_src, n_src] τ Cτ`, with probability at least `1 - δ`,
`|twoSourceDiffStat ω - (‖μ₁‖² - ‖μ₂‖²)| ≤ C * τ * √(log(1/δ)) * (‖μ₁‖ + ‖μ₂‖) *
(1 / √n_src + 1 / √n₀) + C * τ² * ((d + log(1/δ)) / n_src + √((d + log(1/δ)) / n_src) *
√(log(1/δ) / n₀))` where `C = diffStatConcConst Cτ`. -/
theorem twoSourceDiffStat_concentration {d n₀ n_src : ℕ} (hd : 1 ≤ d) (hn₀ : 1 ≤ n₀)
    (hn_src : 1 ≤ n_src) {h : Fin 2 → ℝ} {τ Cτ δ : ℝ} (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    {P : Measure (Fin 3 → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ transferClass d 2 h ![n₀, n_src, n_src] τ Cτ) :
    let θ : Fin 3 → EuclideanSpace ℝ (Fin d) := fun k ↦ ∫ ω, ω k ∂P
    let μ₁ := θ 1 - θ 0
    let μ₂ := θ 2 - θ 0
    let C := diffStatConcConst Cτ
    let L := Real.log (1 / δ)
    P.real {ω |
      C * τ * Real.sqrt L * (‖μ₁‖ + ‖μ₂‖) * (1 / Real.sqrt n_src + 1 / Real.sqrt n₀) +
        C * τ ^ 2 * (((d : ℝ) + L) / (n_src : ℝ) +
          Real.sqrt (((d : ℝ) + L) / (n_src : ℝ)) * Real.sqrt (L / (n₀ : ℝ))) <
      |twoSourceDiffStat ω - (‖μ₁‖ ^ 2 - ‖μ₂‖ ^ 2)|} ≤ δ := by
  intro θ μ₁ μ₂ C L
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_transferClass hP
  have hδ1 : δ < 1 := lt_of_le_of_lt hδ_half (by norm_num)
  have hτ : 0 < τ := hP.2.1
  have hinv_ge2 : 2 ≤ 1 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
  have hL_nn : 0 ≤ L := (log_div_ge_half_of_two_le hinv_ge2).trans' (by norm_num)
  let L₂ := Real.log (2 / δ)
  have hL₂_le : L₂ ≤ 2 * L := by
    have hprod : 2 / δ ≤ (1 / δ) ^ 2 := by
      have h2eq : 2 / δ = 2 * (1 / δ) := div_eq_mul_one_div 2 δ
      rw [h2eq]; nlinarith only [hinv_ge2]
    have hlog := Real.log_le_log (by positivity) hprod
    rw [Real.log_pow] at hlog
    dsimp [L₂, L]; push_cast at hlog; exact hlog
  have hrt_L₂ : Real.sqrt L₂ ≤ 2 * Real.sqrt L := by
    calc Real.sqrt L₂ ≤ Real.sqrt (2 * L) := Real.sqrt_le_sqrt hL₂_le
      _ ≤ Real.sqrt (2 ^ 2 * L) := Real.sqrt_le_sqrt (by linarith only [hL_nn])
      _ = 2 * Real.sqrt L := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
  have hdL₂_le : ((d : ℝ) + L₂) / (n_src : ℝ) ≤ 2 * (((d : ℝ) + L) / (n_src : ℝ)) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) d]) (Nat.cast_nonneg _)
  have hL₂_div : L₂ / (n₀ : ℝ) ≤ 2 * (L / (n₀ : ℝ)) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hL₂_le (Nat.cast_nonneg _)
  have hcross_le :
      Real.sqrt (((d : ℝ) + L₂) / (n_src : ℝ)) * Real.sqrt (L₂ / (n₀ : ℝ)) ≤
        2 * (Real.sqrt (((d : ℝ) + L) / (n_src : ℝ)) * Real.sqrt (L / (n₀ : ℝ))) := by
    have h1 : Real.sqrt (((d : ℝ) + L₂) / (n_src : ℝ)) ≤
        Real.sqrt 2 * Real.sqrt (((d : ℝ) + L) / (n_src : ℝ)) :=
      (Real.sqrt_le_sqrt hdL₂_le).trans_eq (Real.sqrt_mul zero_le_two _)
    have h2 : Real.sqrt (L₂ / (n₀ : ℝ)) ≤ Real.sqrt 2 * Real.sqrt (L / (n₀ : ℝ)) :=
      (Real.sqrt_le_sqrt hL₂_div).trans_eq (Real.sqrt_mul zero_le_two _)
    calc Real.sqrt (((d : ℝ) + L₂) / (n_src : ℝ)) * Real.sqrt (L₂ / (n₀ : ℝ))
        ≤ (Real.sqrt 2 * Real.sqrt (((d : ℝ) + L) / (n_src : ℝ))) *
            (Real.sqrt 2 * Real.sqrt (L / (n₀ : ℝ))) :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
      _ = (Real.sqrt 2 * Real.sqrt 2) *
            (Real.sqrt (((d : ℝ) + L) / (n_src : ℝ)) * Real.sqrt (L / (n₀ : ℝ))) := by ring
      _ = 2 * (Real.sqrt (((d : ℝ) + L) / (n_src : ℝ)) * Real.sqrt (L / (n₀ : ℝ))) := by
          rw [Real.mul_self_sqrt zero_le_two]
  have hC_pos : 0 < C := diffStatConcConst_pos Cτ
  have hsub : {ω : Fin 3 → EuclideanSpace ℝ (Fin d) |
      C * τ * Real.sqrt L * (‖μ₁‖ + ‖μ₂‖) * (1 / Real.sqrt n_src + 1 / Real.sqrt n₀) +
        C * τ ^ 2 * (((d : ℝ) + L) / (n_src : ℝ) +
          Real.sqrt (((d : ℝ) + L) / (n_src : ℝ)) * Real.sqrt (L / (n₀ : ℝ))) <
      |twoSourceDiffStat ω - (‖μ₁‖ ^ 2 - ‖μ₂‖ ^ 2)|} ⊆
    {ω : Fin 3 → EuclideanSpace ℝ (Fin d) |
      (1 / 2 : ℝ) * C * τ * Real.sqrt L₂ * (‖μ₁‖ + ‖μ₂‖) *
          (1 / Real.sqrt n_src + 1 / Real.sqrt n₀) +
        (1 / 2 : ℝ) * C * τ ^ 2 * (((d : ℝ) + L₂) / (n_src : ℝ) +
          Real.sqrt (((d : ℝ) + L₂) / (n_src : ℝ)) * Real.sqrt (L₂ / (n₀ : ℝ))) <
      |twoSourceDiffStat ω - (‖μ₁‖ ^ 2 - ‖μ₂‖ ^ 2)|} := by
    intro ω hω
    dsimp only [Set.mem_ofPred_eq] at hω ⊢
    refine lt_of_le_of_lt ?_ hω
    have hlin_le : (1 / 2 : ℝ) * C * τ * Real.sqrt L₂ * (‖μ₁‖ + ‖μ₂‖) *
        (1 / Real.sqrt n_src + 1 / Real.sqrt n₀) ≤
        C * τ * Real.sqrt L * (‖μ₁‖ + ‖μ₂‖) * (1 / Real.sqrt n_src + 1 / Real.sqrt n₀) := by
      have hfac : 0 ≤ (1 / 2 : ℝ) * C * τ * (‖μ₁‖ + ‖μ₂‖) *
          (1 / Real.sqrt n_src + 1 / Real.sqrt n₀) := by positivity
      calc (1 / 2 : ℝ) * C * τ * Real.sqrt L₂ * (‖μ₁‖ + ‖μ₂‖) *
            (1 / Real.sqrt n_src + 1 / Real.sqrt n₀)
          = ((1 / 2 : ℝ) * C * τ * (‖μ₁‖ + ‖μ₂‖) *
              (1 / Real.sqrt n_src + 1 / Real.sqrt n₀)) * Real.sqrt L₂ := by ring
        _ ≤ ((1 / 2 : ℝ) * C * τ * (‖μ₁‖ + ‖μ₂‖) *
              (1 / Real.sqrt n_src + 1 / Real.sqrt n₀)) * (2 * Real.sqrt L) :=
            mul_le_mul_of_nonneg_left hrt_L₂ hfac
        _ = C * τ * Real.sqrt L * (‖μ₁‖ + ‖μ₂‖) * (1 / Real.sqrt n_src + 1 / Real.sqrt n₀) := by
            ring
    have hq_le : (1 / 2 : ℝ) * C * τ ^ 2 * (((d : ℝ) + L₂) / (n_src : ℝ) +
        Real.sqrt (((d : ℝ) + L₂) / (n_src : ℝ)) * Real.sqrt (L₂ / (n₀ : ℝ))) ≤
        C * τ ^ 2 * (((d : ℝ) + L) / (n_src : ℝ) +
          Real.sqrt (((d : ℝ) + L) / (n_src : ℝ)) * Real.sqrt (L / (n₀ : ℝ))) := by
      have hsum : ((d : ℝ) + L₂) / (n_src : ℝ) +
          Real.sqrt (((d : ℝ) + L₂) / (n_src : ℝ)) * Real.sqrt (L₂ / (n₀ : ℝ)) ≤
          2 * (((d : ℝ) + L) / (n_src : ℝ) +
            Real.sqrt (((d : ℝ) + L) / (n_src : ℝ)) * Real.sqrt (L / (n₀ : ℝ))) := by linarith
      calc (1 / 2 : ℝ) * C * τ ^ 2 * (((d : ℝ) + L₂) / (n_src : ℝ) +
            Real.sqrt (((d : ℝ) + L₂) / (n_src : ℝ)) * Real.sqrt (L₂ / (n₀ : ℝ)))
          ≤ (1 / 2 : ℝ) * C * τ ^ 2 * (2 * (((d : ℝ) + L) / (n_src : ℝ) +
              Real.sqrt (((d : ℝ) + L) / (n_src : ℝ)) * Real.sqrt (L / (n₀ : ℝ)))) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = _ := by ring
    linarith
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (twoSourceDiffStat_concentration_log_two_div hd hn₀ hn_src hδ0 hδ1 hP)

end DiffStatConcentration

/-! ### 2. Bias Bounds on the Concentration Event -/

section BiasBounds

/-- Calibrated selection threshold `10 * C² * (τ² / n₀) * log(1 / δ)` for `twoSourceDiffStat`
(repairing the uncalibrated `1 * (τ² / n₀) * log(1 / δ)` cutoff in Eq. (3.4) and
Lemma 29). -/
def twoSourceThreshold (n₀ : ℕ) (τ C δ : ℝ) : ℝ :=
  10 * C ^ 2 * τ ^ 2 * Real.log (1 / δ) / (n₀ : ℝ)

lemma twoSourceThreshold_def (n₀ : ℕ) (τ C δ : ℝ) :
    twoSourceThreshold n₀ τ C δ = 10 * C ^ 2 * τ ^ 2 * Real.log (1 / δ) / (n₀ : ℝ) := by rfl

@[simp, grind =]
theorem twoSourceThreshold_apply (n₀ : ℕ) (τ C δ : ℝ) :
    twoSourceThreshold n₀ τ C δ = 10 * C ^ 2 * τ ^ 2 * Real.log (1 / δ) / (n₀ : ℝ) := by rfl

/-- **Counterexample to Case 1 of Lemma 29 with uncalibrated threshold**
(`restricted-config-prev.tex:484-492`, `arXiv:2605.09471v1`): for every `C ≥ 2` (in particular
`C = diffStatConcConst Cτ`), `0 < τ`, `0 < δ < 1`, and `1 ≤ n₀`, there exist `n_src ≥ 1` and
vectors `θ, ω : Fin 3 → EuclideanSpace ℝ (Fin 1)` satisfying `16 * C² * (1 + log(1/δ)) / n_src ≤
log(1/δ) / n₀`, `ν₁ < ν₂`, `(τ² / n₀) * log(1/δ) < twoSourceDiffStat ω`, and the concentration
bound of Lemma 28, yet `ν₁² = 0 < τ² * log(1/δ) / (2 * n₀)`. -/
theorem bias_bounds_uncalibrated_threshold_counterexample {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {C τ δ : ℝ} (hC : 2 ≤ C) (hτ : 0 < τ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L := Real.log (1 / δ)
    ∃ (n_src : ℕ) (θ ω : Fin 3 → EuclideanSpace ℝ (Fin 1)),
      1 ≤ n_src ∧
      16 * C ^ 2 * (1 + L) / (n_src : ℝ) ≤ L / (n₀ : ℝ) ∧
      ‖θ 1 - θ 0‖ < ‖θ 2 - θ 0‖ ∧
      (τ ^ 2 / (n₀ : ℝ)) * L < twoSourceDiffStat ω ∧
      |twoSourceDiffStat ω - (‖θ 1 - θ 0‖ ^ 2 - ‖θ 2 - θ 0‖ ^ 2)| ≤
        C * τ * Real.sqrt L * (‖θ 1 - θ 0‖ + ‖θ 2 - θ 0‖) *
          (1 / Real.sqrt n_src + 1 / Real.sqrt n₀) +
        C * τ ^ 2 * (((1 : ℝ) + L) / (n_src : ℝ) +
          Real.sqrt (((1 : ℝ) + L) / (n_src : ℝ)) * Real.sqrt (L / (n₀ : ℝ))) ∧
      ‖θ 1 - θ 0‖ ^ 2 < τ ^ 2 * L / (2 * (n₀ : ℝ)) := by
  intro L
  have hn0_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have h1δ : 1 < 1 / δ := (one_lt_div hδ0).mpr hδ1
  have hL_pos : 0 < L := Real.log_pos h1δ
  let B : ℝ := 16 * C ^ 2 * (1 + L) * (n₀ : ℝ) / L + 1
  have hB_ge1 : 1 ≤ B := by
    have hd_pos : 0 < 16 * C ^ 2 * (1 + L) * (n₀ : ℝ) / L := by positivity
    dsimp [B]; linarith only [hd_pos]
  let n_src : ℕ := Nat.ceil B
  have hB_le : B ≤ (n_src : ℝ) := Nat.le_ceil B
  have hns_ge1 : 1 ≤ n_src := by exact_mod_cast hB_ge1.trans hB_le
  have hns_pos : (0 : ℝ) < n_src := by exact_mod_cast hns_ge1
  have hsample : 16 * C ^ 2 * (1 + L) / (n_src : ℝ) ≤ L / (n₀ : ℝ) := by
    rw [div_le_div_iff₀ hns_pos hn0_pos]
    have h1 : 16 * C ^ 2 * (1 + L) * (n₀ : ℝ) ≤ B * L := by
      dsimp [B]
      have hdiv : (16 * C ^ 2 * (1 + L) * (n₀ : ℝ) / L) * L =
          16 * C ^ 2 * (1 + L) * (n₀ : ℝ) := div_mul_cancel₀ _ hL_pos.ne'
      linarith only [hdiv, hL_pos]
    have h2 := mul_le_mul_of_nonneg_right hB_le hL_pos.le
    linarith only [h1, h2]
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := EuclideanSpace.orthonormal_single.1 0
  let s : ℝ := τ * Real.sqrt (L / (n₀ : ℝ))
  have hs_pos : 0 < s := mul_pos hτ (Real.sqrt_pos.mpr (div_pos hL_pos hn0_pos))
  have hs_sq : s ^ 2 = (τ ^ 2 / (n₀ : ℝ)) * L := by
    dsimp [s]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  let Q : ℝ := C * τ ^ 2 * (((1 : ℝ) + L) / (n_src : ℝ) +
    Real.sqrt (((1 : ℝ) + L) / (n_src : ℝ)) * Real.sqrt (L / (n₀ : ℝ)))
  have hQ_pos : 0 < Q := by dsimp [Q]; positivity
  let θ : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![0, 0, ((C / 2) * s) • e₀]
  let ω : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![0, Real.sqrt (s ^ 2 + Q / 2) • e₀, 0]
  have hν₁ : ‖θ 1 - θ 0‖ = 0 := by
    have h0 : θ 0 = 0 := rfl
    have h1 : θ 1 = 0 := rfl
    rw [h0, h1, sub_self, norm_zero]
  have hν₂ : ‖θ 2 - θ 0‖ = (C / 2) * s := by
    have h0 : θ 0 = 0 := rfl
    have h2 : θ 2 = ((C / 2) * s) • e₀ := rfl
    rw [h0, h2, sub_zero, norm_smul, he₀, mul_one, Real.norm_of_nonneg (by positivity)]
  have hT : twoSourceDiffStat ω = s ^ 2 + Q / 2 := by
    have hω0 : ω 0 = 0 := rfl
    have hω1 : ω 1 = Real.sqrt (s ^ 2 + Q / 2) • e₀ := rfl
    have hω2 : ω 2 = 0 := rfl
    have hrad_nn : 0 ≤ s ^ 2 + Q / 2 := by positivity
    rw [twoSourceDiffStat_def, hω0, hω1, hω2, sub_zero, sub_zero, norm_zero, norm_smul, he₀,
      mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hrad_nn]
    ring
  refine ⟨n_src, θ, ω, hns_ge1, hsample, ?_, ?_, ?_, ?_⟩
  · rw [hν₁, hν₂]; positivity
  · rw [hT, ← hs_sq]; linarith only [hQ_pos]
  · rw [hν₁, hν₂, hT]
    have habs : |s ^ 2 + Q / 2 - (0 ^ 2 - ((C / 2) * s) ^ 2)| =
        (1 + C ^ 2 / 4) * s ^ 2 + Q / 2 := by
      have hpos : 0 ≤ s ^ 2 + Q / 2 - (0 ^ 2 - ((C / 2) * s) ^ 2) := by
        nlinarith only [sq_nonneg s, hQ_pos, sq_nonneg ((C / 2) * s)]
      rw [abs_of_nonneg hpos]; ring
    rw [habs]
    have h1 : (1 + C ^ 2 / 4) * s ^ 2 ≤ (C ^ 2 / 2) * s ^ 2 := by
      nlinarith only [hC, sq_nonneg (C - 2), sq_nonneg s]
    have hs_id : τ * Real.sqrt L * (1 / Real.sqrt n₀) = s := by
      dsimp [s]; rw [Real.sqrt_div hL_pos.le]; ring
    have hlin_ge : (C ^ 2 / 2) * s ^ 2 ≤
        C * τ * Real.sqrt L * (0 + (C / 2) * s) * (1 / Real.sqrt n_src + 1 / Real.sqrt n₀) := by
      have hnonneg : 0 ≤ C * τ * Real.sqrt L * ((C / 2) * s) * (1 / Real.sqrt n_src) := by
        positivity
      have heq : C * τ * Real.sqrt L * ((C / 2) * s) * (1 / Real.sqrt n₀) =
          (C ^ 2 / 2) * s ^ 2 := by
        calc C * τ * Real.sqrt L * ((C / 2) * s) * (1 / Real.sqrt n₀)
            = (C ^ 2 / 2) * s * (τ * Real.sqrt L * (1 / Real.sqrt n₀)) := by ring
          _ = (C ^ 2 / 2) * s ^ 2 := by rw [hs_id]; ring
      linarith only [hnonneg, heq]
    change (1 + C ^ 2 / 4) * s ^ 2 + Q / 2 ≤
      C * τ * Real.sqrt L * (0 + C / 2 * s) * (1 / Real.sqrt n_src + 1 / Real.sqrt n₀) + Q
    linarith only [h1, hlin_ge, hQ_pos]
  · rw [hν₁]; norm_num; positivity

/-- Explicit refutation of the uncalibrated Case 1 implication in Lemma 29 at
`C = diffStatConcConst Cτ`, `d = 1`, `n₀ = 1`, `τ = 1`, and `δ = 1 / 4`. -/
theorem bias_bounds_uncalibrated_refutes_case1 (Cτ : ℝ) :
    let C := diffStatConcConst Cτ
    let L := Real.log (1 / (1 / 4 : ℝ))
    ¬ ∀ (n_src : ℕ) (θ ω : Fin 3 → EuclideanSpace ℝ (Fin 1)),
      1 ≤ n_src →
      C ^ 2 * ((1 : ℝ) + L) / (n_src : ℝ) ≤ L / ((1 : ℕ) : ℝ) →
      ‖θ 1 - θ 0‖ < ‖θ 2 - θ 0‖ →
      ((1 : ℝ) ^ 2 / ((1 : ℕ) : ℝ)) * L < twoSourceDiffStat ω →
      |twoSourceDiffStat ω - (‖θ 1 - θ 0‖ ^ 2 - ‖θ 2 - θ 0‖ ^ 2)| ≤
        C * 1 * Real.sqrt L * (‖θ 1 - θ 0‖ + ‖θ 2 - θ 0‖) *
          (1 / Real.sqrt n_src + 1 / Real.sqrt (1 : ℕ)) +
        C * (1 : ℝ) ^ 2 * (((1 : ℝ) + L) / (n_src : ℝ) +
          Real.sqrt (((1 : ℝ) + L) / (n_src : ℝ)) * Real.sqrt (L / ((1 : ℕ) : ℝ))) →
      (1 : ℝ) ^ 2 * L / (2 * ((1 : ℕ) : ℝ)) ≤ ‖θ 1 - θ 0‖ ^ 2 := by
  intro C L hall
  obtain ⟨n_src, θ, ω, hns, h16, hlt, hT, hconc, hviol⟩ :=
    bias_bounds_uncalibrated_threshold_counterexample (le_rfl : 1 ≤ 1)
      (two_le_diffStatConcConst Cτ) zero_lt_one (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)
  have h1_le_16 : C ^ 2 * ((1 : ℝ) + L) / (n_src : ℝ) ≤
      16 * C ^ 2 * (1 + L) / (n_src : ℝ) := by
    have hL_nn : 0 ≤ L := Real.log_nonneg (by norm_num)
    exact div_le_div_of_nonneg_right (by nlinarith only [hL_nn, sq_nonneg C]) (Nat.cast_nonneg _)
  exact hviol.not_ge (hall n_src θ ω hns (h1_le_16.trans h16) hlt hT hconc)

/-- **Calibrated bias bounds on the concentration event (repaired Lemma 29,
`restricted-config-prev.tex:476-502`)**: with calibrated cutoff `twoSourceThreshold n₀ τ C δ` and
`1 ≤ C`:
1. (**Case 1**) If `ν₁ < ν₂`, `16 * C² * (d + log(1/δ)) / n_src ≤ log(1/δ) / n₀`, and
   `twoSourceThreshold n₀ τ C δ < twoSourceDiffStat ω`, then
   `5 * C² * τ² * log(1/δ) / n₀ ≤ ν₁²` and `ν₂ ≤ ν₁ + 2 * C * τ * √(log(1/δ) / n₀)`.
2. (**Case 2**) If `ν₂ < ν₁` and `twoSourceDiffStat ω ≤ twoSourceThreshold n₀ τ C δ`, then
   `ν₁ ≤ ν₂ + 3 * √(2 * C) * K` where `K = √(2 * C * τ² * max((d + log(1/δ))/n_src, log(1/δ)/n₀))`.
-/
theorem bias_bounds_calibrated {d n₀ n_src : ℕ} (hn₀ : 1 ≤ n₀) (hn_src : 1 ≤ n_src)
    {τ C δ : ℝ} (hC : 1 ≤ C) (hτ : 0 < τ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {θ ω : Fin 3 → EuclideanSpace ℝ (Fin d)}
    (hconc : |twoSourceDiffStat ω - (‖θ 1 - θ 0‖ ^ 2 - ‖θ 2 - θ 0‖ ^ 2)| ≤
      C * τ * Real.sqrt (Real.log (1 / δ)) * (‖θ 1 - θ 0‖ + ‖θ 2 - θ 0‖) *
        (1 / Real.sqrt n_src + 1 / Real.sqrt n₀) +
      C * τ ^ 2 * (((d : ℝ) + Real.log (1 / δ)) / (n_src : ℝ) +
        Real.sqrt (((d : ℝ) + Real.log (1 / δ)) / (n_src : ℝ)) *
          Real.sqrt (Real.log (1 / δ) / (n₀ : ℝ)))) :
    let ν₁ := ‖θ 1 - θ 0‖
    let ν₂ := ‖θ 2 - θ 0‖
    let L := Real.log (1 / δ)
    let K := Real.sqrt (2 * C * τ ^ 2 * max (((d : ℝ) + L) / (n_src : ℝ)) (L / (n₀ : ℝ)))
    (ν₁ < ν₂ → 16 * C ^ 2 * ((d : ℝ) + L) / (n_src : ℝ) ≤ L / (n₀ : ℝ) →
      twoSourceThreshold n₀ τ C δ < twoSourceDiffStat ω →
      5 * C ^ 2 * τ ^ 2 * L / (n₀ : ℝ) ≤ ν₁ ^ 2 ∧
        ν₂ ≤ ν₁ + 2 * C * τ * Real.sqrt (L / (n₀ : ℝ))) ∧
    (ν₂ < ν₁ → twoSourceDiffStat ω ≤ twoSourceThreshold n₀ τ C δ →
      ν₁ ≤ ν₂ + 3 * Real.sqrt (2 * C) * K) := by
  intro ν₁ ν₂ L K
  have hn0_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hns_pos : (0 : ℝ) < n_src := by exact_mod_cast hn_src
  have hL_pos : 0 < L := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hν₁_nn : 0 ≤ ν₁ := norm_nonneg _
  have hν₂_nn : 0 ≤ ν₂ := norm_nonneg _
  let s : ℝ := τ * Real.sqrt (L / (n₀ : ℝ))
  have hs_pos : 0 < s := mul_pos hτ (Real.sqrt_pos.mpr (div_pos hL_pos hn0_pos))
  have hs_sq : s ^ 2 = τ ^ 2 * L / (n₀ : ℝ) := by
    dsimp [s]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hs_id : τ * Real.sqrt L * (1 / Real.sqrt n₀) = s := by
    dsimp [s]; rw [Real.sqrt_div hL_pos.le]; ring
  constructor
  · intro hlt hsample hT
    have hC2_ge1 : 1 ≤ C ^ 2 := by nlinarith only [hC]
    have hC_sq_ge : C ≤ C ^ 2 := by nlinarith only [hC]
    have hdL_ge : L ≤ (d : ℝ) + L := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hns_ge_n0 : (n₀ : ℝ) ≤ (n_src : ℝ) := by
      have h1 : L / (n_src : ℝ) ≤ 16 * C ^ 2 * ((d : ℝ) + L) / (n_src : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith only [hC2_ge1, hdL_ge, hL_pos]) hns_pos.le
      have h2 := h1.trans hsample
      exact (div_le_div_iff_of_pos_left hL_pos hns_pos hn0_pos).mp h2
    have hinv_sqrt : 1 / Real.sqrt n_src ≤ 1 / Real.sqrt n₀ :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn0_pos) (Real.sqrt_le_sqrt hns_ge_n0)
    have hlin_ub : C * τ * Real.sqrt L * (ν₁ + ν₂) * (1 / Real.sqrt n_src + 1 / Real.sqrt n₀) ≤
        4 * C * s * ν₂ := by
      calc C * τ * Real.sqrt L * (ν₁ + ν₂) * (1 / Real.sqrt n_src + 1 / Real.sqrt n₀)
          ≤ C * τ * Real.sqrt L * (2 * ν₂) * (2 * (1 / Real.sqrt n₀)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hlt]) (by positivity))
              (by linarith only [hinv_sqrt]) (by positivity) (by positivity)
        _ = 4 * C * (τ * Real.sqrt L * (1 / Real.sqrt n₀)) * ν₂ := by ring
        _ = 4 * C * s * ν₂ := by rw [hs_id]
    have hterm1 : C * (((d : ℝ) + L) / (n_src : ℝ)) ≤ (1 / 16 : ℝ) * (L / (n₀ : ℝ)) := by
      have h1 : C * (((d : ℝ) + L) / (n_src : ℝ)) ≤ C ^ 2 * ((d : ℝ) + L) / (n_src : ℝ) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC_sq_ge (by positivity)) hns_pos.le
      have h2 : C ^ 2 * ((d : ℝ) + L) / (n_src : ℝ) =
          (1 / 16 : ℝ) * (16 * C ^ 2 * ((d : ℝ) + L) / (n_src : ℝ)) := by ring
      linarith only [h1, h2, hsample]
    have hterm2 : C * (Real.sqrt (((d : ℝ) + L) / (n_src : ℝ)) * Real.sqrt (L / (n₀ : ℝ))) ≤
        (1 / 4 : ℝ) * (L / (n₀ : ℝ)) := by
      have hrt : C * Real.sqrt (((d : ℝ) + L) / (n_src : ℝ)) ≤
          (1 / 4 : ℝ) * Real.sqrt (L / (n₀ : ℝ)) := by
        have hsq : (C * Real.sqrt (((d : ℝ) + L) / (n_src : ℝ))) ^ 2 ≤
            ((1 / 4 : ℝ) * Real.sqrt (L / (n₀ : ℝ))) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          have hrew : C ^ 2 * (((d : ℝ) + L) / (n_src : ℝ)) =
              (1 / 16 : ℝ) * (16 * C ^ 2 * ((d : ℝ) + L) / (n_src : ℝ)) := by ring
          have h16_sq : (1 / 4 : ℝ) ^ 2 = 1 / 16 := by norm_num
          rw [h16_sq, hrew]
          exact mul_le_mul_of_nonneg_left hsample (by norm_num)
        exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
      calc C * (Real.sqrt (((d : ℝ) + L) / (n_src : ℝ)) * Real.sqrt (L / (n₀ : ℝ)))
          = (C * Real.sqrt (((d : ℝ) + L) / (n_src : ℝ))) * Real.sqrt (L / (n₀ : ℝ)) := by ring
        _ ≤ ((1 / 4 : ℝ) * Real.sqrt (L / (n₀ : ℝ))) * Real.sqrt (L / (n₀ : ℝ)) :=
            mul_le_mul_of_nonneg_right hrt (Real.sqrt_nonneg _)
        _ = (1 / 4 : ℝ) * (L / (n₀ : ℝ)) := by
            rw [mul_assoc, Real.mul_self_sqrt (by positivity)]
    have hquad_ub : C * τ ^ 2 * (((d : ℝ) + L) / (n_src : ℝ) +
        Real.sqrt (((d : ℝ) + L) / (n_src : ℝ)) * Real.sqrt (L / (n₀ : ℝ))) ≤
        (1 / 2 : ℝ) * C ^ 2 * s ^ 2 := by
      have hLn0_pos : 0 < L / (n₀ : ℝ) := div_pos hL_pos hn0_pos
      have hsum : C * (((d : ℝ) + L) / (n_src : ℝ) +
          Real.sqrt (((d : ℝ) + L) / (n_src : ℝ)) * Real.sqrt (L / (n₀ : ℝ))) ≤
          (1 / 2 : ℝ) * (L / (n₀ : ℝ)) := by
        rw [mul_add]; linarith only [hterm1, hterm2, hLn0_pos]
      calc C * τ ^ 2 * (((d : ℝ) + L) / (n_src : ℝ) +
            Real.sqrt (((d : ℝ) + L) / (n_src : ℝ)) * Real.sqrt (L / (n₀ : ℝ)))
          = τ ^ 2 * (C * (((d : ℝ) + L) / (n_src : ℝ) +
              Real.sqrt (((d : ℝ) + L) / (n_src : ℝ)) * Real.sqrt (L / (n₀ : ℝ)))) := by ring
        _ ≤ τ ^ 2 * ((1 / 2 : ℝ) * (L / (n₀ : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum (sq_nonneg τ)
        _ = (1 / 2 : ℝ) * 1 * s ^ 2 := by rw [hs_sq]; ring
        _ ≤ (1 / 2 : ℝ) * C ^ 2 * s ^ 2 := by
            exact mul_le_mul_of_nonneg_right (by linarith only [hC2_ge1]) (sq_nonneg s)
    have hupper := (le_abs_self _).trans hconc
    have hthresh : 10 * C ^ 2 * s ^ 2 < twoSourceDiffStat ω := by
      have hrew : twoSourceThreshold n₀ τ C δ = 10 * C ^ 2 * s ^ 2 := by
        rw [twoSourceThreshold_def, hs_sq]; ring
      rwa [← hrew]
    have hquad_ineq : 0 < ν₁ ^ 2 - (ν₂ - 2 * C * s) ^ 2 - (11 / 2 : ℝ) * C ^ 2 * s ^ 2 := by
      have hlin_step : twoSourceDiffStat ω - (ν₁ ^ 2 - ν₂ ^ 2) ≤
          4 * C * s * ν₂ + (1 / 2 : ℝ) * C ^ 2 * s ^ 2 :=
        hupper.trans (add_le_add hlin_ub hquad_ub)
      have hid : ν₁ ^ 2 - (ν₂ - 2 * C * s) ^ 2 - (11 / 2 : ℝ) * C ^ 2 * s ^ 2 =
          (ν₁ ^ 2 - ν₂ ^ 2) + 4 * C * s * ν₂ - (19 / 2 : ℝ) * C ^ 2 * s ^ 2 := by ring
      rw [hid]
      linarith only [hthresh, hlin_step]
    have hC2s2_pos : 0 < C ^ 2 * s ^ 2 := by positivity
    constructor
    · rw [show 5 * C ^ 2 * τ ^ 2 * L / (n₀ : ℝ) = 5 * (C ^ 2 * s ^ 2) by rw [hs_sq]; ring]
      have hsq_nn := sq_nonneg (ν₂ - 2 * C * s)
      linarith only [hquad_ineq, hsq_nn, hC2s2_pos]
    · have hsq_lt : (ν₂ - 2 * C * s) ^ 2 < ν₁ ^ 2 := by linarith only [hquad_ineq, hC2s2_pos]
      have hdiff : (ν₂ - 2 * C * s - ν₁) * (ν₂ - 2 * C * s + ν₁) < 0 := by
        have hid : (ν₂ - 2 * C * s - ν₁) * (ν₂ - 2 * C * s + ν₁) =
            (ν₂ - 2 * C * s) ^ 2 - ν₁ ^ 2 := by ring
        linarith only [hid, hsq_lt]
      by_contra hnot
      push Not at hnot
      have h1 : 0 < ν₂ - 2 * C * s - ν₁ := by linarith only [hnot]
      have h2 : 0 < ν₂ - 2 * C * s + ν₁ := by linarith only [hnot, hν₁_nn]
      exact hdiff.not_ge (mul_nonneg h1.le h2.le)
  · intro hlt hT
    let M : ℝ := max (((d : ℝ) + L) / (n_src : ℝ)) (L / (n₀ : ℝ))
    have hM_ge_src : ((d : ℝ) + L) / (n_src : ℝ) ≤ M := le_max_left _ _
    have hM_ge_tgt : L / (n₀ : ℝ) ≤ M := le_max_right _ _
    have hM_pos : 0 < M := lt_of_lt_of_le (div_pos hL_pos hn0_pos) hM_ge_tgt
    let u : ℝ := τ * Real.sqrt M
    have hu_pos : 0 < u := mul_pos hτ (Real.sqrt_pos.mpr hM_pos)
    have hu_sq : u ^ 2 = τ ^ 2 * M := by
      dsimp [u]; rw [mul_pow, Real.sq_sqrt hM_pos.le]
    have hs_le_u : s ≤ u :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM_ge_tgt) hτ.le
    have hsrc_le_u : τ * Real.sqrt L * (1 / Real.sqrt n_src) ≤ u := by
      have h1 : L / (n_src : ℝ) ≤ M :=
        (div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) d])
          hns_pos.le).trans hM_ge_src
      calc τ * Real.sqrt L * (1 / Real.sqrt n_src)
          = τ * Real.sqrt (L / (n_src : ℝ)) := by rw [Real.sqrt_div hL_pos.le]; ring
        _ ≤ τ * Real.sqrt M := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) hτ.le
    have hlin_ub : C * τ * Real.sqrt L * (ν₁ + ν₂) * (1 / Real.sqrt n_src + 1 / Real.sqrt n₀) ≤
        4 * C * u * ν₁ := by
      have hsum_u : τ * Real.sqrt L * (1 / Real.sqrt n_src + 1 / Real.sqrt n₀) ≤ 2 * u := by
        have hdist : τ * Real.sqrt L * (1 / Real.sqrt n_src + 1 / Real.sqrt n₀) =
            τ * Real.sqrt L * (1 / Real.sqrt n_src) + τ * Real.sqrt L * (1 / Real.sqrt n₀) := by
          ring
        linarith only [hdist, hs_id, hs_le_u, hsrc_le_u]
      calc C * τ * Real.sqrt L * (ν₁ + ν₂) * (1 / Real.sqrt n_src + 1 / Real.sqrt n₀)
          = C * (ν₁ + ν₂) * (τ * Real.sqrt L * (1 / Real.sqrt n_src + 1 / Real.sqrt n₀)) := by
            ring
        _ ≤ (C * (2 * ν₁)) * (2 * u) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hlt]) (by positivity))
              hsum_u (by positivity) (by positivity)
        _ = 4 * C * u * ν₁ := by ring
    have hC_sq_ge : C ≤ C ^ 2 := by nlinarith only [hC]
    have hquad_ub : C * τ ^ 2 * (((d : ℝ) + L) / (n_src : ℝ) +
        Real.sqrt (((d : ℝ) + L) / (n_src : ℝ)) * Real.sqrt (L / (n₀ : ℝ))) ≤
        2 * C ^ 2 * u ^ 2 := by
      have hcross_M : Real.sqrt (((d : ℝ) + L) / (n_src : ℝ)) * Real.sqrt (L / (n₀ : ℝ)) ≤ M := by
        calc Real.sqrt (((d : ℝ) + L) / (n_src : ℝ)) * Real.sqrt (L / (n₀ : ℝ))
            ≤ Real.sqrt M * Real.sqrt M :=
              mul_le_mul (Real.sqrt_le_sqrt hM_ge_src) (Real.sqrt_le_sqrt hM_ge_tgt)
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = M := Real.mul_self_sqrt hM_pos.le
      calc C * τ ^ 2 * (((d : ℝ) + L) / (n_src : ℝ) +
            Real.sqrt (((d : ℝ) + L) / (n_src : ℝ)) * Real.sqrt (L / (n₀ : ℝ)))
          ≤ C * τ ^ 2 * (M + M) :=
            mul_le_mul_of_nonneg_left (add_le_add hM_ge_src hcross_M) (by positivity)
        _ = 2 * C * u ^ 2 := by rw [hu_sq]; ring
        _ ≤ 2 * C ^ 2 * u ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith only [hC_sq_ge]) (sq_nonneg u)
    have hT_ub : twoSourceDiffStat ω ≤ 10 * C ^ 2 * u ^ 2 := by
      have hs_sq_le : s ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hs_pos.le hs_le_u 2
      have h1 : twoSourceThreshold n₀ τ C δ = 10 * C ^ 2 * s ^ 2 := by
        rw [twoSourceThreshold_def, hs_sq]; ring
      exact hT.trans (h1 ▸ mul_le_mul_of_nonneg_left hs_sq_le (by positivity))
    have hlower : (ν₁ ^ 2 - ν₂ ^ 2) - twoSourceDiffStat ω ≤
        4 * C * u * ν₁ + 2 * C ^ 2 * u ^ 2 := by
      have habs : (ν₁ ^ 2 - ν₂ ^ 2) - twoSourceDiffStat ω ≤
          |twoSourceDiffStat ω - (ν₁ ^ 2 - ν₂ ^ 2)| := by
        rw [abs_sub_comm]; exact le_abs_self _
      exact (habs.trans hconc).trans (add_le_add hlin_ub hquad_ub)
    have hcomp_sq : (ν₁ - 2 * C * u) ^ 2 ≤ (ν₂ + 4 * C * u) ^ 2 := by
      have hprod_nn : 0 ≤ 8 * ν₂ * (C * u) := by positivity
      have hid1 : (ν₁ - 2 * C * u) ^ 2 =
          (ν₁ ^ 2 - ν₂ ^ 2 - twoSourceDiffStat ω) + twoSourceDiffStat ω -
            4 * C * u * ν₁ + ν₂ ^ 2 + 4 * C ^ 2 * u ^ 2 := by ring
      have hid2 : (ν₂ + 4 * C * u) ^ 2 = ν₂ ^ 2 + 8 * ν₂ * (C * u) + 16 * C ^ 2 * u ^ 2 := by ring
      linarith only [hid1, hid2, hlower, hT_ub, hprod_nn]
    have hν₁_le : ν₁ ≤ ν₂ + 6 * C * u := by
      by_contra hnot
      push Not at hnot
      have h1 : ν₂ + 4 * C * u < ν₁ - 2 * C * u := by linarith only [hnot]
      have h2 : 0 ≤ ν₂ + 4 * C * u := by positivity
      have hsq_gt : (ν₂ + 4 * C * u) ^ 2 < (ν₁ - 2 * C * u) ^ 2 :=
        pow_lt_pow_left₀ h1 h2 (by norm_num : 2 ≠ 0)
      exact hsq_gt.not_ge hcomp_sq
    have hK_eq : 3 * Real.sqrt (2 * C) * K = 6 * C * u := by
      have hK_u : K = Real.sqrt (2 * C) * u := by
        change Real.sqrt (2 * C * τ ^ 2 * M) = Real.sqrt (2 * C) * u
        rw [show 2 * C * τ ^ 2 * M = (2 * C) * u ^ 2 by rw [hu_sq]; ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq hu_pos.le]
      rw [hK_u]
      calc 3 * Real.sqrt (2 * C) * (Real.sqrt (2 * C) * u)
          = 3 * (Real.sqrt (2 * C) * Real.sqrt (2 * C)) * u := by ring
        _ = 3 * (2 * C) * u := by rw [Real.mul_self_sqrt (by positivity)]
        _ = 6 * C * u := by ring
    linarith only [hν₁_le, hK_eq]

end BiasBounds

end Papers.arxiv_2605_09471

end
