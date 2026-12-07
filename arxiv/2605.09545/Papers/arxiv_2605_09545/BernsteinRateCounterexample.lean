module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wu, "Diagnostic Certificates of Data
   Quality and Regression Identifiability for Koopman Identification", arXiv:2605.09545,
   https://arxiv.org/abs/2605.09545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09545.PopulationStandardization

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration

/-!
# Matrix Bernstein Two-Sided Deviation Rate Counterexample

This module formalizes an explicit real-carrier counterexample to the Matrix Bernstein two-sided
operator-norm sample-complexity rate claim from Section 5.2 (lines 335–354)
of `main.tex` (`arXiv:2605.09545`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_09545.discrepancyWeights`,
  `Papers.arxiv_2605_09545.discrepancyWeights_def`,
  `Papers.arxiv_2605_09545.discrepancyWeights_zero`,
  `Papers.arxiv_2605_09545.discrepancyWeights_one`,
  `Papers.arxiv_2605_09545.discrepancyWeights_two`,
  `Papers.arxiv_2605_09545.discrepancyWeights_three`,
  `Papers.arxiv_2605_09545.discrepancyWeights_four`
* `Papers.arxiv_2605_09545.discrepancyMeasure`,
  `Papers.arxiv_2605_09545.discrepancyMeasure_def`
* `Papers.arxiv_2605_09545.discrepancyVec`,
  `Papers.arxiv_2605_09545.discrepancyVec_def`,
  `Papers.arxiv_2605_09545.discrepancyVec_zero`,
  `Papers.arxiv_2605_09545.discrepancyVec_one`,
  `Papers.arxiv_2605_09545.discrepancyVec_two`,
  `Papers.arxiv_2605_09545.discrepancyVec_three_zero`,
  `Papers.arxiv_2605_09545.discrepancyVec_three_one`,
  `Papers.arxiv_2605_09545.discrepancyVec_four_zero`,
  `Papers.arxiv_2605_09545.discrepancyVec_four_one`
* `Papers.arxiv_2605_09545.matrixBernstein_rate_discrepancy_counterexample`

## Source correspondence

* `main.tex`, Section 5.2 (lines 335–354):
  - `matrixBernstein_rate_discrepancy_counterexample` demonstrates that the claimed
    $O((R^2 / \mu) \log(p / \delta))$ sample complexity (line 350) does not suffice for the
    two-sided operator-norm deviation event $\|\widehat{G}_N - G_\rho\|_2 \le \mu / 2$ (line 337)
    on standardized regressors.

## Formalization Notes

* **Matrix Bernstein two-sided deviation rate discrepancy in Section 5.2 (`arXiv:2605.09545`,
  lines 335–354)**:
  Section 5.2 asserts that under $\|\bar{\xi}_{\rho, k}\|_2 \le R$, a matrix Bernstein-type
  inequality ensures $\|\widehat{G}_N - G_\rho\|_2 \le \mu / 2$ with probability at least
  $1 - \delta$ whenever $N \gtrsim \frac{R^2}{\mu} \log \frac{p}{\delta}$ ($\mu \le
  \lambda_{\min}(G_\rho)$). Because standardized regressors satisfy $\mathrm{diag}(G_\rho) = I_p$
  and hence $\|G_\rho\|_2 \ge 1$, the matrix variance of the centered empirical Gram average
  scales as $\frac{R^2}{N} \|G_\rho\|_2 \ge \frac{R^2}{N}$ rather than $\frac{R^2 \mu}{N}$. Below,
  `matrixBernstein_rate_discrepancy_counterexample` exhibits a five-point standardized
  distribution on $\mathbb{R}^2$ ($R = 2$) showing that for every constant $C > 0$, choosing
  $N \ge C \frac{R^2}{\lambda_{\min}(G_\rho)} \log \frac{p}{1/20}$ still allows
  $\|\widehat{G}_N - G_\rho\|_2 > \lambda_{\min}(G_\rho) / 2$ with probability at least
  $1 / 12 > 1 / 20$. See `Papers/arxiv_2605_09545/SamplingConcentration.lean` for both the
  repaired Matrix Bernstein sample complexity (`matrixBernstein_sampleComplexity`) and the direct
  $O((R^2 / \mu) \log(p / \delta))$ Matrix Chernoff sample complexity for the lower spectral event
  $C_{\mathrm{reg}}^\rho(\mathcal{D}_N) \ge \mu / 2$ (`matrixChernoff_sampleComplexity`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_09545

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

/-! ### Five-Point Standardized Counterexample Family -/

section DiscrepancyCounterexample

/-- Five-point probability weights on `Fin 5` parameterized by `μ₀ ∈ (0, 1 / 4)`:
`w 0 = 1 / 2`, `w 1 = w 2 = (1 - μ₀) / 4`, and `w 3 = w 4 = μ₀ / 4`. -/
def discrepancyWeights (μ₀ : ℝ) : Fin 5 → ℝ
  | 0 => 1 / 2
  | 1 => (1 - μ₀) / 4
  | 2 => (1 - μ₀) / 4
  | 3 => μ₀ / 4
  | 4 => μ₀ / 4

/-- Definitional unfolding of `discrepancyWeights`. -/
lemma discrepancyWeights_def (μ₀ : ℝ) :
    discrepancyWeights μ₀ = fun i : Fin 5 ↦ match i with
      | 0 => 1 / 2
      | 1 => (1 - μ₀) / 4
      | 2 => (1 - μ₀) / 4
      | 3 => μ₀ / 4
      | 4 => μ₀ / 4 := by
  ext i
  fin_cases i <;> rfl

@[simp, grind =]
lemma discrepancyWeights_zero (μ₀ : ℝ) : discrepancyWeights μ₀ 0 = 1 / 2 := by rfl

@[simp, grind =]
lemma discrepancyWeights_one (μ₀ : ℝ) : discrepancyWeights μ₀ 1 = (1 - μ₀) / 4 := by rfl

@[simp, grind =]
lemma discrepancyWeights_two (μ₀ : ℝ) : discrepancyWeights μ₀ 2 = (1 - μ₀) / 4 := by rfl

@[simp, grind =]
lemma discrepancyWeights_three (μ₀ : ℝ) : discrepancyWeights μ₀ 3 = μ₀ / 4 := by rfl

@[simp, grind =]
lemma discrepancyWeights_four (μ₀ : ℝ) : discrepancyWeights μ₀ 4 = μ₀ / 4 := by rfl

/-- Atomic probability measure on `Fin 5` with weights `discrepancyWeights μ₀`. -/
def discrepancyMeasure (μ₀ : ℝ) : Measure (Fin 5) :=
  Measure.sum fun i : Fin 5 ↦ ENNReal.ofReal (discrepancyWeights μ₀ i) • Measure.dirac i

/-- Definitional unfolding of `discrepancyMeasure`. -/
lemma discrepancyMeasure_def (μ₀ : ℝ) :
    discrepancyMeasure μ₀ =
      Measure.sum fun i : Fin 5 ↦
        ENNReal.ofReal (discrepancyWeights μ₀ i) • Measure.dirac i := by rfl

/-- Five-point standardized regressor vectors in `ℝ²` supporting the rate-discrepancy
counterexample: `(0, 0)`, `±(√2, √2)`, and `±(√2, -√2)`. -/
def discrepancyVec : Fin 5 → Fin 2 → ℝ
  | 0, _ => 0
  | 1, _ => √2
  | 2, _ => -√2
  | 3, 0 => √2
  | 3, 1 => -√2
  | 4, 0 => -√2
  | 4, 1 => √2

/-- Definitional unfolding of `discrepancyVec`. -/
lemma discrepancyVec_def :
    discrepancyVec = fun i j ↦ match i, j with
      | 0, _ => 0
      | 1, _ => √2
      | 2, _ => -√2
      | 3, 0 => √2
      | 3, 1 => -√2
      | 4, 0 => -√2
      | 4, 1 => √2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =]
lemma discrepancyVec_zero (j : Fin 2) : discrepancyVec 0 j = 0 := by rfl

@[simp, grind =]
lemma discrepancyVec_one (j : Fin 2) : discrepancyVec 1 j = √2 := by rfl

@[simp, grind =]
lemma discrepancyVec_two (j : Fin 2) : discrepancyVec 2 j = -√2 := by rfl

@[simp, grind =]
lemma discrepancyVec_three_zero : discrepancyVec 3 0 = √2 := by rfl

@[simp, grind =]
lemma discrepancyVec_three_one : discrepancyVec 3 1 = -√2 := by rfl

@[simp, grind =]
lemma discrepancyVec_four_zero : discrepancyVec 4 0 = -√2 := by rfl

@[simp, grind =]
lemma discrepancyVec_four_one : discrepancyVec 4 1 = √2 := by rfl

private lemma discrepancyWeights_nonneg {μ₀ : ℝ} (h0 : 0 ≤ μ₀) (h1 : μ₀ ≤ 1) (i : Fin 5) :
    0 ≤ discrepancyWeights μ₀ i := by
  fin_cases i <;> simp <;> linarith

private lemma sum_discrepancyWeights (μ₀ : ℝ) :
    ∑ i : Fin 5, discrepancyWeights μ₀ i = 1 := by
  rw [Fin.sum_univ_five]
  simp
  ring

private lemma discrepancyMeasure_singleton {μ₀ : ℝ} (i : Fin 5) :
    discrepancyMeasure μ₀ {i} = ENNReal.ofReal (discrepancyWeights μ₀ i) := by
  rw [discrepancyMeasure_def, Measure.sum_apply _ (MeasurableSet.singleton i), tsum_fintype]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.singleton i),
    Set.indicator_apply, Set.mem_singleton_iff]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · simp

private lemma isProbabilityMeasure_discrepancyMeasure {μ₀ : ℝ} (h0 : 0 ≤ μ₀) (h1 : μ₀ ≤ 1) :
    IsProbabilityMeasure (discrepancyMeasure μ₀) := by
  refine ⟨?_⟩
  rw [discrepancyMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ discrepancyWeights_nonneg h0 h1 i,
    sum_discrepancyWeights, ENNReal.ofReal_one]

private lemma integral_discrepancyMeasure {μ₀ : ℝ} (h0 : 0 ≤ μ₀) (h1 : μ₀ ≤ 1) (f : Fin 5 → ℝ) :
    ∫ x, f x ∂(discrepancyMeasure μ₀) = ∑ i : Fin 5, discrepancyWeights μ₀ i * f i := by
  have hρ_prob : IsProbabilityMeasure (discrepancyMeasure μ₀) :=
    isProbabilityMeasure_discrepancyMeasure h0 h1
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.real_def, discrepancyMeasure_singleton,
    ENNReal.toReal_ofReal (discrepancyWeights_nonneg h0 h1 i), smul_eq_mul]

private lemma popMean_discrepancyVec_eq_zero {μ₀ : ℝ} (h0 : 0 ≤ μ₀) (h1 : μ₀ ≤ 1) (j : Fin 2) :
    popMean (discrepancyMeasure μ₀) discrepancyVec j = 0 := by
  rw [popMean_apply, integral_discrepancyMeasure h0 h1, Fin.sum_univ_five]
  fin_cases j <;> simp

private lemma popStdDev_discrepancyVec_eq_one {μ₀ : ℝ} (h0 : 0 ≤ μ₀) (h1 : μ₀ ≤ 1) (j : Fin 2) :
    popStdDev (discrepancyMeasure μ₀) discrepancyVec j = 1 := by
  rw [popStdDev_apply]
  simp_rw [popMean_discrepancyVec_eq_zero h0 h1 j, sub_zero]
  rw [integral_discrepancyMeasure h0 h1, Fin.sum_univ_five]
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsum :
      discrepancyWeights μ₀ 0 * discrepancyVec 0 j ^ 2 +
        discrepancyWeights μ₀ 1 * discrepancyVec 1 j ^ 2 +
        discrepancyWeights μ₀ 2 * discrepancyVec 2 j ^ 2 +
        discrepancyWeights μ₀ 3 * discrepancyVec 3 j ^ 2 +
        discrepancyWeights μ₀ 4 * discrepancyVec 4 j ^ 2 = 1 := by
    fin_cases j <;> (simp [h2]; ring)
  rw [hsum, Real.sqrt_one]

private lemma popStdRegressor_discrepancyVec_eq {μ₀ : ℝ} (h0 : 0 ≤ μ₀) (h1 : μ₀ ≤ 1) :
    popStdRegressor (discrepancyMeasure μ₀) discrepancyVec = discrepancyVec := by
  ext ω j
  rw [popStdRegressor_apply, popMean_discrepancyVec_eq_zero h0 h1 j,
    popStdDev_discrepancyVec_eq_one h0 h1 j, sub_zero, div_one]

private lemma norm_discrepancyVec_le_two (x : Fin 5) :
    ‖WithLp.toLp 2 (discrepancyVec x)‖ ≤ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases x <;> simp [h2] <;> norm_num

private lemma popSecondMoment_discrepancyVec_apply {μ₀ : ℝ} (h0 : 0 ≤ μ₀) (h1 : μ₀ ≤ 1)
    (i j : Fin 2) :
    popSecondMoment (discrepancyMeasure μ₀) discrepancyVec i j =
      if i = j then 1 else 1 - 2 * μ₀ := by
  rw [popSecondMoment_apply, integral_discrepancyMeasure h0 h1, Fin.sum_univ_five]
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> simp [mul_neg, neg_mul, h2] <;> ring

private lemma popSecondMoment_discrepancyVec_lambdaMin {μ₀ : ℝ} (h0 : 0 < μ₀)
    (h1 : μ₀ < 1 / 2) :
    (popSecondMoment (discrepancyMeasure μ₀) discrepancyVec).lambdaMin = 2 * μ₀ := by
  set G := popSecondMoment (discrepancyMeasure μ₀) discrepancyVec
  have hG_symm : G.IsSymm := popSecondMoment_isSymm (discrepancyMeasure μ₀) discrepancyVec
  have h1le : μ₀ ≤ 1 := by linarith
  refine le_antisymm ?_ ?_
  · have hle : G.lambdaMin • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ G :=
      (hG_symm.le_lambdaMin_iff_smul_one_le _).mp le_rfl
    let u : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    have hq := (Matrix.le_iff.mp hle).re_dotProduct_nonneg u
    simp only [RCLike.re_to_real, star_trivial, sub_mulVec, smul_mulVec, one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hq
    have h1' : u ⬝ᵥ G *ᵥ u = 4 * μ₀ := by
      simp only [u, dotProduct, mulVec, Fin.sum_univ_two, G,
        popSecondMoment_discrepancyVec_apply h0.le h1le]
      norm_num; ring
    have h2 : u ⬝ᵥ u = 2 := by
      simp [u, dotProduct, Fin.sum_univ_two]; norm_num
    rw [h1', h2] at hq
    linarith
  · rw [hG_symm.le_lambdaMin_iff_smul_one_le, Matrix.le_iff]
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (hG_symm.sub (isSymm_one.smul (2 * μ₀)))) fun v ↦ ?_
    have hq :
        star v ⬝ᵥ (G - (2 * μ₀) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ v =
          (1 - 2 * μ₀) * (v 0 + v 1) ^ 2 := by
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, G,
        popSecondMoment_discrepancyVec_apply h0.le h1le]
      norm_num; ring
    rw [hq]
    exact mul_nonneg (by linarith) (sq_nonneg _)

private lemma popSecondMoment_discrepancyVec_posDef {μ₀ : ℝ} (h0 : 0 < μ₀)
    (h1 : μ₀ < 1 / 2) :
    (popSecondMoment (discrepancyMeasure μ₀) discrepancyVec).PosDef := by
  set G := popSecondMoment (discrepancyMeasure μ₀) discrepancyVec
  have hG_symm : G.IsSymm := popSecondMoment_isSymm (discrepancyMeasure μ₀) discrepancyVec
  have hle : (2 * μ₀) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ G :=
    (hG_symm.le_lambdaMin_iff_smul_one_le _).mp
      (popSecondMoment_discrepancyVec_lambdaMin h0 h1).ge
  refine ⟨isHermitian_iff_isSymm.mpr hG_symm, fun {v} hv ↦ ?_⟩
  have hq := (Matrix.le_iff.mp hle).re_dotProduct_nonneg (fun i ↦ v i)
  have hsupp :
      (v.sum fun i vi ↦ v.sum fun j vj ↦ star vi * G i j * vj) =
        (fun i ↦ v i) ⬝ᵥ G *ᵥ (fun i ↦ v i) := by
    simp only [Finsupp.sum, star_trivial, dotProduct, mulVec]
    rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi]]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
      simp [Finsupp.notMem_support_iff.mp hj], Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hpos_v : 0 < ∑ i : Fin 2, v i ^ 2 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 2, v i₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (Finsupp.ext h)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (v i)) (Finset.mem_univ i₀))
  simp only [RCLike.re_to_real, star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, sub_nonneg] at hq
  have hdot : (fun i : Fin 2 ↦ v i) ⬝ᵥ (fun i : Fin 2 ↦ v i) = ∑ i : Fin 2, v i ^ 2 := by
    simp [dotProduct, sq]
  rw [hdot] at hq
  rw [hsupp]
  have h2μ : 0 < 2 * μ₀ * ∑ i : Fin 2, v i ^ 2 := mul_pos (by linarith) hpos_v
  linarith

/-! ### Fourth-Moment Paley–Zygmund Lower Tail Helper -/

private lemma rademacher_sum_moments {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : ι → Ω → ℝ} (hY_ind : iIndepFun Y μ)
    (hY_meas : ∀ i, Measurable (Y i)) (hY_bdd : ∀ i ω, |Y i ω| ≤ 1)
    (hY_mean : ∀ i, ∫ ω, Y i ω ∂μ = 0) (hY_sq : ∀ i, ∫ ω, Y i ω ^ 2 ∂μ = 1) (s : Finset ι) :
    ∫ ω, (∑ i ∈ s, Y i ω) ∂μ = 0 ∧
      ∫ ω, (∑ i ∈ s, Y i ω) ^ 2 ∂μ = (s.card : ℝ) ∧
      ∫ ω, (∑ i ∈ s, Y i ω) ^ 4 ∂μ ≤ 3 * (s.card : ℝ) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s' ha ih =>
    rcases ih with ⟨ih1, ih2, ih4⟩
    set T : Ω → ℝ := fun ω ↦ ∑ i ∈ s', Y i ω
    have hTm : Measurable T := Finset.measurable_sum s' fun i _ ↦ hY_meas i
    have hTb : ∀ ω, |T ω| ≤ (s'.card : ℝ) := fun ω ↦
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i _ ↦ hY_bdd i ω).trans_eq (by simp))
    have hInd : IndepFun T (Y a) μ := by
      simpa only [show (∑ i ∈ s', Y i) = T from funext fun ω ↦ Finset.sum_apply ω s' Y] using
        hY_ind.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hY_meas i).aemeasurable) ha
    have hT_pow_int (k : ℕ) : Integrable (fun ω ↦ T ω ^ k) μ :=
      Integrable.of_bound (hTm.pow_const k).aestronglyMeasurable ((s'.card : ℝ) ^ k)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hTb ω) k)
    have hYa_pow_int (k : ℕ) : Integrable (fun ω ↦ Y a ω ^ k) μ :=
      Integrable.of_bound ((hY_meas a).pow_const k).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact (pow_le_pow_left₀ (abs_nonneg _) (hY_bdd a ω) k).trans_eq (one_pow k))
    have hprod_int (k m : ℕ) : Integrable (fun ω ↦ T ω ^ k * Y a ω ^ m) μ :=
      Integrable.of_bound
        ((hTm.pow_const k).mul ((hY_meas a).pow_const m)).aestronglyMeasurable
        ((s'.card : ℝ) ^ k) (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
          have h1 : |T ω| ^ k ≤ (s'.card : ℝ) ^ k := pow_le_pow_left₀ (abs_nonneg _) (hTb ω) k
          have h2 : |Y a ω| ^ m ≤ 1 :=
            (pow_le_pow_left₀ (abs_nonneg _) (hY_bdd a ω) m).trans_eq (one_pow m)
          nlinarith [pow_nonneg (abs_nonneg (T ω)) k, pow_nonneg (abs_nonneg (Y a ω)) m])
    have hprod_eq (k m : ℕ) :
        ∫ ω, T ω ^ k * Y a ω ^ m ∂μ = (∫ ω, T ω ^ k ∂μ) * (∫ ω, Y a ω ^ m ∂μ) :=
      IndepFun.integral_fun_comp_mul_comp hInd hTm.aemeasurable (hY_meas a).aemeasurable
        (measurable_id.pow_const k).aestronglyMeasurable
        (measurable_id.pow_const m).aestronglyMeasurable
    have add_int {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
        Integrable (fun ω ↦ f ω + g ω) μ :=
      (hf.add hg).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    have mul_c_int {f : Ω → ℝ} (c : ℝ) (hf : Integrable f μ) :
        Integrable (fun ω ↦ c * f ω) μ :=
      (hf.const_mul c).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
    have h1_new : ∫ ω, ∑ i ∈ insert a s', Y i ω ∂μ = 0 := by
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (f := Y a) (g := T) (by simpa using hYa_pow_int 1)
        (by simpa using hT_pow_int 1), hY_mean a, ih1, add_zero]
    have h2_new : ∫ ω, (∑ i ∈ insert a s', Y i ω) ^ 2 ∂μ = ((insert a s').card : ℝ) := by
      have hexp :
          (fun ω ↦ (∑ i ∈ insert a s', Y i ω) ^ 2) =
            fun ω ↦ (T ω ^ 2 + 2 * (T ω * Y a ω)) + Y a ω ^ 2 := by
        ext ω; simp only [Finset.sum_insert ha, T]; ring
      have h11 : Integrable (fun ω ↦ T ω * Y a ω) μ := by simpa using hprod_int 1 1
      rw [hexp, integral_add (f := fun ω ↦ T ω ^ 2 + 2 * (T ω * Y a ω)) (g := fun ω ↦ Y a ω ^ 2)
          (add_int (hT_pow_int 2) (mul_c_int 2 h11)) (hYa_pow_int 2),
        integral_add (f := fun ω ↦ T ω ^ 2) (g := fun ω ↦ 2 * (T ω * Y a ω))
          (hT_pow_int 2) (mul_c_int 2 h11),
        integral_const_mul, ih2]
      have hcross : ∫ ω, T ω * Y a ω ∂μ = 0 := by
        simpa only [pow_one] using
          (hprod_eq 1 1).trans (by simp_rw [pow_one, hY_mean a, mul_zero])
      rw [hcross, mul_zero, add_zero, hY_sq a, Finset.card_insert_of_notMem ha]
      push_cast; ring
    have h4_new :
        ∫ ω, (∑ i ∈ insert a s', Y i ω) ^ 4 ∂μ ≤ 3 * ((insert a s').card : ℝ) ^ 2 := by
      have hexp :
          (fun ω ↦ (∑ i ∈ insert a s', Y i ω) ^ 4) =
            fun ω ↦
              (((T ω ^ 4 + 4 * (T ω ^ 3 * Y a ω)) + 6 * (T ω ^ 2 * Y a ω ^ 2)) +
                4 * (T ω * Y a ω ^ 3)) + Y a ω ^ 4 := by
        ext ω; simp only [Finset.sum_insert ha, T]; ring
      have h31_int : Integrable (fun ω ↦ T ω ^ 3 * Y a ω) μ := by simpa using hprod_int 3 1
      have h13_int : Integrable (fun ω ↦ T ω * Y a ω ^ 3) μ := by simpa using hprod_int 1 3
      rw [hexp,
        integral_add
          (f := fun ω ↦
            ((T ω ^ 4 + 4 * (T ω ^ 3 * Y a ω)) + 6 * (T ω ^ 2 * Y a ω ^ 2)) +
              4 * (T ω * Y a ω ^ 3))
          (g := fun ω ↦ Y a ω ^ 4)
          (add_int (add_int (add_int (hT_pow_int 4) (mul_c_int 4 h31_int))
            (mul_c_int 6 (hprod_int 2 2))) (mul_c_int 4 h13_int))
          (hYa_pow_int 4),
        integral_add
          (f := fun ω ↦ (T ω ^ 4 + 4 * (T ω ^ 3 * Y a ω)) + 6 * (T ω ^ 2 * Y a ω ^ 2))
          (g := fun ω ↦ 4 * (T ω * Y a ω ^ 3))
          (add_int (add_int (hT_pow_int 4) (mul_c_int 4 h31_int)) (mul_c_int 6 (hprod_int 2 2)))
          (mul_c_int 4 h13_int),
        integral_add
          (f := fun ω ↦ T ω ^ 4 + 4 * (T ω ^ 3 * Y a ω))
          (g := fun ω ↦ 6 * (T ω ^ 2 * Y a ω ^ 2))
          (add_int (hT_pow_int 4) (mul_c_int 4 h31_int)) (mul_c_int 6 (hprod_int 2 2)),
        integral_add (f := fun ω ↦ T ω ^ 4) (g := fun ω ↦ 4 * (T ω ^ 3 * Y a ω))
          (hT_pow_int 4) (mul_c_int 4 h31_int)]
      simp_rw [integral_const_mul]
      have h31 : ∫ ω, T ω ^ 3 * Y a ω ∂μ = 0 := by
        simpa only [pow_one] using
          (hprod_eq 3 1).trans (by simp_rw [pow_one, hY_mean a, mul_zero])
      have h22 : ∫ ω, T ω ^ 2 * Y a ω ^ 2 ∂μ = (s'.card : ℝ) := by
        rw [hprod_eq 2 2, ih2, hY_sq a, mul_one]
      have h13 : ∫ ω, T ω * Y a ω ^ 3 ∂μ = 0 := by
        have hT1 : ∫ ω, T ω ^ 1 ∂μ = 0 := by simpa only [pow_one] using ih1
        simpa only [pow_one] using (hprod_eq 1 3).trans (by rw [hT1, zero_mul])
      have h04 : ∫ ω, Y a ω ^ 4 ∂μ ≤ 1 := by
        have hle1 : ∫ ω, Y a ω ^ 4 ∂μ ≤ ∫ _ : Ω, (1 : ℝ) ∂μ :=
          integral_mono (hYa_pow_int 4) (integrable_const 1) fun ω ↦ by
            have hbd := abs_le.mp (hY_bdd a ω)
            have hsq1 : Y a ω ^ 2 ≤ 1 := by nlinarith
            nlinarith [sq_nonneg (Y a ω ^ 2)]
        simpa only [integral_const, probReal_univ, one_smul] using hle1
      rw [h31, h22, h13, Finset.card_insert_of_notMem ha]
      push_cast; linarith
    exact ⟨h1_new, h2_new, h4_new⟩

private lemma probReal_sq_sum_le_of_fourth_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Ω → ℝ} {N : ℕ} (hN : 1 ≤ N) {lam : ℝ}
    (hlam : (N : ℝ) * lam ^ 2 ≤ 1) (hSm : Measurable S) (hSb : ∃ B : ℝ, ∀ ω, |S ω| ≤ B)
    (hS2 : ∫ ω, S ω ^ 2 ∂μ = (N : ℝ)) (hS4 : ∫ ω, S ω ^ 4 ∂μ ≤ 3 * (N : ℝ) ^ 2) :
    μ.real {ω | S ω ^ 2 ≤ (N : ℝ) ^ 2 * lam ^ 2 / 4} ≤ 13 / 16 := by
  obtain ⟨B, hSB⟩ := hSb
  have hS2_int : Integrable (fun ω ↦ S ω ^ 2) μ :=
    Integrable.of_bound (hSm.pow_const 2).aestronglyMeasurable (B ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hSB ω) 2)
  have hS4_int : Integrable (fun ω ↦ S ω ^ 4) μ :=
    Integrable.of_bound (hSm.pow_const 4).aestronglyMeasurable (B ^ 4)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hSB ω) 4)
  set A : Set Ω := {ω | S ω ^ 2 ≤ (N : ℝ) ^ 2 * lam ^ 2 / 4}
  have hAm : MeasurableSet A := measurableSet_le (hSm.pow_const 2) measurable_const
  set q : ℝ := μ.real Aᶜ
  have hq_nonneg : 0 ≤ q := measureReal_nonneg
  let ind : Ω → ℝ := Aᶜ.indicator (fun _ ↦ 1)
  have hind_sq : ∀ ω, ind ω ^ 2 = ind ω := fun ω ↦ by
    by_cases hω : ω ∈ Aᶜ <;> simp [ind, hω]
  have hind_int : Integrable ind μ := (integrable_const (1 : ℝ)).indicator hAm.compl
  have hind_val : ∫ ω, ind ω ∂μ = q := by
    simp [ind, integral_indicator hAm.compl, integral_const, Measure.real_def, q]
  let J : ℝ := ∫ ω, ind ω * S ω ^ 2 ∂μ
  have hJ_fn : (fun ω ↦ ind ω * S ω ^ 2) = Aᶜ.indicator (fun ω ↦ S ω ^ 2) := by
    ext ω; by_cases hω : ω ∈ Aᶜ <;> simp [ind, hω]
  have hJ_int : Integrable (fun ω ↦ ind ω * S ω ^ 2) μ := by
    rw [hJ_fn]; exact hS2_int.indicator hAm.compl
  have hsplit : (N : ℝ) ≤ (N : ℝ) ^ 2 * lam ^ 2 / 4 + J := by
    have hadd_fn :
        (fun ω ↦ S ω ^ 2) = fun ω ↦ A.indicator (fun ω ↦ S ω ^ 2) ω + ind ω * S ω ^ 2 := by
      ext ω; by_cases hω : ω ∈ A
      · have hnot : ω ∉ Aᶜ := fun hc ↦ hc hω; simp [ind, hω, hnot]
      · simp [ind, hω]
    have hA_int : Integrable (A.indicator fun ω ↦ S ω ^ 2) μ := hS2_int.indicator hAm
    have hA_le : ∫ ω, A.indicator (fun ω ↦ S ω ^ 2) ω ∂μ ≤ (N : ℝ) ^ 2 * lam ^ 2 / 4 := by
      have hpt : ∀ ω, A.indicator (fun ω ↦ S ω ^ 2) ω ≤ (N : ℝ) ^ 2 * lam ^ 2 / 4 := fun ω ↦ by
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω]; exact hω
        · rw [Set.indicator_of_notMem hω]; positivity
      exact (integral_mono hA_int (integrable_const ((N : ℝ) ^ 2 * lam ^ 2 / 4)) hpt).trans_eq
        (by simp [integral_const, probReal_univ])
    have heq : ∫ ω, S ω ^ 2 ∂μ =
        ∫ ω, (A.indicator (fun ω ↦ S ω ^ 2) ω + ind ω * S ω ^ 2) ∂μ := by rw [← hadd_fn]
    rw [hS2, integral_add (f := A.indicator fun ω ↦ S ω ^ 2) (g := fun ω ↦ ind ω * S ω ^ 2)
      hA_int hJ_int] at heq
    dsimp only [J]; linarith
  have hCS : J ^ 2 ≤ q * ∫ ω, S ω ^ 4 ∂μ := by
    by_cases hq0 : q = 0
    · have hzero : (fun ω ↦ ind ω * S ω ^ 2) =ᵐ[μ] 0 := by
        have hnull : μ Aᶜ = 0 := by
          have hq_eq : μ.real Aᶜ = 0 := hq0
          rwa [Measure.real_def, ENNReal.toReal_eq_zero_iff,
            or_iff_left (measure_ne_top μ Aᶜ)] at hq_eq
        filter_upwards [ae_iff.mpr (by simpa [Set.compl_def] using hnull)] with ω hω
        simp [ind, hω]
      rw [show J = 0 from integral_eq_zero_of_ae hzero, hq0]; norm_num
    · have hqpos : 0 < q := lt_of_le_of_ne hq_nonneg (Ne.symm hq0)
      have hquad_nonneg : 0 ≤ ∫ ω, (J * ind ω - q * S ω ^ 2) ^ 2 ∂μ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hexp :
          (fun ω ↦ (J * ind ω - q * S ω ^ 2) ^ 2) =
            fun ω ↦ (J ^ 2 * ind ω - (2 * J * q) * (ind ω * S ω ^ 2)) + q ^ 2 * S ω ^ 4 := by
        ext ω
        calc (J * ind ω - q * S ω ^ 2) ^ 2
            = J ^ 2 * ind ω ^ 2 - 2 * J * q * (ind ω * S ω ^ 2) + q ^ 2 * S ω ^ 4 := by ring
          _ = (J ^ 2 * ind ω - (2 * J * q) * (ind ω * S ω ^ 2)) + q ^ 2 * S ω ^ 4 := by
              rw [hind_sq ω]
      rw [hexp,
        integral_add (f := fun ω ↦ J ^ 2 * ind ω - (2 * J * q) * (ind ω * S ω ^ 2))
          (g := fun ω ↦ q ^ 2 * S ω ^ 4) ((hind_int.const_mul _).sub (hJ_int.const_mul _))
          (hS4_int.const_mul _),
        integral_sub (f := fun ω ↦ J ^ 2 * ind ω) (g := fun ω ↦ (2 * J * q) * (ind ω * S ω ^ 2))
          (hind_int.const_mul _) (hJ_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, hind_val] at hquad_nonneg
      change 0 ≤ (J ^ 2 * q - (2 * J * q) * J) + q ^ 2 * ∫ ω, S ω ^ 4 ∂μ at hquad_nonneg
      rw [show (J ^ 2 * q - (2 * J * q) * J) + q ^ 2 * ∫ ω, S ω ^ 4 ∂μ =
          q * (q * ∫ ω, S ω ^ 4 ∂μ - J ^ 2) by ring] at hquad_nonneg
      have hnonneg : 0 ≤ q * ∫ ω, S ω ^ 4 ∂μ - J ^ 2 :=
        (mul_nonneg_iff_of_pos_left hqpos).mp hquad_nonneg
      linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hJ_lo : 3 / 4 * (N : ℝ) ≤ J := by
    have hlam' : (N : ℝ) ^ 2 * lam ^ 2 ≤ (N : ℝ) := by nlinarith
    linarith
  have hsq_lo : (3 / 4 * (N : ℝ)) ^ 2 ≤ q * (3 * (N : ℝ) ^ 2) :=
    (pow_le_pow_left₀ (by positivity) hJ_lo 2).trans (hCS.trans
      (mul_le_mul_of_nonneg_left hS4 hq_nonneg))
  have hq_lo : 3 / 16 ≤ q := by
    have h1 : (9 / 16 : ℝ) * (N : ℝ) ^ 2 ≤ (3 * q) * (N : ℝ) ^ 2 := by linarith
    have h2 : (9 / 16 : ℝ) ≤ 3 * q := le_of_mul_le_mul_right h1 (pow_pos hNpos 2)
    linarith
  have hcompl : μ.real A + q = 1 := by
    simpa [q, probReal_univ] using measureReal_add_measureReal_compl (μ := μ) hAm
  linarith

/-! ### Main Rate-Discrepancy Counterexample -/

private lemma discrepancy_prob_bound_of_inv_sq {μ₀ : ℝ} {N : ℕ} (hμ₀_pos : 0 < μ₀)
    (hμ₀_lt : μ₀ < 1 / 4) (hN_pos : 0 < N) (hN_le_inv_sq : (N : ℝ) * (2 * μ₀) ^ 2 ≤ 1) :
    let ρ := discrepancyMeasure μ₀
    let μN : Measure (Fin N → Fin 5) := Measure.pi fun _ ↦ ρ
    let X : ℕ → (Fin N → Fin 5) → Fin 2 → ℝ :=
      fun k ω ↦ if hk : k < N then discrepancyVec (ω ⟨k, hk⟩) else 0
    μN.real {ω | ‖empGramSample X N ω - popSecondMoment ρ discrepancyVec‖ ≤
        (popSecondMoment ρ discrepancyVec).lambdaMin / 2} ≤ 11 / 12 := by
  intro ρ μN X
  have hρ_prob : IsProbabilityMeasure ρ :=
    isProbabilityMeasure_discrepancyMeasure hμ₀_pos.le (by linarith)
  have hμN_prob : IsProbabilityMeasure μN := inferInstance
  set lam : ℝ := 2 * μ₀
  set G := popSecondMoment ρ discrepancyVec
  have hG_lmin : G.lambdaMin = lam :=
    popSecondMoment_discrepancyVec_lambdaMin hμ₀_pos (by linarith)
  have hcoord_ind : iIndepFun (fun k : Fin N ↦ fun ω : Fin N → Fin 5 ↦ ω k) μN :=
    iIndepFun_pi (X := fun _ ↦ (id : Fin 5 → Fin 5)) (fun _ ↦ aemeasurable_id)
  let y : Fin 5 → ℝ := fun x ↦ discrepancyVec x 0 ^ 2 - 1
  have hy_val (x : Fin 5) : y x = if x = 0 then -1 else 1 := by
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    fin_cases x <;> simp [y, h2] <;> norm_num
  have hy_bdd (x : Fin 5) : |y x| ≤ 1 := by rw [hy_val]; split_ifs <;> norm_num
  have hy_mean : ∫ x, y x ∂ρ = 0 := by
    rw [integral_discrepancyMeasure hμ₀_pos.le (by linarith), Fin.sum_univ_five]
    simp only [hy_val, Fin.isValue]; simp; ring
  have hy_sq : ∫ x, y x ^ 2 ∂ρ = 1 := by
    rw [integral_discrepancyMeasure hμ₀_pos.le (by linarith), Fin.sum_univ_five]
    simp only [hy_val, Fin.isValue]; simp; ring
  let Y : Fin N → (Fin N → Fin 5) → ℝ := fun k ω ↦ y (ω k)
  have hY_ind : iIndepFun Y μN := hcoord_ind.comp (fun _ ↦ y) (fun _ ↦ measurable_of_finite y)
  have hY_meas (k : Fin N) : Measurable (Y k) :=
    (measurable_of_finite y).comp (measurable_pi_apply k)
  have hY_mean (k : Fin N) : ∫ ω, Y k ω ∂μN = 0 := by
    have hmp := measurePreserving_eval (fun _ : Fin N ↦ ρ) k
    rw [← hy_mean, ← hmp.map_eq, integral_map (measurable_pi_apply k).aemeasurable
      (measurable_of_finite y).aestronglyMeasurable]
  have hY_sq (k : Fin N) : ∫ ω, Y k ω ^ 2 ∂μN = 1 := by
    have hmp := measurePreserving_eval (fun _ : Fin N ↦ ρ) k
    rw [← hy_sq, ← hmp.map_eq, integral_map (measurable_pi_apply k).aemeasurable
      ((measurable_of_finite y).pow_const 2).aestronglyMeasurable]
  obtain ⟨_, hS2, hS4⟩ :=
    rademacher_sum_moments hY_ind hY_meas (fun k ω ↦ hy_bdd (ω k)) hY_mean hY_sq Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at hS2 hS4
  let S : (Fin N → Fin 5) → ℝ := fun ω ↦ ∑ k : Fin N, Y k ω
  have hPZ := probReal_sq_sum_le_of_fourth_moment hN_pos hN_le_inv_sq
    (Finset.measurable_sum Finset.univ fun k _ ↦ hY_meas k)
    ⟨N, fun ω ↦ (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun k _ ↦ hy_bdd (ω k)).trans_eq (by simp))⟩ hS2 hS4
  have hsub :
      {ω | ‖empGramSample X N ω - G‖ ≤ G.lambdaMin / 2} ⊆
        {ω | S ω ^ 2 ≤ (N : ℝ) ^ 2 * lam ^ 2 / 4} := by
    intro ω hω
    dsimp only [Set.mem_ofPred_eq] at hω ⊢
    have hNposR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have hG00 : G 0 0 = 1 := by
      change popSecondMoment (discrepancyMeasure μ₀) discrepancyVec 0 0 = 1
      simpa using popSecondMoment_discrepancyVec_apply hμ₀_pos.le (by linarith) 0 0
    have hdiff00 : (empGramSample X N ω - G) 0 0 = (N : ℝ)⁻¹ * S ω := by
      rw [Matrix.sub_apply, empGramSample_apply, hG00]
      have hsum_eq : (∑ k : Fin N, X k ω 0 * X k ω 0) = S ω + (N : ℝ) := by
        simp only [S, Y, y]
        have hterm (k : Fin N) : X k ω 0 * X k ω 0 = (discrepancyVec (ω k) 0 ^ 2 - 1) + 1 := by
          simp [X, k.isLt, sq]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [hsum_eq, mul_add, inv_mul_cancel₀ hNposR.ne']; ring
    have habs : |(N : ℝ)⁻¹ * S ω| ≤ lam / 2 := by
      rw [← hdiff00, ← Real.norm_eq_abs, ← hG_lmin]
      exact (norm_apply_le_l2_opNorm (empGramSample X N ω - G) 0 0).trans hω
    have hSabs : |S ω| ≤ (N : ℝ) * (lam / 2) := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hNposR)] at habs
      exact (inv_mul_le_iff₀ hNposR).mp habs
    have hsq := pow_le_pow_left₀ (abs_nonneg (S ω)) hSabs 2
    rw [sq_abs] at hsq; linarith
  exact (measureReal_mono hsub).trans (hPZ.trans (by norm_num))

/-- Counterexample to achieving two-sided empirical Gram operator-norm concentration at the
$O((R^2 / \lambda_{\min}(G)) \log(p / \delta))$ sample-complexity scaling: for every constant
`C > 0`, there exist `μ₀ ∈ (0, 1 / 4)` and `N ≥ 1` together with an i.i.d. standardized
distribution on `ℝ²` (`R = 2`, `p = 2`, `δ = 1 / 20`) such that
`N ≥ C * (R ^ 2 / G.lambdaMin) * Real.log (2 / (1 / 20))`, yet the two-sided operator-norm
deviation event `‖empGramSample X N ω - G‖ ≤ G.lambdaMin / 2` holds with probability at most
`11 / 12 < 1 - 1 / 20`. -/
theorem matrixBernstein_rate_discrepancy_counterexample {C : ℝ} (hC : 0 < C) :
    ∃ (μ₀ : ℝ) (N : ℕ) (ρ : Measure (Fin 5)) (μN : Measure (Fin N → Fin 5))
      (X : ℕ → (Fin N → Fin 5) → Fin 2 → ℝ),
      0 < μ₀ ∧ μ₀ < 1 / 4 ∧ 0 < N ∧
      IsProbabilityMeasure ρ ∧ IsProbabilityMeasure μN ∧
      (∀ j : Fin 2, popMean ρ discrepancyVec j = 0 ∧ popStdDev ρ discrepancyVec j = 1) ∧
      popStdRegressor ρ discrepancyVec = discrepancyVec ∧
      (popSecondMoment ρ discrepancyVec).PosDef ∧
      (popSecondMoment ρ discrepancyVec).lambdaMin = 2 * μ₀ ∧
      iIndepFun (fun k : Fin N ↦ X k) μN ∧
      (∀ k : Fin N, IdentDistrib (X k) (popStdRegressor ρ discrepancyVec) μN ρ) ∧
      (∀ k : Fin N, ∀ ω, ‖WithLp.toLp 2 (X k ω)‖ ≤ 2) ∧
      C * ((2 : ℝ) ^ 2 / (popSecondMoment ρ discrepancyVec).lambdaMin) *
          Real.log ((Fintype.card (Fin 2) : ℝ) / (1 / 20)) ≤ (N : ℝ) ∧
      μN.real {ω | ‖empGramSample X N ω - popSecondMoment ρ discrepancyVec‖ ≤
          (popSecondMoment ρ discrepancyVec).lambdaMin / 2} ≤ 11 / 12 ∧
      (11 / 12 : ℝ) < 1 - 1 / 20 := by
  let L : ℝ := 1 + C * 4 * Real.log 40
  have hlog : 0 ≤ Real.log 40 := Real.log_nonneg (by norm_num)
  have hL1 : 1 ≤ L := by
    have hnonneg : 0 ≤ C * 4 * Real.log 40 := mul_nonneg (mul_nonneg hC.le (by norm_num)) hlog
    dsimp only [L]; linarith
  have hCL_le : C * 4 * Real.log 40 ≤ L := by dsimp only [L]; linarith
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  let lam : ℝ := 1 / (2 * (L + 1))
  let μ₀ : ℝ := lam / 2
  have hlam_pos : 0 < lam := by positivity
  have hlam_le : lam ≤ 1 / 4 := by
    simp only [lam, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have hμ₀_def : μ₀ = lam / 2 := rfl
  have hμ₀_pos : 0 < μ₀ := half_pos hlam_pos
  have hμ₀_lt : μ₀ < 1 / 4 := by linarith
  have hμ₀_half : μ₀ < 1 / 2 := by linarith
  let N : ℕ := Nat.ceil (L / lam)
  have hN_ge_ratio : L / lam ≤ (N : ℝ) := Nat.le_ceil _
  have hratio_ge : 4 ≤ L / lam := by
    rw [show L / lam = 2 * L * (L + 1) by simp only [lam, div_div_eq_mul_div, div_one]; ring]
    nlinarith
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hN_pos : 0 < N := Nat.cast_pos.mp (lt_of_lt_of_le zero_lt_one hN_ge_one)
  have hN_le_inv_sq : (N : ℝ) * (2 * μ₀) ^ 2 ≤ 1 := by
    have h2μ : 2 * μ₀ = lam := by rw [hμ₀_def]; ring
    rw [h2μ]
    have hlt : (N : ℝ) < L / lam + 1 := Nat.ceil_lt_add_one (div_nonneg hL_pos.le hlam_pos.le)
    have hmul : (N : ℝ) * lam ^ 2 < L * lam + lam ^ 2 := by
      have h := mul_lt_mul_of_pos_right hlt (pow_pos hlam_pos 2)
      rwa [show (L / lam + 1) * lam ^ 2 = L * lam + lam ^ 2 by field_simp [hlam_pos.ne']] at h
    have hLlam : L * lam < 1 / 2 := by
      dsimp only [lam]
      rw [mul_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (L + 1))]
      linarith
    have hlam2 : lam ^ 2 ≤ 1 / 16 := by nlinarith
    linarith
  let ρ : Measure (Fin 5) := discrepancyMeasure μ₀
  have hρ_prob : IsProbabilityMeasure ρ :=
    isProbabilityMeasure_discrepancyMeasure hμ₀_pos.le (by linarith)
  let μN : Measure (Fin N → Fin 5) := Measure.pi fun _ ↦ ρ
  have hμN_prob : IsProbabilityMeasure μN := inferInstance
  let X : ℕ → (Fin N → Fin 5) → Fin 2 → ℝ :=
    fun k ω ↦ if hk : k < N then discrepancyVec (ω ⟨k, hk⟩) else 0
  have hG_lmin : (popSecondMoment ρ discrepancyVec).lambdaMin = 2 * μ₀ :=
    popSecondMoment_discrepancyVec_lambdaMin hμ₀_pos hμ₀_half
  have hstd_eq : popStdRegressor ρ discrepancyVec = discrepancyVec :=
    popStdRegressor_discrepancyVec_eq hμ₀_pos.le (by linarith)
  have hcoord_ind : iIndepFun (fun k : Fin N ↦ fun ω : Fin N → Fin 5 ↦ ω k) μN :=
    iIndepFun_pi (X := fun _ ↦ (id : Fin 5 → Fin 5)) (fun _ ↦ aemeasurable_id)
  have hX_fin : (fun k : Fin N ↦ X k) = fun k ω ↦ discrepancyVec (ω k) := by
    ext k ω j; simp [X, k.isLt]
  have hX_ind : iIndepFun (fun k : Fin N ↦ X k) μN := by
    rw [hX_fin]; exact hcoord_ind.comp (fun _ ↦ discrepancyVec) (fun _ ↦ measurable_of_finite _)
  have hX_id (k : Fin N) : IdentDistrib (X k) (popStdRegressor ρ discrepancyVec) μN ρ := by
    rw [hstd_eq]
    have hXk : X k = fun ω ↦ discrepancyVec (ω k) := by ext ω j; simp [X, k.isLt]
    rw [hXk]
    have hmeas : Measurable (fun ω : Fin N → Fin 5 ↦ discrepancyVec (ω k)) :=
      (measurable_of_finite discrepancyVec).comp (measurable_pi_apply k)
    refine ⟨hmeas.aemeasurable, (measurable_of_finite discrepancyVec).aemeasurable, ?_⟩
    rw [show (fun ω : Fin N → Fin 5 ↦ discrepancyVec (ω k)) =
          discrepancyVec ∘ Function.eval k from rfl,
      ← Measure.map_map (measurable_of_finite discrepancyVec) (measurable_pi_apply k),
      (measurePreserving_eval (fun _ : Fin N ↦ ρ) k).map_eq]
  have hX_bdd (k : Fin N) (ω : Fin N → Fin 5) : ‖WithLp.toLp 2 (X k ω)‖ ≤ 2 := by
    have hXk : X k ω = discrepancyVec (ω k) := by ext j; simp [X, k.isLt]
    rw [hXk]; exact norm_discrepancyVec_le_two (ω k)
  have hN_thresh :
      C * ((2 : ℝ) ^ 2 / (popSecondMoment ρ discrepancyVec).lambdaMin) *
          Real.log ((Fintype.card (Fin 2) : ℝ) / (1 / 20)) ≤ (N : ℝ) := by
    rw [hG_lmin, show 2 * μ₀ = lam by dsimp only [μ₀]; ring,
      show ((Fintype.card (Fin 2) : ℝ) / (1 / 20)) = 40 by norm_num]
    have h1 : C * ((2 : ℝ) ^ 2 / lam) * Real.log 40 ≤ L / lam := by
      rw [show C * ((2 : ℝ) ^ 2 / lam) * Real.log 40 = (C * 4 * Real.log 40) / lam by ring]
      exact div_le_div_of_nonneg_right hCL_le hlam_pos.le
    exact h1.trans hN_ge_ratio
  exact ⟨μ₀, N, ρ, μN, X, hμ₀_pos, hμ₀_lt, hN_pos, hρ_prob, hμN_prob,
    fun j ↦ ⟨popMean_discrepancyVec_eq_zero hμ₀_pos.le (by linarith) j,
      popStdDev_discrepancyVec_eq_one hμ₀_pos.le (by linarith) j⟩,
    hstd_eq, popSecondMoment_discrepancyVec_posDef hμ₀_pos hμ₀_half, hG_lmin, hX_ind, hX_id,
    hX_bdd, hN_thresh, discrepancy_prob_bound_of_inv_sq hμ₀_pos hμ₀_lt hN_pos hN_le_inv_sq,
    by norm_num⟩

end DiscrepancyCounterexample

end Papers.arxiv_2605_09545
