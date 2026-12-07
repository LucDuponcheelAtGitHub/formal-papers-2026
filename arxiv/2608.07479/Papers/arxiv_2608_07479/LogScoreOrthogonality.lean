module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Cotton, "Marginally Useful: An
   Information-Gap Identity in Conformal Prediction", arXiv:2608.07479 (v2),
   https://arxiv.org/abs/2608.07479. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2608_07479.SplitConformal

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Orthogonality of Residual-Score Conformal Coverage and the Log-Score

Formalizes Remark 1 ("Residual-score coverage does not constrain the log-score") and the
horizontal-invariance discussion in Section 4 of Peter Cotton,
*Marginally Useful: An Information-Gap Identity in Split Conformal Prediction*
(`arXiv:2608.07479v2`):

1. Two forecasters sharing the same location predictor $\hat{\mu}(x)$ produce identical
   split-conformal prediction sets $C_\alpha(x)$ (under the canonical residual score
   $s(x, y) = |y - \hat{\mu}(x)|$) and identical marginal coverage probabilities at every level
   $\alpha$, regardless of their predictive densities $f_1(\cdot \mid x), f_2(\cdot \mid x)$.
2. For degenerate $X \equiv x_0$ and standard normal $Y \sim N(0, 1)$, a zero-location Gaussian
   forecaster $f_\sigma = N(0, \sigma^2)$ ($\sigma > 0$) has fixed conformal interval
   $[-\hat{q}, \hat{q}]$ independent of $\sigma$, while its expected log-score is
   $$\mathbb{E}[\log f_\sigma(Y)] = -\frac{1}{2}\log(2\pi\sigma^2) - \frac{1}{2\sigma^2},$$
   which diverges to $-\infty$ both as $\sigma \to 0^+$ and as $\sigma \to +\infty$, yielding
   arbitrarily large expected log-score gaps at identical conformal coverage.

## Main declarations

* `Papers.arxiv_2608_07479.expectedLogScore`: conditional expected logarithmic score
  $\mathbb{E}[\log f(Y \mid X)]$.
* `Papers.arxiv_2608_07479.expectedLogScoreUncond`: unconditional expected logarithmic score
  $\mathbb{E}[\log f(Y)]$.
* `Papers.arxiv_2608_07479.forecasterConformalSet`,
  `Papers.arxiv_2608_07479.conformalSet_invariant_of_same_location`,
  `Papers.arxiv_2608_07479.conformalCoverage_invariant_of_same_location`: residual conformal
  prediction set of a forecaster $(\hat{\mu}, f)$ and invariance of sets and marginal coverage
  under arbitrary changes to the predictive density at fixed location $\hat{\mu}$.
* `Papers.arxiv_2608_07479.expectedLogScore_gaussianReal_stdNormal`: exact closed form
  $\mathbb{E}_{Y \sim N(0, 1)}[\log f_\sigma(Y)] = -\frac{1}{2}\log(2\pi\sigma^2) -
  \frac{1}{2\sigma^2}$.
* `Papers.arxiv_2608_07479.tendsto_expectedLogScore_gaussianReal_atTop`,
  `Papers.arxiv_2608_07479.tendsto_expectedLogScore_gaussianReal_nhdsGT_zero`: divergence to
  $-\infty$ at both ends of $\sigma \in (0, \infty)$.
* `Papers.arxiv_2608_07479.exists_same_location_arbitrarily_large_logScore_gap`: existence of
  same-location genuine probability densities with identical conformal sets and coverage whose
  expected log-scores differ by more than any prescribed $M \in \mathbb{R}$.

## Source correspondence

* Remark 1 in `marginally-useful.tex`:
  `Papers.arxiv_2608_07479.conformalSet_invariant_of_same_location`,
  `Papers.arxiv_2608_07479.conformalCoverage_invariant_of_same_location`,
  `Papers.arxiv_2608_07479.expectedLogScore_gaussianReal_stdNormal`,
  `Papers.arxiv_2608_07479.tendsto_expectedLogScore_gaussianReal_atTop`,
  `Papers.arxiv_2608_07479.tendsto_expectedLogScore_gaussianReal_nhdsGT_zero`,
  `Papers.arxiv_2608_07479.exists_same_location_arbitrarily_large_logScore_gap`.
* Section 4 (Discussion) in `marginally-useful.tex`:
  `Papers.arxiv_2608_07479.conformalSet_invariant_of_same_location`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2608_07479

section LogScoreDefinitions

/-- Expected logarithmic score $\mathbb{E}[\log f(Y \mid X)]$ of a conditional predictive density
$f : \mathcal{X} \to \mathcal{Y} \to \mathbb{R}$ under a measure $P$. -/
noncomputable def expectedLogScore {Ω α Y : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → α) (YVal : Ω → Y) (f : α → Y → ℝ) : ℝ :=
  ∫ ω, Real.log (f (X ω) (YVal ω)) ∂P

theorem expectedLogScore_def {Ω α Y : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → α) (YVal : Ω → Y) (f : α → Y → ℝ) :
    expectedLogScore P X YVal f = ∫ ω, Real.log (f (X ω) (YVal ω)) ∂P := by
  delta expectedLogScore
  rfl

/-- Unconditional expected logarithmic score $\mathbb{E}_{Y \sim P}[\log f(Y)]$. -/
noncomputable def expectedLogScoreUncond {Y : Type*} [MeasurableSpace Y] (P : Measure Y)
    (f : Y → ℝ) : ℝ :=
  ∫ y, Real.log (f y) ∂P

theorem expectedLogScoreUncond_def {Y : Type*} [MeasurableSpace Y] (P : Measure Y) (f : Y → ℝ) :
    expectedLogScoreUncond P f = ∫ y, Real.log (f y) ∂P := by
  delta expectedLogScoreUncond
  rfl

end LogScoreDefinitions

section InvarianceAndGaussianWitness

/-- Residual split-conformal prediction set $C_\alpha(x)$ of a forecaster $(\hat{\mu}, f)$
reporting a point predictor $\hat{\mu}$ and a predictive density $f$, computed from the
canonical residual score $s(x, y) = |y - \hat{\mu}(x)|$. -/
noncomputable def forecasterConformalSet {α : Type*} (μHat : α → ℝ) (_f : α → ℝ → ℝ) {n : ℕ}
    (cal : Fin n → α × ℝ) (αLevel : ℝ) (x : α) : Set ℝ :=
  splitConformalPredictionSet (absResidualScore μHat) cal αLevel x

theorem forecasterConformalSet_def {α : Type*} (μHat : α → ℝ) (f : α → ℝ → ℝ) {n : ℕ}
    (cal : Fin n → α × ℝ) (αLevel : ℝ) (x : α) :
    forecasterConformalSet μHat f cal αLevel x =
      splitConformalPredictionSet (absResidualScore μHat) cal αLevel x := by
  delta forecasterConformalSet
  rfl

/-- Two forecasters $(\hat{\mu}, f_1)$ and $(\hat{\mu}, f_2)$ with the same location predictor
$\hat{\mu}$ and different predictive densities $f_1, f_2$ produce identical residual
split-conformal prediction sets at every level $\alpha$ and every test input $x$. -/
theorem conformalSet_invariant_of_same_location {α : Type*} (μHat : α → ℝ)
    (f₁ f₂ : α → ℝ → ℝ) {n : ℕ} (cal : Fin n → α × ℝ) (αLevel : ℝ) (x : α) :
    forecasterConformalSet μHat f₁ cal αLevel x =
      forecasterConformalSet μHat f₂ cal αLevel x := by
  rw [forecasterConformalSet_def, forecasterConformalSet_def]

/-- Two forecasters $(\hat{\mu}, f_1)$ and $(\hat{\mu}, f_2)$ sharing the location predictor
$\hat{\mu}$ attain identical marginal coverage probabilities under any joint distribution $P$ on
calibration and test pairs, regardless of their predictive densities $f_1, f_2$. -/
theorem conformalCoverage_invariant_of_same_location {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (μHat : α → ℝ) (f₁ f₂ : α → ℝ → ℝ) {n : ℕ}
    (Z : Fin (n + 1) → Ω → α × ℝ) (αLevel : ℝ) :
    P {ω | (Z (Fin.last n) ω).2 ∈
        forecasterConformalSet μHat f₁
          (fun i : Fin n ↦ Z i.castSucc ω) αLevel (Z (Fin.last n) ω).1} =
      P {ω | (Z (Fin.last n) ω).2 ∈
        forecasterConformalSet μHat f₂
          (fun i : Fin n ↦ Z i.castSucc ω) αLevel (Z (Fin.last n) ω).1} := by
  simp only [forecasterConformalSet_def]

private lemma log_gaussianPDFReal_zero_mean {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    Real.log (gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) y) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi * σ ^ 2) - y ^ 2 / (2 * σ ^ 2) := by
  have hpi : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  rw [gaussianPDFReal_def, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_inv, Real.log_exp]
  simp only [sub_zero, Real.coe_toNNReal _ (sq_nonneg σ)]
  rw [Real.log_sqrt hpi.le]
  ring

private lemma integrable_log_gaussianPDFReal_stdNormal {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun y ↦ Real.log (gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) y))
      (gaussianReal 0 1) := by
  have heq : (fun y ↦ Real.log (gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) y)) =
      fun y ↦ -(1 / 2 : ℝ) * Real.log (2 * Real.pi * σ ^ 2) - (2 * σ ^ 2)⁻¹ * y ^ 2 := by
    ext y
    rw [log_gaussianPDFReal_zero_mean hσ y]
    ring
  rw [heq]
  have hsq : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 1) := by
    by_contra hnot
    have h0 := integral_undef hnot
    rw [TauCeti.Probability.integral_sq_gaussianReal] at h0
    norm_num at h0
  exact (integrable_const _).sub (hsq.const_mul _)

/-- **Exact Gaussian log-score under $Y \sim N(0, 1)$**: for a zero-mean predictive density
$f_\sigma = N(0, \sigma^2)$ with $\sigma > 0$,
$$\mathbb{E}_{Y \sim N(0, 1)}[\log f_\sigma(Y)] = -\frac{1}{2}\log(2\pi\sigma^2) -
\frac{1}{2\sigma^2}.$$ -/
theorem expectedLogScore_gaussianReal_stdNormal {σ : ℝ} (hσ : 0 < σ) :
    expectedLogScoreUncond (gaussianReal 0 1)
      (gaussianPDFReal 0 (Real.toNNReal (σ ^ 2))) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi * σ ^ 2) - 1 / (2 * σ ^ 2) := by
  rw [expectedLogScoreUncond_def]
  have heq : (fun y ↦ Real.log (gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) y)) =
      fun y ↦ -(1 / 2 : ℝ) * Real.log (2 * Real.pi * σ ^ 2) - (2 * σ ^ 2)⁻¹ * y ^ 2 := by
    ext y
    rw [log_gaussianPDFReal_zero_mean hσ y]
    ring
  have hsq : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 1) := by
    by_contra hnot
    have h0 := integral_undef hnot
    rw [TauCeti.Probability.integral_sq_gaussianReal] at h0
    norm_num at h0
  rw [heq, integral_sub (integrable_const _) (hsq.const_mul _), integral_const,
    probReal_univ, one_smul, integral_const_mul, TauCeti.Probability.integral_sq_gaussianReal]
  simp only [NNReal.coe_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    mul_one]
  ring

/-- As $\sigma \to +\infty$, $\mathbb{E}_{Y \sim N(0, 1)}[\log f_\sigma(Y)] \to -\infty$. -/
theorem tendsto_expectedLogScore_gaussianReal_atTop :
    Tendsto
      (fun σ : ℝ ↦
        expectedLogScoreUncond (gaussianReal 0 1)
          (gaussianPDFReal 0 (Real.toNNReal (σ ^ 2))))
      atTop atBot := by
  have hev : (fun σ : ℝ ↦
      expectedLogScoreUncond (gaussianReal 0 1)
        (gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)))) =ᶠ[atTop]
      fun σ : ℝ ↦ -(1 / 2 : ℝ) * Real.log (2 * Real.pi * σ ^ 2) - 1 / (2 * σ ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
    exact expectedLogScore_gaussianReal_stdNormal hσ
  rw [tendsto_congr' hev]
  have h1 : Tendsto (fun σ : ℝ ↦ 2 * Real.pi * σ ^ 2) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) (tendsto_pow_atTop (by norm_num))
  have h2 : Tendsto (fun σ : ℝ ↦ -(1 / 2 : ℝ) * Real.log (2 * Real.pi * σ ^ 2)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by norm_num) (Real.tendsto_log_atTop.comp h1)
  have h3 : Tendsto (fun σ : ℝ ↦ 1 / (2 * σ ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop (by norm_num)))
  simpa [sub_eq_add_neg] using Tendsto.atBot_add h2 h3.neg

/-- As $\sigma \to 0^+$, $\mathbb{E}_{Y \sim N(0, 1)}[\log f_\sigma(Y)] \to -\infty$. -/
theorem tendsto_expectedLogScore_gaussianReal_nhdsGT_zero :
    Tendsto
      (fun σ : ℝ ↦
        expectedLogScoreUncond (gaussianReal 0 1)
          (gaussianPDFReal 0 (Real.toNNReal (σ ^ 2))))
      (𝓝[>] 0) atBot := by
  have hev : (fun σ : ℝ ↦
      expectedLogScoreUncond (gaussianReal 0 1)
        (gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)))) =ᶠ[𝓝[>] 0]
      fun σ : ℝ ↦ -(1 / 2 : ℝ) * Real.log (2 * Real.pi * σ ^ 2) - 1 / (2 * σ ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    exact expectedLogScore_gaussianReal_stdNormal hσ
  rw [tendsto_congr' hev]
  have hrew : (fun σ : ℝ ↦
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi * σ ^ 2) - 1 / (2 * σ ^ 2)) =ᶠ[𝓝[>] 0]
      fun σ : ℝ ↦ -(1 / 2 : ℝ) * Real.log (2 * Real.pi) +
        (Real.log (σ⁻¹) - (1 / 2 : ℝ) * (σ⁻¹) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hsq : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
    rw [Real.log_mul hpi hsq, Real.log_pow, Real.log_inv]
    push_cast
    ring
  rw [tendsto_congr' hrew]
  have hinv : Tendsto (fun σ : ℝ ↦ σ⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hquad : Tendsto (fun t : ℝ ↦ Real.log t - (1 / 2 : ℝ) * t ^ 2) atTop atBot := by
    have hdom : ∀ᶠ t : ℝ in atTop,
        Real.log t - (1 / 2 : ℝ) * t ^ 2 ≤ t - (1 / 2 : ℝ) * t ^ 2 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      linarith [Real.log_le_sub_one_of_pos ht]
    have hpoly : Tendsto (fun t : ℝ ↦ t - (1 / 2 : ℝ) * t ^ 2) atTop atBot := by
      have hev2 : (fun t : ℝ ↦ t - (1 / 2 : ℝ) * t ^ 2) =ᶠ[atTop]
          fun t : ℝ ↦ -(t * ((1 / 2 : ℝ) * t - 1)) := by
        filter_upwards with t
        ring
      rw [tendsto_congr' hev2]
      have hlin : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * t - 1) atTop atTop :=
        (Tendsto.const_mul_atTop (by norm_num) tendsto_id).atTop_add tendsto_const_nhds
      exact tendsto_neg_atTop_atBot.comp (Tendsto.atTop_mul_atTop₀ tendsto_id hlin)
    exact tendsto_atBot_mono' atTop hdom hpoly
  exact tendsto_const_nhds.add_atBot (hquad.comp hinv)

/-- **Arbitrary expected log-score gap at fixed residual conformal sets**: for degenerate
$X \equiv x_0$, $Y \sim N(0, 1)$, and location predictor $\hat{\mu} \equiv 0$, for every
$M \in \mathbb{R}$ there exist two genuine probability densities $f_1, f_2$ (measurable,
everywhere strictly positive, integrable, and integrating to $1$ on $\mathbb{R}$ for every $x$,
with integrable log-scores under $\delta_{x_0} \otimes N(0, 1)$) sharing location
$\hat{\mu} \equiv 0$ (hence yielding identical conformal intervals $[-\hat{q}, \hat{q}]$ and
identical marginal coverage at every level $\alpha$) whose expected log-scores differ by more
than $M$. -/
theorem exists_same_location_arbitrarily_large_logScore_gap {α : Type*} [MeasurableSpace α]
    (x₀ : α) (M : ℝ) :
    ∃ (f₁ f₂ : α → ℝ → ℝ),
      (∀ x, Measurable (f₁ x) ∧ (∀ y, 0 < f₁ x y) ∧
        Integrable (f₁ x) volume ∧ ∫ y, f₁ x y = 1) ∧
      (∀ x, Measurable (f₂ x) ∧ (∀ y, 0 < f₂ x y) ∧
        Integrable (f₂ x) volume ∧ ∫ y, f₂ x y = 1) ∧
      Integrable (fun p : α × ℝ ↦ Real.log (f₁ p.1 p.2))
        ((Measure.dirac x₀).prod (gaussianReal 0 1)) ∧
      Integrable (fun p : α × ℝ ↦ Real.log (f₂ p.1 p.2))
        ((Measure.dirac x₀).prod (gaussianReal 0 1)) ∧
      (∀ (n : ℕ) (cal : Fin n → α × ℝ) (αLevel : ℝ) (x : α),
        forecasterConformalSet (fun _ : α ↦ (0 : ℝ)) f₁ cal αLevel x =
          forecasterConformalSet (fun _ : α ↦ (0 : ℝ)) f₂ cal αLevel x) ∧
      M < expectedLogScore ((Measure.dirac x₀).prod (gaussianReal 0 1)) Prod.fst Prod.snd f₁ -
        expectedLogScore ((Measure.dirac x₀).prod (gaussianReal 0 1)) Prod.fst Prod.snd f₂ := by
  let v₁ : ℝ≥0 := Real.toNNReal (1 ^ 2)
  have hv₁ : v₁ ≠ 0 := by norm_num [v₁]
  let g₁ : ℝ → ℝ := gaussianPDFReal 0 v₁
  have h1 : expectedLogScoreUncond (gaussianReal 0 1) g₁ =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi) - 1 / 2 := by
    have h := expectedLogScore_gaussianReal_stdNormal (σ := 1) zero_lt_one
    simpa [g₁, v₁] using h
  have hbot := tendsto_expectedLogScore_gaussianReal_atTop
  rw [tendsto_atTop_atBot] at hbot
  obtain ⟨B, hB⟩ := hbot (-(1 / 2 : ℝ) * Real.log (2 * Real.pi) - 1 / 2 - (M + 1))
  let σ₂ := max B 1
  have hσ₂ : 0 < σ₂ := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  let v₂ : ℝ≥0 := Real.toNNReal (σ₂ ^ 2)
  have hv₂ : v₂ ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    exact not_le_of_gt (sq_pos_of_pos hσ₂)
  let g₂ : ℝ → ℝ := gaussianPDFReal 0 v₂
  refine ⟨fun _ y ↦ g₁ y, fun _ y ↦ g₂ y,
    fun _ ↦ ⟨measurable_gaussianPDFReal 0 v₁, fun y ↦ gaussianPDFReal_pos 0 v₁ y hv₁,
      integrable_gaussianPDFReal 0 v₁, integral_gaussianPDFReal_eq_one 0 hv₁⟩,
    fun _ ↦ ⟨measurable_gaussianPDFReal 0 v₂, fun y ↦ gaussianPDFReal_pos 0 v₂ y hv₂,
      integrable_gaussianPDFReal 0 v₂, integral_gaussianPDFReal_eq_one 0 hv₂⟩,
    (integrable_log_gaussianPDFReal_stdNormal zero_lt_one).comp_snd (Measure.dirac x₀),
    (integrable_log_gaussianPDFReal_stdNormal hσ₂).comp_snd (Measure.dirac x₀),
    fun _ cal αLevel x ↦ conformalSet_invariant_of_same_location _ _ _ cal αLevel x, ?_⟩
  have hscore : ∀ {σ : ℝ} (hσ : 0 < σ),
      expectedLogScore ((Measure.dirac x₀).prod (gaussianReal 0 1)) Prod.fst Prod.snd
        (fun _ y ↦ gaussianPDFReal 0 (Real.toNNReal (σ ^ 2)) y) =
        expectedLogScoreUncond (gaussianReal 0 1)
          (gaussianPDFReal 0 (Real.toNNReal (σ ^ 2))) := by
    intro σ hσ
    rw [expectedLogScore_def, expectedLogScoreUncond_def,
      integral_prod _ ((integrable_log_gaussianPDFReal_stdNormal hσ).comp_snd (Measure.dirac x₀))]
    simp
  dsimp only [g₁, g₂, v₁, v₂]
  rw [hscore zero_lt_one, hscore hσ₂]
  change M < expectedLogScoreUncond (gaussianReal 0 1) g₁ -
    expectedLogScoreUncond (gaussianReal 0 1) g₂
  rw [h1]
  have h2 := hB σ₂ (le_max_left B 1)
  dsimp only [g₂, v₂]
  linarith

end InvarianceAndGaussianWitness

end Papers.arxiv_2608_07479
