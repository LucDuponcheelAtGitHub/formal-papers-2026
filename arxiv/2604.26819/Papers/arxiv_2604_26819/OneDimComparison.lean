module

/- Source paper attribution (adapted work):
   Adapted from: Yihan Zhang, "Sharp One-Dimensional Sub-Gaussian Comparison in Convex Order",
   arXiv:2604.26819 (v2), https://arxiv.org/abs/2604.26819. Copyright (c) 2026 Yihan Zhang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original author is implied.
-/

public import Papers.arxiv_2604_26819.ConvexSubgaussian
public import Papers.arxiv_2604_26819.GaussianIsoperimetric
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Sharp One-Dimensional Sub-Gaussian Comparison in Convex Order

This module establishes the sharp one-dimensional sub-Gaussian convex-order comparison theorem from
Yihan Zhang, *Sharp One-Dimensional Sub-Gaussian Comparison in Convex Order* (`arXiv:2604.26819v2`):
every real random variable $X$ whose moment-generating function is pointwise bounded by
$\exp(\lambda^2 / 2)$ is dominated in convex order by $\sqrt{\pi / 2}\, G = G / \mathbb{E}[|G|]$
for $G \sim \mathcal{N}(0, 1)$, and the constant $c_{\mathrm{mgf}} = \sqrt{\pi / 2}$ is optimal,
saturated by $X \sim \mathrm{Unif}(\{-1, 1\})$ and $f(x) = |x|$.

The proof combines three ingredients across three sections:
1. **Centered two-point scale bounds and stop-loss formulas**: parameterizing centered two-point
   laws as $p \delta_{(1 - p) \nu} + (1 - p) \delta_{-p \nu}$ ($p \in (0, 1)$, $\nu > 0$), proving
   $\nu^2 \le 2 K(p)$ both away from $p = 1 / 2$ (evaluating the MGF at $2 \beta / \nu$ with
   $\beta = \log((1 - p) / p)$) and at $p = 1 / 2$ (via $\mathbb{E}[Y^2] \le 1$), deducing
   $p (1 - p) \nu \le \sqrt{\pi / 2}\, I(p)$ from the Gaussian isoperimetric lower bound, and
   computing the three-branch / maximum stop-loss formula
   $S_Y(t) = \max\{-t, \max\{p((1 - p)\nu - t), 0\}\}$.
2. **One-dimensional stop-loss dominance and upper bound**: proving
   $S_X(t) \le S_{\sqrt{\pi / 2}\, G}(t)$ across boundary ($p = 0$, $p = 1$) and interior
   ($p \in (0, 1)$) threshold probabilities via `Papers.arxiv_2604_26819.thresholdTwoPointLaw` and
   the Gaussian isoperimetric tangent lower bound, lifting to measure-level and random-variable
   convex dominance (including the $G / \mathbb{E}[|G|]$ formulation), and deducing
   $c_{\mathrm{mgf}} \le \sqrt{\pi / 2}$.
3. **Rademacher sharpness and exact comparison constant**: proving $1$-sub-Gaussianity of
   `TauCeti.Probability.rademacherMeasure` via $\cosh \lambda \le \exp(\lambda^2 / 2)$, testing
   convex dominance on $x \mapsto |x|$ to obtain $\sqrt{\pi / 2} \le c$ for every
   `c ∈ Papers.arxiv_2604_26819.subgaussianComparisonSet1D`, verifying saturation of
   $\mathbb{E}[|X|] = \mathbb{E}[|\sqrt{\pi / 2}\, G|] = 1$, and concluding
   `cmgf = √(π / 2) = (∫ x, |x| ∂gaussianReal 0 1)⁻¹` and `cmgfDim 1 = √(π / 2)`.

## Main declarations

- `Papers.arxiv_2604_26819.thresholdTwoPointLaw_eq_centeredTwoPoint`: symmetric centered
  parameterization `thresholdTwoPointLaw X P t = p • δ_{(1 - p) * ν} + (1 - p) • δ_{-p * ν}` for
  interior tail probability `p = P.real {ω | t < X ω} ∈ (0, 1)` and
  `ν = upperTailCondMean X P t / (1 - p)`.
- `Papers.arxiv_2604_26819.sq_le_two_mul_kearnsSaulRatio_of_twoPoint_hasSubgaussianMGF`,
  `Papers.arxiv_2604_26819.sq_le_two_mul_log_div_of_twoPoint_hasSubgaussianMGF`,
  `Papers.arxiv_2604_26819.twoPoint_scale_le_mul_sqrt_two_mul_kearnsSaulRatio`,
  `Papers.arxiv_2604_26819.twoPoint_scale_le_sqrt_pi_div_two_mul_gaussianIsoperimetric`: scale
  bounds `ν ^ 2 ≤ 2 * kearnsSaulRatio p` and
  `p * ((1 - p) * ν) ≤ √(π / 2) * gaussianIsoperimetric p`.
- `Papers.arxiv_2604_26819.stopLoss_twoPoint_of_le`,
  `Papers.arxiv_2604_26819.stopLoss_twoPoint_of_mem_Icc`,
  `Papers.arxiv_2604_26819.stopLoss_twoPoint_of_ge`,
  `Papers.arxiv_2604_26819.stopLoss_twoPoint_eq_max`: three-branch piecewise and `max` stop-loss
  identities for centered two-point laws.
- `Papers.arxiv_2604_26819.mul_gaussianIsoperimetric_sub_mul_le_stopLoss_mul_gaussianReal`,
  `Papers.arxiv_2604_26819.max_le_stopLoss_sqrt_pi_div_two_mul_gaussianReal_of_twoPoint`,
  `Papers.arxiv_2604_26819.stopLoss_le_stopLoss_sqrt_pi_div_two_mul_gaussianReal`: Gaussian
  isoperimetric tangent bound and pointwise 1D sub-Gaussian stop-loss dominance.
- `Papers.arxiv_2604_26819.isConvexOrderLe_sqrt_pi_div_two_mul_gaussianReal`,
  `Papers.arxiv_2604_26819.isRVConvexOrderLe_sqrt_pi_div_two_mul_of_hasSubgaussianMGF_one`,
  `Papers.arxiv_2604_26819.isRVConvexOrderLe_div_integral_abs_of_hasSubgaussianMGF_one`,
  `Papers.arxiv_2604_26819.isRVConvexOrderLe_div_integral_abs_map_of_hasSubgaussianMGF_one`,
  `Papers.arxiv_2604_26819.isRVConvexOrderLe_div_integral_abs_of_mgf_le`: measure-level and
  random-variable convex-order dominance by `√(π / 2) * G = G / 𝔼[|G|]`.
- `Papers.arxiv_2604_26819.sqrt_pi_div_two_mem_subgaussianComparisonSet1D`,
  `Papers.arxiv_2604_26819.subgaussianComparisonSet1D_nonempty`,
  `Papers.arxiv_2604_26819.cmgf_le_sqrt_pi_div_two`: membership and upper bound on `cmgf`.
- `Papers.arxiv_2604_26819.hasSubgaussianMGF_one_rademacher`,
  `Papers.arxiv_2604_26819.sqrt_pi_div_two_le_of_mem_subgaussianComparisonSet1D`,
  `Papers.arxiv_2604_26819.integral_abs_rademacher_eq_integral_abs_sqrt_pi_div_two_gaussianReal`,
  `Papers.arxiv_2604_26819.sqrt_pi_div_two_le_cmgf`: Rademacher $1$-sub-Gaussianity, lower bound,
  and sharpness saturation.
- `Papers.arxiv_2604_26819.cmgf_eq_sqrt_pi_div_two`,
  `Papers.arxiv_2604_26819.isLeast_subgaussianComparisonSet1D`,
  `Papers.arxiv_2604_26819.cmgf_eq_inv_integral_abs_stdGaussianReal`,
  `Papers.arxiv_2604_26819.cmgfDim_one_eq_sqrt_pi_div_two`: exact determination of `cmgf` and
  `cmgfDim 1`.

## Source correspondence

- `cx_mgf.tex` (`arXiv:2604.26819v2`):
  - Abstract (lines 52–54):
    `Papers.arxiv_2604_26819.isRVConvexOrderLe_div_integral_abs_of_hasSubgaussianMGF_one`,
    `Papers.arxiv_2604_26819.isRVConvexOrderLe_div_integral_abs_map_of_hasSubgaussianMGF_one`,
    `Papers.arxiv_2604_26819.isRVConvexOrderLe_div_integral_abs_of_mgf_le`,
    `Papers.arxiv_2604_26819.integral_abs_rademacher_eq_integral_abs_sqrt_pi_div_two_gaussianReal`,
    `Papers.arxiv_2604_26819.integral_abs_eq_of_hasLaw_rademacher_stdGaussianReal`.
  - `\label{thm:cmgf}` (lines 128–131):
    `Papers.arxiv_2604_26819.cmgf_eq_sqrt_pi_div_two`,
    `Papers.arxiv_2604_26819.isLeast_subgaussianComparisonSet1D`,
    `Papers.arxiv_2604_26819.cmgfDim_one_eq_sqrt_pi_div_two`,
    `Papers.arxiv_2604_26819.isConvexOrderLe_sqrt_pi_div_two_mul_gaussianReal`,
    `Papers.arxiv_2604_26819.isRVConvexOrderLe_sqrt_pi_div_two_mul_of_hasSubgaussianMGF_one`.
  - `\label{rk:compare}` (line 145):
    `Papers.arxiv_2604_26819.sqrt_pi_div_two_eq_inv_integral_abs_stdGaussianReal`,
    `Papers.arxiv_2604_26819.cmgf_eq_inv_integral_abs_stdGaussianReal`.
  - Section 3 `\label{sec:pf}`:
    - `\label{eqn:TODO}` and boundary cases $p \in \{0, 1\}$ (lines 298–314):
      `Papers.arxiv_2604_26819.stopLoss_eq_zero_of_measureReal_gt_eq_zero`,
      `Papers.arxiv_2604_26819.stopLoss_eq_neg_of_measureReal_gt_eq_one`,
      `Papers.arxiv_2604_26819.stopLoss_le_stopLoss_sqrt_pi_div_two_mul_gaussianReal`.
    - Centered two-point parameterization (lines 359–372):
      `Papers.arxiv_2604_26819.thresholdTwoPointLaw_eq_centeredTwoPoint`,
      `Papers.arxiv_2604_26819.mgf_twoPoint`.
    - `\label{eqn:nu}` (lines 374–418):
      `Papers.arxiv_2604_26819.sq_le_two_mul_kearnsSaulRatio_of_twoPoint_hasSubgaussianMGF`,
      `Papers.arxiv_2604_26819.sq_le_two_mul_log_div_of_twoPoint_hasSubgaussianMGF`.
    - `\label{eqn:ineq0}` and `\label{eqn:ineq}` (lines 419–428, 469):
      `Papers.arxiv_2604_26819.twoPoint_scale_le_mul_sqrt_two_mul_kearnsSaulRatio`,
      `Papers.arxiv_2604_26819.twoPoint_scale_le_sqrt_pi_div_two_mul_gaussianIsoperimetric`.
    - `\label{eqn:lb}` and `\label{eqn:S}` (lines 447–478):
      `Papers.arxiv_2604_26819.mul_gaussianIsoperimetric_sub_mul_le_stopLoss_mul_gaussianReal`,
      `Papers.arxiv_2604_26819.max_le_stopLoss_sqrt_pi_div_two_mul_gaussianReal_of_twoPoint`.
    - Centered two-point stop-loss formula (lines 480–497):
      `Papers.arxiv_2604_26819.stopLoss_twoPoint_of_le`,
      `Papers.arxiv_2604_26819.stopLoss_twoPoint_of_mem_Icc`,
      `Papers.arxiv_2604_26819.stopLoss_twoPoint_of_ge`,
      `Papers.arxiv_2604_26819.stopLoss_twoPoint_eq_max`,
      `Papers.arxiv_2604_26819.sqrt_pi_div_two_mem_subgaussianComparisonSet1D`,
      `Papers.arxiv_2604_26819.subgaussianComparisonSet1D_nonempty`,
      `Papers.arxiv_2604_26819.cmgf_le_sqrt_pi_div_two`.
    - `\label{eqn:emerge}` (lines 499–508):
      `Papers.arxiv_2604_26819.hasSubgaussianMGF_one_rademacher`,
      `Papers.arxiv_2604_26819.integral_abs_rademacher_eq_one`,
      `Papers.arxiv_2604_26819.sqrt_pi_div_two_le_of_mem_subgaussianComparisonSet1D`,
      `Papers.arxiv_2604_26819.sqrt_pi_div_two_le_cmgf`.
-/

public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_26819

/-! ### 1. Centered two-point parameterization, scale bounds, and stop-loss formulas -/

section CenteredTwoPoint

private lemma isProbabilityMeasure_twoPoint {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : ℝ) :
    IsProbabilityMeasure (ENNReal.ofReal p • Measure.dirac a +
      ENNReal.ofReal (1 - p) • Measure.dirac b) := by
  refine ⟨?_⟩
  simp only [_root_.add_apply, _root_.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

private lemma integral_twoPoint {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : ℝ) (f : ℝ → ℝ) :
    ∫ y, f y ∂(ENNReal.ofReal p • Measure.dirac a +
      ENNReal.ofReal (1 - p) • Measure.dirac b) = p * f a + (1 - p) * f b := by
  have ha : Integrable f (ENNReal.ofReal p • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hb : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure ha hb, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

/-- Moment-generating function of the centered two-point law
`p • δ_{(1 - p) * ν} + (1 - p) • δ_{-p * ν}` for `p ∈ [0, 1]`. -/
theorem mgf_twoPoint {p : ℝ} (hp : p ∈ Set.Icc 0 1) (ν r : ℝ) :
    mgf id (ENNReal.ofReal p • Measure.dirac ((1 - p) * ν) +
      ENNReal.ofReal (1 - p) • Measure.dirac (-p * ν)) r =
      p * Real.exp (r * ((1 - p) * ν)) + (1 - p) * Real.exp (r * (-p * ν)) := by
  rw [mgf, integral_twoPoint hp.1 hp.2]
  simp only [id_eq]

/-- Symmetric centered parameterization of `thresholdTwoPointLaw X P t` when `X` is $1$-sub-Gaussian
on a probability space `(Ω, P)` and `p = P.real {ω | t < X ω} ∈ (0, 1)`: setting
`ν = upperTailCondMean X P t / (1 - p)`, the threshold law equals
`p • δ_{(1 - p) * ν} + (1 - p) • δ_{-p * ν}`. -/
theorem thresholdTwoPointLaw_eq_centeredTwoPoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : HasSubgaussianMGF X 1 P) {t : ℝ}
    (hp : P.real {ω | t < X ω} ∈ Set.Ioo 0 1) :
    thresholdTwoPointLaw X P t =
      ENNReal.ofReal (P.real {ω | t < X ω}) •
        Measure.dirac ((1 - P.real {ω | t < X ω}) *
          (upperTailCondMean X P t / (1 - P.real {ω | t < X ω}))) +
      ENNReal.ofReal (1 - P.real {ω | t < X ω}) •
        Measure.dirac (-P.real {ω | t < X ω} *
          (upperTailCondMean X P t / (1 - P.real {ω | t < X ω}))) := by
  set p := P.real {ω | t < X ω}
  set ν := upperTailCondMean X P t / (1 - p)
  have h1p_ne : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  have hupper : (1 - p) * ν = upperTailCondMean X P t := mul_div_cancel₀ _ h1p_ne
  have hlower : -p * ν = lowerTailCondMean X P t := by
    have hsum := weighted_sum_tailCondMean_eq_zero hX t
    change p * upperTailCondMean X P t + (1 - p) * lowerTailCondMean X P t = 0 at hsum
    rw [← hupper] at hsum
    have hfac : (1 - p) * (p * ν + lowerTailCondMean X P t) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h0
    · exact absurd h0 h1p_ne
    · linarith
  have hnull : NullMeasurableSet {ω | t < X ω} P := hX.aemeasurable.nullMeasurable measurableSet_Ioi
  have hcompl : {ω | t < X ω}ᶜ = {ω | X ω ≤ t} := by ext ω; simp [not_lt]
  have hp_meas : P {ω | t < X ω} = ENNReal.ofReal p := by
    rw [show p = (P {ω | t < X ω}).toReal from rfl, ENNReal.ofReal_toReal (measure_ne_top P _)]
  have hq_meas : P {ω | X ω ≤ t} = ENNReal.ofReal (1 - p) := by
    have hqr : P.real {ω | X ω ≤ t} = 1 - p := by
      rw [← hcompl, probReal_compl_eq_one_sub₀ hnull]
    rw [← hqr, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
  rw [thresholdTwoPointLaw_def, hp_meas, hq_meas, hupper, hlower]

/-- Sub-Gaussian scale bound for centered two-point laws: if `p ∈ (0, 1)`, `0 < ν`, and
`p • δ_{(1 - p) * ν} + (1 - p) • δ_{-p * ν}` is $1$-sub-Gaussian, then
`ν ^ 2 ≤ 2 * kearnsSaulRatio p`. -/
theorem sq_le_two_mul_kearnsSaulRatio_of_twoPoint_hasSubgaussianMGF {p ν : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hν : 0 < ν)
    (hY : HasSubgaussianMGF id 1
      (ENNReal.ofReal p • Measure.dirac ((1 - p) * ν) +
        ENNReal.ofReal (1 - p) • Measure.dirac (-p * ν))) :
    ν ^ 2 ≤ 2 * kearnsSaulRatio p := by
  let μ := ENNReal.ofReal p • Measure.dirac ((1 - p) * ν) +
    ENNReal.ofReal (1 - p) • Measure.dirac (-p * ν)
  by_cases hne : p = 1 / 2
  · have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_twoPoint hp.1.le hp.2.le _ _
    have hsq := hY.integral_sq_le
    rw [integral_twoPoint hp.1.le hp.2.le] at hsq
    simp only [id_eq, NNReal.coe_one] at hsq
    rw [hne] at hsq
    rw [hne, kearnsSaulRatio_one_half]
    nlinarith
  · set β : ℝ := Real.log ((1 - p) / p)
    have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
    have hdiv_pos : 0 < (1 - p) / p := div_pos h1p_pos hp.1
    have hexp_β : Real.exp β = (1 - p) / p := Real.exp_log hdiv_pos
    have hmgf := hY.mgf_le (2 * β / ν)
    rw [mgf_twoPoint (Ioo_subset_Icc_self hp), NNReal.coe_one, one_mul] at hmgf
    have hexp1 : (2 * β / ν) * ((1 - p) * ν) = (β + β) + (-2 * β * p) := by
      field_simp [hν.ne']; ring
    have hexp2 : (2 * β / ν) * (-p * ν) = -2 * β * p := by
      field_simp [hν.ne']
    have hlhs : p * Real.exp ((2 * β / ν) * ((1 - p) * ν)) +
        (1 - p) * Real.exp ((2 * β / ν) * (-p * ν)) = Real.exp ((1 - 2 * p) * β) := by
      rw [hexp1, hexp2, Real.exp_add, Real.exp_add, hexp_β]
      calc p * ((1 - p) / p * ((1 - p) / p) * Real.exp (-2 * β * p)) +
            (1 - p) * Real.exp (-2 * β * p)
          = (1 - p) / p * Real.exp (-2 * β * p) := by field_simp [hp.1.ne']; ring
        _ = Real.exp β * Real.exp (-2 * β * p) := by rw [hexp_β]
        _ = Real.exp (β + -2 * β * p) := (Real.exp_add _ _).symm
        _ = Real.exp ((1 - 2 * p) * β) := by ring_nf
    have hrhs : (2 * β / ν) ^ 2 / 2 = 2 * β ^ 2 / ν ^ 2 := by ring
    rw [hlhs, hrhs, Real.exp_le_exp] at hmgf
    have hν2_pos : 0 < ν ^ 2 := sq_pos_of_pos hν
    have hmul_ν : (1 - 2 * p) * β * ν ^ 2 ≤ 2 * β ^ 2 := (le_div_iff₀ hν2_pos).mp hmgf
    have hden_ne : 1 - 2 * p ≠ 0 := fun h0 ↦ hne (by linarith)
    have hprod_pos : 0 < (1 - 2 * p) * β := by
      have hks := kearnsSaulRatio_pos hp
      rw [kearnsSaulRatio_of_ne_one_half hne] at hks
      have heq : (1 - 2 * p) * β = (1 - 2 * p) ^ 2 * (β / (1 - 2 * p)) := by
        field_simp [hden_ne]
      rw [heq]
      exact mul_pos (sq_pos_of_ne_zero hden_ne) hks
    rw [kearnsSaulRatio_of_ne_one_half hne]
    have htarget : 2 * β ^ 2 = (1 - 2 * p) * β * (2 * (β / (1 - 2 * p))) := by
      field_simp [hden_ne]
    exact le_of_mul_le_mul_left (hmul_ν.trans_eq htarget) hprod_pos

/-- Away from `p = 1 / 2`, a $1$-sub-Gaussian centered two-point law
`p • δ_{(1 - p) * ν} + (1 - p) • δ_{-p * ν}` (`p ∈ (0, 1)`, `0 < ν`) satisfies
`ν ^ 2 ≤ 2 * log ((1 - p) / p) / (1 - 2 * p)`. -/
theorem sq_le_two_mul_log_div_of_twoPoint_hasSubgaussianMGF {p ν : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hne : p ≠ 1 / 2) (hν : 0 < ν)
    (hY : HasSubgaussianMGF id 1
      (ENNReal.ofReal p • Measure.dirac ((1 - p) * ν) +
        ENNReal.ofReal (1 - p) • Measure.dirac (-p * ν))) :
    ν ^ 2 ≤ 2 * Real.log ((1 - p) / p) / (1 - 2 * p) := by
  have h := sq_le_two_mul_kearnsSaulRatio_of_twoPoint_hasSubgaussianMGF hp hν hY
  rwa [kearnsSaulRatio_of_ne_one_half hne, ← mul_div_assoc] at h

/-- First-moment scale bound for a $1$-sub-Gaussian centered two-point law (`p ∈ (0, 1)`, `0 < ν`):
`p * ((1 - p) * ν) ≤ p * (1 - p) * √(2 * kearnsSaulRatio p)`. -/
theorem twoPoint_scale_le_mul_sqrt_two_mul_kearnsSaulRatio {p ν : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hν : 0 < ν)
    (hY : HasSubgaussianMGF id 1
      (ENNReal.ofReal p • Measure.dirac ((1 - p) * ν) +
        ENNReal.ofReal (1 - p) • Measure.dirac (-p * ν))) :
    p * ((1 - p) * ν) ≤ p * (1 - p) * √(2 * kearnsSaulRatio p) := by
  have hν_le : ν ≤ √(2 * kearnsSaulRatio p) :=
    Real.le_sqrt_of_sq_le (sq_le_two_mul_kearnsSaulRatio_of_twoPoint_hasSubgaussianMGF hp hν hY)
  have hp1p : 0 ≤ p * (1 - p) := mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le)
  calc p * ((1 - p) * ν) = p * (1 - p) * ν := by ring
    _ ≤ p * (1 - p) * √(2 * kearnsSaulRatio p) := mul_le_mul_of_nonneg_left hν_le hp1p

/-- Gaussian isoperimetric scale bound for a $1$-sub-Gaussian centered two-point law
(`p ∈ (0, 1)`, `0 < ν`): `p * ((1 - p) * ν) ≤ √(π / 2) * gaussianIsoperimetric p`. -/
theorem twoPoint_scale_le_sqrt_pi_div_two_mul_gaussianIsoperimetric {p ν : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hν : 0 < ν)
    (hY : HasSubgaussianMGF id 1
      (ENNReal.ofReal p • Measure.dirac ((1 - p) * ν) +
        ENNReal.ofReal (1 - p) • Measure.dirac (-p * ν))) :
    p * ((1 - p) * ν) ≤ √(Real.pi / 2) * gaussianIsoperimetric p :=
  (twoPoint_scale_le_mul_sqrt_two_mul_kearnsSaulRatio hp hν hY).trans
    (sqrt_two_mul_isoperimetric_bound (Ioo_subset_Icc_self hp))

/-- Below the lower atom (`t ≤ -p * ν`), the stop-loss of
`p • δ_{(1 - p) * ν} + (1 - p) • δ_{-p * ν}` (`p ∈ (0, 1)`, `0 ≤ ν`) equals `-t`. -/
theorem stopLoss_twoPoint_of_le {p ν t : ℝ} (hp : p ∈ Set.Ioo 0 1) (hν : 0 ≤ ν)
    (ht : t ≤ -p * ν) :
    stopLoss id
      (ENNReal.ofReal p • Measure.dirac ((1 - p) * ν) +
        ENNReal.ofReal (1 - p) • Measure.dirac (-p * ν)) t = -t := by
  have hord : -p * ν ≤ (1 - p) * ν := by nlinarith [hp.1, hp.2]
  rw [stopLoss_apply, integral_twoPoint hp.1.le hp.2.le]
  simp only [id_eq]
  rw [max_eq_left (sub_nonneg.mpr (ht.trans hord)), max_eq_left (sub_nonneg.mpr ht)]
  ring

/-- Between the two atoms (`t ∈ [-p * ν, (1 - p) * ν]`), the stop-loss of
`p • δ_{(1 - p) * ν} + (1 - p) • δ_{-p * ν}` (`p ∈ (0, 1)`) equals `p * ((1 - p) * ν - t)`. -/
theorem stopLoss_twoPoint_of_mem_Icc {p ν t : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (ht : t ∈ Set.Icc (-p * ν) ((1 - p) * ν)) :
    stopLoss id
      (ENNReal.ofReal p • Measure.dirac ((1 - p) * ν) +
        ENNReal.ofReal (1 - p) • Measure.dirac (-p * ν)) t = p * ((1 - p) * ν - t) := by
  rw [stopLoss_apply, integral_twoPoint hp.1.le hp.2.le]
  simp only [id_eq]
  rw [max_eq_left (sub_nonneg.mpr ht.2), max_eq_right (sub_nonpos.mpr ht.1), mul_zero, add_zero]

/-- Above the upper atom (`(1 - p) * ν ≤ t`), the stop-loss of
`p • δ_{(1 - p) * ν} + (1 - p) • δ_{-p * ν}` (`p ∈ (0, 1)`, `0 ≤ ν`) vanishes. -/
theorem stopLoss_twoPoint_of_ge {p ν t : ℝ} (hp : p ∈ Set.Ioo 0 1) (hν : 0 ≤ ν)
    (ht : (1 - p) * ν ≤ t) :
    stopLoss id
      (ENNReal.ofReal p • Measure.dirac ((1 - p) * ν) +
        ENNReal.ofReal (1 - p) • Measure.dirac (-p * ν)) t = 0 := by
  have hord : -p * ν ≤ (1 - p) * ν := by nlinarith [hp.1, hp.2]
  rw [stopLoss_apply, integral_twoPoint hp.1.le hp.2.le]
  simp only [id_eq]
  rw [max_eq_right (sub_nonpos.mpr ht), max_eq_right (sub_nonpos.mpr (hord.trans ht))]
  ring

/-- Unified maximum formula for the stop-loss of the centered two-point law
`p • δ_{(1 - p) * ν} + (1 - p) • δ_{-p * ν}` (`p ∈ (0, 1)`, `0 ≤ ν`) at any threshold `t : ℝ`. -/
theorem stopLoss_twoPoint_eq_max {p ν : ℝ} (hp : p ∈ Set.Ioo 0 1) (hν : 0 ≤ ν) (t : ℝ) :
    stopLoss id
      (ENNReal.ofReal p • Measure.dirac ((1 - p) * ν) +
        ENNReal.ofReal (1 - p) • Measure.dirac (-p * ν)) t =
      max (-t) (max (p * ((1 - p) * ν - t)) 0) := by
  have hneg_le : -p * ν ≤ 0 := by nlinarith [hp.1]
  have hpos_ge : 0 ≤ (1 - p) * ν := by nlinarith [hp.2]
  rcases le_total t (-p * ν) with ht_low | ht_mid
  · rw [stopLoss_twoPoint_of_le hp hν ht_low]
    have h1 : p * ((1 - p) * ν - t) ≤ -t := by
      have hdiff : (-t) - p * ((1 - p) * ν - t) = (1 - p) * (-p * ν - t) := by ring
      linarith [mul_nonneg (sub_nonneg.mpr hp.2.le) (sub_nonneg.mpr ht_low)]
    have h2 : 0 ≤ -t := by linarith
    exact (max_eq_left (max_le h1 h2)).symm
  · rcases le_total t ((1 - p) * ν) with ht_up | ht_high
    · rw [stopLoss_twoPoint_of_mem_Icc hp ⟨ht_mid, ht_up⟩]
      have h0 : 0 ≤ p * ((1 - p) * ν - t) :=
        mul_nonneg hp.1.le (sub_nonneg.mpr ht_up)
      have hnt : -t ≤ p * ((1 - p) * ν - t) := by
        have hdiff : p * ((1 - p) * ν - t) - (-t) = (1 - p) * (t - (-p * ν)) := by ring
        linarith [mul_nonneg (sub_nonneg.mpr hp.2.le) (sub_nonneg.mpr ht_mid)]
      rw [max_eq_left h0, max_eq_right hnt]
    · rw [stopLoss_twoPoint_of_ge hp hν ht_high]
      have h0 : p * ((1 - p) * ν - t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hp.1.le (sub_nonpos.mpr ht_high)
      have hnt : -t ≤ 0 := by linarith
      rw [max_eq_right h0, max_eq_right hnt]

end CenteredTwoPoint

/-! ### 2. One-dimensional stop-loss dominance and upper bound `cmgf ≤ √(π / 2)` -/

section UpperBound

/-- Gaussian isoperimetric tangent lower bound for the scaled standard Gaussian stop-loss function:
for `0 < b`, `p ∈ [0, 1]`, and `t : ℝ`,
`b * gaussianIsoperimetric p - p * t ≤ stopLoss (fun y ↦ b * y) (gaussianReal 0 1) t`. -/
theorem mul_gaussianIsoperimetric_sub_mul_le_stopLoss_mul_gaussianReal {b p : ℝ} (hb : 0 < b)
    (hp : p ∈ Set.Icc 0 1) (t : ℝ) :
    b * gaussianIsoperimetric p - p * t ≤ stopLoss (fun y ↦ b * y) (gaussianReal 0 1) t := by
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · rw [gaussianIsoperimetric_zero, mul_zero, zero_mul, sub_zero]
    exact stopLoss_nonneg _ _ t
  rcases eq_or_lt_of_le hp.2 with rfl | hp1
  · rw [gaussianIsoperimetric_one, mul_zero, one_mul, zero_sub]
    exact neg_le_stopLoss_mul_gaussianReal b t
  · rw [gaussianIsoperimetric_of_mem_Ioo ⟨hp0, hp1⟩, stdNormalQuantile_eq_quantile]
    exact mul_gaussianPDFReal_quantile_sub_mul_le_stopLoss_mul_gaussianReal hb ⟨hp0, hp1⟩ t

/-- Pointwise lower bound on `stopLoss (fun x ↦ √(π / 2) * x) (gaussianReal 0 1) t` dominating all
three branches of a $1$-sub-Gaussian centered two-point stop-loss (`p ∈ (0, 1)`, `0 < ν`). -/
theorem max_le_stopLoss_sqrt_pi_div_two_mul_gaussianReal_of_twoPoint {p ν : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hν : 0 < ν)
    (hY : HasSubgaussianMGF id 1
      (ENNReal.ofReal p • Measure.dirac ((1 - p) * ν) +
        ENNReal.ofReal (1 - p) • Measure.dirac (-p * ν))) (t : ℝ) :
    max (-t) (max (p * ((1 - p) * ν - t)) 0) ≤
      stopLoss (fun x ↦ √(Real.pi / 2) * x) (gaussianReal 0 1) t := by
  have hb : 0 < √(Real.pi / 2) := Real.sqrt_pos.mpr (div_pos Real.pi_pos zero_lt_two)
  refine max_le (neg_le_stopLoss_mul_gaussianReal _ t) (max_le ?_ (stopLoss_nonneg _ _ t))
  have hscale := twoPoint_scale_le_sqrt_pi_div_two_mul_gaussianIsoperimetric hp hν hY
  have htan := mul_gaussianIsoperimetric_sub_mul_le_stopLoss_mul_gaussianReal hb
    (Ioo_subset_Icc_self hp) t
  linarith

/-- Boundary case `P.real {ω | t < X ω} = 0`: when `X ≤ t` almost surely on a finite measure space,
`stopLoss X P t = 0`. -/
theorem stopLoss_eq_zero_of_measureReal_gt_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} {t : ℝ} (hp : P.real {ω | t < X ω} = 0) :
    stopLoss X P t = 0 := by
  have hP0 : P {ω | t < X ω} = 0 := (measureReal_eq_zero_iff (μ := P) (s := {ω | t < X ω})).mp hp
  rw [stopLoss_apply]
  refine integral_eq_zero_of_ae (ae_iff.mpr ?_)
  refine measure_mono_null (fun ω hω ↦ ?_) hP0
  by_contra hle
  exact hω (max_eq_right (sub_nonpos.mpr (not_lt.mp hle)))

/-- Boundary case `P.real {ω | t < X ω} = 1`: when `X > t` almost surely for a $1$-sub-Gaussian
random variable on a probability space, `stopLoss X P t = -t`. -/
theorem stopLoss_eq_neg_of_measureReal_gt_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : HasSubgaussianMGF X 1 P) {t : ℝ}
    (hp : P.real {ω | t < X ω} = 1) :
    stopLoss X P t = -t := by
  have hnull : NullMeasurableSet {ω | t < X ω} P := hX.aemeasurable.nullMeasurable measurableSet_Ioi
  have hcompl : {ω | t < X ω}ᶜ = {ω | X ω ≤ t} := by ext ω; simp [not_lt]
  have hlow_real : P.real {ω | X ω ≤ t} = 0 := by
    rw [← hcompl, probReal_compl_eq_one_sub₀ hnull, hp, sub_self]
  have hP_low : P {ω | X ω ≤ t} = 0 :=
    (measureReal_eq_zero_iff (μ := P) (s := {ω | X ω ≤ t})).mp hlow_real
  have hae : (fun ω ↦ max (X ω - t) 0) =ᵐ[P] fun ω ↦ X ω - t := by
    refine ae_iff.mpr (measure_mono_null (fun ω hω ↦ ?_) hP_low)
    by_contra hgt
    exact hω (max_eq_left (sub_nonneg.mpr (not_le.mp hgt).le))
  rw [stopLoss_apply, integral_congr_ae hae, integral_sub hX.integrable (integrable_const t),
    integral_eq_zero_of_hasSubgaussianMGF_one hX, integral_const, probReal_univ, one_smul, zero_sub]

/-- Sharp one-dimensional stop-loss dominance: for any $1$-sub-Gaussian real random variable `X` on
a probability space `(Ω, P)` and any threshold `t : ℝ`,
`stopLoss X P t ≤ stopLoss (fun x ↦ √(π / 2) * x) (gaussianReal 0 1) t`. -/
theorem stopLoss_le_stopLoss_sqrt_pi_div_two_mul_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : HasSubgaussianMGF X 1 P)
    (t : ℝ) :
    stopLoss X P t ≤ stopLoss (fun x ↦ √(Real.pi / 2) * x) (gaussianReal 0 1) t := by
  set p := P.real {ω | t < X ω}
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := by
    simpa only [probReal_univ] using
      measureReal_mono (Set.subset_univ {ω | t < X ω}) (measure_ne_top P Set.univ)
  rcases eq_or_lt_of_le hp0 with hp_zero | hp_pos
  · rw [stopLoss_eq_zero_of_measureReal_gt_eq_zero hp_zero.symm]
    exact stopLoss_nonneg _ _ t
  rcases eq_or_lt_of_le hp1 with hp_one | hp_lt
  · rw [stopLoss_eq_neg_of_measureReal_gt_eq_one hX hp_one]
    exact neg_le_stopLoss_mul_gaussianReal _ t
  · have hp_mem : p ∈ Set.Ioo 0 1 := ⟨hp_pos, hp_lt⟩
    set ν := upperTailCondMean X P t / (1 - p)
    have hν_pos : 0 < ν := div_pos (upperTailCondMean_pos hX hp_pos hp_lt) (sub_pos.mpr hp_lt)
    have hlaw_eq : thresholdTwoPointLaw X P t =
        ENNReal.ofReal p • Measure.dirac ((1 - p) * ν) +
          ENNReal.ofReal (1 - p) • Measure.dirac (-p * ν) :=
      thresholdTwoPointLaw_eq_centeredTwoPoint hX hp_mem
    have hsub : HasSubgaussianMGF id 1
        (ENNReal.ofReal p • Measure.dirac ((1 - p) * ν) +
          ENNReal.ofReal (1 - p) • Measure.dirac (-p * ν)) :=
      hlaw_eq ▸ hasSubgaussianMGF_thresholdTwoPointLaw hX t
    rw [← stopLoss_thresholdTwoPointLaw hX t, hlaw_eq, stopLoss_twoPoint_eq_max hp_mem hν_pos.le t]
    exact max_le_stopLoss_sqrt_pi_div_two_mul_gaussianReal_of_twoPoint hp_mem hν_pos hsub t

private lemma integrable_id_stdGaussianReal : Integrable (id : ℝ → ℝ) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl

/-- Measure-level sharp one-dimensional sub-Gaussian convex comparison: every $1$-sub-Gaussian Borel
probability measure `μ` on `ℝ` is dominated in convex order by the pushforward of `gaussianReal 0 1`
under multiplication by `√(π / 2)`. -/
theorem isConvexOrderLe_sqrt_pi_div_two_mul_gaussianReal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : HasSubgaussianMGF id 1 μ) :
    IsConvexOrderLe μ ((gaussianReal 0 1).map (fun x ↦ √(Real.pi / 2) * x)) := by
  let b : ℝ := √(Real.pi / 2)
  have hm : Measurable (fun x : ℝ ↦ b * x) := measurable_const_mul b
  have hprob_map : IsProbabilityMeasure ((gaussianReal 0 1).map (fun x ↦ b * x)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hid_map : Integrable id ((gaussianReal 0 1).map (fun x ↦ b * x)) :=
    (integrable_map_measure continuous_id.aestronglyMeasurable hm.aemeasurable).mpr
      (integrable_id_stdGaussianReal.const_mul b)
  rw [isConvexOrderLe_iff_integral_eq_and_callPriceMeasure_le hμ.integrable hid_map]
  refine ⟨?_, fun t ↦ ?_⟩
  · have h0 : ∫ x, x ∂μ = 0 := integral_eq_zero_of_hasSubgaussianMGF_one hμ
    rw [h0, integral_map hm.aemeasurable continuous_id'.aestronglyMeasurable,
      integral_const_mul, integral_id_gaussianReal, mul_zero]
  · have hleft : callPriceMeasure μ t = stopLoss id μ t := by
      simpa only [Measure.map_id] using (stopLoss_eq_callPriceMeasure_map aemeasurable_id t).symm
    have hright : callPriceMeasure ((gaussianReal 0 1).map (fun x ↦ b * x)) t =
        stopLoss (fun x ↦ b * x) (gaussianReal 0 1) t :=
      (stopLoss_eq_callPriceMeasure_map hm.aemeasurable t).symm
    rw [hleft, hright]
    exact stopLoss_le_stopLoss_sqrt_pi_div_two_mul_gaussianReal hμ t

/-- The constant `√(π / 2)` belongs to `subgaussianComparisonSet1D`. -/
theorem sqrt_pi_div_two_mem_subgaussianComparisonSet1D :
    √(Real.pi / 2) ∈ subgaussianComparisonSet1D :=
  mem_subgaussianComparisonSet1D_iff.mpr
    ⟨Real.sqrt_pos.mpr (div_pos Real.pi_pos zero_lt_two),
      fun μ hprob hμ ↦ @isConvexOrderLe_sqrt_pi_div_two_mul_gaussianReal μ hprob hμ⟩

/-- `subgaussianComparisonSet1D` is nonempty. -/
theorem subgaussianComparisonSet1D_nonempty : subgaussianComparisonSet1D.Nonempty :=
  ⟨√(Real.pi / 2), sqrt_pi_div_two_mem_subgaussianComparisonSet1D⟩

/-- Upper bound `cmgf ≤ √(π / 2)` on the one-dimensional sub-Gaussian comparison constant. -/
theorem cmgf_le_sqrt_pi_div_two : cmgf ≤ √(Real.pi / 2) := by
  rw [cmgf_def]
  exact csInf_le bddBelow_subgaussianComparisonSet1D sqrt_pi_div_two_mem_subgaussianComparisonSet1D

/-- Random-variable sharp one-dimensional sub-Gaussian convex comparison: if `X` is $1$-sub-Gaussian
on a probability space `(Ω, P)` and `G` has law `gaussianReal 0 1` under `Q`, then `X` is dominated
in convex order by `ω' ↦ √(π / 2) * G ω'`. -/
theorem isRVConvexOrderLe_sqrt_pi_div_two_mul_of_hasSubgaussianMGF_one {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {G : Ω' → ℝ}
    (hX : HasSubgaussianMGF X 1 P) (hG : HasLaw G (gaussianReal 0 1) Q) :
    IsRVConvexOrderLe X P (fun ω' ↦ √(Real.pi / 2) * G ω') Q :=
  (mem_subgaussianComparisonSet1D_iff_forall_rv.mp
    sqrt_pi_div_two_mem_subgaussianComparisonSet1D).2 P Q X G hX hG

/-- Identity `√(π / 2) = (∫ x, |x| ∂gaussianReal 0 1)⁻¹` expressing the optimal comparison constant
as the reciprocal first absolute moment of a standard normal random variable. -/
theorem sqrt_pi_div_two_eq_inv_integral_abs_stdGaussianReal :
    √(Real.pi / 2) = (∫ x, |x| ∂gaussianReal 0 1)⁻¹ := by
  rw [integral_abs_stdGaussianReal, ← Real.sqrt_inv, inv_div]

/-- Random-variable convex-order dominance by `G / 𝔼[|G|]`: any $1$-sub-Gaussian real random
variable `X` on a probability space `(Ω, P)` is dominated in convex order by
`ω' ↦ G ω' / ∫ ω'', |G ω''| ∂Q` whenever `HasLaw G (gaussianReal 0 1) Q`. -/
theorem isRVConvexOrderLe_div_integral_abs_of_hasSubgaussianMGF_one {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {G : Ω' → ℝ}
    (hX : HasSubgaussianMGF X 1 P) (hG : HasLaw G (gaussianReal 0 1) Q) :
    IsRVConvexOrderLe X P (fun ω' ↦ G ω' / ∫ ω'', |G ω''| ∂Q) Q := by
  have hint_G : ∫ ω'', |G ω''| ∂Q = ∫ z, |z| ∂gaussianReal 0 1 := by
    rw [← hG.map_eq, integral_map hG.aemeasurable continuous_abs.aestronglyMeasurable]
  have hfun : (fun ω' ↦ G ω' / ∫ ω'', |G ω''| ∂Q) = fun ω' ↦ √(Real.pi / 2) * G ω' := by
    ext ω'
    rw [hint_G, div_eq_inv_mul, ← sqrt_pi_div_two_eq_inv_integral_abs_stdGaussianReal]
  rw [hfun]
  exact isRVConvexOrderLe_sqrt_pi_div_two_mul_of_hasSubgaussianMGF_one hX hG

/-- Pushforward-law formulation of convex dominance by `G / 𝔼[|G|]`: if `X` is $1$-sub-Gaussian on
`(Ω, P)` and `HasLaw G (gaussianReal 0 1) Q`, then `X` is dominated in convex order by
`ω' ↦ G ω' / ∫ z, |z| ∂Q.map G`. -/
theorem isRVConvexOrderLe_div_integral_abs_map_of_hasSubgaussianMGF_one {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {G : Ω' → ℝ}
    (hX : HasSubgaussianMGF X 1 P) (hG : HasLaw G (gaussianReal 0 1) Q) :
    IsRVConvexOrderLe X P (fun ω' ↦ G ω' / ∫ z, |z| ∂Q.map G) Q := by
  have hfun : (fun ω' ↦ G ω' / ∫ z, |z| ∂Q.map G) = fun ω' ↦ √(Real.pi / 2) * G ω' := by
    ext ω'
    rw [hG.map_eq, div_eq_inv_mul, ← sqrt_pi_div_two_eq_inv_integral_abs_stdGaussianReal]
  rw [hfun]
  exact isRVConvexOrderLe_sqrt_pi_div_two_mul_of_hasSubgaussianMGF_one hX hG

/-- Direct moment-generating-function dominance formulation: if `X` on `(Ω, P)` has integrable
exponential moments and its MGF is pointwise bounded by the MGF of `G` with
`HasLaw G (gaussianReal 0 1) Q`, then `X` is dominated in convex order by `G / 𝔼[|G|]`. -/
theorem isRVConvexOrderLe_div_integral_abs_of_mgf_le {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {G : Ω' → ℝ}
    (hX_int : ∀ r : ℝ, Integrable (fun ω ↦ Real.exp (r * X ω)) P)
    (hG : HasLaw G (gaussianReal 0 1) Q) (hmgf : ∀ r : ℝ, mgf X P r ≤ mgf G Q r) :
    IsRVConvexOrderLe X P (fun ω' ↦ G ω' / ∫ ω'', |G ω''| ∂Q) Q := by
  have hX : HasSubgaussianMGF X 1 P :=
    ⟨hX_int, fun r ↦ (hmgf r).trans_eq (by simpa using mgf_gaussianReal hG r)⟩
  exact isRVConvexOrderLe_div_integral_abs_of_hasSubgaussianMGF_one hX hG

end UpperBound

/-! ### 3. Rademacher sharpness witness and exact comparison constant `cmgf = √(π / 2)` -/

section RademacherSharpness

/-- The Rademacher distribution `TauCeti.Probability.rademacherMeasure` on `{-1, 1}` is
$1$-sub-Gaussian in the moment-generating-function sense (`cosh λ ≤ exp (λ ^ 2 / 2)`). -/
theorem hasSubgaussianMGF_one_rademacher :
    HasSubgaussianMGF id 1 TauCeti.Probability.rademacherMeasure where
  integrable_exp_mul := TauCeti.Probability.integrable_exp_mul_id_rademacherMeasure
  mgf_le t := by
    rw [TauCeti.Probability.mgf_id_rademacherMeasure, NNReal.coe_one, one_mul]
    exact Real.cosh_le_exp_half_sq t

/-- First absolute moment `∫ x, |x| ∂rademacherMeasure = 1` of the Rademacher law. -/
theorem integral_abs_rademacher_eq_one :
    ∫ x, |x| ∂TauCeti.Probability.rademacherMeasure = 1 := by
  rw [TauCeti.Probability.integral_rademacherMeasure]
  norm_num

private lemma integrable_abs_map_mul_stdGaussianReal (c : ℝ) :
    Integrable (fun y : ℝ ↦ |y|) ((gaussianReal 0 1).map (fun x ↦ c * x)) := by
  have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const_mul c
  rw [integrable_map_measure continuous_abs.aestronglyMeasurable hm.aemeasurable]
  have heq : (fun x : ℝ ↦ |c * x|) = fun x ↦ |c| * |x| := funext fun x ↦ abs_mul c x
  change Integrable (fun x : ℝ ↦ |c * x|) (gaussianReal 0 1)
  rw [heq]
  exact (TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul |c|

private lemma integral_abs_map_mul_stdGaussianReal (c : ℝ) :
    ∫ y, |y| ∂(gaussianReal 0 1).map (fun x ↦ c * x) = |c| * √(2 / Real.pi) := by
  have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const_mul c
  rw [integral_map hm.aemeasurable continuous_abs.aestronglyMeasurable]
  simp_rw [abs_mul]
  rw [integral_const_mul, integral_abs_stdGaussianReal]

/-- Sharpness saturation identity: `fun x ↦ |x|` has equal expectation `1` under
`TauCeti.Probability.rademacherMeasure` and under `(gaussianReal 0 1).map (fun x ↦ √(π / 2) * x)`.
-/
theorem integral_abs_rademacher_eq_integral_abs_sqrt_pi_div_two_gaussianReal :
    ∫ x, |x| ∂TauCeti.Probability.rademacherMeasure =
      ∫ y, |y| ∂(gaussianReal 0 1).map (fun x ↦ √(Real.pi / 2) * x) := by
  have hc : 0 ≤ √(Real.pi / 2) := Real.sqrt_nonneg _
  rw [integral_abs_rademacher_eq_one, integral_abs_map_mul_stdGaussianReal, abs_of_nonneg hc,
    ← Real.sqrt_mul (div_nonneg Real.pi_pos.le zero_le_two),
    show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp [Real.pi_pos.ne'], Real.sqrt_one]

/-- Random-variable sharpness witness: if `X` has the Rademacher law under `P` and `G` has the
standard Gaussian law under `Q`, then `∫ ω, |X ω| ∂P = ∫ ω', |G ω' / ∫ ω'', |G ω''| ∂Q| ∂Q`. -/
theorem integral_abs_eq_of_hasLaw_rademacher_stdGaussianReal {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {X : Ω → ℝ} {G : Ω' → ℝ}
    (hX : HasLaw X TauCeti.Probability.rademacherMeasure P)
    (hG : HasLaw G (gaussianReal 0 1) Q) :
    ∫ ω, |X ω| ∂P = ∫ ω', |G ω' / ∫ ω'', |G ω''| ∂Q| ∂Q := by
  have hint_X : ∫ ω, |X ω| ∂P = 1 := by
    rw [← integral_abs_rademacher_eq_one, ← hX.map_eq,
      integral_map hX.aemeasurable continuous_abs.aestronglyMeasurable]
  have hint_G : ∫ ω'', |G ω''| ∂Q = ∫ z, |z| ∂gaussianReal 0 1 := by
    rw [← hG.map_eq, integral_map hG.aemeasurable continuous_abs.aestronglyMeasurable]
  have hpos : 0 < ∫ z, |z| ∂gaussianReal 0 1 := by
    rw [integral_abs_stdGaussianReal]; positivity
  have hint_rhs : ∫ ω', |G ω' / ∫ ω'', |G ω''| ∂Q| ∂Q = 1 := by
    rw [hint_G]
    simp_rw [abs_div, abs_of_pos hpos, div_eq_mul_inv]
    rw [integral_mul_const, hint_G, mul_inv_cancel₀ hpos.ne']
  rw [hint_X, hint_rhs]

/-- Lower bound on every admissible comparison constant: any `c ∈ subgaussianComparisonSet1D`
satisfies `√(π / 2) ≤ c`, proved by testing convex order on `TauCeti.Probability.rademacherMeasure`
against `fun x ↦ |x|`. -/
theorem sqrt_pi_div_two_le_of_mem_subgaussianComparisonSet1D {c : ℝ}
    (hc : c ∈ subgaussianComparisonSet1D) : √(Real.pi / 2) ≤ c := by
  obtain ⟨hc_pos, hc_dom⟩ := mem_subgaussianComparisonSet1D_iff.mp hc
  have hcx := hc_dom TauCeti.Probability.rademacherMeasure inferInstance
    hasSubgaussianMGF_one_rademacher
  have hconv_abs : ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x|) := by
    simpa only [sub_zero] using convexOn_abs_sub_right 0
  have hle := hcx.integral_le hconv_abs
    (TauCeti.Probability.integrable_rademacherMeasure _)
    (integrable_abs_map_mul_stdGaussianReal c)
  rw [integral_abs_rademacher_eq_one, integral_abs_map_mul_stdGaussianReal,
    abs_of_pos hc_pos] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg (Real.pi / 2))
  have hprod : √(Real.pi / 2) * (c * √(2 / Real.pi)) = c := by
    calc √(Real.pi / 2) * (c * √(2 / Real.pi))
        = c * (√(Real.pi / 2) * √(2 / Real.pi)) := by ring
      _ = c * √(Real.pi / 2 * (2 / Real.pi)) := by
          rw [← Real.sqrt_mul (div_nonneg Real.pi_pos.le zero_le_two)]
      _ = c := by
          rw [show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp [Real.pi_pos.ne'], Real.sqrt_one,
            mul_one]
  linarith

/-- Lower bound `√(π / 2) ≤ cmgf` on the one-dimensional sub-Gaussian comparison constant. -/
theorem sqrt_pi_div_two_le_cmgf : √(Real.pi / 2) ≤ cmgf := by
  rw [cmgf_def]
  exact le_csInf subgaussianComparisonSet1D_nonempty fun _ hc ↦
    sqrt_pi_div_two_le_of_mem_subgaussianComparisonSet1D hc

/-- Exact value of the sharp one-dimensional sub-Gaussian convex-order comparison constant:
`cmgf = √(π / 2)`. -/
theorem cmgf_eq_sqrt_pi_div_two : cmgf = √(Real.pi / 2) :=
  le_antisymm cmgf_le_sqrt_pi_div_two sqrt_pi_div_two_le_cmgf

/-- `√(π / 2)` is the least element of `subgaussianComparisonSet1D` (not merely its infimum). -/
theorem isLeast_subgaussianComparisonSet1D : IsLeast subgaussianComparisonSet1D √(Real.pi / 2) :=
  ⟨sqrt_pi_div_two_mem_subgaussianComparisonSet1D,
    fun _ hc ↦ sqrt_pi_div_two_le_of_mem_subgaussianComparisonSet1D hc⟩

/-- Reciprocal first-absolute-moment characterization of the sharp comparison constant:
`cmgf = (∫ x, |x| ∂gaussianReal 0 1)⁻¹`. -/
theorem cmgf_eq_inv_integral_abs_stdGaussianReal :
    cmgf = (∫ x, |x| ∂gaussianReal 0 1)⁻¹ := by
  rw [cmgf_eq_sqrt_pi_div_two, sqrt_pi_div_two_eq_inv_integral_abs_stdGaussianReal]

/-- In dimension `1`, the multivariate sub-Gaussian comparison constant evaluates to
`cmgfDim 1 = √(π / 2)`. -/
theorem cmgfDim_one_eq_sqrt_pi_div_two : cmgfDim 1 = √(Real.pi / 2) := by
  rw [cmgfDim_one, cmgf_eq_sqrt_pi_div_two]

end RademacherSharpness

end Papers.arxiv_2604_26819
