module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Erickson, Mikael Johansson,
   "Clipping Makes Distributed and Federated Asynchronous SGD Robust to Stragglers",
   arXiv:2606.13287 (v1), https://arxiv.org/abs/2606.13287. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.SubWeibullBernstein
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Sub-Weibull Random Variables, Characterizations, Quantile Bounds, and Freedman's Inequality

This module formalizes the probabilistic foundations of `arXiv:2606.13287v1`:

1. **Orlicz sub-Weibull random variables**: `Papers.arxiv_2606_13287.IsSubWeibull` models
   $X \sim \mathrm{subW}(\theta, \sigma)$ via $\mathbb{E}[\exp((|X|/\sigma)^{1/\theta})] \le 2$
   with $\theta > 0$ and $\sigma > 0$, together with scale monotonicity, scalar-multiplication
   closure, automatic a.e.-measurability of $|X|$, and the Markov bridge to
   `ProbabilityTheory.HasSubWeibullTail X μ 2 σ (1 / θ)`.
2. **Sub-Weibull quantile, union, and second-moment bounds**: high-probability quantile bounds
   $\mathbb{P}(|X| \le \sigma \log^\theta(2/\delta)) \ge 1 - \delta$, finite-horizon union bounds
   $\mathbb{P}(\forall t < T,\, |X_t| \le \sigma \log^\theta(4T/\delta)) \ge 1 - \delta/2$, and
   second-moment bounds $\mathbb{E}[X^2] \le 2 \Gamma(2\theta + 1) \sigma^2$.
3. **Equivalent sub-Weibull characterizations and counterexample**: the four equivalent
   tail, moment, MGF, and Orlicz characterizations (`HasSubWeibullTailChar`,
   `HasSubWeibullMomentChar`, `HasSubWeibullMGFChar`, `HasSubWeibullOrliczChar`), their full cycle
   of equivalences with $K_1 = K_4$, and the counterexample `not_literal_thm_a1_ii_weibullMeasure`
   showing that the literal printed exponent $K_2^{1/q}$ in item (ii) fails on the exponential
   distribution $\mathrm{Weibull}(1, 2e)$.
4. **Conditional sub-Weibull noise**: `Papers.arxiv_2606_13287.IsCondSubWeibull` and its bridges
   to `ProbabilityTheory.HasCondSubWeibullTail`, conditional tail indicator bounds, and conditional
   second-moment bounds.
5. **Freedman's inequality**: the quadratic exponential inequality $\exp(u) \le 1 + u + u^2$ for
   $u \le 1$, the exponential supermartingale expectation bound, and the high-probability martingale
   difference concentration inequality.

## Main declarations

* `Papers.arxiv_2606_13287.IsSubWeibull`: Orlicz sub-Weibull predicate
  $\mathbb{E}[\exp((|X|/\sigma)^{1/\theta})] \le 2$.
* `Papers.arxiv_2606_13287.IsSubWeibull.hasSubWeibullTail`: bridge from `IsSubWeibull X μ θ σ`
  to `ProbabilityTheory.HasSubWeibullTail X μ 2 σ (1 / θ)`.
* `Papers.arxiv_2606_13287.IsSubWeibull.measureReal_abs_le_ge_one_sub`,
  `Papers.arxiv_2606_13287.IsSubWeibull.measureReal_forall_lt_abs_le_ge_one_sub_half`,
  `Papers.arxiv_2606_13287.IsSubWeibull.integral_sq_le`: sub-Weibull quantile, finite-horizon
  union, and second-moment bounds.
* `Papers.arxiv_2606_13287.HasSubWeibullTailChar`,
  `Papers.arxiv_2606_13287.HasSubWeibullMomentChar`,
  `Papers.arxiv_2606_13287.HasSubWeibullMGFChar`,
  `Papers.arxiv_2606_13287.HasSubWeibullOrliczChar`: the four equivalent sub-Weibull
  characterizations and their equivalence cycle.
* `Papers.arxiv_2606_13287.not_literal_thm_a1_ii_weibullMeasure`: counterexample to the literal
  $K_2^{1/q}$ factor in item (ii) of the sub-Weibull characterization theorem.
* `Papers.arxiv_2606_13287.IsCondSubWeibull`: conditional Orlicz sub-Weibull predicate and
  conditional tail/second-moment bridges.
* `Papers.arxiv_2606_13287.freedman_inequality`,
  `Papers.arxiv_2606_13287.freedman_inequality_tail`: Freedman's martingale difference
  concentration inequality.

## Source correspondence

* Definition 3.1 (`main.tex:428-436`): `IsSubWeibull`, `isSubWeibull_def`, `isSubWeibull_iff`,
  `IsSubWeibull.hasSubWeibullTail`.
* Theorem A.1 (`main.tex:967-990`): `HasSubWeibullTailChar`, `HasSubWeibullMomentChar`,
  `HasSubWeibullMGFChar`, `HasSubWeibullOrliczChar`, `hasSubWeibullTailChar_of_isSubWeibull`,
  `hasSubWeibullMGFChar_of_isSubWeibull`, `hasSubWeibullOrliczChar_iff_hasSubWeibullMGFChar`,
  `hasSubWeibullTailChar_iff_hasSubWeibullMomentChar`,
  `hasSubWeibullTailChar_iff_hasSubWeibullOrliczChar`, `subWeibull_characterizations_tfae`,
  `subWeibull_characterizations_constant_ratios`, `not_literal_thm_a1_ii_weibullMeasure`.
* Lemma A.2 (`main.tex:992-999`): `IsSubWeibull.measureReal_abs_gt_le`,
  `IsSubWeibull.measureReal_abs_le_ge_one_sub`,
  `IsSubWeibull.measureReal_forall_lt_abs_le_ge_one_sub_half`, `IsSubWeibull.integral_sq_le`.
* Lemma A.5 (`main.tex:1019-1027`): `exp_le_one_add_add_sq_of_le_one`, `freedman_inequality`,
  `freedman_inequality_tail`.

## Formalization Notes

* In Theorem A.1(ii) (`main.tex:975`, `arXiv:2606.13287v1`), the moment growth condition is printed
  as $\mathbb{E}[|X|^q]^{1/q} \le K_2^{1/q} q^\theta$ for all $q \in (1, \infty)$ instead of
  $\mathbb{E}[|X|^q]^{1/q} \le K_2 q^\theta$. Because $K_2^{1/q} \to 1$ as $q \to \infty$, the
  printed inequality forces the effective scale to be at most $1/e$:
  `not_literal_thm_a1_ii_weibullMeasure` demonstrates on `weibullMeasure 1 (2 * Real.exp 1)` that
  $X = \mathrm{id}$ satisfies (i), (iii), and (iv) with $\theta = 1$, yet no $K_2 > 0$ satisfies
  the literal printed inequality (ii). `HasSubWeibullMomentChar` formalizes the standard linear
  scale bound $K_2 q^\theta$.
* In Theorem A.1(iii) (`main.tex:978-980`), the stretched-exponential MGF inequality is stated
  without restricting $\lambda$ to $0 < \lambda \le (\log 2)^\theta / K_3$ (and with a misplaced
  exponent on the right-hand side); see `not_literal_thm_a1_iii_weibullMeasure` in
  `Papers.arxiv_2606_13287.StragglerRealization` for the formal counterexample showing that
  unrestricted $\lambda > 0$ fails for $\mathrm{Exp}(1) = \mathrm{Weibull}(1, 1)$.
  `HasSubWeibullMGFChar` formalizes the sharp domain
  $0 < \lambda \le (\log 2)^\theta / K_3$, and
  `subWeibull_characterizations_constant_ratios` captures the $\theta$-dependent multiplicative
  constant relationships (including $K_1 = K_4$) stated at `main.tex:987-988`.
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2606_13287

/-! ### 1. Sub-Weibull Random Variables (Definition 3.1) -/

section SubWeibullDef

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Orlicz sub-Weibull random variable $X \sim \mathrm{subW}(\theta, \sigma)$: $\theta > 0$,
$\sigma > 0$, $\exp((|X|/\sigma)^{1/\theta})$ is $\mu$-integrable, and
$\int \exp((|X(\omega)|/\sigma)^{1/\theta})\,d\mu(\omega) \le 2$. -/
@[nolint defsWithUnderscore]
def IsSubWeibull (X : Ω → ℝ) (μ : Measure Ω) (θ σ : ℝ) : Prop :=
  0 < θ ∧ 0 < σ ∧
    Integrable (fun ω ↦ Real.exp ((|X ω| / σ) ^ (1 / θ))) μ ∧
    (∫ ω, Real.exp ((|X ω| / σ) ^ (1 / θ)) ∂μ) ≤ 2

/-- Definitional expansion of `IsSubWeibull`. -/
theorem isSubWeibull_def (X : Ω → ℝ) (μ : Measure Ω) (θ σ : ℝ) :
    IsSubWeibull X μ θ σ ↔
      0 < θ ∧ 0 < σ ∧
        Integrable (fun ω ↦ Real.exp ((|X ω| / σ) ^ (1 / θ))) μ ∧
        (∫ ω, Real.exp ((|X ω| / σ) ^ (1 / θ)) ∂μ) ≤ 2 := by rfl

/-- Characterization of `IsSubWeibull`. -/
theorem isSubWeibull_iff (X : Ω → ℝ) (μ : Measure Ω) (θ σ : ℝ) :
    IsSubWeibull X μ θ σ ↔
      0 < θ ∧ 0 < σ ∧
        Integrable (fun ω ↦ Real.exp ((|X ω| / σ) ^ (1 / θ))) μ ∧
        (∫ ω, Real.exp ((|X ω| / σ) ^ (1 / θ)) ∂μ) ≤ 2 := by rfl

variable {X Y : Ω → ℝ} {μ : Measure Ω} {θ σ σ' : ℝ}

/-- Tail exponent positivity `0 < θ` from `IsSubWeibull X μ θ σ`. -/
theorem IsSubWeibull.theta_pos (h : IsSubWeibull X μ θ σ) : 0 < θ := h.1

/-- Scale parameter positivity `0 < σ` from `IsSubWeibull X μ θ σ`. -/
theorem IsSubWeibull.sigma_pos (h : IsSubWeibull X μ θ σ) : 0 < σ := h.2.1

/-- Reciprocal tail exponent positivity `0 < 1 / θ` from `IsSubWeibull X μ θ σ`. -/
theorem IsSubWeibull.one_div_theta_pos (h : IsSubWeibull X μ θ σ) : 0 < 1 / θ :=
  one_div_pos.mpr h.1

/-- Integrability of `ω ↦ exp ((|X ω| / σ) ^ (1 / θ))` from `IsSubWeibull X μ θ σ`. -/
theorem IsSubWeibull.integrable_exp (h : IsSubWeibull X μ θ σ) :
    Integrable (fun ω ↦ Real.exp ((|X ω| / σ) ^ (1 / θ))) μ := h.2.2.1

/-- The Orlicz expectation bound `∫ exp ((|X ω| / σ) ^ (1 / θ)) ∂μ ≤ 2`. -/
theorem IsSubWeibull.integral_exp_le_two (h : IsSubWeibull X μ θ σ) :
    (∫ ω, Real.exp ((|X ω| / σ) ^ (1 / θ)) ∂μ) ≤ 2 := h.2.2.2

/-- Every sub-Weibull random variable has a.e.-measurable absolute value `|X|`, recovered from
`|X ω| = σ * (log (exp ((|X ω| / σ) ^ (1 / θ)))) ^ θ`. -/
theorem IsSubWeibull.aemeasurable_abs (h : IsSubWeibull X μ θ σ) :
    AEMeasurable (fun ω ↦ |X ω|) μ := by
  have hm : AEMeasurable (fun ω ↦ σ * (Real.log (Real.exp ((|X ω| / σ) ^ (1 / θ)))) ^ θ) μ :=
    ((Real.measurable_log.comp_aemeasurable h.integrable_exp.aemeasurable).pow_const θ).const_mul σ
  refine hm.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [Real.log_exp, ← Real.rpow_mul (div_nonneg (abs_nonneg _) h.sigma_pos.le),
    one_div_mul_cancel h.theta_pos.ne', Real.rpow_one, mul_div_cancel₀ _ h.sigma_pos.ne']

/-- Equivalently, `IsSubWeibull` holds for `|X|` iff it holds for `X`. -/
theorem isSubWeibull_abs_iff :
    IsSubWeibull (fun ω ↦ |X ω|) μ θ σ ↔ IsSubWeibull X μ θ σ := by
  simp only [isSubWeibull_iff, abs_abs]

/-- Almost-everywhere congruence for `IsSubWeibull`. -/
theorem IsSubWeibull.congr (h : IsSubWeibull X μ θ σ) (hXY : X =ᵐ[μ] Y) :
    IsSubWeibull Y μ θ σ := by
  have hexp : (fun ω ↦ Real.exp ((|X ω| / σ) ^ (1 / θ))) =ᵐ[μ]
      fun ω ↦ Real.exp ((|Y ω| / σ) ^ (1 / θ)) :=
    hXY.mono fun ω hω ↦ by dsimp only; rw [hω]
  exact ⟨h.theta_pos, h.sigma_pos, h.integrable_exp.congr hexp,
    (integral_congr_ae hexp.symm).trans_le h.integral_exp_le_two⟩

/-- Monotonicity of `IsSubWeibull` in the scale parameter `σ ≤ σ'`. -/
theorem IsSubWeibull.mono_sigma (h : IsSubWeibull X μ θ σ) (hσ : σ ≤ σ') :
    IsSubWeibull X μ θ σ' := by
  have hσ' : 0 < σ' := h.sigma_pos.trans_le hσ
  have hle (ω : Ω) :
      Real.exp ((|X ω| / σ') ^ (1 / θ)) ≤ Real.exp ((|X ω| / σ) ^ (1 / θ)) := by
    refine Real.exp_le_exp.mpr (Real.rpow_le_rpow (div_nonneg (abs_nonneg _) hσ'.le) ?_
      h.one_div_theta_pos.le)
    exact div_le_div_of_nonneg_left (abs_nonneg _) h.sigma_pos hσ
  have hmeas : AEMeasurable (fun ω ↦ Real.exp ((|X ω| / σ') ^ (1 / θ))) μ :=
    Real.measurable_exp.comp_aemeasurable
      ((h.aemeasurable_abs.div_const σ').pow_const (1 / θ))
  have hint' : Integrable (fun ω ↦ Real.exp ((|X ω| / σ') ^ (1 / θ))) μ :=
    h.integrable_exp.mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hle ω)
  exact ⟨h.theta_pos, hσ', hint',
    (integral_mono hint' h.integrable_exp hle).trans h.integral_exp_le_two⟩

/-- Nonzero scalar multiplication scales the sub-Weibull parameter `σ` by `|a|`. -/
theorem IsSubWeibull.const_mul (h : IsSubWeibull X μ θ σ) {a : ℝ} (ha : a ≠ 0) :
    IsSubWeibull (fun ω ↦ a * X ω) μ θ (|a| * σ) := by
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have heq : (fun ω ↦ Real.exp ((|a * X ω| / (|a| * σ)) ^ (1 / θ))) =
      fun ω ↦ Real.exp ((|X ω| / σ) ^ (1 / θ)) := by
    funext ω
    rw [abs_mul, mul_div_mul_left _ _ ha_pos.ne']
  refine ⟨h.theta_pos, mul_pos ha_pos h.sigma_pos, ?_, ?_⟩
  · rw [heq]; exact h.integrable_exp
  · rw [heq]; exact h.integral_exp_le_two

private lemma mul_measure_ge_le_ofReal_integral {f : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf : Integrable f μ) (c : ℝ) :
    ENNReal.ofReal c * μ {ω | c ≤ f ω} ≤ ENNReal.ofReal (∫ ω, f ω ∂μ) := by
  calc ENNReal.ofReal c * μ {ω | c ≤ f ω}
      ≤ ENNReal.ofReal c * μ {ω | ENNReal.ofReal c ≤ ENNReal.ofReal (f ω)} :=
        mul_le_mul_right (measure_mono fun _ hω ↦ ENNReal.ofReal_le_ofReal hω) _
    _ ≤ ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ :=
        mul_meas_ge_le_lintegral₀ hf.aemeasurable.ennreal_ofReal (ENNReal.ofReal c)
    _ = ENNReal.ofReal (∫ ω, f ω ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hf_nn)).symm

/-- Markov tail bridge: if `IsSubWeibull X μ θ σ`, then `X` satisfies
`ProbabilityTheory.HasSubWeibullTail X μ 2 σ (1 / θ)` (with exact scale `K₁ = K₄ = σ`). -/
theorem IsSubWeibull.hasSubWeibullTail (h : IsSubWeibull X μ θ σ) :
    HasSubWeibullTail X μ 2 σ (1 / θ) := by
  rw [hasSubWeibullTail_iff]
  refine ⟨two_pos, h.sigma_pos, h.one_div_theta_pos, fun t ht ↦ ?_⟩
  let c : ℝ := Real.exp ((t / σ) ^ (1 / θ))
  have hsub : {ω | t ≤ |X ω|} ⊆ {ω | c ≤ Real.exp ((|X ω| / σ) ^ (1 / θ))} := fun ω hω ↦ by
    dsimp only [mem_ofPred_eq, c] at hω ⊢
    exact Real.exp_le_exp.mpr (Real.rpow_le_rpow (div_nonneg ht h.sigma_pos.le)
      (div_le_div_of_nonneg_right hω h.sigma_pos.le) h.one_div_theta_pos.le)
  have hmarkov : ENNReal.ofReal c * μ {ω | t ≤ |X ω|} ≤ ENNReal.ofReal 2 :=
    calc ENNReal.ofReal c * μ {ω | t ≤ |X ω|}
        ≤ ENNReal.ofReal c * μ {ω | c ≤ Real.exp ((|X ω| / σ) ^ (1 / θ))} :=
          mul_le_mul_right (measure_mono hsub) _
      _ ≤ ENNReal.ofReal (∫ ω, Real.exp ((|X ω| / σ) ^ (1 / θ)) ∂μ) :=
          mul_measure_ge_le_ofReal_integral (fun _ ↦ Real.exp_nonneg _) h.integrable_exp c
      _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal h.integral_exp_le_two
  have hmul := mul_le_mul_right hmarkov (ENNReal.ofReal (Real.exp (-(t / σ) ^ (1 / θ))))
  have hleft : ENNReal.ofReal (Real.exp (-(t / σ) ^ (1 / θ))) *
      (ENNReal.ofReal c * μ {ω | t ≤ |X ω|}) = μ {ω | t ≤ |X ω|} := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      show Real.exp (-(t / σ) ^ (1 / θ)) * c = 1 by
        dsimp [c]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero],
      ENNReal.ofReal_one, one_mul]
  have hright : ENNReal.ofReal (Real.exp (-(t / σ) ^ (1 / θ))) * ENNReal.ofReal 2 =
      ENNReal.ofReal (2 * Real.exp (-(t / σ) ^ (1 / θ))) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm]
  rwa [hleft, hright] at hmul

/-- Any measure supporting an `IsSubWeibull` random variable is finite. -/
theorem IsSubWeibull.isFiniteMeasure (h : IsSubWeibull X μ θ σ) : IsFiniteMeasure μ :=
  h.hasSubWeibullTail.isFiniteMeasure

/-- Real-valued non-strict sub-Weibull tail bound: for `t ≥ 0`,
`μ.real {ω | t ≤ |X ω|} ≤ 2 * exp (-(t / σ) ^ (1 / θ))`. -/
theorem IsSubWeibull.measureReal_ge_le (h : IsSubWeibull X μ θ σ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-(t / σ) ^ (1 / θ)) :=
  h.hasSubWeibullTail.measureReal_ge_le ht

/-- Real-valued strict sub-Weibull tail bound: for `t ≥ 0`,
`μ.real {ω | t < |X ω|} ≤ 2 * exp (-(t / σ) ^ (1 / θ))`. -/
theorem IsSubWeibull.measureReal_gt_le (h : IsSubWeibull X μ θ σ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t < |X ω|} ≤ 2 * Real.exp (-(t / σ) ^ (1 / θ)) := by
  have := h.isFiniteMeasure
  exact (measureReal_mono (ofPred_subset_ofPred.mpr fun _ hω ↦ hω.le)).trans
    (h.measureReal_ge_le ht)

end SubWeibullDef

/-! ### 2. Sub-Weibull Quantile and Second-Moment Bounds (Lemma A.2) -/

section SubWeibullLemmaA2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {X : Ω → ℝ} {μ : Measure Ω} {θ σ : ℝ}

/-- Tail failure probability bound at threshold `σ * (log (2 / δ)) ^ θ`: for `0 < δ ≤ 2`,
`μ.real {ω | σ * (log (2 / δ)) ^ θ < |X ω|} ≤ δ`. -/
theorem IsSubWeibull.measureReal_abs_gt_le (h : IsSubWeibull X μ θ σ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    μ.real {ω | σ * (Real.log (2 / δ)) ^ θ < |X ω|} ≤ δ := by
  have hlog : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ2)
  have ht : 0 ≤ σ * (Real.log (2 / δ)) ^ θ :=
    mul_nonneg h.sigma_pos.le (Real.rpow_nonneg hlog θ)
  refine (h.measureReal_gt_le ht).trans_eq ?_
  rw [mul_div_cancel_left₀ _ h.sigma_pos.ne', ← Real.rpow_mul hlog,
    mul_one_div_cancel h.theta_pos.ne', Real.rpow_one, Real.exp_neg,
    Real.exp_log (div_pos two_pos hδ0), inv_div, mul_div_cancel₀ _ two_ne_zero]

/-- High-probability sub-Weibull quantile bound: on a probability space, if
`IsSubWeibull X μ θ σ` and `0 < δ ≤ 2`, then
`1 - δ ≤ μ.real {ω | |X ω| ≤ σ * (log (2 / δ)) ^ θ}`. -/
theorem IsSubWeibull.measureReal_abs_le_ge_one_sub [IsProbabilityMeasure μ]
    (h : IsSubWeibull X μ θ σ) {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    1 - δ ≤ μ.real {ω | |X ω| ≤ σ * (Real.log (2 / δ)) ^ θ} := by
  let q := σ * (Real.log (2 / δ)) ^ θ
  have hmeas : NullMeasurableSet {ω | |X ω| ≤ q} μ :=
    h.aemeasurable_abs.nullMeasurable measurableSet_Iic
  have hcompl : ({ω | |X ω| ≤ q})ᶜ = {ω | q < |X ω|} := by
    ext ω; simp [not_le]
  have hprob : μ.real {ω | q < |X ω|} = 1 - μ.real {ω | |X ω| ≤ q} := by
    rw [← hcompl, measureReal_compl₀ hmeas, probReal_univ]
  linarith [h.measureReal_abs_gt_le hδ0 hδ2]

/-- Finite-horizon sub-Weibull union bound: for a sequence `X : ℕ → Ω → ℝ` satisfying
`∀ t < T, IsSubWeibull (X t) μ θ σ` on a probability space with `0 < T` and `0 < δ ≤ 2`,
`1 - δ / 2 ≤ μ.real {ω | ∀ t < T, |X t ω| ≤ σ * (log (4 * T / δ)) ^ θ}`. -/
theorem IsSubWeibull.measureReal_forall_lt_abs_le_ge_one_sub_half [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {T : ℕ} {δ : ℝ} (hT : 0 < T) (hδ0 : 0 < δ) (hδ2 : δ ≤ 2)
    (hX : ∀ t < T, IsSubWeibull (X t) μ θ σ) :
    1 - δ / 2 ≤ μ.real {ω | ∀ t < T, |X t ω| ≤ σ * (Real.log (4 * (T : ℝ) / δ)) ^ θ} := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  let δ' : ℝ := δ / (2 * (T : ℝ))
  have hδ'0 : 0 < δ' := div_pos hδ0 (mul_pos two_pos hT_pos)
  have hδ'2 : δ' ≤ 2 := by
    have h1 : 1 ≤ 2 * (T : ℝ) := by
      have : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr hT
      linarith
    exact (div_le_self hδ0.le h1).trans hδ2
  have hratio : 2 / δ' = 4 * (T : ℝ) / δ := by
    dsimp [δ']; field_simp; ring
  let q : ℝ := σ * (Real.log (4 * (T : ℝ) / δ)) ^ θ
  have hS_meas : NullMeasurableSet {ω | ∀ t < T, |X t ω| ≤ q} μ := by
    have heq : {ω | ∀ t < T, |X t ω| ≤ q} =
        ⋂ t ∈ (Finset.range T : Set ℕ), {ω | |X t ω| ≤ q} := by
      ext ω; simp only [mem_ofPred_eq, mem_iInter, Finset.mem_coe, Finset.mem_range]
    rw [heq]
    exact NullMeasurableSet.biInter (Finset.countable_toSet (Finset.range T)) fun t ht ↦
      (hX t (Finset.mem_range.mp ht)).aemeasurable_abs.nullMeasurable measurableSet_Iic
  have hcompl : ({ω | ∀ t < T, |X t ω| ≤ q})ᶜ = ⋃ t ∈ Finset.range T, {ω | q < |X t ω|} := by
    ext ω; simp only [mem_compl_iff, mem_ofPred_eq, not_forall, not_le, mem_iUnion,
      Finset.mem_range, exists_prop]
  have hprob : μ.real (⋃ t ∈ Finset.range T, {ω | q < |X t ω|}) =
      1 - μ.real {ω | ∀ t < T, |X t ω| ≤ q} := by
    rw [← hcompl, measureReal_compl₀ hS_meas, probReal_univ]
  have hunion : μ.real (⋃ t ∈ Finset.range T, {ω | q < |X t ω|}) ≤ δ / 2 := by
    calc μ.real (⋃ t ∈ Finset.range T, {ω | q < |X t ω|})
        ≤ ∑ t ∈ Finset.range T, μ.real {ω | q < |X t ω|} := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _t ∈ Finset.range T, δ' := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have hxt := (hX t (Finset.mem_range.mp ht)).measureReal_abs_gt_le hδ'0 hδ'2
          rwa [hratio] at hxt
      _ = δ / 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp [δ']
          field_simp
  linarith

/-- Sub-Weibull second-moment bound: if `IsSubWeibull X μ θ σ`, then `X ^ 2` is `μ`-integrable and
`∫ ω, (X ω) ^ 2 ∂μ ≤ 2 * Real.Gamma (2 * θ + 1) * σ ^ 2`. -/
theorem IsSubWeibull.integral_sq_le (h : IsSubWeibull X μ θ σ) :
    Integrable (fun ω ↦ (X ω) ^ 2) μ ∧
      (∫ ω, (X ω) ^ 2 ∂μ) ≤ 2 * Real.Gamma (2 * θ + 1) * σ ^ 2 := by
  have htail : HasSubWeibullTail (fun ω ↦ |X ω|) μ 2 σ (1 / θ) := by
    rw [hasSubWeibullTail_iff]
    simpa only [abs_abs] using (hasSubWeibullTail_iff X μ 2 σ (1 / θ)).mp h.hasSubWeibullTail
  have hint := htail.integrable_abs_pow h.aemeasurable_abs 2
  have hle := htail.integral_abs_pow_le h.aemeasurable_abs 2
  simp only [abs_abs, sq_abs] at hint hle
  refine ⟨hint, hle.trans_eq ?_⟩
  rw [Nat.cast_ofNat, div_div_eq_mul_div, div_one]
  ring

/-- Projection of `IsSubWeibull.integral_sq_le` to integrability of `X ^ 2`. -/
theorem IsSubWeibull.integrable_sq (h : IsSubWeibull X μ θ σ) :
    Integrable (fun ω ↦ (X ω) ^ 2) μ := h.integral_sq_le.1

end SubWeibullLemmaA2

/-! ### 3. Equivalent Sub-Weibull Characterizations and Counterexample (Theorem A.1) -/

section SubWeibullTheoremA1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Sub-Weibull characterization (i) (tail decay): there exists `K₁ > 0` such that
`μ.real {ω | x ≤ |X ω|} ≤ 2 * exp (-(x / K₁) ^ (1 / θ))` for all `x ≥ 0`. -/
@[nolint defsWithUnderscore]
def HasSubWeibullTailChar (X : Ω → ℝ) (μ : Measure Ω) (θ : ℝ) : Prop :=
  ∃ K₁ > 0, ∀ x : ℝ, 0 ≤ x → μ.real {ω | x ≤ |X ω|} ≤ 2 * Real.exp (-(x / K₁) ^ (1 / θ))

/-- Characterization of `HasSubWeibullTailChar`. -/
theorem hasSubWeibullTailChar_iff (X : Ω → ℝ) (μ : Measure Ω) (θ : ℝ) :
    HasSubWeibullTailChar X μ θ ↔
      ∃ K₁ > 0, ∀ x : ℝ, 0 ≤ x → μ.real {ω | x ≤ |X ω|} ≤ 2 * Real.exp (-(x / K₁) ^ (1 / θ)) :=
  by rfl

/-- Sub-Weibull characterization (ii) (moment growth): there exists `K₂ > 0` such that for all
`q > 1`, `|X| ^ q` is `μ`-integrable and `(∫ |X ω| ^ q ∂μ) ^ (1 / q) ≤ K₂ * q ^ θ`. -/
@[nolint defsWithUnderscore]
def HasSubWeibullMomentChar (X : Ω → ℝ) (μ : Measure Ω) (θ : ℝ) : Prop :=
  ∃ K₂ > 0, ∀ q : ℝ, 1 < q →
    Integrable (fun ω ↦ |X ω| ^ q) μ ∧ (∫ ω, |X ω| ^ q ∂μ) ^ (1 / q) ≤ K₂ * q ^ θ

/-- Characterization of `HasSubWeibullMomentChar`. -/
theorem hasSubWeibullMomentChar_iff (X : Ω → ℝ) (μ : Measure Ω) (θ : ℝ) :
    HasSubWeibullMomentChar X μ θ ↔
      ∃ K₂ > 0, ∀ q : ℝ, 1 < q →
        Integrable (fun ω ↦ |X ω| ^ q) μ ∧ (∫ ω, |X ω| ^ q ∂μ) ^ (1 / q) ≤ K₂ * q ^ θ := by rfl

/-- Sub-Weibull characterization (iii) (stretched-exponential MGF bound): there exists `K₃ > 0`
such that for all `0 < l ≤ (log 2) ^ θ / K₃`, `exp ((l * |X|) ^ (1 / θ))` is `μ`-integrable and
`∫ exp ((l * |X ω|) ^ (1 / θ)) ∂μ ≤ exp ((l * K₃) ^ (1 / θ))`. -/
@[nolint defsWithUnderscore]
def HasSubWeibullMGFChar (X : Ω → ℝ) (μ : Measure Ω) (θ : ℝ) : Prop :=
  ∃ K₃ > 0, ∀ l : ℝ, 0 < l → l ≤ (Real.log 2) ^ θ / K₃ →
    Integrable (fun ω ↦ Real.exp ((l * |X ω|) ^ (1 / θ))) μ ∧
      (∫ ω, Real.exp ((l * |X ω|) ^ (1 / θ)) ∂μ) ≤ Real.exp ((l * K₃) ^ (1 / θ))

/-- Characterization of `HasSubWeibullMGFChar`. -/
theorem hasSubWeibullMGFChar_iff (X : Ω → ℝ) (μ : Measure Ω) (θ : ℝ) :
    HasSubWeibullMGFChar X μ θ ↔
      ∃ K₃ > 0, ∀ l : ℝ, 0 < l → l ≤ (Real.log 2) ^ θ / K₃ →
        Integrable (fun ω ↦ Real.exp ((l * |X ω|) ^ (1 / θ))) μ ∧
          (∫ ω, Real.exp ((l * |X ω|) ^ (1 / θ)) ∂μ) ≤ Real.exp ((l * K₃) ^ (1 / θ)) := by rfl

/-- Sub-Weibull characterization (iv) (Orlicz norm): there exists `K₄ > 0` such that
`IsSubWeibull X μ θ K₄` holds. -/
@[nolint defsWithUnderscore]
def HasSubWeibullOrliczChar (X : Ω → ℝ) (μ : Measure Ω) (θ : ℝ) : Prop :=
  ∃ K₄ > 0, IsSubWeibull X μ θ K₄

/-- Characterization of `HasSubWeibullOrliczChar`. -/
theorem hasSubWeibullOrliczChar_iff (X : Ω → ℝ) (μ : Measure Ω) (θ : ℝ) :
    HasSubWeibullOrliczChar X μ θ ↔ ∃ K₄ > 0, IsSubWeibull X μ θ K₄ := by rfl

variable {X : Ω → ℝ} {μ : Measure Ω} {θ : ℝ}

/-- Implication `(iv) → (i)` with exact equality of constants `K₁ = K₄`. -/
theorem hasSubWeibullTailChar_of_isSubWeibull {K₄ : ℝ} (h : IsSubWeibull X μ θ K₄) :
    (∀ x : ℝ, 0 ≤ x → μ.real {ω | x ≤ |X ω|} ≤ 2 * Real.exp (-(x / K₄) ^ (1 / θ))) ∧
      HasSubWeibullTailChar X μ θ :=
  ⟨fun _ hx ↦ h.measureReal_ge_le hx, ⟨K₄, h.sigma_pos, fun _ hx ↦ h.measureReal_ge_le hx⟩⟩

/-- Implication `(iv) → (i)`: an Orlicz sub-Weibull bound implies the sub-Weibull tail bound. -/
theorem HasSubWeibullOrliczChar.hasSubWeibullTailChar (h : HasSubWeibullOrliczChar X μ θ) :
    HasSubWeibullTailChar X μ θ := by
  rcases h with ⟨K₄, _, hK₄⟩
  exact (hasSubWeibullTailChar_of_isSubWeibull hK₄).2

/-- Implication `(iv) → (iii)` on a probability space with exact equality of constants
`K₃ = K₄`. -/
theorem hasSubWeibullMGFChar_of_isSubWeibull [IsProbabilityMeasure μ] {K₄ : ℝ}
    (hK₄ : IsSubWeibull X μ θ K₄) :
    (∀ l : ℝ, 0 < l → l ≤ (Real.log 2) ^ θ / K₄ →
      Integrable (fun ω ↦ Real.exp ((l * |X ω|) ^ (1 / θ))) μ ∧
        (∫ ω, Real.exp ((l * |X ω|) ^ (1 / θ)) ∂μ) ≤ Real.exp ((l * K₄) ^ (1 / θ))) ∧
      HasSubWeibullMGFChar X μ θ := by
  have hθ : 0 < θ := hK₄.theta_pos
  have hK₄_pos : 0 < K₄ := hK₄.sigma_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp two_pos]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hbound : ∀ l : ℝ, 0 < l → l ≤ (Real.log 2) ^ θ / K₄ →
      Integrable (fun ω ↦ Real.exp ((l * |X ω|) ^ (1 / θ))) μ ∧
        (∫ ω, Real.exp ((l * |X ω|) ^ (1 / θ)) ∂μ) ≤ Real.exp ((l * K₄) ^ (1 / θ)) := by
    intro l hl0 hle
    let α : ℝ := (l * K₄) ^ (1 / θ)
    have hα0 : 0 ≤ α := Real.rpow_nonneg (mul_nonneg hl0.le hK₄_pos.le) _
    have hα1 : α ≤ 1 := by
      have hmul : l * K₄ ≤ (Real.log 2) ^ θ := (le_div_iff₀ hK₄_pos).mp hle
      calc α ≤ ((Real.log 2) ^ θ) ^ (1 / θ) :=
            Real.rpow_le_rpow (mul_nonneg hl0.le hK₄_pos.le) hmul hK₄.one_div_theta_pos.le
        _ = Real.log 2 := by
            rw [← Real.rpow_mul hlog2_pos.le, mul_one_div_cancel hθ.ne', Real.rpow_one]
        _ ≤ 1 := hlog2_le_one
    have hconv (ω : Ω) :
        Real.exp ((l * |X ω|) ^ (1 / θ)) ≤
          (1 - α) + α * Real.exp ((|X ω| / K₄) ^ (1 / θ)) := by
      let y : ℝ := (|X ω| / K₄) ^ (1 / θ)
      have hxy : (l * |X ω|) ^ (1 / θ) = (1 - α) • (0 : ℝ) + α • y := by
        simp only [smul_eq_mul, mul_zero, zero_add]
        dsimp only [α, y]
        rw [← Real.mul_rpow (mul_nonneg hl0.le hK₄_pos.le) (div_nonneg (abs_nonneg _) hK₄_pos.le),
          mul_assoc, mul_div_cancel₀ _ hK₄_pos.ne']
      have hc := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ y) (sub_nonneg.mpr hα1) hα0
        (sub_add_cancel 1 α)
      rw [← hxy, Real.exp_zero] at hc
      simpa only [smul_eq_mul, mul_one] using hc
    have hdom_int :
        Integrable (fun ω ↦ (1 - α) + α * Real.exp ((|X ω| / K₄) ^ (1 / θ))) μ :=
      (integrable_const (1 - α)).add (hK₄.integrable_exp.const_mul α)
    have hmeas : AEMeasurable (fun ω ↦ Real.exp ((l * |X ω|) ^ (1 / θ))) μ :=
      Real.measurable_exp.comp_aemeasurable
        ((hK₄.aemeasurable_abs.const_mul l).pow_const (1 / θ))
    have hint : Integrable (fun ω ↦ Real.exp ((l * |X ω|) ^ (1 / θ))) μ :=
      hdom_int.mono' hmeas.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hconv ω)
    refine ⟨hint, ?_⟩
    have hint_le := integral_mono hint hdom_int hconv
    rw [integral_add (integrable_const (1 - α)) (hK₄.integrable_exp.const_mul α),
      integral_const, probReal_univ, one_smul, integral_const_mul] at hint_le
    have h1 : (1 - α) + α * ∫ ω, Real.exp ((|X ω| / K₄) ^ (1 / θ)) ∂μ ≤ α + 1 := by
      nlinarith [hK₄.integral_exp_le_two]
    exact (hint_le.trans h1).trans (Real.add_one_le_exp α)
  exact ⟨hbound, ⟨K₄, hK₄_pos, hbound⟩⟩

/-- Implication `(iv) → (iii)` on a probability space with `K₃ = K₄`. -/
theorem HasSubWeibullOrliczChar.hasSubWeibullMGFChar [IsProbabilityMeasure μ]
    (h : HasSubWeibullOrliczChar X μ θ) : HasSubWeibullMGFChar X μ θ := by
  rcases h with ⟨_, _, hK₄⟩
  exact (hasSubWeibullMGFChar_of_isSubWeibull hK₄).2

private theorem isSubWeibull_of_mgfBound (hθ : 0 < θ) {K₃ : ℝ} (hK₃_pos : 0 < K₃)
    (hK₃ : ∀ l : ℝ, 0 < l → l ≤ (Real.log 2) ^ θ / K₃ →
      Integrable (fun ω ↦ Real.exp ((l * |X ω|) ^ (1 / θ))) μ ∧
        (∫ ω, Real.exp ((l * |X ω|) ^ (1 / θ)) ∂μ) ≤ Real.exp ((l * K₃) ^ (1 / θ))) :
    IsSubWeibull X μ θ (K₃ / (Real.log 2) ^ θ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_rpow : 0 < (Real.log 2) ^ θ := Real.rpow_pos_of_pos hlog2_pos θ
  let l : ℝ := (Real.log 2) ^ θ / K₃
  have hl_pos : 0 < l := div_pos hlog2_rpow hK₃_pos
  obtain ⟨hint, hle⟩ := hK₃ l hl_pos le_rfl
  let K₄ : ℝ := K₃ / (Real.log 2) ^ θ
  have hK₄_pos : 0 < K₄ := div_pos hK₃_pos hlog2_rpow
  have hfun : (fun ω ↦ Real.exp ((l * |X ω|) ^ (1 / θ))) =
      fun ω ↦ Real.exp ((|X ω| / K₄) ^ (1 / θ)) := by
    funext ω; congr 2; dsimp [l, K₄]; field_simp
  have hrhs : Real.exp ((l * K₃) ^ (1 / θ)) = 2 := by
    dsimp [l]
    rw [div_mul_cancel₀ _ hK₃_pos.ne', ← Real.rpow_mul hlog2_pos.le,
      mul_one_div_cancel hθ.ne', Real.rpow_one, Real.exp_log two_pos]
  rw [hfun] at hint hle
  rw [hrhs] at hle
  exact ⟨hθ, hK₄_pos, hint, hle⟩

/-- Implication `(iii) → (iv)`: evaluating the stretched-exponential MGF bound at
`l = (log 2) ^ θ / K₃` yields `IsSubWeibull X μ θ (K₃ / (log 2) ^ θ)`. -/
theorem HasSubWeibullMGFChar.hasSubWeibullOrliczChar (hθ : 0 < θ)
    (h : HasSubWeibullMGFChar X μ θ) : HasSubWeibullOrliczChar X μ θ := by
  rcases h with ⟨K₃, hK₃_pos, hK₃⟩
  exact ⟨K₃ / (Real.log 2) ^ θ,
    div_pos hK₃_pos (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) θ),
    isSubWeibull_of_mgfBound hθ hK₃_pos hK₃⟩

/-- Equivalence `(iv) ↔ (iii)` on a probability space for `0 < θ`. -/
theorem hasSubWeibullOrliczChar_iff_hasSubWeibullMGFChar [IsProbabilityMeasure μ] (hθ : 0 < θ) :
    HasSubWeibullOrliczChar X μ θ ↔ HasSubWeibullMGFChar X μ θ :=
  ⟨HasSubWeibullOrliczChar.hasSubWeibullMGFChar, HasSubWeibullMGFChar.hasSubWeibullOrliczChar hθ⟩

private lemma gamma_add_one_le_two_mul_rpow {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + 1) ≤ 2 * (2 * x) ^ x := by
  have h1 := integral_rpow_mul_exp_neg_mul_rpow
    zero_lt_one (by linarith : -1 < x) zero_lt_one
  simp only [Real.rpow_one, neg_one_mul, div_one, one_rpow, one_mul] at h1
  have h2 := integral_rpow_mul_exp_neg_mul_rpow
    zero_lt_one neg_one_lt_zero (by norm_num : (0 : ℝ) < 1 / 2)
  norm_num [Real.Gamma_one] at h2
  have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ x * Real.exp (-t)) (Ioi 0) := by
    simpa only [Real.rpow_one, neg_one_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow
        (by linarith : -1 < x) zero_lt_one zero_lt_one
  have hint2 : IntegrableOn (fun t : ℝ ↦ (2 * x) ^ x * (t ^ (0 : ℝ) *
      Real.exp (-(1 / 2) * t ^ (1 : ℝ)))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow
      neg_one_lt_zero zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)).const_mul ((2 * x) ^ x)
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      t ^ x * Real.exp (-t) ≤
        (2 * x) ^ x * (t ^ (0 : ℝ) * Real.exp (-(1 / 2) * t ^ (1 : ℝ))) := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have htle : t ≤ 2 * x * Real.exp (t / (2 * x)) := by
      have hle := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (t / (2 * x)))
      exact (div_le_iff₀' (by positivity : 0 < 2 * x)).mp hle
    have hrpow : t ^ x ≤ (2 * x) ^ x * Real.exp (t / 2) := by
      calc t ^ x ≤ (2 * x * Real.exp (t / (2 * x))) ^ x :=
            Real.rpow_le_rpow ht0.le htle hx.le
        _ = (2 * x) ^ x * (Real.exp (t / (2 * x))) ^ x :=
            Real.mul_rpow (by positivity) (Real.exp_nonneg _)
        _ = (2 * x) ^ x * Real.exp (t / 2) := by
            rw [← Real.exp_mul, show t / (2 * x) * x = t / 2 by field_simp]
    calc t ^ x * Real.exp (-t)
        ≤ (2 * x) ^ x * Real.exp (t / 2) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right hrpow (Real.exp_nonneg _)
      _ = (2 * x) ^ x * (t ^ (0 : ℝ) * Real.exp (-(1 / 2) * t ^ (1 : ℝ))) := by
          rw [Real.rpow_zero, Real.rpow_one, one_mul, mul_assoc, ← Real.exp_add]
          congr 2; ring
  have hmono := setIntegral_mono_on hint1 hint2 measurableSet_Ioi hpt
  rw [h1, integral_const_mul] at hmono
  norm_num at hmono
  rw [h2] at hmono
  linarith

private theorem momentBound_of_tailBound [IsFiniteMeasure μ] (hθ : 0 < θ)
    (hX : AEMeasurable X μ) {K₁ : ℝ} (hK₁_pos : 0 < K₁)
    (htail_real : ∀ x : ℝ, 0 ≤ x → μ.real {ω | x ≤ |X ω|} ≤ 2 * Real.exp (-(x / K₁) ^ (1 / θ))) :
    ∀ q : ℝ, 1 < q →
      Integrable (fun ω ↦ |X ω| ^ q) μ ∧
        (∫ ω, |X ω| ^ q ∂μ) ^ (1 / q) ≤ (4 * (2 * θ) ^ θ * K₁) * q ^ θ := by
  have htail : HasSubWeibullTail X μ 2 K₁ (1 / θ) :=
    hasSubWeibullTail_iff_measureReal.mpr ⟨two_pos, hK₁_pos, one_div_pos.mpr hθ, htail_real⟩
  let K₂ : ℝ := 4 * (2 * θ) ^ θ * K₁
  intro q hq1
  have hq0 : 0 < q := zero_lt_one.trans hq1
  refine ⟨htail.integrable_abs_rpow hX hq0, ?_⟩
  have hmom := htail.integral_abs_rpow_le hX hq0
  rw [div_div_eq_mul_div, div_one] at hmom
  have hgam := gamma_add_one_le_two_mul_rpow (mul_pos hq0 hθ)
  have hbound : ∫ ω, |X ω| ^ q ∂μ ≤ (4 * K₁ * (2 * (q * θ)) ^ θ) ^ q := by
    calc ∫ ω, |X ω| ^ q ∂μ
        ≤ 2 * K₁ ^ q * (2 * (2 * (q * θ)) ^ (q * θ)) :=
          hmom.trans (mul_le_mul_of_nonneg_left hgam (by positivity))
      _ = 4 * K₁ ^ q * ((2 * (q * θ)) ^ θ) ^ q := by
          rw [← Real.rpow_mul (by positivity : 0 ≤ 2 * (q * θ)), mul_comm θ q]
          ring
      _ ≤ (4 : ℝ) ^ q * K₁ ^ q * ((2 * (q * θ)) ^ θ) ^ q := by
          gcongr
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hq1.le
      _ = (4 * K₁ * (2 * (q * θ)) ^ θ) ^ q := by
          rw [← Real.mul_rpow (by positivity) (by positivity),
            ← Real.mul_rpow (by positivity) (by positivity)]
  have hint_nn : 0 ≤ ∫ ω, |X ω| ^ q ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q
  calc (∫ ω, |X ω| ^ q ∂μ) ^ (1 / q)
      ≤ ((4 * K₁ * (2 * (q * θ)) ^ θ) ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow hint_nn hbound (one_div_pos.mpr hq0).le
    _ = 4 * K₁ * (2 * (q * θ)) ^ θ := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one]
    _ = K₂ * q ^ θ := by
        dsimp [K₂]
        rw [show 2 * (q * θ) = (2 * θ) * q by ring,
          Real.mul_rpow (by positivity) hq0.le]
        ring

/-- Implication `(i) → (ii)`: a sub-Weibull tail bound implies the sub-Weibull moment growth bound
with `K₂ = 4 * (2 * θ) ^ θ * K₁`. -/
theorem HasSubWeibullTailChar.hasSubWeibullMomentChar [IsFiniteMeasure μ] (hθ : 0 < θ)
    (hX : AEMeasurable X μ) (h : HasSubWeibullTailChar X μ θ) :
    HasSubWeibullMomentChar X μ θ := by
  rcases h with ⟨K₁, hK₁_pos, htail_real⟩
  exact ⟨4 * (2 * θ) ^ θ * K₁, by positivity,
    momentBound_of_tailBound hθ hX hK₁_pos htail_real⟩

private theorem tailBound_of_momentBound [IsProbabilityMeasure μ] (hθ : 0 < θ)
    {K₂ : ℝ} (hK₂_pos : 0 < K₂)
    (hmom : ∀ q : ℝ, 1 < q →
      Integrable (fun ω ↦ |X ω| ^ q) μ ∧ (∫ ω, |X ω| ^ q ∂μ) ^ (1 / q) ≤ K₂ * q ^ θ) :
    ∀ x : ℝ, 0 ≤ x →
      μ.real {ω | x ≤ |X ω|} ≤
        2 * Real.exp (-(x / ((2 / Real.log 2) ^ θ * Real.exp 1 * K₂)) ^ (1 / θ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp two_pos]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  let K₁ : ℝ := (2 / Real.log 2) ^ θ * Real.exp 1 * K₂
  have hK₁_pos : 0 < K₁ := by positivity
  have hK₁_ge : Real.exp 1 * K₂ ≤ K₁ := by
    have hdiv1 : (1 : ℝ) ≤ 2 / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]; linarith
    have h2 : (1 : ℝ) ≤ (2 / Real.log 2) ^ θ := Real.one_le_rpow hdiv1 hθ.le
    rw [show K₁ = (2 / Real.log 2) ^ θ * (Real.exp 1 * K₂) by dsimp [K₁]; ring]
    exact le_mul_of_one_le_left (by positivity) h2
  intro x hx0
  by_cases hsmall : x < (2 : ℝ) ^ θ * (Real.exp 1 * K₂)
  · have hratio : x / K₁ ≤ (Real.log 2) ^ θ := by
      dsimp [K₁]
      rw [Real.div_rpow two_pos.le hlog2_pos.le]
      have hle : x ≤ (2 : ℝ) ^ θ * (Real.exp 1 * K₂) := hsmall.le
      rw [div_le_iff₀ (by positivity)]
      calc x ≤ (2 : ℝ) ^ θ * (Real.exp 1 * K₂) := hle
        _ = (Real.log 2) ^ θ * ((2 : ℝ) ^ θ / (Real.log 2) ^ θ * Real.exp 1 * K₂) := by
            field_simp
    have hrpow : (x / K₁) ^ (1 / θ) ≤ Real.log 2 := by
      calc (x / K₁) ^ (1 / θ) ≤ ((Real.log 2) ^ θ) ^ (1 / θ) :=
            Real.rpow_le_rpow (div_nonneg hx0 hK₁_pos.le) hratio (one_div_pos.mpr hθ).le
        _ = Real.log 2 := by
            rw [← Real.rpow_mul hlog2_pos.le, mul_one_div_cancel hθ.ne', Real.rpow_one]
    have hexp : 1 ≤ 2 * Real.exp (-(x / K₁) ^ (1 / θ)) := by
      have h1 : Real.exp (-Real.log 2) ≤ Real.exp (-(x / K₁) ^ (1 / θ)) :=
        Real.exp_le_exp.mpr (neg_le_neg hrpow)
      rw [Real.exp_neg, Real.exp_log two_pos] at h1
      linarith
    exact ((measureReal_mono (subset_univ _)).trans_eq probReal_univ).trans hexp
  · push Not at hsmall
    have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hsmall
    let q : ℝ := (x / (Real.exp 1 * K₂)) ^ (1 / θ)
    have hq2 : 2 ≤ q := by
      have hdiv : (2 : ℝ) ^ θ ≤ x / (Real.exp 1 * K₂) :=
        (le_div_iff₀ (by positivity)).mpr hsmall
      calc (2 : ℝ) = ((2 : ℝ) ^ θ) ^ (1 / θ) := by
            rw [← Real.rpow_mul two_pos.le, mul_one_div_cancel hθ.ne', Real.rpow_one]
        _ ≤ q := Real.rpow_le_rpow (by positivity) hdiv (one_div_pos.mpr hθ).le
    have hq1 : 1 < q := by linarith
    have hq0 : 0 < q := by linarith
    obtain ⟨hint, hq_le⟩ := hmom q hq1
    have hKq : K₂ * q ^ θ = x / Real.exp 1 := by
      dsimp [q]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ.ne', Real.rpow_one]
      field_simp
    rw [hKq] at hq_le
    have hint_nn : 0 ≤ ∫ ω, |X ω| ^ q ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q
    have hint_bound : ∫ ω, |X ω| ^ q ∂μ ≤ x ^ q * Real.exp (-q) := by
      calc ∫ ω, |X ω| ^ q ∂μ
          = ((∫ ω, |X ω| ^ q ∂μ) ^ (1 / q)) ^ q := by
            rw [← Real.rpow_mul hint_nn, one_div_mul_cancel hq0.ne', Real.rpow_one]
        _ ≤ (x / Real.exp 1) ^ q :=
            Real.rpow_le_rpow (Real.rpow_nonneg hint_nn _) hq_le hq0.le
        _ = x ^ q * Real.exp (-q) := by
            rw [Real.div_rpow hx_pos.le (Real.exp_nonneg 1), ← Real.exp_mul, one_mul,
              div_eq_mul_inv, ← Real.exp_neg]
    have hsub : {ω | x ≤ |X ω|} ⊆ {ω | x ^ q ≤ |X ω| ^ q} := fun ω hω ↦
      Real.rpow_le_rpow hx_pos.le hω hq0.le
    have hmarkov := mul_measure_ge_le_ofReal_integral
      (fun ω ↦ Real.rpow_nonneg (abs_nonneg (X ω)) q) hint (x ^ q)
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((mul_le_mul_right (measure_mono hsub) _).trans hmarkov)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hx_pos q).le,
      ENNReal.toReal_ofReal hint_nn, ← measureReal_def] at hto
    have hprob : μ.real {ω | x ≤ |X ω|} ≤ Real.exp (-q) :=
      le_of_mul_le_mul_left (hto.trans hint_bound) (Real.rpow_pos_of_pos hx_pos q)
    have hq_ge : (x / K₁) ^ (1 / θ) ≤ q :=
      Real.rpow_le_rpow (div_nonneg hx_pos.le hK₁_pos.le)
        (div_le_div_of_nonneg_left hx_pos.le (by positivity) hK₁_ge) (one_div_pos.mpr hθ).le
    calc μ.real {ω | x ≤ |X ω|}
        ≤ Real.exp (-q) := hprob
      _ ≤ Real.exp (-(x / K₁) ^ (1 / θ)) := Real.exp_le_exp.mpr (neg_le_neg hq_ge)
      _ ≤ 2 * Real.exp (-(x / K₁) ^ (1 / θ)) := by linarith [Real.exp_pos (-(x / K₁) ^ (1 / θ))]

/-- Implication `(ii) → (i)` on a probability space via Markov's inequality at optimal order `q`. -/
theorem HasSubWeibullMomentChar.hasSubWeibullTailChar [IsProbabilityMeasure μ] (hθ : 0 < θ)
    (h : HasSubWeibullMomentChar X μ θ) : HasSubWeibullTailChar X μ θ := by
  rcases h with ⟨K₂, hK₂_pos, hmom⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact ⟨(2 / Real.log 2) ^ θ * Real.exp 1 * K₂, by positivity,
    tailBound_of_momentBound hθ hK₂_pos hmom⟩

/-- Equivalence `(i) ↔ (ii)` on a probability space for `0 < θ`. -/
theorem hasSubWeibullTailChar_iff_hasSubWeibullMomentChar [IsProbabilityMeasure μ] (hθ : 0 < θ)
    (hX : AEMeasurable X μ) :
    HasSubWeibullTailChar X μ θ ↔ HasSubWeibullMomentChar X μ θ :=
  ⟨HasSubWeibullTailChar.hasSubWeibullMomentChar hθ hX,
    HasSubWeibullMomentChar.hasSubWeibullTailChar hθ⟩

private lemma hasSum_real_exp_div (x : ℝ) :
    HasSum (fun m : ℕ ↦ x ^ m / (m ! : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

private theorem isSubWeibull_of_tailBound [IsProbabilityMeasure μ] (hθ : 0 < θ)
    (hX : AEMeasurable X μ) {K₁ : ℝ} (hK₁_pos : 0 < K₁)
    (htail_real : ∀ x : ℝ, 0 ≤ x → μ.real {ω | x ≤ |X ω|} ≤ 2 * Real.exp (-(x / K₁) ^ (1 / θ))) :
    IsSubWeibull X μ θ ((4 : ℝ) ^ θ * K₁) := by
  let K₄ : ℝ := (4 : ℝ) ^ θ * K₁
  have hK₄_pos : 0 < K₄ := by positivity
  let Z : Ω → ℝ := fun ω ↦ (|X ω| / K₄) ^ (1 / θ)
  have hZ_nn (ω : Ω) : 0 ≤ Z ω := Real.rpow_nonneg (div_nonneg (abs_nonneg _) hK₄_pos.le) _
  have hZ_meas : AEMeasurable Z μ :=
    ((continuous_abs.measurable.comp_aemeasurable hX).div_const K₄).pow_const (1 / θ)
  have hZ_tail : HasSubWeibullTail Z μ 2 (1 / 4) 1 := by
    rw [hasSubWeibullTail_iff_measureReal]
    refine ⟨two_pos, by norm_num, zero_lt_one, fun t ht ↦ ?_⟩
    have hsub : {ω | t ≤ |Z ω|} ⊆ {ω | K₄ * t ^ θ ≤ |X ω|} := fun ω hω ↦ by
      dsimp only [mem_ofPred_eq] at hω ⊢
      rw [abs_of_nonneg (hZ_nn ω)] at hω
      have hpow := Real.rpow_le_rpow ht hω hθ.le
      dsimp only [Z] at hpow
      rw [← Real.rpow_mul (div_nonneg (abs_nonneg _) hK₄_pos.le),
        one_div_mul_cancel hθ.ne', Real.rpow_one, le_div_iff₀' hK₄_pos] at hpow
      exact hpow
    refine (measureReal_mono hsub).trans ((htail_real (K₄ * t ^ θ) (by positivity)).trans_eq ?_)
    have harg : (K₄ * t ^ θ / K₁) ^ (1 / θ) = (t / (1 / 4)) ^ (1 : ℝ) := by
      dsimp [K₄]
      rw [mul_right_comm, mul_div_cancel_right₀ _ hK₁_pos.ne',
        ← Real.mul_rpow (by norm_num) ht, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hθ.ne', Real.rpow_one, Real.rpow_one]
      ring
    rw [harg]
  let F : ℕ → Ω → ℝ := fun m ω ↦ (Z ω) ^ m / (m ! : ℝ)
  have hF_nn (m : ℕ) (ω : Ω) : 0 ≤ F m ω :=
    div_nonneg (pow_nonneg (hZ_nn ω) m) (Nat.cast_nonneg _)
  have hF_int (m : ℕ) : Integrable (F m) μ := by
    have hm := (hZ_tail.integrable_abs_pow hZ_meas m).div_const (m ! : ℝ)
    refine hm.congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only [F]; rw [abs_of_nonneg (hZ_nn ω)]
  have hF_bound (k : ℕ) : ∫ ω, ‖F (k + 1) ω‖ ∂μ ≤ (1 / 2 : ℝ) * (1 / 4 : ℝ) ^ k := by
    have heq : (fun ω ↦ ‖F (k + 1) ω‖) = fun ω ↦ |Z ω| ^ (k + 1) / ((k + 1)! : ℝ) := by
      funext ω; dsimp only [F]
      rw [Real.norm_of_nonneg (hF_nn (k + 1) ω), abs_of_nonneg (hZ_nn ω)]
    rw [heq, integral_div]
    have hfac : (0 : ℝ) < ((k + 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hle := div_le_div_of_nonneg_right
      (hZ_tail.integral_abs_pow_le_factorial hZ_meas le_rfl (k + 1)) hfac.le
    refine hle.trans_eq ?_
    rw [mul_div_cancel_right₀ _ hfac.ne', pow_succ']
    ring
  have hsum_norm : Summable (fun m : ℕ ↦ ∫ ω, ‖F m ω‖ ∂μ) :=
    (summable_nat_add_iff 1).mp (Summable.of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_bound
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _))
  have hexp_int : Integrable (fun ω ↦ Real.exp (Z ω)) μ := by
    refine ⟨(Real.continuous_exp.measurable.comp_aemeasurable hZ_meas).aestronglyMeasurable,
      ((lintegral_mono fun ω ↦ ?_).trans_eq (by
        rw [lintegral_tsum fun m ↦ (hF_int m).norm.aemeasurable.ennreal_ofReal,
          ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum_norm]
        exact tsum_congr fun m ↦ (ofReal_integral_eq_lintegral_ofReal (hF_int m).norm
          (ae_of_all _ fun _ ↦ norm_nonneg _)).symm)).trans_lt ENNReal.ofReal_lt_top⟩
    have hne (m : ℕ) : (Z ω) ^ m / (m ! : ℝ) = ‖F m ω‖ :=
      (Real.norm_of_nonneg (hF_nn m ω)).symm
    rw [Real.eNorm_eq_ofReal (Real.exp_nonneg _), ← (hasSum_real_exp_div (Z ω)).tsum_eq,
      tsum_congr hne, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _)
        ((hasSum_real_exp_div (Z ω)).summable.congr hne)]
  have hsum_F : Summable (fun m : ℕ ↦ ∫ ω, F m ω ∂μ) :=
    hsum_norm.of_norm_bounded fun m ↦ norm_integral_le_integral_norm _
  have htail_sum : (∑' k : ℕ, ∫ ω, F (k + 1) ω ∂μ) ≤ 2 / 3 := by
    refine (((summable_nat_add_iff 1).mpr hsum_F).tsum_le_tsum
      (fun k ↦ (le_abs_self _).trans
        ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans (hF_bound k)))
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hexp_le : (∫ ω, Real.exp (Z ω) ∂μ) ≤ 2 := by
    rw [show (fun ω ↦ Real.exp (Z ω)) = fun ω ↦ ∑' m : ℕ, F m ω from
        funext fun ω ↦ (hasSum_real_exp_div (Z ω)).tsum_eq.symm,
      ← integral_tsum_of_summable_integral_norm hF_int hsum_norm, hsum_F.tsum_eq_zero_add]
    have h0 : ∫ ω, F 0 ω ∂μ = 1 := by simp [F]
    linarith
  exact ⟨hθ, hK₄_pos, hexp_int, hexp_le⟩

/-- Implication `(i) → (iv)` on a probability space: a sub-Weibull tail bound with scale `K₁`
implies `IsSubWeibull X μ θ ((4 ^ θ) * K₁)` via exponential power series and factorial moments. -/
theorem HasSubWeibullTailChar.hasSubWeibullOrliczChar [IsProbabilityMeasure μ] (hθ : 0 < θ)
    (hX : AEMeasurable X μ) (h : HasSubWeibullTailChar X μ θ) :
    HasSubWeibullOrliczChar X μ θ := by
  rcases h with ⟨K₁, hK₁_pos, htail_real⟩
  exact ⟨(4 : ℝ) ^ θ * K₁, by positivity, isSubWeibull_of_tailBound hθ hX hK₁_pos htail_real⟩

/-- Equivalence `(i) ↔ (iv)` on a probability space for `0 < θ`. -/
theorem hasSubWeibullTailChar_iff_hasSubWeibullOrliczChar [IsProbabilityMeasure μ] (hθ : 0 < θ)
    (hX : AEMeasurable X μ) :
    HasSubWeibullTailChar X μ θ ↔ HasSubWeibullOrliczChar X μ θ :=
  ⟨HasSubWeibullTailChar.hasSubWeibullOrliczChar hθ hX,
    HasSubWeibullOrliczChar.hasSubWeibullTailChar⟩

/-- Full equivalence of the four sub-Weibull characterizations (i)–(iv) on a probability space;
see `subWeibull_characterizations_constant_ratios` for the explicit $\theta$-dependent constant
conversion factors. -/
theorem subWeibull_characterizations_tfae [IsProbabilityMeasure μ] (hθ : 0 < θ)
    (hX : AEMeasurable X μ) :
    (HasSubWeibullTailChar X μ θ ↔ HasSubWeibullMomentChar X μ θ) ∧
      (HasSubWeibullMomentChar X μ θ ↔ HasSubWeibullMGFChar X μ θ) ∧
      (HasSubWeibullMGFChar X μ θ ↔ HasSubWeibullOrliczChar X μ θ) := by
  have h12 := hasSubWeibullTailChar_iff_hasSubWeibullMomentChar (X := X) (μ := μ) hθ hX
  have h14 := hasSubWeibullTailChar_iff_hasSubWeibullOrliczChar (X := X) (μ := μ) hθ hX
  have h43 := hasSubWeibullOrliczChar_iff_hasSubWeibullMGFChar (X := X) (μ := μ) hθ
  exact ⟨h12, h12.symm.trans (h14.trans h43), h43.symm⟩

/-- Quantitative constant-ratio companion to `subWeibull_characterizations_tfae`
(Theorem A.1, `main.tex:987-988`): the constants $K_1, K_2, K_3, K_4$ across (i)–(iv)
differ at most by positive multiplicative factors depending only on $\theta$, with exact equality
$K_1 = K_4$ (and $K_3 = K_4$) from (iv). -/
theorem subWeibull_characterizations_constant_ratios [IsProbabilityMeasure μ] (hθ : 0 < θ)
    (hX : AEMeasurable X μ) :
    (∀ {K₄ : ℝ}, IsSubWeibull X μ θ K₄ →
      (∀ x : ℝ, 0 ≤ x → μ.real {ω | x ≤ |X ω|} ≤ 2 * Real.exp (-(x / K₄) ^ (1 / θ))) ∧
      (∀ l : ℝ, 0 < l → l ≤ (Real.log 2) ^ θ / K₄ →
        Integrable (fun ω ↦ Real.exp ((l * |X ω|) ^ (1 / θ))) μ ∧
          (∫ ω, Real.exp ((l * |X ω|) ^ (1 / θ)) ∂μ) ≤ Real.exp ((l * K₄) ^ (1 / θ)))) ∧
    (∀ {K₁ : ℝ}, 0 < K₁ →
      (∀ x : ℝ, 0 ≤ x → μ.real {ω | x ≤ |X ω|} ≤ 2 * Real.exp (-(x / K₁) ^ (1 / θ))) →
      IsSubWeibull X μ θ ((4 : ℝ) ^ θ * K₁) ∧
      (∀ q : ℝ, 1 < q → Integrable (fun ω ↦ |X ω| ^ q) μ ∧
        (∫ ω, |X ω| ^ q ∂μ) ^ (1 / q) ≤ (4 * (2 * θ) ^ θ * K₁) * q ^ θ)) ∧
    (∀ {K₂ : ℝ}, 0 < K₂ →
      (∀ q : ℝ, 1 < q → Integrable (fun ω ↦ |X ω| ^ q) μ ∧
        (∫ ω, |X ω| ^ q ∂μ) ^ (1 / q) ≤ K₂ * q ^ θ) →
      ∀ x : ℝ, 0 ≤ x →
        μ.real {ω | x ≤ |X ω|} ≤
          2 * Real.exp (-(x / ((2 / Real.log 2) ^ θ * Real.exp 1 * K₂)) ^ (1 / θ))) ∧
    (∀ {K₃ : ℝ}, 0 < K₃ →
      (∀ l : ℝ, 0 < l → l ≤ (Real.log 2) ^ θ / K₃ →
        Integrable (fun ω ↦ Real.exp ((l * |X ω|) ^ (1 / θ))) μ ∧
          (∫ ω, Real.exp ((l * |X ω|) ^ (1 / θ)) ∂μ) ≤ Real.exp ((l * K₃) ^ (1 / θ))) →
      IsSubWeibull X μ θ (K₃ / (Real.log 2) ^ θ)) :=
  ⟨fun hK₄ ↦ ⟨(hasSubWeibullTailChar_of_isSubWeibull hK₄).1,
      (hasSubWeibullMGFChar_of_isSubWeibull hK₄).1⟩,
    fun hK₁ htail ↦ ⟨isSubWeibull_of_tailBound hθ hX hK₁ htail,
      momentBound_of_tailBound hθ hX hK₁ htail⟩,
    fun hK₂ hmom ↦ tailBound_of_momentBound hθ hK₂ hmom,
    fun hK₃ hmgf ↦ isSubWeibull_of_mgfBound hθ hK₃ hmgf⟩

/-- **Counterexample to the literal $K_2^{1/q}$ moment exponent**:
on the exponential measure `μ = weibullMeasure 1 (2 * exp 1)` with `θ = 1` and `X = id`, `X`
satisfies `HasSubWeibullTailChar X μ 1`, `HasSubWeibullMomentChar X μ 1`,
`HasSubWeibullMGFChar X μ 1`, and `HasSubWeibullOrliczChar X μ 1`, yet there is no `K₂ > 0`
satisfying the literal inequality
`∀ q > 1, (∫ y, |y| ^ q ∂μ) ^ (1 / q) ≤ K₂ ^ (1 / q) * q ^ (1 : ℝ)`. -/
theorem not_literal_thm_a1_ii_weibullMeasure :
    let K : ℝ := 2 * Real.exp 1
    let μ : Measure ℝ := TauCeti.Probability.weibullMeasure 1 K
    HasSubWeibullTailChar id μ 1 ∧
      HasSubWeibullOrliczChar id μ 1 ∧
      ¬ ∃ K₂ > 0, ∀ q : ℝ, 1 < q →
        (∫ y : ℝ, |y| ^ q ∂μ) ^ (1 / q) ≤ K₂ ^ (1 / q) * q ^ (1 : ℝ) := by
  intro K μ
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure zero_lt_one hK_pos
  have hweib := hasSubWeibullTail_id_weibullMeasure zero_lt_one hK_pos
  have htail2 : HasSubWeibullTail id μ 2 K (1 / 1) := by
    simpa only [div_one] using hweib.1.mono one_le_two le_rfl
  have hchar1 : HasSubWeibullTailChar id μ 1 :=
    ⟨K, hK_pos, fun x hx ↦ htail2.measureReal_ge_le hx⟩
  have hchar4 : HasSubWeibullOrliczChar id μ 1 :=
    hchar1.hasSubWeibullOrliczChar zero_lt_one measurable_id.aemeasurable
  refine ⟨hchar1, hchar4, ?_⟩
  rintro ⟨K₂, hK₂_pos, hlit⟩
  let N : ℕ := Nat.ceil K₂ + 2
  have hN2 : 2 ≤ N := by omega
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans hN_gt1
  have hq := hlit (N : ℝ) hN_gt1
  rw [Real.rpow_one] at hq
  have hmom := hweib.2.2 (N : ℝ) hN_pos
  rw [one_mul, div_one, Real.Gamma_nat_eq_factorial N] at hmom
  have hterm : (N : ℝ) ^ N / (N ! : ℝ) ≤ Real.exp (N : ℝ) := by
    have hmem : N ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_self N)
    exact (Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg hN_pos.le i) (Nat.cast_nonneg _))
      hmem).trans (Real.sum_le_exp_of_nonneg hN_pos.le (N + 1))
  have hfac_pos : (0 : ℝ) < (N ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hexpN : Real.exp (N : ℝ) = (Real.exp 1) ^ N := by
    rw [← Real.exp_nat_mul, mul_one]
  have hN_pow_le : (N : ℝ) ^ N ≤ (Real.exp 1) ^ N * (N ! : ℝ) := by
    rw [← hexpN, ← div_le_iff₀ hfac_pos]
    exact hterm
  have hint_ge : (2 : ℝ) ^ N * (N : ℝ) ^ N ≤ ∫ y : ℝ, |y| ^ (N : ℝ) ∂μ := by
    rw [show ∫ y : ℝ, |y| ^ (N : ℝ) ∂μ = 1 * K ^ (N : ℝ) * Real.Gamma ((N : ℝ) / 1 + 1) from
      hweib.2.2 (N : ℝ) hN_pos, one_mul, div_one, Real.Gamma_nat_eq_factorial N,
      Real.rpow_natCast]
    dsimp [K]
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hN_pow_le (by positivity)
  have hint_nn : 0 ≤ ∫ y : ℝ, |y| ^ (N : ℝ) ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hpowN : ∫ y : ℝ, |y| ^ (N : ℝ) ∂μ ≤ K₂ * (N : ℝ) ^ N := by
    calc ∫ y : ℝ, |y| ^ (N : ℝ) ∂μ
        = (((∫ y : ℝ, |y| ^ (N : ℝ) ∂μ) ^ (1 / (N : ℝ))) ^ (N : ℝ)) := by
          rw [← Real.rpow_mul hint_nn, one_div_mul_cancel hN_pos.ne', Real.rpow_one]
      _ ≤ (K₂ ^ (1 / (N : ℝ)) * (N : ℝ)) ^ (N : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hint_nn _) hq hN_pos.le
      _ = K₂ * (N : ℝ) ^ N := by
          rw [Real.mul_rpow (Real.rpow_nonneg hK₂_pos.le _) hN_pos.le,
            ← Real.rpow_mul hK₂_pos.le, one_div_mul_cancel hN_pos.ne', Real.rpow_one,
            Real.rpow_natCast]
  have h2N_le : (2 : ℝ) ^ N ≤ K₂ :=
    le_of_mul_le_mul_right (hint_ge.trans hpowN) (pow_pos hN_pos N)
  have hN_lt_2N : (N : ℝ) < (2 : ℝ) ^ N := by
    exact_mod_cast Nat.lt_two_pow_self (n := N)
  have hK₂_lt_N : K₂ < (N : ℝ) := by
    dsimp [N]; push_cast; linarith [Nat.le_ceil K₂]
  linarith

end SubWeibullTheoremA1

/-! ### 4. Conditional Sub-Weibull Noise Bridge (Assumption 3.3 and Lemma B.2) -/

section CondSubWeibull

variable {Ω : Type*}

/-- Conditional Orlicz sub-Weibull random variable given a sub-σ-algebra `mG`:
`0 < θ`, `0 < σ`, `exp ((|X| / σ) ^ (1 / θ))` is `μ`-integrable, and
`μ[exp ((|X| / σ) ^ (1 / θ)) | mG] ≤ᵐ[μ] 2`. -/
@[nolint defsWithUnderscore]
def IsCondSubWeibull (mG : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (X : Ω → ℝ)
    (μ : Measure Ω) (θ σ : ℝ) : Prop :=
  0 < θ ∧ 0 < σ ∧
    Integrable (fun ω ↦ Real.exp ((|X ω| / σ) ^ (1 / θ))) μ ∧
    μ[(fun ω ↦ Real.exp ((|X ω| / σ) ^ (1 / θ))) | mG] ≤ᵐ[μ] fun _ ↦ (2 : ℝ)

/-- Definitional expansion of `IsCondSubWeibull`. -/
theorem isCondSubWeibull_def (mG : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (X : Ω → ℝ)
    (μ : Measure Ω) (θ σ : ℝ) :
    IsCondSubWeibull mG X μ θ σ ↔
      0 < θ ∧ 0 < σ ∧
        Integrable (fun ω ↦ Real.exp ((|X ω| / σ) ^ (1 / θ))) μ ∧
        μ[(fun ω ↦ Real.exp ((|X ω| / σ) ^ (1 / θ))) | mG] ≤ᵐ[μ] fun _ ↦ (2 : ℝ) := by rfl

/-- Characterization of `IsCondSubWeibull`. -/
theorem isCondSubWeibull_iff (mG : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (X : Ω → ℝ)
    (μ : Measure Ω) (θ σ : ℝ) :
    IsCondSubWeibull mG X μ θ σ ↔
      0 < θ ∧ 0 < σ ∧
        Integrable (fun ω ↦ Real.exp ((|X ω| / σ) ^ (1 / θ))) μ ∧
        μ[(fun ω ↦ Real.exp ((|X ω| / σ) ^ (1 / θ))) | mG] ≤ᵐ[μ] fun _ ↦ (2 : ℝ) := by rfl

variable {mG mΩ : MeasurableSpace Ω} {X : Ω → ℝ} {μ : Measure Ω} {θ σ : ℝ}

/-- Tail exponent positivity `0 < θ` from `IsCondSubWeibull`. -/
theorem IsCondSubWeibull.theta_pos (h : IsCondSubWeibull mG X μ θ σ) : 0 < θ := h.1

/-- Scale parameter positivity `0 < σ` from `IsCondSubWeibull`. -/
theorem IsCondSubWeibull.sigma_pos (h : IsCondSubWeibull mG X μ θ σ) : 0 < σ := h.2.1

/-- Reciprocal tail exponent positivity `0 < 1 / θ` from `IsCondSubWeibull`. -/
theorem IsCondSubWeibull.one_div_theta_pos (h : IsCondSubWeibull mG X μ θ σ) : 0 < 1 / θ :=
  one_div_pos.mpr h.1

/-- Integrability of `exp ((|X| / σ) ^ (1 / θ))` from `IsCondSubWeibull`. -/
theorem IsCondSubWeibull.integrable_exp (h : IsCondSubWeibull mG X μ θ σ) :
    Integrable (fun ω ↦ Real.exp ((|X ω| / σ) ^ (1 / θ))) μ := h.2.2.1

/-- Almost-everywhere conditional Orlicz bound `μ[exp ((|X| / σ) ^ (1 / θ)) | mG] ≤ᵐ[μ] 2`. -/
theorem IsCondSubWeibull.condExp_exp_le_two (h : IsCondSubWeibull mG X μ θ σ) :
    μ[(fun ω ↦ Real.exp ((|X ω| / σ) ^ (1 / θ))) | mG] ≤ᵐ[μ] fun _ ↦ (2 : ℝ) := h.2.2.2

/-- On a probability space, `IsCondSubWeibull mG X μ θ σ` (`mG ≤ mΩ`) implies unconditional
`IsSubWeibull X μ θ σ` by the tower property of conditional expectation. -/
theorem IsCondSubWeibull.isSubWeibull [IsProbabilityMeasure μ] (hm : mG ≤ mΩ)
    (h : IsCondSubWeibull mG X μ θ σ) : IsSubWeibull X μ θ σ := by
  refine ⟨h.theta_pos, h.sigma_pos, h.integrable_exp, ?_⟩
  have hle := integral_mono_ae integrable_condExp (integrable_const (2 : ℝ)) h.condExp_exp_le_two
  rw [integral_condExp hm] at hle
  simpa only [integral_const, probReal_univ, one_smul] using hle

/-- Conditional Markov tail bridge: on a finite measure space, if `hm : mG ≤ mΩ`,
`hX : Measurable X`, and `IsCondSubWeibull mG X μ θ σ`, then
`ProbabilityTheory.HasCondSubWeibullTail mG X μ 2 σ (1 / θ)` holds. -/
theorem IsCondSubWeibull.hasCondSubWeibullTail [IsFiniteMeasure μ] (hm : mG ≤ mΩ)
    (hX : Measurable X) (h : IsCondSubWeibull mG X μ θ σ) :
    HasCondSubWeibullTail mG X μ 2 σ (1 / θ) := by
  rw [hasCondSubWeibullTail_iff]
  refine ⟨two_pos, h.sigma_pos, h.one_div_theta_pos, fun t ht s hs ↦ ?_⟩
  let c : ℝ := Real.exp ((t / σ) ^ (1 / θ))
  let f : Ω → ℝ := fun ω ↦ Real.exp ((|X ω| / σ) ^ (1 / θ))
  have hA : MeasurableSet {ω | t ≤ |X ω|} :=
    measurableSet_Ici.preimage (continuous_abs.measurable.comp hX)
  have hpt : ∀ ω ∈ s, ({ω' | t ≤ |X ω'|}).indicator (fun _ ↦ c) ω ≤ f ω := by
    intro ω _
    by_cases hω : ω ∈ {ω' | t ≤ |X ω'|}
    · rw [indicator_of_mem hω]
      exact Real.exp_le_exp.mpr (Real.rpow_le_rpow (div_nonneg ht h.sigma_pos.le)
        (div_le_div_of_nonneg_right hω h.sigma_pos.le) h.one_div_theta_pos.le)
    · rw [indicator_of_notMem hω]; exact Real.exp_nonneg _
  have hset_le : c * μ.real ({ω | t ≤ |X ω|} ∩ s) ≤ 2 * μ.real s := by
    have hind_int : IntegrableOn (({ω' | t ≤ |X ω'|}).indicator (fun _ ↦ c)) s μ :=
      ((integrable_const c).indicator hA).integrableOn
    have h1 := setIntegral_mono_on hind_int h.integrable_exp.integrableOn (hm s hs) hpt
    rw [setIntegral_indicator hA, setIntegral_const, smul_eq_mul, mul_comm, inter_comm] at h1
    have h2 : ∫ ω in s, f ω ∂μ ≤ 2 * μ.real s := by
      rw [← setIntegral_condExp hm h.integrable_exp hs]
      have hmono := setIntegral_mono_ae (s := s) (μ := μ)
        integrable_condExp.integrableOn (integrable_const (2 : ℝ)).integrableOn h.condExp_exp_le_two
      simpa only [setIntegral_const, smul_eq_mul, mul_comm] using hmono
    exact h1.trans h2
  have hreal : μ.real ({ω | t ≤ |X ω|} ∩ s) ≤ 2 * Real.exp (-(t / σ) ^ (1 / θ)) * μ.real s := by
    have hmul := mul_le_mul_of_nonneg_left hset_le (Real.exp_nonneg (-(t / σ) ^ (1 / θ)))
    have hleft : Real.exp (-(t / σ) ^ (1 / θ)) * (c * μ.real ({ω | t ≤ |X ω|} ∩ s)) =
        μ.real ({ω | t ≤ |X ω|} ∩ s) := by
      rw [← mul_assoc, show Real.exp (-(t / σ) ^ (1 / θ)) * c = 1 by
        dsimp [c]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero], one_mul]
    rw [hleft] at hmul
    exact hmul.trans_eq (by ring)
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ ({ω | t ≤ |X ω|} ∩ s)),
    ← ENNReal.ofReal_toReal (measure_ne_top μ s),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Conditional tail indicator bound: under `IsCondSubWeibull mG X μ θ σ`, for all `t ≥ 0`,
`μ[({ω | t ≤ |X ω|}).indicator 1 | mG] ≤ᵐ[μ] 2 * exp (-(t / σ) ^ (1 / θ))`. -/
theorem IsCondSubWeibull.condExp_indicator_ge_le [IsFiniteMeasure μ] (hm : mG ≤ mΩ)
    (hX : Measurable X) (h : IsCondSubWeibull mG X μ θ σ) {t : ℝ} (ht : 0 ≤ t) :
    μ[({ω | t ≤ |X ω|}).indicator (fun _ ↦ (1 : ℝ)) | mG] ≤ᵐ[μ]
      fun _ ↦ 2 * Real.exp (-(t / σ) ^ (1 / θ)) :=
  ((hasCondSubWeibullTail_iff_condExp_indicator_le (c := 2) (K := σ) (r := 1 / θ) hm hX).mp
    (h.hasCondSubWeibullTail hm hX)).2.2.2 t ht

/-- Strict conditional tail indicator bound: under `IsCondSubWeibull mG X μ θ σ`, for all `t ≥ 0`,
`μ[({ω | t < |X ω|}).indicator 1 | mG] ≤ᵐ[μ] 2 * exp (-(t / σ) ^ (1 / θ))`. -/
theorem IsCondSubWeibull.condExp_indicator_gt_le [IsFiniteMeasure μ] (hm : mG ≤ mΩ)
    (hX : Measurable X) (h : IsCondSubWeibull mG X μ θ σ) {t : ℝ} (ht : 0 ≤ t) :
    μ[({ω | t < |X ω|}).indicator (fun _ ↦ (1 : ℝ)) | mG] ≤ᵐ[μ]
      fun _ ↦ 2 * Real.exp (-(t / σ) ^ (1 / θ)) :=
  ((hasCondSubWeibullTail_iff_condExp_indicator_lt (c := 2) (K := σ) (r := 1 / θ)
    hm hX one_le_two).mp (h.hasCondSubWeibullTail hm hX)).2.2.2 t ht

/-- Conditional second-moment bound: under `IsCondSubWeibull mG X μ θ σ`,
`μ[X ^ 2 | mG] ≤ᵐ[μ] 2 * Real.Gamma (2 * θ + 1) * σ ^ 2`. -/
theorem IsCondSubWeibull.condExp_sq_le [IsFiniteMeasure μ] (hm : mG ≤ mΩ)
    (hX : Measurable X) (h : IsCondSubWeibull mG X μ θ σ) :
    μ[(fun ω ↦ (X ω) ^ 2) | mG] ≤ᵐ[μ] fun _ ↦ 2 * Real.Gamma (2 * θ + 1) * σ ^ 2 := by
  have hle := (h.hasCondSubWeibullTail hm hX).condExp_abs_pow_le hm hX.aemeasurable 2
  simp only [sq_abs, Nat.cast_ofNat, div_div_eq_mul_div, div_one] at hle
  exact hle.mono fun _ hω ↦ hω.trans_eq (by ring)

end CondSubWeibull

/-! ### 5. Freedman's Inequality (Lemma A.5) -/

section FreedmanInequality

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Elementary quadratic upper bound on the exponential: for all `u ≤ 1`,
`Real.exp u ≤ 1 + u + u ^ 2`. -/
theorem exp_le_one_add_add_sq_of_le_one {u : ℝ} (hu : u ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have h := Real.exp_le_one_add_add_sq_div_of_le hu zero_le_one (by norm_num)
  norm_num at h
  linarith [sq_nonneg u]

/-- The Freedman exponential test process at horizon `k` for a martingale difference sequence `Z`
with parameter `l = ρ / ℓ`:
`exp (l * ∑ t < k, Z t ω - l ^ 2 * ∑ t < k, μ[Z t ^ 2 | ℱ t] ω)`. -/
@[nolint defsWithUnderscore]
def freedmanExpProcess (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω)
    (l : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  Real.exp (l * (∑ t ∈ Finset.range k, Z t ω) -
    l ^ 2 * (∑ t ∈ Finset.range k, μ[(fun ω' ↦ (Z t ω') ^ 2) | ℱ t] ω))

/-- Definitional expansion of `freedmanExpProcess`. -/
theorem freedmanExpProcess_def (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω)
    (l : ℝ) (k : ℕ) (ω : Ω) :
    freedmanExpProcess Z ℱ μ l k ω =
      Real.exp (l * (∑ t ∈ Finset.range k, Z t ω) -
        l ^ 2 * (∑ t ∈ Finset.range k, μ[(fun ω' ↦ (Z t ω') ^ 2) | ℱ t] ω)) := by rfl

/-- At `k = 0`, `freedmanExpProcess Z ℱ μ l 0 ω = 1`. -/
@[simp, grind =]
theorem freedmanExpProcess_zero (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω)
    (l : ℝ) (ω : Ω) : freedmanExpProcess Z ℱ μ l 0 ω = 1 := by
  simp [freedmanExpProcess_def]

/-- Positivity of `freedmanExpProcess`. -/
theorem freedmanExpProcess_pos (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω)
    (l : ℝ) (k : ℕ) (ω : Ω) : 0 < freedmanExpProcess Z ℱ μ l k ω :=
  Real.exp_pos _

/-- Nonnegativity of `freedmanExpProcess`. -/
theorem freedmanExpProcess_nonneg (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω)
    (l : ℝ) (k : ℕ) (ω : Ω) : 0 ≤ freedmanExpProcess Z ℱ μ l k ω :=
  (Real.exp_pos _).le

private lemma stronglyMeasurable_freedmanExpProcess {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    (hZ : IsMartingaleDifference Z ℱ μ) (l : ℝ) (k : ℕ) :
    StronglyMeasurable[ℱ k] (freedmanExpProcess Z ℱ μ l k) := by
  have hsum1 : StronglyMeasurable[ℱ k] (fun ω ↦ ∑ t ∈ Finset.range k, Z t ω) := by
    rw [show (fun ω ↦ ∑ t ∈ Finset.range k, Z t ω) = ∑ t ∈ Finset.range k, Z t by ext ω; simp]
    exact Finset.stronglyMeasurable_sum (Finset.range k) fun t ht ↦
      (hZ.stronglyMeasurable_succ t).mono (ℱ.mono (Finset.mem_range.mp ht))
  have hsum2 : StronglyMeasurable[ℱ k]
      (fun ω ↦ ∑ t ∈ Finset.range k, μ[(fun ω' ↦ (Z t ω') ^ 2) | ℱ t] ω) := by
    rw [show (fun ω ↦ ∑ t ∈ Finset.range k, μ[(fun ω' ↦ (Z t ω') ^ 2) | ℱ t] ω) =
        ∑ t ∈ Finset.range k, μ[(fun ω' ↦ (Z t ω') ^ 2) | ℱ t] by ext ω; simp]
    exact Finset.stronglyMeasurable_sum (Finset.range k) fun t ht ↦
      stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_of_lt (Finset.mem_range.mp ht)))
  exact Real.continuous_exp.comp_stronglyMeasurable
    ((hsum1.const_mul l).sub (hsum2.const_mul (l ^ 2)))

private lemma ae_freedmanExpProcess_le_exp {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ} {T : ℕ}
    {ℓ ρ : ℝ} (hℓ : 0 < ℓ) (hρ0 : 0 < ρ) (hbdd : ∀ t < T, ∀ᵐ ω ∂μ, |Z t ω| ≤ ℓ) :
    ∀ k ≤ T, ∀ᵐ ω ∂μ, freedmanExpProcess Z ℱ μ (ρ / ℓ) k ω ≤ Real.exp ((k : ℝ) * ρ) := by
  intro k hk
  induction k with
  | zero =>
      filter_upwards with ω
      simp [freedmanExpProcess_zero]
  | succ k ih =>
      have hk_lt : k < T := Nat.lt_of_succ_le hk
      have hcond_nn : 0 ≤ᵐ[μ] μ[(fun ω' ↦ (Z k ω') ^ 2) | ℱ k] :=
        condExp_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      filter_upwards [ih (Nat.le_of_succ_le hk), hbdd k hk_lt, hcond_nn] with ω hprev hzk hvk
      have hfactor : freedmanExpProcess Z ℱ μ (ρ / ℓ) (k + 1) ω =
          freedmanExpProcess Z ℱ μ (ρ / ℓ) k ω *
            Real.exp ((ρ / ℓ) * Z k ω - (ρ / ℓ) ^ 2 * μ[(fun ω' ↦ (Z k ω') ^ 2) | ℱ k] ω) := by
        simp only [freedmanExpProcess_def, Finset.sum_range_succ, ← Real.exp_add]
        congr 1; ring
      have hstep : Real.exp ((ρ / ℓ) * Z k ω -
          (ρ / ℓ) ^ 2 * μ[(fun ω' ↦ (Z k ω') ^ 2) | ℱ k] ω) ≤ Real.exp ρ := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : (ρ / ℓ) * Z k ω ≤ ρ := by
          calc (ρ / ℓ) * Z k ω ≤ (ρ / ℓ) * |Z k ω| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
            _ ≤ (ρ / ℓ) * ℓ := mul_le_mul_of_nonneg_left hzk (by positivity)
            _ = ρ := div_mul_cancel₀ ρ hℓ.ne'
        have h2 : 0 ≤ (ρ / ℓ) ^ 2 * μ[(fun ω' ↦ (Z k ω') ^ 2) | ℱ k] ω :=
          mul_nonneg (sq_nonneg _) hvk
        linarith
      rw [hfactor]
      calc freedmanExpProcess Z ℱ μ (ρ / ℓ) k ω *
            Real.exp ((ρ / ℓ) * Z k ω - (ρ / ℓ) ^ 2 * μ[(fun ω' ↦ (Z k ω') ^ 2) | ℱ k] ω)
          ≤ Real.exp ((k : ℝ) * ρ) * Real.exp ρ :=
            mul_le_mul hprev hstep (Real.exp_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp (((k + 1 : ℕ) : ℝ) * ρ) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring

/-- Exponential supermartingale expectation bound for Freedman's inequality: for an adapted
martingale difference sequence `Z` with `|Z t| ≤ ℓ` almost surely for `t < T` (`0 < ℓ`) and
`ρ ∈ (0, 1)`, `freedmanExpProcess Z ℱ μ (ρ / ℓ) k` is `μ`-integrable and has expectation at most `1`
for every `k ≤ T`. -/
theorem integrable_and_integral_freedmanExpProcess_le_one [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ} (hZ : IsMartingaleDifference Z ℱ μ)
    {T : ℕ} {ℓ ρ : ℝ} (hℓ : 0 < ℓ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hbdd : ∀ t < T, ∀ᵐ ω ∂μ, |Z t ω| ≤ ℓ) (k : ℕ) (hk : k ≤ T) :
    Integrable (freedmanExpProcess Z ℱ μ (ρ / ℓ) k) μ ∧
      (∫ ω, freedmanExpProcess Z ℱ μ (ρ / ℓ) k ω ∂μ) ≤ 1 := by
  let l : ℝ := ρ / ℓ
  have hl_pos : 0 < l := div_pos hρ0 hℓ
  have hint_all (n : ℕ) (hn : n ≤ T) : Integrable (freedmanExpProcess Z ℱ μ l n) μ := by
    refine Integrable.of_bound
      ((stronglyMeasurable_freedmanExpProcess hZ l n).mono (ℱ.le n)).aestronglyMeasurable
      (Real.exp ((n : ℝ) * ρ)) ?_
    filter_upwards [ae_freedmanExpProcess_le_exp hℓ hρ0 hbdd n hn] with ω hω
    rw [Real.norm_of_nonneg (freedmanExpProcess_nonneg Z ℱ μ l n ω)]
    exact hω
  refine ⟨hint_all k hk, ?_⟩
  induction k with
  | zero =>
      simp [freedmanExpProcess_zero]
  | succ k ih =>
      have hk_lt : k < T := Nat.lt_of_succ_le hk
      have hk_le : k ≤ T := Nat.le_of_succ_le hk
      let v : Ω → ℝ := μ[(fun ω' ↦ (Z k ω') ^ 2) | ℱ k]
      let W : Ω → ℝ := fun ω ↦ freedmanExpProcess Z ℱ μ l k ω * Real.exp (-(l ^ 2) * v ω)
      let G : Ω → ℝ := fun ω ↦ Real.exp (l * Z k ω)
      have hW_meas : StronglyMeasurable[ℱ k] W :=
        (stronglyMeasurable_freedmanExpProcess hZ l k).mul
          (Real.continuous_exp.comp_stronglyMeasurable
            (stronglyMeasurable_condExp.const_mul (-(l ^ 2))))
      have hfact : freedmanExpProcess Z ℱ μ l (k + 1) = W * G := by
        ext ω
        simp only [W, G, v, Pi.mul_apply, freedmanExpProcess_def, Finset.sum_range_succ]
        rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      have hG_meas : StronglyMeasurable G :=
        Real.continuous_exp.comp_stronglyMeasurable
          (((hZ.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).const_mul l)
      have hG_int : Integrable G μ := by
        refine Integrable.of_bound hG_meas.aestronglyMeasurable (Real.exp ρ) ?_
        filter_upwards [hbdd k hk_lt] with ω hω
        rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
        calc l * Z k ω ≤ l * |Z k ω| := mul_le_mul_of_nonneg_left (le_abs_self _) hl_pos.le
          _ ≤ l * ℓ := mul_le_mul_of_nonneg_left hω hl_pos.le
          _ = ρ := div_mul_cancel₀ ρ hℓ.ne'
      have hWG_int : Integrable (W * G) μ := by
        rw [← hfact]; exact hint_all (k + 1) hk
      have hpull : μ[freedmanExpProcess Z ℱ μ l (k + 1) | ℱ k] =ᵐ[μ] W * μ[G | ℱ k] := by
        rw [hfact]
        exact condExp_mul_of_stronglyMeasurable_left hW_meas hWG_int hG_int
      have hZk2_int : Integrable (fun ω ↦ (Z k ω) ^ 2) μ := by
        refine Integrable.of_bound
          (((hZ.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).pow 2).aestronglyMeasurable
          (ℓ ^ 2) ?_
        filter_upwards [hbdd k hk_lt] with ω hω
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hω 2
      let Q : Ω → ℝ := fun ω ↦ 1 + l * Z k ω + l ^ 2 * (Z k ω) ^ 2
      have hQ_int : Integrable Q μ :=
        ((integrable_const 1).add ((hZ.integrable k).const_mul l)).add
          (hZk2_int.const_mul (l ^ 2))
      have hG_le_Q : G ≤ᵐ[μ] Q := by
        filter_upwards [hbdd k hk_lt] with ω hω
        have hle1 : l * Z k ω ≤ 1 := by
          calc l * Z k ω ≤ l * |Z k ω| := mul_le_mul_of_nonneg_left (le_abs_self _) hl_pos.le
            _ ≤ l * ℓ := mul_le_mul_of_nonneg_left hω hl_pos.le
            _ = ρ := div_mul_cancel₀ ρ hℓ.ne'
            _ ≤ 1 := hρ1.le
        have hexp := exp_le_one_add_add_sq_of_le_one hle1
        simpa only [G, Q, mul_pow] using hexp
      have hcond_le : μ[G | ℱ k] ≤ᵐ[μ] μ[Q | ℱ k] := condExp_mono hG_int hQ_int hG_le_Q
      have hcond_Q : μ[Q | ℱ k] =ᵐ[μ] fun ω ↦ 1 + l ^ 2 * v ω := by
        have h12 : Integrable (fun ω ↦ 1 + l * Z k ω) μ :=
          (integrable_const 1).add ((hZ.integrable k).const_mul l)
        have h3 : Integrable (fun ω ↦ l ^ 2 * (Z k ω) ^ 2) μ := hZk2_int.const_mul (l ^ 2)
        have ha1 := condExp_add h12 h3 (ℱ k)
        have ha2 := condExp_add (integrable_const (1 : ℝ)) ((hZ.integrable k).const_mul l) (ℱ k)
        have hc1 : μ[(fun _ : Ω ↦ (1 : ℝ)) | ℱ k] = fun _ ↦ 1 := condExp_const (ℱ.le k) 1
        have hsZ : μ[(fun ω ↦ l * Z k ω) | ℱ k] =ᵐ[μ] l • μ[Z k | ℱ k] :=
          condExp_smul l (Z k) (ℱ k)
        have hsv : μ[(fun ω ↦ l ^ 2 * (Z k ω) ^ 2) | ℱ k] =ᵐ[μ] (l ^ 2) • v :=
          condExp_smul (l ^ 2) (fun ω ↦ (Z k ω) ^ 2) (ℱ k)
        filter_upwards [ha1, ha2, hsZ, hsv, hZ.condExp_ae_eq_zero k] with ω h_a1 h_a2 h_sZ h_sv h0
        have h_a1' : μ[Q | ℱ k] ω = μ[(fun _ ↦ (1 : ℝ)) + (fun ω ↦ l * Z k ω) | ℱ k] ω +
            μ[(fun ω ↦ l ^ 2 * (Z k ω) ^ 2) | ℱ k] ω := h_a1
        have h_a2' : μ[(fun _ ↦ (1 : ℝ)) + (fun ω ↦ l * Z k ω) | ℱ k] ω =
            1 + μ[(fun ω ↦ l * Z k ω) | ℱ k] ω := by
          rw [h_a2, Pi.add_apply, hc1]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h_sZ h_sv h0
        rw [h_a1', h_a2', h_sZ, h0, mul_zero, add_zero, h_sv]
      have hstep_ae : μ[freedmanExpProcess Z ℱ μ l (k + 1) | ℱ k] ≤ᵐ[μ]
          freedmanExpProcess Z ℱ μ l k := by
        filter_upwards [hpull, hcond_le, hcond_Q] with ω hp hle hq
        rw [hp, Pi.mul_apply]
        have hG_bound : μ[G | ℱ k] ω ≤ Real.exp (l ^ 2 * v ω) :=
          (hle.trans_eq hq).trans ((add_comm (1 : ℝ) (l ^ 2 * v ω)) ▸ Real.add_one_le_exp _)
        have hW_nn : 0 ≤ W ω :=
          mul_nonneg (freedmanExpProcess_nonneg Z ℱ μ l k ω) (Real.exp_nonneg _)
        calc W ω * μ[G | ℱ k] ω
            ≤ W ω * Real.exp (l ^ 2 * v ω) := mul_le_mul_of_nonneg_left hG_bound hW_nn
          _ = freedmanExpProcess Z ℱ μ l k ω *
                (Real.exp (-(l ^ 2) * v ω) * Real.exp (l ^ 2 * v ω)) := by
              simp only [W, mul_assoc]
          _ = freedmanExpProcess Z ℱ μ l k ω := by
              rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
      have hint_step : ∫ ω, freedmanExpProcess Z ℱ μ l (k + 1) ω ∂μ ≤
          ∫ ω, freedmanExpProcess Z ℱ μ l k ω ∂μ := by
        rw [← integral_condExp (ℱ.le k)]
        exact integral_mono_ae integrable_condExp (hint_all k hk_le) hstep_ae
      exact hint_step.trans (ih hk_le)

/-- **Freedman's inequality (tail form)**: on a probability space, for a martingale difference
sequence `Z` adapted to `ℱ` with `|Z t| ≤ ℓ` almost surely for all `t < T` (`0 < ℓ`), and any
`ρ ∈ (0, 1)` and `δ > 0`, the upper-tail probability beyond
`(ρ / ℓ) * ∑ t < T, μ[Z t ^ 2 | ℱ t] ω + (ℓ / ρ) * log (1 / δ)` is at most `δ`. -/
theorem freedman_inequality_tail [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Z : ℕ → Ω → ℝ} (hZ : IsMartingaleDifference Z ℱ μ) {T : ℕ} {ℓ ρ δ : ℝ}
    (hℓ : 0 < ℓ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ0 : 0 < δ)
    (hbdd : ∀ t < T, ∀ᵐ ω ∂μ, |Z t ω| ≤ ℓ) :
    μ.real {ω | (ρ / ℓ) * (∑ t ∈ Finset.range T, μ[(fun ω' ↦ (Z t ω') ^ 2) | ℱ t] ω) +
        (ℓ / ρ) * Real.log (1 / δ) < ∑ t ∈ Finset.range T, Z t ω} ≤ δ := by
  let l : ℝ := ρ / ℓ
  have hl_pos : 0 < l := div_pos hρ0 hℓ
  obtain ⟨hintM, hleM⟩ :=
    integrable_and_integral_freedmanExpProcess_le_one hZ hℓ hρ0 hρ1 hbdd T le_rfl
  let S : Set Ω := {ω | (ρ / ℓ) * (∑ t ∈ Finset.range T, μ[(fun ω' ↦ (Z t ω') ^ 2) | ℱ t] ω) +
      (ℓ / ρ) * Real.log (1 / δ) < ∑ t ∈ Finset.range T, Z t ω}
  have hsub : S ⊆ {ω | 1 / δ ≤ freedmanExpProcess Z ℱ μ l T ω} := fun ω hω ↦ by
    dsimp only [S, mem_ofPred_eq] at hω ⊢
    rw [freedmanExpProcess_def, ← Real.exp_log (one_div_pos.mpr hδ0), Real.exp_le_exp]
    have hmul := mul_lt_mul_of_pos_left hω hl_pos
    have hcancel : l * (ℓ / ρ) = 1 := by dsimp [l]; field_simp
    have hrew : l * ((ρ / ℓ) * (∑ t ∈ Finset.range T, μ[(fun ω' ↦ (Z t ω') ^ 2) | ℱ t] ω) +
        (ℓ / ρ) * Real.log (1 / δ)) =
        l ^ 2 * (∑ t ∈ Finset.range T, μ[(fun ω' ↦ (Z t ω') ^ 2) | ℱ t] ω) +
          Real.log (1 / δ) := by
      calc l * ((ρ / ℓ) * (∑ t ∈ Finset.range T, μ[(fun ω' ↦ (Z t ω') ^ 2) | ℱ t] ω) +
            (ℓ / ρ) * Real.log (1 / δ))
          = (l * (ρ / ℓ)) * (∑ t ∈ Finset.range T, μ[(fun ω' ↦ (Z t ω') ^ 2) | ℱ t] ω) +
              (l * (ℓ / ρ)) * Real.log (1 / δ) := by ring
        _ = l ^ 2 * (∑ t ∈ Finset.range T, μ[(fun ω' ↦ (Z t ω') ^ 2) | ℱ t] ω) +
              Real.log (1 / δ) := by
            rw [hcancel, one_mul]; dsimp [l]; ring
    linarith
  have hmarkov := mul_measure_ge_le_ofReal_integral
    (freedmanExpProcess_nonneg Z ℱ μ l T) hintM (1 / δ)
  have hle1 : ENNReal.ofReal (1 / δ) * μ S ≤ ENNReal.ofReal 1 :=
    ((mul_le_mul_right (measure_mono hsub) _).trans hmarkov).trans (ENNReal.ofReal_le_ofReal hleM)
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (one_div_pos.mpr hδ0).le,
    ENNReal.toReal_ofReal zero_le_one, ← measureReal_def] at hto
  exact le_of_mul_le_mul_left (hto.trans_eq (one_div_mul_cancel hδ0.ne').symm)
    (one_div_pos.mpr hδ0)

/-- **Freedman's inequality**: on a probability space, for a martingale difference sequence `Z`
adapted to `ℱ` with `|Z t| ≤ ℓ` almost surely for all `t < T` (`0 < ℓ`), and any `ρ ∈ (0, 1)` and
`δ > 0`, `∑ t < T, Z t ω ≤ (ρ / ℓ) * ∑ t < T, μ[Z t ^ 2 | ℱ t] ω + (ℓ / ρ) * log (1 / δ)` holds
with probability at least `1 - δ`. -/
theorem freedman_inequality [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {Z : ℕ → Ω → ℝ} (hZ : IsMartingaleDifference Z ℱ μ) {T : ℕ} {ℓ ρ δ : ℝ}
    (hℓ : 0 < ℓ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ0 : 0 < δ)
    (hbdd : ∀ t < T, ∀ᵐ ω ∂μ, |Z t ω| ≤ ℓ) :
    1 - δ ≤ μ.real {ω | ∑ t ∈ Finset.range T, Z t ω ≤
      (ρ / ℓ) * (∑ t ∈ Finset.range T, μ[(fun ω' ↦ (Z t ω') ^ 2) | ℱ t] ω) +
        (ℓ / ρ) * Real.log (1 / δ)} := by
  let A : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.range T, Z t ω
  let B : Ω → ℝ := fun ω ↦
    (ρ / ℓ) * (∑ t ∈ Finset.range T, μ[(fun ω' ↦ (Z t ω') ^ 2) | ℱ t] ω) +
      (ℓ / ρ) * Real.log (1 / δ)
  have hA_meas : StronglyMeasurable A := by
    rw [show A = ∑ t ∈ Finset.range T, Z t by ext ω; simp [A]]
    exact Finset.stronglyMeasurable_sum (Finset.range T) fun t _ ↦
      (hZ.stronglyMeasurable_succ t).mono (ℱ.le (t + 1))
  have hB_meas : StronglyMeasurable B := by
    have hsum : StronglyMeasurable
        (fun ω ↦ ∑ t ∈ Finset.range T, μ[(fun ω' ↦ (Z t ω') ^ 2) | ℱ t] ω) := by
      rw [show (fun ω ↦ ∑ t ∈ Finset.range T, μ[(fun ω' ↦ (Z t ω') ^ 2) | ℱ t] ω) =
          ∑ t ∈ Finset.range T, μ[(fun ω' ↦ (Z t ω') ^ 2) | ℱ t] by ext ω; simp]
      exact Finset.stronglyMeasurable_sum (Finset.range T) fun t _ ↦
        stronglyMeasurable_condExp.mono (ℱ.le t)
    exact (hsum.const_mul (ρ / ℓ)).add stronglyMeasurable_const
  have hE_meas : MeasurableSet {ω | A ω ≤ B ω} :=
    measurableSet_le hA_meas.measurable hB_meas.measurable
  have hcompl : ({ω | A ω ≤ B ω})ᶜ = {ω | B ω < A ω} := by
    ext ω; simp [not_le]
  have hprob : μ.real {ω | B ω < A ω} = 1 - μ.real {ω | A ω ≤ B ω} := by
    rw [← hcompl, measureReal_compl hE_meas, probReal_univ]
  have htail : μ.real {ω | B ω < A ω} ≤ δ :=
    freedman_inequality_tail hZ hℓ hρ0 hρ1 hδ0 hbdd
  linarith

end FreedmanInequality

end Papers.arxiv_2606_13287

end
