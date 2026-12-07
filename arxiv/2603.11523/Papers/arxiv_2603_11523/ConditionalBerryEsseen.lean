module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingen Pan, "Strict Optimality of Frequency
   and Distribution Estimation Under Local Differential Privacy", arXiv:2603.11523 (v2),
   https://arxiv.org/abs/2603.11523v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.HajekConvolution.BowlShaped
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Osipov
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Conditional Berry-Esseen $L_1$ Risk Bounds (`arXiv:2603.11523v2`)

This module establishes the Gaussian absolute-loss convolution and quantitative $L_1$
Berry-Esseen lower bounds used in the unconditional asymptotic minimax analysis for
`arXiv:2603.11523v2`:

- `gaussianAbsLoss`: the smoothed absolute loss
  $a \mapsto \mathbb{E}_{Y \sim \mathcal{N}(0, v)}[|a - Y|]$, together with its nonnegativity,
  symmetry, $1$-Lipschitz continuity, convexity, bowl-shaped coordinate sum
  (`isBowlShaped_sum_gaussianAbsLoss`), and Gaussian convolution evaluation
  (`lintegral_gaussianAbsLoss_gaussianReal`).
- `abs_integral_abs_sub_gaussianReal_le`: a quantitative $L_1$-expectation comparison between a
  centered finite-variance probability law $\mu$ and $\mathcal{N}(0, v)$ in terms of the
  Kolmogorov-Smirnov distances of $\mu$ and its reflection.
- `indicatorAvg_integral_abs_sub_ge`: a uniform asymptotic lower bound on
  $\mathbb{E}[|u - n^{-1/2} \sum_i (\mathbf{1}\{X_i = x\} - q_i)|]$ via Berry-Esseen and
  Osipov's Gaussian CDF perturbation bound.
-/

public section

namespace Papers.arxiv_2603_11523

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory TauCeti.Probability

section GaussianAbsLoss

/-- Smoothed absolute loss $a \mapsto \int |a - y|\, d\mathcal{N}(0, v)(y)$. -/
noncomputable def gaussianAbsLoss (v : ℝ≥0) (a : ℝ) : ℝ :=
  ∫ y, |a - y| ∂(gaussianReal 0 v)

/-- Unfolding formula for `gaussianAbsLoss`. -/
lemma gaussianAbsLoss_def (v : ℝ≥0) (a : ℝ) :
    gaussianAbsLoss v a = ∫ y, |a - y| ∂(gaussianReal 0 v) := by rfl

private lemma integrable_abs_sub_gaussianReal (v : ℝ≥0) (a : ℝ) :
    Integrable (fun y : ℝ ↦ |a - y|) (gaussianReal 0 v) := by
  refine ((integrable_const |a|).add (integrable_abs_gaussianReal 0 v)).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  exact abs_sub a y

/-- `gaussianAbsLoss` is everywhere nonnegative. -/
lemma gaussianAbsLoss_nonneg (v : ℝ≥0) (a : ℝ) : 0 ≤ gaussianAbsLoss v a := by
  rw [gaussianAbsLoss_def]
  exact integral_nonneg fun _ ↦ abs_nonneg _

/-- `gaussianAbsLoss` is even in its shift argument. -/
lemma gaussianAbsLoss_neg (v : ℝ≥0) (a : ℝ) :
    gaussianAbsLoss v (-a) = gaussianAbsLoss v a := by
  rw [gaussianAbsLoss_def, gaussianAbsLoss_def]
  have hmap : (gaussianReal 0 v).map (fun x ↦ -x) = gaussianReal 0 v := by
    simpa using gaussianReal_map_neg (μ := 0) (v := v)
  conv_lhs => rw [← hmap]
  rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]

/-- `gaussianAbsLoss v` is $1$-Lipschitz. -/
lemma gaussianAbsLoss_abs_sub_le (v : ℝ≥0) (a b : ℝ) :
    |gaussianAbsLoss v a - gaussianAbsLoss v b| ≤ |a - b| := by
  rw [gaussianAbsLoss_def, gaussianAbsLoss_def,
    ← integral_sub (integrable_abs_sub_gaussianReal v a)
      (integrable_abs_sub_gaussianReal v b), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hmono : ∫ y, ‖|a - y| - |b - y|‖ ∂(gaussianReal 0 v) ≤
      ∫ _ : ℝ, |a - b| ∂(gaussianReal 0 v) := by
    refine integral_mono
      ((integrable_abs_sub_gaussianReal v a).sub
        (integrable_abs_sub_gaussianReal v b)).norm
      (integrable_const _) fun y ↦ ?_
    rw [Real.norm_eq_abs]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq (by rw [sub_sub_sub_cancel_right])
  simpa using hmono

/-- `gaussianAbsLoss v` is continuous. -/
lemma continuous_gaussianAbsLoss (v : ℝ≥0) : Continuous (gaussianAbsLoss v) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ ?_).continuous
  simpa [Real.dist_eq] using gaussianAbsLoss_abs_sub_le v a b

/-- `gaussianAbsLoss v` is convex. -/
lemma convex_gaussianAbsLoss (v : ℝ≥0) (a b : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) :
    gaussianAbsLoss v (s * a + t * b) ≤ s * gaussianAbsLoss v a + t * gaussianAbsLoss v b := by
  rw [gaussianAbsLoss_def, gaussianAbsLoss_def, gaussianAbsLoss_def,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_abs_sub_gaussianReal v a).const_mul s)
      ((integrable_abs_sub_gaussianReal v b).const_mul t)]
  refine integral_mono (integrable_abs_sub_gaussianReal v _)
    (((integrable_abs_sub_gaussianReal v a).const_mul s).add
      ((integrable_abs_sub_gaussianReal v b).const_mul t)) fun y ↦ ?_
  have hsplit : s * a + t * b - y = s * (a - y) + t * (b - y) := by
    calc s * a + t * b - y = s * a + t * b - (s + t) * y := by rw [hst, one_mul]
      _ = s * (a - y) + t * (b - y) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans_eq ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]

/-- Any finite coordinate sum of `gaussianAbsLoss (v x)` on `EuclideanSpace ℝ (Fin d)`
is bowl-shaped. -/
theorem isBowlShaped_sum_gaussianAbsLoss {d : ℕ} (v : Fin d → ℝ≥0) :
    IsBowlShaped
      (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ x : Fin d, gaussianAbsLoss (v x) (z x)) := by
  let W : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ∑ x : Fin d, gaussianAbsLoss (v x) (z x)
  refine (isBowlShaped_iff W).mpr ⟨fun u ↦ Finset.sum_nonneg fun x _ ↦
    gaussianAbsLoss_nonneg (v x) (u x), fun a _ ↦ ?_⟩
  refine ⟨isClosed_Iic.preimage (continuous_finsetSum Finset.univ fun x _ ↦
    (continuous_gaussianAbsLoss (v x)).comp
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) x)), ?_, fun u hu ↦ ?_⟩
  · intro u hu u' hu' s t hs ht hst
    simp only [Set.mem_ofPred_eq] at hu hu' ⊢
    calc W (s • u + t • u')
        = ∑ x : Fin d, gaussianAbsLoss (v x) (s * u x + t * u' x) := by
          simp [W, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      _ ≤ ∑ x : Fin d, (s * gaussianAbsLoss (v x) (u x) + t * gaussianAbsLoss (v x) (u' x)) :=
          Finset.sum_le_sum fun x _ ↦ convex_gaussianAbsLoss (v x) (u x) (u' x) hs ht hst
      _ = s * W u + t * W u' := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ a := by nlinarith
  · calc W (-u) = ∑ x : Fin d, gaussianAbsLoss (v x) (-(u x)) := rfl
      _ = ∑ x : Fin d, gaussianAbsLoss (v x) (u x) :=
          Finset.sum_congr rfl fun x _ ↦ gaussianAbsLoss_neg (v x) (u x)
      _ ≤ a := hu

/-- Integrating `gaussianAbsLoss v` against `gaussianReal 0 σ_sq` yields
`ENNReal.ofReal √(2 * (σ_sq + v) / π)`. -/
theorem lintegral_gaussianAbsLoss_gaussianReal (σ_sq v : ℝ≥0) :
    ∫⁻ u, ENNReal.ofReal (gaussianAbsLoss v u) ∂(gaussianReal 0 σ_sq) =
      ENNReal.ofReal √(2 * ((σ_sq : ℝ) + (v : ℝ)) / Real.pi) := by
  have hint_u : Integrable (fun u : ℝ ↦ gaussianAbsLoss v u) (gaussianReal 0 σ_sq) := by
    refine ((integrable_const (gaussianAbsLoss v 0)).add
      (integrable_abs_gaussianReal 0 σ_sq)).mono'
      (continuous_gaussianAbsLoss v).aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (gaussianAbsLoss_nonneg v u)]
    have hlip := gaussianAbsLoss_abs_sub_le v u 0
    rw [sub_zero] at hlip
    change gaussianAbsLoss v u ≤ gaussianAbsLoss v 0 + |u|
    linarith [(le_abs_self _).trans hlip]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_u
    (Filter.Eventually.of_forall fun u ↦ gaussianAbsLoss_nonneg v u)]
  congr 1
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ |p.1 - p.2|)
      ((gaussianReal 0 σ_sq).prod (gaussianReal 0 v)) := by
    refine (integrable_abs_add_abs_gaussianReal 0 0 σ_sq v).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact abs_sub p.1 p.2
  have hprod_eq : (∫ u, gaussianAbsLoss v u ∂(gaussianReal 0 σ_sq)) =
      ∫ p : ℝ × ℝ, |p.1 - p.2| ∂((gaussianReal 0 σ_sq).prod (gaussianReal 0 v)) := by
    rw [integral_prod _ hint_prod]
    rfl
  have hmap_law : ((gaussianReal 0 σ_sq).prod (gaussianReal 0 v)).map
      (fun p : ℝ × ℝ ↦ p.1 - p.2) = gaussianReal 0 (σ_sq + v) := by
    have hcomp : ((gaussianReal 0 σ_sq).prod (gaussianReal 0 v)).map
        (fun p : ℝ × ℝ ↦ p.1 - p.2) =
        ((gaussianReal 0 σ_sq) ∗ ((gaussianReal 0 v).map (fun y ↦ -y))) := by
      rw [Measure.conv]
      conv_rhs =>
        rw [← Measure.map_id (μ := gaussianReal 0 σ_sq),
          Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
          Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    rw [hcomp, gaussianReal_map_neg, neg_zero, gaussianReal_conv_gaussianReal, add_zero]
  rw [hprod_eq, show (∫ p : ℝ × ℝ, |p.1 - p.2| ∂((gaussianReal 0 σ_sq).prod (gaussianReal 0 v))) =
      ∫ z : ℝ, |z| ∂(((gaussianReal 0 σ_sq).prod (gaussianReal 0 v)).map
        (fun p : ℝ × ℝ ↦ p.1 - p.2)) by
      rw [integral_map (by fun_prop) (by fun_prop)],
    hmap_law, integral_abs_gaussianReal]
  norm_cast

end GaussianAbsLoss

section QuantitativeComparison

private lemma integrable_id_of_integrable_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint2 : Integrable (fun y : ℝ ↦ y ^ 2) μ) :
    Integrable (fun y : ℝ ↦ y) μ := by
  refine ((integrable_const (1 : ℝ)).add hint2).mono' measurable_id.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  change |y| ≤ 1 + y ^ 2
  rcases le_or_gt |y| 1 with h | h
  · linarith [sq_nonneg y]
  · nlinarith [sq_abs y]

private lemma max_sub_le_sq_div {K y : ℝ} (hK : 0 < K) :
    max (y - K) 0 ≤ y ^ 2 / K := by
  refine max_le ?_ (by positivity)
  exact (le_div_iff₀ hK).mpr (by nlinarith [sq_nonneg (y - K / 2), sq_nonneg K])

private lemma integrable_max_sub_of_integrable_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hint2 : Integrable (fun y : ℝ ↦ y ^ 2) μ) (u : ℝ) :
    Integrable (fun y : ℝ ↦ max (y - u) 0) μ := by
  have hint1 := integrable_id_of_integrable_sq hint2
  refine ((hint1.sub (integrable_const u)).norm).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
  exact max_le (le_abs_self _) (abs_nonneg _)

private lemma intervalIntegrable_ite_lt (y a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ if t < y then (1 : ℝ) else 0) volume a b := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
    ⟨by simp [Real.volume_uIoc]⟩
  refine intervalIntegrable_iff.mpr
    (Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun t ↦ ?_))
  · exact (Measurable.ite (measurableSet_Iio (a := y)) measurable_const
      measurable_const).aestronglyMeasurable
  · split_ifs <;> norm_num

private lemma intervalIntegral_ite_lt_of_le_left {a b y : ℝ} (hab : a ≤ b) (hya : y ≤ a) :
    (∫ t in a..b, if t < y then (1 : ℝ) else 0) = 0 := by
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
    ite_eq_right_iff.mpr fun hlt ↦ absurd (hlt.trans_le (hya.trans ht.1.le)) (lt_irrefl _)

private lemma intervalIntegral_ite_lt_of_right_le {a b y : ℝ} (hab : a ≤ b) (hby : b ≤ y) :
    (∫ t in a..b, if t < y then (1 : ℝ) else 0) = b - a := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  have hcongr : ∫ t in Set.Ioo a b, (if t < y then (1 : ℝ) else 0) =
      ∫ _ in Set.Ioo a b, (1 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd (ht.2.trans_le hby) hnot
  rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma intervalIntegral_ite_lt (u K y : ℝ) (huK : u ≤ K) :
    (∫ t in u..K, if t < y then (1 : ℝ) else 0) = min (max (y - u) 0) (K - u) := by
  rcases le_total y u with hyu | huy
  · rw [intervalIntegral_ite_lt_of_le_left huK hyu]
    have h1 : max (y - u) 0 = 0 := max_eq_right (sub_nonpos.mpr hyu)
    rw [h1, min_eq_left (sub_nonneg.mpr huK)]
  · rcases le_total K y with hKy | hyK
    · rw [intervalIntegral_ite_lt_of_right_le huK hKy]
      exact (min_eq_right (le_trans (sub_le_sub_right hKy u) (le_max_left _ _))).symm
    · rw [← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_ite_lt y u y) (intervalIntegrable_ite_lt y y K),
        intervalIntegral_ite_lt_of_right_le huy le_rfl,
        intervalIntegral_ite_lt_of_le_left hyK le_rfl, add_zero]
      have h1 : max (y - u) 0 = y - u := max_eq_left (sub_nonneg.mpr huy)
      rw [h1, min_eq_left (sub_le_sub_right hyK u)]

private lemma integral_abs_sub_eq_add_two_mul_max {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint2 : Integrable (fun y : ℝ ↦ y ^ 2) μ) (hmean : ∫ y, y ∂μ = 0) (u : ℝ) :
    ∫ y, |u - y| ∂μ = u + 2 * ∫ y, max (y - u) 0 ∂μ := by
  have hint1 := integrable_id_of_integrable_sq hint2
  have hint_sub : Integrable (fun y : ℝ ↦ u - y) μ := (integrable_const u).sub hint1
  have hint_max : Integrable (fun y : ℝ ↦ max (y - u) 0) μ :=
    integrable_max_sub_of_integrable_sq hint2 u
  have hpt : ∀ y : ℝ, |u - y| = (u - y) + 2 * max (y - u) 0 := fun y ↦ by
    rcases le_total u y with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_add hint_sub (hint_max.const_mul 2),
    integral_sub (integrable_const u) hint1,
    integral_const_mul, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
    one_smul, hmean, sub_zero]

private lemma integral_max_sub_le_sq_div {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint2 : Integrable (fun y : ℝ ↦ y ^ 2) μ) {K u : ℝ} (hK : 0 < K) (hKu : K ≤ u) :
    ∫ y, max (y - u) 0 ∂μ ≤ (∫ y, y ^ 2 ∂μ) / K := by
  calc ∫ y, max (y - u) 0 ∂μ
      ≤ ∫ y, max (y - K) 0 ∂μ :=
        integral_mono (integrable_max_sub_of_integrable_sq hint2 u)
          (integrable_max_sub_of_integrable_sq hint2 K)
          fun y ↦ max_le_max (sub_le_sub_left hKu y) le_rfl
    _ ≤ ∫ y, y ^ 2 / K ∂μ :=
        integral_mono (integrable_max_sub_of_integrable_sq hint2 K) (hint2.div_const K)
          fun _ ↦ max_sub_le_sq_div hK
    _ = (∫ y, y ^ 2 ∂μ) / K := integral_div K _

private lemma integral_ite_lt_eq_one_sub_real {μ : Measure ℝ} [IsProbabilityMeasure μ] (t : ℝ) :
    (∫ y : ℝ, if t < y then (1 : ℝ) else 0 ∂μ) = 1 - μ.real (Set.Iic t) := by
  have hind : (fun y : ℝ ↦ if t < y then (1 : ℝ) else 0) =
      (Set.Ioi t).indicator (fun _ ↦ (1 : ℝ)) := by
    ext y
    simp [Set.indicator_apply]
  rw [hind, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
    ← Set.compl_Iic, measureReal_compl measurableSet_Iic, Measure.real_def, measure_univ,
    ENNReal.toReal_one]

private lemma integral_min_max_sub_eq_intervalIntegral {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {u K : ℝ} (huK : u ≤ K) :
    (∫ y : ℝ, min (max (y - u) 0) (K - u) ∂μ) =
      ∫ t in u..K, (1 - μ.real (Set.Iic t)) := by
  have hint_prod : Integrable
      (Function.uncurry fun t y : ℝ ↦ if t < y then (1 : ℝ) else 0)
      ((volume.restrict (Set.uIoc u K)).prod μ) := by
    have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc u K)) :=
      ⟨by simp [Real.volume_uIoc]⟩
    refine Integrable.of_bound ?_ 1 (Filter.Eventually.of_forall fun p ↦ ?_)
    · exact (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        measurable_const measurable_const).aestronglyMeasurable
    · dsimp only [Function.uncurry]
      split_ifs <;> norm_num
  have hswap := intervalIntegral_integral_swap (a := u) (b := K) hint_prod
  have hpt : ∀ y : ℝ, min (max (y - u) 0) (K - u) =
      ∫ t in u..K, if t < y then (1 : ℝ) else 0 := fun y ↦
    (intervalIntegral_ite_lt u K y huK).symm
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), ← hswap]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  exact integral_ite_lt_eq_one_sub_real t

private lemma abs_integral_abs_sub_gaussianReal_le_of_nonneg {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hint2 : Integrable (fun y : ℝ ↦ y ^ 2) μ)
    (hmean : ∫ y, y ∂μ = 0) (v : ℝ≥0) {δ_KS K : ℝ} (hK : 0 < K)
    (hks_pos : ∀ t : ℝ, |μ.real (Set.Iic t) - cdf (gaussianReal 0 v) t| ≤ δ_KS)
    {u : ℝ} (hu : 0 ≤ u) :
    |∫ y, |u - y| ∂μ - gaussianAbsLoss v u| ≤
      2 * K * δ_KS + 2 * (∫ y, y ^ 2 ∂μ + (v : ℝ)) / K := by
  have hδ : 0 ≤ δ_KS := (abs_nonneg _).trans (hks_pos 0)
  have hint2_g : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 v) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_id_gaussianReal 2 (μ := 0) (v := v)).integrable_norm_rpow (by norm_num) (by norm_num)
  have hmean_g : ∫ z, z ∂(gaussianReal 0 v) = 0 := integral_id_gaussianReal
  have hsq_g : ∫ z, z ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
    simpa using integral_sq_gaussianReal 0 v
  have hdiff_eq : ∫ y, |u - y| ∂μ - gaussianAbsLoss v u =
      2 * (∫ y, max (y - u) 0 ∂μ - ∫ z, max (z - u) 0 ∂(gaussianReal 0 v)) := by
    rw [gaussianAbsLoss_def,
      integral_abs_sub_eq_add_two_mul_max hint2 hmean u,
      integral_abs_sub_eq_add_two_mul_max hint2_g hmean_g u]
    ring
  rw [hdiff_eq, abs_mul, abs_of_nonneg zero_le_two]
  have htail_bd : ∀ w : ℝ, K ≤ w →
      |∫ y, max (y - w) 0 ∂μ - ∫ z, max (z - w) 0 ∂(gaussianReal 0 v)| ≤
        (∫ y, y ^ 2 ∂μ + (v : ℝ)) / K := fun w hw ↦ by
    have h1_nonneg : 0 ≤ ∫ y, max (y - w) 0 ∂μ := integral_nonneg fun _ ↦ le_max_right _ _
    have h2_nonneg : 0 ≤ ∫ z, max (z - w) 0 ∂(gaussianReal 0 v) :=
      integral_nonneg fun _ ↦ le_max_right _ _
    have h1_le := integral_max_sub_le_sq_div hint2 hK hw
    have h2_le := (integral_max_sub_le_sq_div hint2_g hK hw).trans_eq (by rw [hsq_g])
    rw [abs_le]
    have hμ2_nonneg : 0 ≤ ∫ y, y ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    rw [add_div]
    constructor <;> linarith [div_nonneg hμ2_nonneg hK.le, div_nonneg v.coe_nonneg hK.le]
  rcases le_or_gt K u with hKu | huK
  · have hcore := htail_bd u hKu
    have hkd : 0 ≤ K * δ_KS := mul_nonneg hK.le hδ
    rw [mul_div_assoc]
    linarith
  · have huK_le : u ≤ K := huK.le
    have hmin_int : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
        Integrable (fun y : ℝ ↦ min (max (y - u) 0) (K - u)) ν := fun ν _ ↦ by
      refine Integrable.of_bound (by fun_prop) (K - u) (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (le_min (le_max_right _ _) (sub_nonneg.mpr huK_le))]
      exact min_le_right _ _
    have hsplit : ∀ y : ℝ,
        max (y - u) 0 = min (max (y - u) 0) (K - u) + max (y - K) 0 := fun y ↦ by
      rcases le_total y u with hyu | huy <;> rcases le_total y K with hyK | hKy
      · rw [max_eq_right (sub_nonpos.mpr hyu), max_eq_right (sub_nonpos.mpr hyK),
          min_eq_left (sub_nonneg.mpr huK_le), add_zero]
      · linarith
      · rw [max_eq_left (sub_nonneg.mpr huy), max_eq_right (sub_nonpos.mpr hyK),
          min_eq_left (sub_le_sub_right hyK u), add_zero]
      · rw [max_eq_left (sub_nonneg.mpr huy), max_eq_left (sub_nonneg.mpr hKy),
          min_eq_right (sub_le_sub_right hKy u)]
        ring
    have hsplit_int : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
        (h2 : Integrable (fun y : ℝ ↦ y ^ 2) ν),
        ∫ y, max (y - u) 0 ∂ν =
          (∫ y, min (max (y - u) 0) (K - u) ∂ν) + ∫ y, max (y - K) 0 ∂ν := fun ν _ h2 ↦ by
      rw [integral_congr_ae (Filter.Eventually.of_forall hsplit)]
      exact integral_add (hmin_int ν) (integrable_max_sub_of_integrable_sq h2 K)
    rw [hsplit_int μ hint2, hsplit_int (gaussianReal 0 v) hint2_g]
    have hrew : (∫ y, min (max (y - u) 0) (K - u) ∂μ) + ∫ y, max (y - K) 0 ∂μ -
        ((∫ z, min (max (z - u) 0) (K - u) ∂(gaussianReal 0 v)) +
          ∫ z, max (z - K) 0 ∂(gaussianReal 0 v)) =
        (∫ y, min (max (y - u) 0) (K - u) ∂μ -
          ∫ z, min (max (z - u) 0) (K - u) ∂(gaussianReal 0 v)) +
        (∫ y, max (y - K) 0 ∂μ - ∫ z, max (z - K) 0 ∂(gaussianReal 0 v)) := by ring
    rw [hrew]
    have hmain_diff : |∫ y, min (max (y - u) 0) (K - u) ∂μ -
        ∫ z, min (max (z - u) 0) (K - u) ∂(gaussianReal 0 v)| ≤ K * δ_KS := by
      rw [integral_min_max_sub_eq_intervalIntegral huK_le,
        integral_min_max_sub_eq_intervalIntegral huK_le]
      have hanti : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
          Antitone (fun t : ℝ ↦ 1 - ν.real (Set.Iic t)) := fun ν _ a b hab ↦
        sub_le_sub_left (ENNReal.toReal_mono (measure_ne_top ν _)
          (measure_mono (Set.Iic_subset_Iic.mpr hab))) 1
      have hsub_int : (∫ t in u..K, (1 - μ.real (Set.Iic t))) -
          (∫ t in u..K, (1 - (gaussianReal 0 v).real (Set.Iic t))) =
          ∫ t in u..K, (cdf (gaussianReal 0 v) t - μ.real (Set.Iic t)) := by
        rw [← intervalIntegral.integral_sub (hanti μ).intervalIntegrable
          (hanti (gaussianReal 0 v)).intervalIntegrable]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [cdf_eq_real]
        ring
      rw [hsub_int, ← Real.norm_eq_abs]
      have hnorm_le := intervalIntegral.norm_integral_le_integral_norm
        (f := fun t ↦ (cdf (gaussianReal 0 v) t : ℝ) - μ.real (Set.Iic t)) (μ := volume) huK_le
      have hmono_int : (∫ t in u..K, ‖(cdf (gaussianReal 0 v) t : ℝ) - μ.real (Set.Iic t)‖) ≤
          ∫ _ in u..K, δ_KS := by
        refine intervalIntegral.integral_mono_on huK_le ?_ intervalIntegrable_const fun t _ ↦ ?_
        · exact ((cdf (gaussianReal 0 v)).mono.intervalIntegrable.sub
            (Monotone.intervalIntegrable fun a b hab ↦ ENNReal.toReal_mono (measure_ne_top μ _)
              (measure_mono (Set.Iic_subset_Iic.mpr hab)))).norm
        · rw [Real.norm_eq_abs, abs_sub_comm]
          exact hks_pos t
      refine (hnorm_le.trans hmono_int).trans ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) hδ
    have htail := htail_bd K le_rfl
    have htri := (abs_add_le _ _).trans (add_le_add hmain_diff htail)
    rw [mul_div_assoc]
    linarith

/-- Quantitative $L_1$-expectation comparison between a centered probability measure `μ` with
finite second moment and `gaussianReal 0 v`, controlled by the Kolmogorov-Smirnov distances of
`μ` and its reflection `μ.map (-·)`. -/
theorem abs_integral_abs_sub_gaussianReal_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint2 : Integrable (fun y : ℝ ↦ y ^ 2) μ) (hmean : ∫ y, y ∂μ = 0)
    (v : ℝ≥0) {δ_KS K : ℝ} (hK : 0 < K)
    (hks_pos : ∀ t : ℝ, |μ.real (Set.Iic t) - cdf (gaussianReal 0 v) t| ≤ δ_KS)
    (hks_neg : ∀ t : ℝ,
      |(μ.map (fun y ↦ -y)).real (Set.Iic t) - cdf (gaussianReal 0 v) t| ≤ δ_KS)
    (u : ℝ) :
    |∫ y, |u - y| ∂μ - gaussianAbsLoss v u| ≤
      2 * K * δ_KS + 2 * (∫ y, y ^ 2 ∂μ + (v : ℝ)) / K := by
  rcases le_total 0 u with hu | hu
  · exact abs_integral_abs_sub_gaussianReal_le_of_nonneg hint2 hmean v hK hks_pos hu
  · let μ' : Measure ℝ := μ.map (fun y ↦ -y)
    have hprob' : IsProbabilityMeasure μ' :=
      (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
    have hint2' : Integrable (fun y : ℝ ↦ y ^ 2) μ' := by
      refine (integrable_map_measure (by fun_prop) measurable_neg.aemeasurable).mpr ?_
      have hcomp : ((fun y : ℝ ↦ y ^ 2) ∘ Neg.neg) = fun y ↦ y ^ 2 := by
        ext y; simp
      rw [hcomp]
      exact hint2
    have hsq_eq : ∫ y, y ^ 2 ∂μ' = ∫ y, y ^ 2 ∂μ := by
      rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
      simp
    have hmean' : ∫ y, y ∂μ' = 0 := by
      rw [integral_map measurable_neg.aemeasurable (by fun_prop), integral_neg, hmean, neg_zero]
    have hloss_eq : gaussianAbsLoss v u = gaussianAbsLoss v (-u) := by
      rw [gaussianAbsLoss_neg]
    have hint_eq : ∫ y, |u - y| ∂μ = ∫ y, |-u - y| ∂μ' := by
      rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]
    rw [hint_eq, hloss_eq, ← hsq_eq]
    exact abs_integral_abs_sub_gaussianReal_le_of_nonneg hint2' hmean' v hK hks_neg
      (neg_nonneg.mpr hu)

end QuantitativeComparison

section IndicatorAverageLowerBound

private lemma berry_esseen_osipov_signed_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n)
    {v : ℝ≥0} (hv : 0 < (v : ℝ)) {v_n : ℝ} (hv_n : 0 < v_n) (ha_half : 1 / 2 ≤ √((v : ℝ) / v_n))
    {X : ℕ → Ω → ℝ} (hX : ∀ j < n, AEMeasurable (X j) P)
    (hind : iIndepFun ((Finset.range n).restrict X) P)
    (hint3 : ∀ j < n, Integrable (fun ω ↦ |X j ω| ^ 3) P)
    (hmean : ∀ j < n, ∫ ω, X j ω ∂P = 0)
    (hB_eq : ∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P = (n : ℝ) * v_n)
    (hcube_le : ∀ j < n, ∫ ω, |X j ω| ^ 3 ∂P ≤ ∫ ω, X j ω ^ 2 ∂P)
    (t : ℝ) :
    |P.real {ω | (√(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, X j ω ≤ t} -
        cdf (gaussianReal 0 v) t| ≤
      27 / (√v_n * √(n : ℝ)) + 4 * |√((v : ℝ) / v_n) - 1| := by
  let B : ℝ := ∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P
  have hn_pos : (0 : ℝ) < n := by positivity
  have hB_pos : 0 < B := by dsimp only [B]; rw [hB_eq]; exact mul_pos hn_pos hv_n
  have hsqrt_vn_pos : 0 < √v_n := Real.sqrt_pos.mpr hv_n
  have hsqrt_n_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsqrtB : √B = √(n : ℝ) * √v_n := by
    rw [show B = (n : ℝ) * v_n from hB_eq, Real.sqrt_mul hn_pos.le]
  have hset : {ω | (√(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, X j ω ≤ t} =
      {ω | (√B)⁻¹ * ∑ j ∈ Finset.range n, X j ω ≤ t / √v_n} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [hsqrtB, mul_inv_rev, mul_assoc, inv_mul_le_iff₀ hsqrt_vn_pos,
      mul_div_cancel₀ _ hsqrt_vn_pos.ne']
  have hbe := abs_measureReal_sum_le_sub_cdf_gaussianReal_le hX hind hint3 hmean hB_pos (t / √v_n)
  have hbe_bound :
      27 * B ^ (-(3 / 2 : ℝ)) * ∑ j ∈ Finset.range n, ∫ ω, |X j ω| ^ 3 ∂P ≤
        27 / (√v_n * √(n : ℝ)) := by
    have hsum_le : ∑ j ∈ Finset.range n, ∫ ω, |X j ω| ^ 3 ∂P ≤ B :=
      Finset.sum_le_sum fun j hj ↦ hcube_le j (Finset.mem_range.mp hj)
    have hrpow : B ^ (-(3 / 2 : ℝ)) * B = (√B)⁻¹ := by
      have h1 : B ^ (-(3 / 2 : ℝ)) * B = B ^ (-(3 / 2 : ℝ) + (1 : ℝ)) := by
        simpa using (Real.rpow_add hB_pos (-(3 / 2 : ℝ)) 1).symm
      rw [h1, show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hB_pos.le,
        ← Real.sqrt_eq_rpow]
    calc 27 * B ^ (-(3 / 2 : ℝ)) * ∑ j ∈ Finset.range n, ∫ ω, |X j ω| ^ 3 ∂P
        ≤ 27 * B ^ (-(3 / 2 : ℝ)) * B := by
          gcongr
      _ = 27 * (B ^ (-(3 / 2 : ℝ)) * B) := by ring
      _ = 27 * (√B)⁻¹ := by rw [hrpow]
      _ = 27 / (√v_n * √(n : ℝ)) := by rw [hsqrtB, div_eq_mul_inv, mul_comm √v_n]
  have hosipov : |cdf (gaussianReal 0 1) (t / √v_n) - cdf (gaussianReal 0 v) t| ≤
      4 * |√((v : ℝ) / v_n) - 1| := by
    have hv_ne : v ≠ 0 := NNReal.coe_ne_zero.mp hv.ne'
    rw [cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne t, sub_zero]
    have harg : t / √v_n = √((v : ℝ) / v_n) * (t / √(v : ℝ)) + 0 := by
      rw [add_zero, Real.sqrt_div v.coe_nonneg]
      have hsqv : (√(v : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
      field_simp [hsqv, hsqrt_vn_pos.ne']
    rw [harg]
    simpa using abs_cdf_gaussianReal_affine_sub_le ha_half 0 (t / √(v : ℝ))
  rw [hset]
  have htri : |P.real {ω | (√B)⁻¹ * ∑ j ∈ Finset.range n, X j ω ≤ t / √v_n} -
        cdf (gaussianReal 0 v) t| ≤
      |P.real {ω | (√B)⁻¹ * ∑ j ∈ Finset.range n, X j ω ≤ t / √v_n} -
          cdf (gaussianReal 0 1) (t / √v_n)| +
        |cdf (gaussianReal 0 1) (t / √v_n) - cdf (gaussianReal 0 v) t| := by
    simpa using abs_sub_le
      (P.real {ω | (√B)⁻¹ * ∑ j ∈ Finset.range n, X j ω ≤ t / √v_n})
      (cdf (gaussianReal 0 1) (t / √v_n)) (cdf (gaussianReal 0 v) t)
  exact htri.trans (add_le_add (hbe.trans hbe_bound) hosipov)

/-- Uniform quantitative lower bound on the $L_1$ deviation of a normalized centered sum of
independent indicator random variables around an arbitrary real center `u`. -/
theorem indicatorAvg_integral_abs_sub_ge {v : ℝ≥0} (hv : 0 < (v : ℝ))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (δ_v : ℝ) (N : ℕ), 0 < δ_v ∧ 1 ≤ N ∧
      ∀ {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
        [DiscreteMeasurableSpace α] (x : α) {n : ℕ}, N ≤ n → ∀ (μ : Fin n → Measure α)
        [∀ i, IsProbabilityMeasure (μ i)],
        |(n : ℝ)⁻¹ * ∑ i : Fin n, (μ i).real {x} * (1 - (μ i).real {x}) - (v : ℝ)| ≤ δ_v →
          ∀ u : ℝ, gaussianAbsLoss v u - ε₀ ≤
            ∫ ω : Fin n → α,
              |u - (√(n : ℝ))⁻¹ * ∑ i : Fin n,
                ((if ω i = x then (1 : ℝ) else 0) - (μ i).real {x})| ∂(Measure.pi μ) := by
  let K : ℝ := 8 * (1 + (v : ℝ)) / ε₀
  have hK : 0 < K := by positivity
  let δ_v : ℝ := min ((v : ℝ) / 2) ((v : ℝ) * ε₀ / (64 * K))
  have hδ_pos : 0 < δ_v := lt_min (by positivity) (by positivity)
  have hsqrt_v2_pos : 0 < √((v : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((27 * (8 * K) / (ε₀ * √((v : ℝ) / 2))) ^ 2 + 1)
  refine ⟨δ_v, max N₀ 1, hδ_pos, le_max_right _ _, ?_⟩
  intro α _ _ _ _ x n hn μ _ hv_close u
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqrt_n_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let P : Measure (Fin n → α) := Measure.pi μ
  let q : Fin n → ℝ := fun i ↦ (μ i).real {x}
  let v_n : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, q i * (1 - q i)
  have hv_le1 : δ_v ≤ (v : ℝ) / 2 := min_le_left _ _
  have hv_le2 : δ_v ≤ (v : ℝ) * ε₀ / (64 * K) := min_le_right _ _
  have hvn_bounds : (v : ℝ) / 2 ≤ v_n ∧ v_n ≤ 3 * (v : ℝ) / 2 := by
    have habs := abs_sub_le_iff.mp hv_close
    constructor <;> linarith
  have hv_n_pos : 0 < v_n := lt_of_lt_of_le (by positivity) hvn_bounds.1
  have hq_bounds : ∀ i : Fin n, 0 ≤ q i ∧ q i ≤ 1 := fun i ↦ by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have hm : (μ i) {x} ≤ (μ i) Set.univ := measure_mono (Set.subset_univ _)
    simpa [q, Measure.real_def] using ENNReal.toReal_mono (measure_ne_top (μ i) _) hm
  have hvn_le_one : v_n ≤ 1 := by
    have hterm : ∀ i : Fin n, q i * (1 - q i) ≤ 1 := fun i ↦ by
      nlinarith [(hq_bounds i).1, (hq_bounds i).2]
    calc v_n ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, (1 : ℝ) := by
          dsimp only [v_n]
          gcongr with i _
          exact hterm i
      _ = 1 := by simp [hn_pos.ne']
  have ha_half : 1 / 2 ≤ √((v : ℝ) / v_n) := by
    have hr_ge : (1 / 2 : ℝ) ^ 2 ≤ (v : ℝ) / v_n := by
      rw [le_div_iff₀ hv_n_pos]
      linarith [hvn_bounds.2]
    calc (1 / 2 : ℝ) = √((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ √((v : ℝ) / v_n) := Real.sqrt_le_sqrt hr_ge
  have hosipov_bd : 4 * |√((v : ℝ) / v_n) - 1| ≤ ε₀ / (8 * K) := by
    have hsqrt_le : |√((v : ℝ) / v_n) - 1| ≤ |(v : ℝ) / v_n - 1| := by
      have hpos : 0 < √((v : ℝ) / v_n) + 1 := by positivity
      have hid : (√((v : ℝ) / v_n) - 1) * (√((v : ℝ) / v_n) + 1) = (v : ℝ) / v_n - 1 := by
        nlinarith [Real.sq_sqrt (div_nonneg v.coe_nonneg hv_n_pos.le)]
      calc |√((v : ℝ) / v_n) - 1|
          ≤ |√((v : ℝ) / v_n) - 1| * (√((v : ℝ) / v_n) + 1) :=
            le_mul_of_one_le_right (abs_nonneg _) (by linarith [Real.sqrt_nonneg ((v : ℝ) / v_n)])
        _ = |(v : ℝ) / v_n - 1| := by
            rw [← abs_of_pos hpos, ← abs_mul, hid]
    have hratio : |(v : ℝ) / v_n - 1| ≤ 2 * δ_v / (v : ℝ) := by
      rw [show (v : ℝ) / v_n - 1 = ((v : ℝ) - v_n) / v_n by field_simp [hv_n_pos.ne'],
        abs_div, abs_of_pos hv_n_pos, abs_sub_comm]
      calc |v_n - (v : ℝ)| / v_n ≤ δ_v / ((v : ℝ) / 2) :=
            div_le_div₀ hδ_pos.le hv_close (by positivity) hvn_bounds.1
        _ = 2 * δ_v / (v : ℝ) := by ring
    calc 4 * |√((v : ℝ) / v_n) - 1| ≤ 4 * (2 * δ_v / (v : ℝ)) := by
          gcongr; exact hsqrt_le.trans hratio
      _ = 8 * δ_v / (v : ℝ) := by ring
      _ ≤ 8 * ((v : ℝ) * ε₀ / (64 * K)) / (v : ℝ) := by gcongr
      _ = ε₀ / (8 * K) := by field_simp [hv.ne']; norm_num
  have hbe_bd : 27 / (√v_n * √(n : ℝ)) ≤ ε₀ / (8 * K) := by
    have hsq_lt : (27 * (8 * K) / (ε₀ * √((v : ℝ) / 2))) ^ 2 < (n : ℝ) := by
      have hN₀_le : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_left N₀ 1).trans hn)
      linarith
    have hsqrt_ge : 27 * (8 * K) / (ε₀ * √((v : ℝ) / 2)) ≤ √(n : ℝ) := by
      exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq_lt.le)
    have h1 : 27 / (√((v : ℝ) / 2) * √(n : ℝ)) ≤ ε₀ / (8 * K) := by
      rw [div_le_div_iff₀ (mul_pos hsqrt_v2_pos hsqrt_n_pos) (by positivity)]
      have h2 := (div_le_iff₀ (mul_pos hε₀ hsqrt_v2_pos)).mp hsqrt_ge
      linarith
    have hsqrt_vn_ge : √((v : ℝ) / 2) ≤ √v_n := Real.sqrt_le_sqrt hvn_bounds.1
    exact (div_le_div_of_nonneg_left (by norm_num) (mul_pos hsqrt_v2_pos hsqrt_n_pos)
      (mul_le_mul_of_nonneg_right hsqrt_vn_ge hsqrt_n_pos.le)).trans h1
  let f_coord : Fin n → α → ℝ := fun i a ↦ (if a = x then (1 : ℝ) else 0) - q i
  have heval : ∀ (i : Fin n) (φ : α → ℝ), ∫ ω, φ (ω i) ∂P = ∫ a, φ a ∂(μ i) := fun i φ ↦ by
    rw [← (measurePreserving_eval μ i).map_eq,
      integral_map (measurable_pi_apply i).aemeasurable
        (measurable_of_finite φ).stronglyMeasurable.aestronglyMeasurable]
  have hf_ind : ∀ i : Fin n, ∫ a, (if a = x then (1 : ℝ) else 0) ∂(μ i) = q i := fun i ↦ by
    have hind : (fun a : α ↦ if a = x then (1 : ℝ) else 0) =
        ({x} : Set α).indicator (fun _ ↦ (1 : ℝ)) := by
      ext a; simp only [Set.indicator_apply, Set.mem_singleton_iff]
    rw [hind, integral_indicator (measurableSet_singleton x), setIntegral_const, smul_eq_mul,
      mul_one]
  have hf_mean : ∀ i : Fin n, ∫ a, f_coord i a ∂(μ i) = 0 := fun i ↦ by
    rw [show f_coord i = fun a ↦ (if a = x then (1 : ℝ) else 0) - q i from rfl,
      integral_sub Integrable.of_finite (integrable_const _), hf_ind i, integral_const,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, sub_self]
  have hf_sq : ∀ i : Fin n, ∫ a, f_coord i a ^ 2 ∂(μ i) = q i * (1 - q i) := fun i ↦ by
    have hpt : ∀ a : α, f_coord i a ^ 2 =
        (1 - 2 * q i) * (if a = x then (1 : ℝ) else 0) + q i ^ 2 := fun a ↦ by
      dsimp only [f_coord]
      split_ifs <;> ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_add (Integrable.of_finite.const_mul _) (integrable_const _),
      integral_const_mul, hf_ind i, integral_const, Measure.real_def, measure_univ,
      ENNReal.toReal_one, one_smul]
    ring
  have hf_abs_le : ∀ i : Fin n, ∀ a : α, |f_coord i a| ≤ 1 := fun i a ↦ by
    dsimp only [f_coord]
    rw [abs_le]
    split_ifs <;> constructor <;> linarith [(hq_bounds i).1, (hq_bounds i).2]
  let S : (Fin n → α) → ℝ := fun ω ↦ (√(n : ℝ))⁻¹ * ∑ i : Fin n, f_coord i (ω i)
  have hS_meas : Measurable S :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_of_finite (f_coord i)).comp (measurable_pi_apply i))
  have hks_signed : ∀ (s : ℝ), s ^ 2 = 1 →
      ∀ t : ℝ, |P.real {ω | s * S ω ≤ t} - cdf (gaussianReal 0 v) t| ≤ ε₀ / (4 * K) := by
    intro s hs2 t
    let X : ℕ → (Fin n → α) → ℝ := fun j ω ↦
      if h : j < n then s * f_coord ⟨j, h⟩ (ω ⟨j, h⟩) else 0
    have hX_meas : ∀ j < n, AEMeasurable (X j) P := fun j hj ↦ by
      have heq : X j = fun ω ↦ s * f_coord ⟨j, hj⟩ (ω ⟨j, hj⟩) := by
        ext ω; dsimp only [X]; rw [dite_eq_left hj]
      rw [heq]
      exact (measurable_const.mul
        ((measurable_of_finite (f_coord ⟨j, hj⟩)).comp (measurable_pi_apply _))).aemeasurable
    have hind : iIndepFun ((Finset.range n).restrict X) P := by
      have hpi : iIndepFun (fun i : Fin n ↦ fun ω : Fin n → α ↦ s * f_coord i (ω i)) P :=
        iIndepFun_pi fun i ↦ (measurable_const.mul (measurable_of_finite (f_coord i))).aemeasurable
      let e : ↥(Finset.range n) → Fin n := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
      have he_inj : Function.Injective e := fun j₁ j₂ h ↦ Subtype.ext (congrArg Fin.val h)
      have hpre := hpi.precomp he_inj
      have heq : (fun j : ↥(Finset.range n) ↦ fun ω : Fin n → α ↦
          s * f_coord (e j) (ω (e j))) = (Finset.range n).restrict X := by
        funext j ω
        dsimp only [Finset.restrict, X, e]
        rw [dite_eq_left (Finset.mem_range.mp j.2)]
      rwa [← heq]
    have hint3 : ∀ j < n, Integrable (fun ω ↦ |X j ω| ^ 3) P := fun _ _ ↦ Integrable.of_finite
    have hX_mean : ∀ j < n, ∫ ω, X j ω ∂P = 0 := fun j hj ↦ by
      have heq : X j = fun ω ↦ s * f_coord ⟨j, hj⟩ (ω ⟨j, hj⟩) := by
        ext ω; dsimp only [X]; rw [dite_eq_left hj]
      rw [heq, integral_const_mul, heval ⟨j, hj⟩ (f_coord ⟨j, hj⟩), hf_mean ⟨j, hj⟩, mul_zero]
    have hX_sq : ∀ (j : ℕ) (hj : j < n),
        ∫ ω, X j ω ^ 2 ∂P = q ⟨j, hj⟩ * (1 - q ⟨j, hj⟩) := fun j hj ↦ by
      have heq : (fun ω ↦ X j ω ^ 2) = fun ω ↦ f_coord ⟨j, hj⟩ (ω ⟨j, hj⟩) ^ 2 := by
        ext ω; dsimp only [X]; rw [dite_eq_left hj, mul_pow, hs2, one_mul]
      rw [heq, heval ⟨j, hj⟩ (fun a ↦ f_coord ⟨j, hj⟩ a ^ 2), hf_sq ⟨j, hj⟩]
    have hB_eq : ∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P = (n : ℝ) * v_n := by
      have h1 : ∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂P =
          ∑ j ∈ Finset.range n, if h : j < n then q ⟨j, h⟩ * (1 - q ⟨j, h⟩) else 0 := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' := Finset.mem_range.mp hj
        rw [dite_eq_left hj', hX_sq j hj']
      have h2 : ∑ i : Fin n, q i * (1 - q i) =
          ∑ j ∈ Finset.range n, if h : j < n then q ⟨j, h⟩ * (1 - q ⟨j, h⟩) else 0 := by
        simpa using Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
          if h : j < n then q ⟨j, h⟩ * (1 - q ⟨j, h⟩) else 0) n
      rw [h1, ← h2]
      dsimp only [v_n]
      field_simp [hn_pos.ne']
    have hcube_le : ∀ j < n, ∫ ω, |X j ω| ^ 3 ∂P ≤ ∫ ω, X j ω ^ 2 ∂P := fun j hj ↦ by
      refine integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦ ?_
      have habs_s : |s| = 1 := by
        have := congrArg Real.sqrt hs2
        simpa [Real.sqrt_sq_eq_abs] using this
      have habs_X : |X j ω| ≤ 1 := by
        dsimp only [X]
        rw [dite_eq_left hj, abs_mul, habs_s, one_mul]
        exact hf_abs_le ⟨j, hj⟩ (ω ⟨j, hj⟩)
      nlinarith [sq_nonneg (X j ω), abs_nonneg (X j ω), sq_abs (X j ω)]
    have hS_sum : ∀ ω : Fin n → α, s * S ω =
        (√(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, X j ω := fun ω ↦ by
      have hsum : ∑ j ∈ Finset.range n, X j ω =
          ∑ i : Fin n, s * f_coord i (ω i) := by
        have h1 : ∑ j ∈ Finset.range n, X j ω =
            ∑ j ∈ Finset.range n, if h : j < n then s * f_coord ⟨j, h⟩ (ω ⟨j, h⟩) else 0 := rfl
        have h2 : ∑ i : Fin n, s * f_coord i (ω i) =
            ∑ j ∈ Finset.range n, if h : j < n then s * f_coord ⟨j, h⟩ (ω ⟨j, h⟩) else 0 := by
          simpa using Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
            if h : j < n then s * f_coord ⟨j, h⟩ (ω ⟨j, h⟩) else 0) n
        rw [h1, ← h2]
      rw [hsum, ← Finset.mul_sum]
      dsimp only [S]
      ring
    have hset : {ω | s * S ω ≤ t} =
        {ω | (√(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, X j ω ≤ t} := by
      ext ω; simp only [Set.mem_ofPred_eq, hS_sum]
    rw [hset]
    have hbound := berry_esseen_osipov_signed_sum hn1 hv hv_n_pos ha_half hX_meas hind hint3
      hX_mean hB_eq hcube_le t
    have hsum_eps : 27 / (√v_n * √(n : ℝ)) + 4 * |√((v : ℝ) / v_n) - 1| ≤ ε₀ / (4 * K) := by
      have hadd := add_le_add hbe_bd hosipov_bd
      have hhalf : ε₀ / (8 * K) + ε₀ / (8 * K) = ε₀ / (4 * K) := by
        field_simp [hK.ne']; norm_num
      linarith
    exact hbound.trans hsum_eps
  let ν : Measure ℝ := P.map S
  have hprob_ν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hS_meas.aemeasurable).mpr inferInstance
  have hint2_ν : Integrable (fun y : ℝ ↦ y ^ 2) ν := by
    refine (integrable_map_measure (by fun_prop) hS_meas.aemeasurable).mpr Integrable.of_finite
  have hmean_sum : ∫ ω, ∑ i : Fin n, f_coord i (ω i) ∂P = 0 := by
    rw [integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite)]
    have hterm : ∀ i : Fin n, ∫ ω, f_coord i (ω i) ∂P = 0 := fun i ↦ by
      rw [heval i (f_coord i), hf_mean i]
    simp_rw [hterm, Finset.sum_const_zero]
  have hmean_S : ∫ ω, S ω ∂P = 0 := by
    dsimp only [S]
    rw [integral_const_mul, hmean_sum, mul_zero]
  have hmean_ν : ∫ y, y ∂ν = 0 := by
    rw [integral_map hS_meas.aemeasurable (by fun_prop), hmean_S]
  have hsq_ν : ∫ y, y ^ 2 ∂ν = v_n := by
    rw [integral_map hS_meas.aemeasurable (by fun_prop)]
    have hsum_meas : AEMeasurable (fun ω : Fin n → α ↦ ∑ i : Fin n, f_coord i (ω i)) P :=
      (Finset.measurable_sum Finset.univ fun i _ ↦
        (measurable_of_finite (f_coord i)).comp (measurable_pi_apply i)).aemeasurable
    have hvar_sum : Var[fun ω : Fin n → α ↦ ∑ i : Fin n, f_coord i (ω i); P] =
        ∑ i : Fin n, Var[f_coord i; μ i] := by
      have heq : (fun ω : Fin n → α ↦ ∑ i : Fin n, f_coord i (ω i)) =
          ∑ i : Fin n, fun ω ↦ f_coord i (ω i) := by
        ext ω; simp
      rw [heq]
      exact variance_sum_pi fun i ↦ MemLp.of_bound
        (measurable_of_finite (f_coord i)).stronglyMeasurable.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun a ↦ by simpa [Real.norm_eq_abs] using hf_abs_le i a)
    have hvar_eq1 : Var[fun ω : Fin n → α ↦ ∑ i : Fin n, f_coord i (ω i); P] =
        ∫ ω, (∑ i : Fin n, f_coord i (ω i)) ^ 2 ∂P := by
      rw [variance_eq_integral hsum_meas, hmean_sum]
      simp
    have hvar_eq2 : ∀ i : Fin n, Var[f_coord i; μ i] = q i * (1 - q i) := fun i ↦ by
      rw [variance_eq_integral (measurable_of_finite (f_coord i)).aemeasurable, hf_mean i]
      simpa using hf_sq i
    have hsum_sq : ∫ ω, (∑ i : Fin n, f_coord i (ω i)) ^ 2 ∂P = ∑ i : Fin n, q i * (1 - q i) := by
      rw [← hvar_eq1, hvar_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hvar_eq2 i
    have hS_sq : (fun ω ↦ S ω ^ 2) = fun ω ↦ (n : ℝ)⁻¹ * (∑ i : Fin n, f_coord i (ω i)) ^ 2 := by
      ext ω
      dsimp only [S]
      rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
    rw [hS_sq, integral_const_mul, hsum_sq]
  have hks_pos : ∀ t : ℝ, |ν.real (Set.Iic t) - cdf (gaussianReal 0 v) t| ≤ ε₀ / (4 * K) := by
    intro t
    have hm : ν.real (Set.Iic t) = P.real {ω | 1 * S ω ≤ t} := by
      rw [Measure.real_def, Measure.map_apply hS_meas measurableSet_Iic, Measure.real_def]
      congr 2
      ext ω
      simp
    rw [hm]
    exact hks_signed 1 (by norm_num) t
  have hks_neg : ∀ t : ℝ,
      |(ν.map (fun y ↦ -y)).real (Set.Iic t) - cdf (gaussianReal 0 v) t| ≤ ε₀ / (4 * K) := by
    intro t
    have hm : (ν.map (fun y ↦ -y)).real (Set.Iic t) = P.real {ω | (-1) * S ω ≤ t} := by
      have hmap_comp : ν.map (fun y ↦ -y) = P.map (Neg.neg ∘ S) :=
        Measure.map_map measurable_neg hS_meas
      rw [hmap_comp, Measure.real_def,
        Measure.map_apply (measurable_neg.comp hS_meas) measurableSet_Iic, Measure.real_def]
      congr 2
      ext ω
      simp
    rw [hm]
    exact hks_signed (-1) (by norm_num) t
  have hcomp := abs_integral_abs_sub_gaussianReal_le hint2_ν hmean_ν v hK hks_pos hks_neg u
  have hint_S : ∫ y, |u - y| ∂ν = ∫ ω, |u - S ω| ∂P :=
    integral_map hS_meas.aemeasurable (by fun_prop)
  rw [hint_S, hsq_ν] at hcomp
  have hfinal_bd : 2 * K * (ε₀ / (4 * K)) + 2 * (v_n + (v : ℝ)) / K ≤ ε₀ := by
    have h1 : 2 * K * (ε₀ / (4 * K)) = ε₀ / 2 := by field_simp [hK.ne']; norm_num
    have h2 : 2 * (v_n + (v : ℝ)) / K ≤ 2 * (1 + (v : ℝ)) / K := by gcongr
    have h3 : 2 * (1 + (v : ℝ)) / K = ε₀ / 4 := by
      dsimp only [K]; field_simp [hε₀.ne']; norm_num
    linarith
  have hle := (abs_sub_le_iff.mp hcomp).2.trans hfinal_bd
  linarith

end IndicatorAverageLowerBound

end Papers.arxiv_2603_11523
