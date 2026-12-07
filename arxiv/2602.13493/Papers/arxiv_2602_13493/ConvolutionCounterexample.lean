/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahesh Godavarti, "Convergence of
   Differential Entropies -- II", arXiv:2602.13493 (v2), https://arxiv.org/abs/2602.13493v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13493.Preliminaries

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.Prod

/-!
# Counterexample to the Unrepaired Table 2 Convolution Criterion

Constructs an explicit counterexample on `ℝ` (with Lebesgue measure `volume`) refuting the
literal Table 2 (`\label{tab:roadmap}`, `convergence_II_v28.tex:513-514` of `arXiv:2602.13493v2`)
smooth additive noise convolution criterion when no moment or tail hypothesis is placed on the
noise density `f_Z`.

Specifically, we define:

* `convCounterNoise` (`f_Z`), the indicator of a countable union of well-separated intervals
  `[10 k, 10 k + w_k]` whose widths `w_k = log 3 * (1 / log(k + 3) - 1 / log(k + 4))` telescope
  to `1`, so `f_Z` is a probability density with `0 ≤ f_Z ≤ 1` and `H(f_Z) = 0`, yet
  `∫ ‖z‖^β f_Z(z) = ∞` for every `β > 0`.
* `convCounterSignal n` (`f_{X_n}`), the uniform density on `[0, 1 / (n + 1)]`, which has
  `∫ ‖y‖^β f_{X_n}(y) ≤ 1` for every `β > 0` and every `n`.
* `convCounterDensity n` (`f_n = f_{X_n} * f_Z`), which is a probability density satisfying
  `0 ≤ f_n ≤ 1`, `f_n → f_Z` almost everywhere, `‖f_n - f_Z‖₁ → 0`, and `f_n → f_Z` in measure,
  yet for every `n`, the entropy integral diverges (`∫⁻ -(f_n log f_n) = ∞`), `f_n log f_n` is
  not integrable, and `{f_n |log f_n|}` fails `UI&T`.

Adding the missing noise-moment hypothesis `∫ ‖z‖^β f_Z(z) < ∞` yields the sharp repaired
theorem `convolution_bounded_moment_entropy_tendsto` in
`Papers.arxiv_2602_13493.Corollaries`.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2602_13493.convCounterWidth`
* `Papers.arxiv_2602_13493.convCounterSupport`
* `Papers.arxiv_2602_13493.convCounterNoise`
* `Papers.arxiv_2602_13493.convCounterSignal`
* `Papers.arxiv_2602_13493.convCounterDensity`
* `Papers.arxiv_2602_13493.hasSum_convCounterWidth`
* `Papers.arxiv_2602_13493.isProbabilityDensity_convCounterNoise`
* `Papers.arxiv_2602_13493.shannonDiffEntropy_convCounterNoise`
* `Papers.arxiv_2602_13493.not_integrable_rpow_convCounterNoise`
* `Papers.arxiv_2602_13493.isProbabilityDensity_convCounterSignal`
* `Papers.arxiv_2602_13493.isProbabilityDensity_convCounterDensity`
* `Papers.arxiv_2602_13493.tendsto_ae_convCounterDensity`
* `Papers.arxiv_2602_13493.lintegral_neg_mul_log_convCounterDensity_eq_top`
* `Papers.arxiv_2602_13493.not_integrable_mul_log_convCounterDensity`
* `Papers.arxiv_2602_13493.not_isUIAndTight_convCounterDensity_entropy`
* `Papers.arxiv_2602_13493.convolution_without_noise_moment_counterexample`

## Source correspondence

* `\label{tab:roadmap}` (Table 2, Row 7, `convergence_II_v28.tex:513-514`):
  `convolution_without_noise_moment_counterexample` (refutation of the literal row without a
  moment assumption on `f_Z`).

## Formalization notes

Table 2 (`\label{tab:roadmap}`, `convergence_II_v28.tex:513-514` of `arXiv:2602.13493v2`) states
the checkable convolution criterion "`f_n = f_{X_n} * f_Z`, `‖f_Z‖_∞ < ∞`,
`sup_n ∫ |x|^β f_{X_n} < ∞`" with reference to Corollary 11, omitting a
finite `β`-moment hypothesis on `f_Z`. Without `∫ |z|^β f_Z(z) dz < ∞`, the criterion fails
even when `f_n → f_Z` almost everywhere and in `L¹` and `H(f_Z) = 0`, as established by
`convolution_without_noise_moment_counterexample`. The sharp repair requiring
`Integrable (fun z ↦ ‖z‖ ^ β * f_Z z) volume` is proved as
`convolution_bounded_moment_entropy_tendsto`.
-/

@[expose] public section

namespace Papers.arxiv_2602_13493

open Filter InformationTheory MeasureTheory Real Set Topology
open scoped ENNReal NNReal

section Definitions

/-- Telescoping interval width `w_k = log 3 * (1 / log(k + 3) - 1 / log(k + 4))`. -/
noncomputable def convCounterWidth (k : ℕ) : ℝ :=
  Real.log 3 * (1 / Real.log ((k + 3 : ℕ) : ℝ) - 1 / Real.log ((k + 4 : ℕ) : ℝ))

/-- Definitional equality for `convCounterWidth`. -/
theorem convCounterWidth_def :
    convCounterWidth = fun k : ℕ ↦
      Real.log 3 * (1 / Real.log ((k + 3 : ℕ) : ℝ) - 1 / Real.log ((k + 4 : ℕ) : ℝ)) :=
  rfl

/-- Evaluation formula for `convCounterWidth`. -/
@[simp]
theorem convCounterWidth_apply (k : ℕ) :
    convCounterWidth k =
      Real.log 3 * ((Real.log ((k : ℝ) + 3))⁻¹ - (Real.log ((k : ℝ) + 4))⁻¹) := by
  simp [convCounterWidth]

/-- Support `⋃ k, [10 k, 10 k + w_k]` of the heavy-tailed bounded noise density `f_Z`. -/
noncomputable def convCounterSupport : Set ℝ :=
  ⋃ k : ℕ, Set.Icc (10 * (k : ℝ)) (10 * (k : ℝ) + convCounterWidth k)

/-- Definitional equality for `convCounterSupport`. -/
theorem convCounterSupport_def :
    convCounterSupport = ⋃ k : ℕ, Set.Icc (10 * (k : ℝ)) (10 * (k : ℝ) + convCounterWidth k) :=
  rfl

/-- Membership characterization for `convCounterSupport`. -/
@[simp]
theorem mem_convCounterSupport (x : ℝ) :
    x ∈ convCounterSupport ↔
      ∃ k : ℕ, 10 * (k : ℝ) ≤ x ∧ x ≤ 10 * (k : ℝ) + convCounterWidth k := by
  simp [convCounterSupport]

/-- Bounded heavy-tailed noise density `f_Z = 1_{convCounterSupport}` on `ℝ`. -/
noncomputable def convCounterNoise : ℝ → ℝ :=
  convCounterSupport.indicator (fun _ ↦ (1 : ℝ))

/-- Definitional equality for `convCounterNoise`. -/
theorem convCounterNoise_def :
    convCounterNoise = convCounterSupport.indicator (fun _ ↦ (1 : ℝ)) :=
  rfl

/-- Pointwise evaluation of `convCounterNoise`. -/
@[simp]
theorem convCounterNoise_apply (z : ℝ) :
    convCounterNoise z = convCounterSupport.indicator (fun _ ↦ (1 : ℝ)) z :=
  rfl

/-- Signal density `f_{X_n}` uniform on `[0, 1 / (n + 1)]`. -/
noncomputable def convCounterSignal (n : ℕ) : ℝ → ℝ :=
  (Set.Icc (0 : ℝ) (1 / ((n + 1 : ℕ) : ℝ))).indicator (fun _ ↦ ((n + 1 : ℕ) : ℝ))

/-- Definitional equality for `convCounterSignal`. -/
theorem convCounterSignal_def :
    convCounterSignal = fun n : ℕ ↦
      (Set.Icc (0 : ℝ) (1 / ((n + 1 : ℕ) : ℝ))).indicator (fun _ ↦ ((n + 1 : ℕ) : ℝ)) :=
  rfl

/-- Pointwise evaluation of `convCounterSignal`. -/
@[simp]
theorem convCounterSignal_apply (n : ℕ) (y : ℝ) :
    convCounterSignal n y =
      (Set.Icc (0 : ℝ) (((n : ℝ) + 1)⁻¹)).indicator (fun _ ↦ (n : ℝ) + 1) y := by
  simp [convCounterSignal]

/-- Convolved density `f_n = f_{X_n} * f_Z` on `ℝ`. -/
noncomputable def convCounterDensity (n : ℕ) (x : ℝ) : ℝ :=
  ∫ y, convCounterSignal n y * convCounterNoise (x - y)

/-- Definitional equality for `convCounterDensity`. -/
theorem convCounterDensity_def :
    convCounterDensity = fun n x ↦ ∫ y, convCounterSignal n y * convCounterNoise (x - y) :=
  rfl

/-- Pointwise evaluation of `convCounterDensity`. -/
theorem convCounterDensity_apply (n : ℕ) (x : ℝ) :
    convCounterDensity n x = ∫ y, convCounterSignal n y * convCounterNoise (x - y) :=
  rfl

end Definitions

section WidthEstimates

private lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  exact Real.exp_one_lt_d9.trans (by norm_num)

private lemma log_three_pos : 0 < Real.log 3 :=
  zero_lt_one.trans one_lt_log_three

private lemma log_add_three_pos (k : ℕ) : 0 < Real.log ((k : ℝ) + 3) := by
  refine Real.log_pos ?_
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

private lemma log_add_four_pos (k : ℕ) : 0 < Real.log ((k : ℝ) + 4) := by
  refine Real.log_pos ?_
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

private lemma log_three_le_log_add_three (k : ℕ) : Real.log 3 ≤ Real.log ((k : ℝ) + 3) := by
  refine Real.log_le_log (by norm_num) ?_
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

private lemma convCounterWidth_pos (k : ℕ) : 0 < convCounterWidth k := by
  rw [convCounterWidth_apply]
  refine mul_pos log_three_pos (sub_pos.mpr ?_)
  refine inv_strictAnti₀ (log_add_three_pos k) (Real.log_lt_log (by positivity) ?_)
  linarith

private lemma convCounterWidth_nonneg (k : ℕ) : 0 ≤ convCounterWidth k :=
  (convCounterWidth_pos k).le

private lemma convCounterWidth_le_one_div (k : ℕ) :
    convCounterWidth k ≤ 1 / ((k : ℝ) + 3) := by
  have h3 : 0 < Real.log ((k : ℝ) + 3) := log_add_three_pos k
  have h4 : 0 < Real.log ((k : ℝ) + 4) := log_add_four_pos k
  have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
  have hk4 : (0 : ℝ) < (k : ℝ) + 4 := by positivity
  have hsub : Real.log ((k : ℝ) + 4) - Real.log ((k : ℝ) + 3) ≤ 1 / ((k : ℝ) + 3) := by
    rw [← Real.log_div hk4.ne' hk3.ne']
    have hle := Real.log_le_sub_one_of_pos (div_pos hk4 hk3)
    have heq : ((k : ℝ) + 4) / ((k : ℝ) + 3) - 1 = 1 / ((k : ℝ) + 3) := by
      field_simp
      ring
    linarith
  have hlog34 : Real.log 3 ≤ Real.log ((k : ℝ) + 3) * Real.log ((k : ℝ) + 4) := by
    have h1 : 1 ≤ Real.log ((k : ℝ) + 4) := by
      have := one_lt_log_three.le.trans (log_three_le_log_add_three k)
      exact this.trans (Real.log_le_log hk3 (by linarith))
    calc Real.log 3 ≤ Real.log ((k : ℝ) + 3) * 1 := by
          rw [mul_one]; exact log_three_le_log_add_three k
      _ ≤ Real.log ((k : ℝ) + 3) * Real.log ((k : ℝ) + 4) :=
          mul_le_mul_of_nonneg_left h1 h3.le
  have hrew : convCounterWidth k =
      Real.log 3 / (Real.log ((k : ℝ) + 3) * Real.log ((k : ℝ) + 4)) *
        (Real.log ((k : ℝ) + 4) - Real.log ((k : ℝ) + 3)) := by
    rw [convCounterWidth_apply]
    field_simp
  rw [hrew]
  have hcoef : Real.log 3 / (Real.log ((k : ℝ) + 3) * Real.log ((k : ℝ) + 4)) ≤ 1 :=
    (div_le_one (mul_pos h3 h4)).mpr hlog34
  have hdiff_nn : 0 ≤ Real.log ((k : ℝ) + 4) - Real.log ((k : ℝ) + 3) :=
    sub_nonneg.mpr (Real.log_le_log hk3 (by linarith))
  calc Real.log 3 / (Real.log ((k : ℝ) + 3) * Real.log ((k : ℝ) + 4)) *
          (Real.log ((k : ℝ) + 4) - Real.log ((k : ℝ) + 3))
      ≤ 1 * (Real.log ((k : ℝ) + 4) - Real.log ((k : ℝ) + 3)) :=
        mul_le_mul_of_nonneg_right hcoef hdiff_nn
    _ ≤ 1 / ((k : ℝ) + 3) := by linarith

private lemma convCounterWidth_le_one_third (k : ℕ) : convCounterWidth k ≤ 1 / 3 := by
  refine (convCounterWidth_le_one_div k).trans ?_
  refine one_div_le_one_div_of_le (by norm_num) ?_
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

private lemma convCounterWidth_lower (k : ℕ) :
    Real.log 3 / (((k : ℝ) + 4) * (Real.log ((k : ℝ) + 4)) ^ 2) ≤ convCounterWidth k := by
  have h3 : 0 < Real.log ((k : ℝ) + 3) := log_add_three_pos k
  have h4 : 0 < Real.log ((k : ℝ) + 4) := log_add_four_pos k
  have hk3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
  have hk4 : (0 : ℝ) < (k : ℝ) + 4 := by positivity
  have hdiff : 1 / ((k : ℝ) + 4) ≤ Real.log ((k : ℝ) + 4) - Real.log ((k : ℝ) + 3) := by
    have hle := Real.log_le_sub_one_of_pos (div_pos hk3 hk4)
    rw [Real.log_div hk3.ne' hk4.ne'] at hle
    have heq : ((k : ℝ) + 3) / ((k : ℝ) + 4) - 1 = -(1 / ((k : ℝ) + 4)) := by
      field_simp
      ring
    linarith
  have hprod : Real.log ((k : ℝ) + 3) * Real.log ((k : ℝ) + 4) ≤ (Real.log ((k : ℝ) + 4)) ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (Real.log_le_log hk3 (by linarith)) h4.le
  have hrew : convCounterWidth k =
      Real.log 3 * (Real.log ((k : ℝ) + 4) - Real.log ((k : ℝ) + 3)) /
        (Real.log ((k : ℝ) + 3) * Real.log ((k : ℝ) + 4)) := by
    rw [convCounterWidth_apply]
    field_simp
  rw [hrew]
  calc Real.log 3 / (((k : ℝ) + 4) * (Real.log ((k : ℝ) + 4)) ^ 2)
      = Real.log 3 * (1 / ((k : ℝ) + 4)) / (Real.log ((k : ℝ) + 4)) ^ 2 := by
        rw [mul_one_div, div_div, mul_comm ((k : ℝ) + 4)]
    _ ≤ Real.log 3 * (Real.log ((k : ℝ) + 4) - Real.log ((k : ℝ) + 3)) /
          (Real.log ((k : ℝ) + 4)) ^ 2 := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff log_three_pos.le)
          (sq_nonneg _)
    _ ≤ Real.log 3 * (Real.log ((k : ℝ) + 4) - Real.log ((k : ℝ) + 3)) /
          (Real.log ((k : ℝ) + 3) * Real.log ((k : ℝ) + 4)) := by
        refine div_le_div_of_nonneg_left ?_ (mul_pos h3 h4) hprod
        exact mul_nonneg log_three_pos.le (by linarith [div_pos zero_lt_one hk4])

/-- The telescoping widths `convCounterWidth` sum to `1`. -/
theorem hasSum_convCounterWidth : HasSum convCounterWidth 1 := by
  refine hasSum_iff_tendsto_nat_of_nonneg convCounterWidth_nonneg 1 |>.mpr ?_
  have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range N, convCounterWidth k =
      1 - Real.log 3 / Real.log ((N : ℝ) + 3) := by
    intro N
    induction N with
    | zero =>
      simp [div_self log_three_pos.ne']
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, convCounterWidth_apply]
      have h34 : ((N + 1 : ℕ) : ℝ) + 3 = (N : ℝ) + 4 := by push_cast; ring
      rw [h34]
      simp only [div_eq_mul_inv]
      ring
  simp_rw [hsum]
  have hlim : Tendsto (fun N : ℕ ↦ Real.log 3 / Real.log ((N : ℝ) + 3)) atTop (𝓝 0) := by
    have hlog : Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) + 3)) atTop atTop :=
      Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.div_atTop hlog
  simpa using tendsto_const_nhds.sub hlim

end WidthEstimates

section NoiseAndSignalProperties

private lemma pairwise_disjoint_convCounterIntervals :
    Pairwise (Function.onFun Disjoint fun k : ℕ ↦
      Set.Icc (10 * (k : ℝ)) (10 * (k : ℝ) + convCounterWidth k)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have hstep : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [hxi.2, hxj.1, convCounterWidth_le_one_third i]
  · have hstep : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [hxj.2, hxi.1, convCounterWidth_le_one_third j]

private lemma measurableSet_convCounterSupport : MeasurableSet convCounterSupport :=
  MeasurableSet.iUnion fun _ ↦ measurableSet_Icc

private lemma volume_convCounterSupport : volume convCounterSupport = 1 := by
  rw [convCounterSupport_def,
    measure_iUnion pairwise_disjoint_convCounterIntervals (fun _ ↦ measurableSet_Icc)]
  have hvol : ∀ k : ℕ,
      volume (Set.Icc (10 * (k : ℝ)) (10 * (k : ℝ) + convCounterWidth k)) =
        ENNReal.ofReal (convCounterWidth k) := fun k ↦ by
    rw [Real.volume_Icc]
    ring_nf
  simp_rw [hvol]
  rw [← ENNReal.ofReal_tsum_of_nonneg convCounterWidth_nonneg hasSum_convCounterWidth.summable,
    hasSum_convCounterWidth.tsum_eq, ENNReal.ofReal_one]

/-- The noise density `convCounterNoise` takes values in `[0, 1]`. -/
theorem convCounterNoise_mem_Icc (z : ℝ) :
    0 ≤ convCounterNoise z ∧ convCounterNoise z ≤ 1 := by
  rw [convCounterNoise_apply]
  by_cases hz : z ∈ convCounterSupport
  · simp [Set.indicator_of_mem hz]
  · simp [Set.indicator_of_notMem hz]

/-- `convCounterNoise` is a Lebesgue probability density on `ℝ`. -/
theorem isProbabilityDensity_convCounterNoise : IsProbabilityDensity convCounterNoise := by
  rw [isProbabilityDensity_iff]
  refine ⟨fun z ↦ (convCounterNoise_mem_Icc z).1, ?_, ?_⟩
  · rw [convCounterNoise_def, integrable_indicator_iff measurableSet_convCounterSupport]
    exact integrableOn_const (by rw [volume_convCounterSupport]; exact ENNReal.one_ne_top)
  · rw [convCounterNoise_def, integral_indicator_const _ measurableSet_convCounterSupport,
      Measure.real, volume_convCounterSupport]
    simp

/-- `convCounterNoise * log convCounterNoise` is identically zero and hence integrable. -/
theorem integrable_convCounterNoise_mul_log :
    Integrable (fun z ↦ convCounterNoise z * Real.log (convCounterNoise z)) volume := by
  have hzero : (fun z ↦ convCounterNoise z * Real.log (convCounterNoise z)) = 0 := by
    funext z
    rw [convCounterNoise_apply]
    by_cases hz : z ∈ convCounterSupport
    · simp [Set.indicator_of_mem hz]
    · simp [Set.indicator_of_notMem hz]
  rw [hzero]
  exact integrable_zero _ _ _

/-- The differential entropy of `convCounterNoise` vanishes. -/
theorem shannonDiffEntropy_convCounterNoise : shannonDiffEntropy convCounterNoise = 0 := by
  rw [shannonDiffEntropy_def]
  have hzero : (fun z ↦ convCounterNoise z * Real.log (convCounterNoise z)) = 0 := by
    funext z
    rw [convCounterNoise_apply]
    by_cases hz : z ∈ convCounterSupport
    · simp [Set.indicator_of_mem hz]
    · simp [Set.indicator_of_notMem hz]
  rw [hzero]
  simp

private lemma not_summable_of_tsum_ofReal_eq_top {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hns : ¬ Summable a) : ∑' k : ℕ, ENNReal.ofReal (a k) = ∞ := by
  by_contra hne
  apply hns
  refine summable_of_sum_le ha (c := (∑' k : ℕ, ENNReal.ofReal (a k)).toReal) fun s ↦ ?_
  have hle : ∑ k ∈ s, ENNReal.ofReal (a k) ≤ ∑' k : ℕ, ENNReal.ofReal (a k) :=
    sum_le_tsum s
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ ha k)] at hle
  exact (ENNReal.ofReal_le_iff_le_toReal hne).mp hle

/-- The noise density `convCounterNoise` has infinite `β`-moment for every `β > 0`. -/
theorem not_integrable_rpow_convCounterNoise {β : ℝ} (hβ : 0 < β) :
    ¬ Integrable (fun z ↦ ‖z‖ ^ β * convCounterNoise z) volume := by
  intro hint
  have hnn : ∀ z : ℝ, 0 ≤ ‖z‖ ^ β * convCounterNoise z := fun z ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg z) β) (convCounterNoise_mem_Icc z).1
  have hlt : ∫⁻ z, ENNReal.ofReal (‖z‖ ^ β * convCounterNoise z) < ∞ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)).mp hint.2
  have hlog_o : (fun x : ℝ ↦ Real.log x) =o[atTop] fun x : ℝ ↦ x ^ (β / 2) :=
    isLittleO_log_rpow_atTop (half_pos hβ)
  have hev : ∀ᶠ k : ℕ in atTop, Real.log ((k : ℝ) + 4) ≤ ((k : ℝ) + 4) ^ (β / 2) := by
    have h1 := hlog_o.bound zero_lt_one
    have hshift : Tendsto (fun k : ℕ ↦ (k : ℝ) + 4) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    filter_upwards [hshift.eventually h1] with k hk
    rw [one_mul, Real.norm_of_nonneg (log_add_four_pos k).le,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hk
    exact hk
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N0, hN0⟩ := hev
  set N : ℕ := max N0 1
  let I : ℕ → Set ℝ := fun k ↦
    Set.Icc (10 * ((k + N : ℕ) : ℝ)) (10 * ((k + N : ℕ) : ℝ) + convCounterWidth (k + N))
  have hdisj : Pairwise (Function.onFun Disjoint I) := by
    intro i j hij
    exact pairwise_disjoint_convCounterIntervals (by omega)
  have hterm : ∀ k : ℕ,
      ENNReal.ofReal (Real.log 3 / (((k + N : ℕ) : ℝ) + 4)) ≤
        ∫⁻ z in I k, ENNReal.ofReal (‖z‖ ^ β * convCounterNoise z) := by
    intro k
    set m : ℕ := k + N
    have hmN0 : N0 ≤ m := le_trans (le_max_left _ _) (Nat.le_add_left N k)
    have hm1 : 1 ≤ m := le_trans (le_max_right _ _) (Nat.le_add_left N k)
    have hlog_le : (Real.log ((m : ℝ) + 4)) ^ 2 ≤ ((m : ℝ) + 4) ^ β := by
      have hle := hN0 m hmN0
      have hsq : (Real.log ((m : ℝ) + 4)) ^ 2 ≤ (((m : ℝ) + 4) ^ (β / 2)) ^ 2 :=
        pow_le_pow_left₀ (log_add_four_pos m).le hle 2
      have hrp : (((m : ℝ) + 4) ^ (β / 2)) ^ 2 = ((m : ℝ) + 4) ^ β := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      linarith
    have hm4 : (m : ℝ) + 4 ≤ 10 * (m : ℝ) := by
      have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      linarith
    have hpt : ∀ z ∈ I k,
        ENNReal.ofReal (((m : ℝ) + 4) ^ β) ≤
          ENNReal.ofReal (‖z‖ ^ β * convCounterNoise z) := by
      intro z hz
      have hmem : z ∈ convCounterSupport :=
        (mem_convCounterSupport z).mpr ⟨m, hz.1, hz.2⟩
      rw [convCounterNoise_apply, Set.indicator_of_mem hmem, mul_one]
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hβ.le)
      rw [Real.norm_of_nonneg (by linarith [hz.1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)])]
      exact hm4.trans hz.1
    calc ENNReal.ofReal (Real.log 3 / ((m : ℝ) + 4))
        = ENNReal.ofReal (((m : ℝ) + 4) ^ β *
            (Real.log 3 / (((m : ℝ) + 4) * ((m : ℝ) + 4) ^ β))) := by
          congr 1
          have hpos : (0 : ℝ) < ((m : ℝ) + 4) ^ β := Real.rpow_pos_of_pos (by positivity) β
          field_simp
      _ ≤ ENNReal.ofReal (((m : ℝ) + 4) ^ β * convCounterWidth m) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
          refine le_trans ?_ (convCounterWidth_lower m)
          exact div_le_div_of_nonneg_left log_three_pos.le
            (mul_pos (by positivity) (sq_pos_of_pos (log_add_four_pos m)))
            (mul_le_mul_of_nonneg_left hlog_le (by positivity))
      _ = ENNReal.ofReal (((m : ℝ) + 4) ^ β) * volume (I k) := by
          rw [ENNReal.ofReal_mul (by positivity), Real.volume_Icc]
          congr 2
          ring
      _ = ∫⁻ _ in I k, ENNReal.ofReal (((m : ℝ) + 4) ^ β) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ z in I k, ENNReal.ofReal (‖z‖ ^ β * convCounterNoise z) :=
          setLIntegral_mono' measurableSet_Icc hpt
  have hsum_top :
      ∑' k : ℕ, ENNReal.ofReal (Real.log 3 / (((k + N : ℕ) : ℝ) + 4)) = ∞ := by
    refine not_summable_of_tsum_ofReal_eq_top (fun k ↦ by positivity) ?_
    intro hs
    have hs1 : Summable (fun k : ℕ ↦ 1 / ((k + (N + 4) : ℕ) : ℝ)) := by
      have h := hs.mul_left (Real.log 3)⁻¹
      refine h.congr fun k ↦ ?_
      push_cast
      have hne : Real.log 3 ≠ 0 := log_three_pos.ne'
      field_simp
      ring
    have hs2 : Summable (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) :=
      (summable_nat_add_iff (N + 4)).mp hs1
    exact Real.not_summable_one_div_natCast hs2
  have hle : ∑' k : ℕ, ENNReal.ofReal (Real.log 3 / (((k + N : ℕ) : ℝ) + 4)) ≤
      ∫⁻ z, ENNReal.ofReal (‖z‖ ^ β * convCounterNoise z) := by
    calc ∑' k : ℕ, ENNReal.ofReal (Real.log 3 / (((k + N : ℕ) : ℝ) + 4))
        ≤ ∑' k : ℕ, ∫⁻ z in I k, ENNReal.ofReal (‖z‖ ^ β * convCounterNoise z) :=
          tsum_le_tsum hterm
      _ = ∫⁻ z in ⋃ k, I k, ENNReal.ofReal (‖z‖ ^ β * convCounterNoise z) :=
          (lintegral_iUnion (fun _ ↦ measurableSet_Icc) hdisj _).symm
      _ ≤ ∫⁻ z, ENNReal.ofReal (‖z‖ ^ β * convCounterNoise z) :=
          setLIntegral_le_lintegral _ _
  rw [hsum_top] at hle
  exact not_top_lt (hle.trans_lt hlt)

/-- Each signal density `convCounterSignal n` is a Lebesgue probability density on `ℝ`. -/
theorem isProbabilityDensity_convCounterSignal (n : ℕ) :
    IsProbabilityDensity (convCounterSignal n) := by
  rw [isProbabilityDensity_iff]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨fun y ↦ ?_, ?_, ?_⟩
  · rw [convCounterSignal_apply]
    exact Set.indicator_nonneg (fun _ _ ↦ hn.le) y
  · rw [convCounterSignal_def, integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  · rw [convCounterSignal_def, integral_indicator_const _ measurableSet_Icc, Measure.real,
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    push_cast
    field_simp

/-- Every signal density `convCounterSignal n` has `β`-moment at most `1` for every `β > 0`. -/
theorem convCounterSignal_rpow_moment {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    Integrable (fun y ↦ ‖y‖ ^ β * convCounterSignal n y) volume ∧
      ∫ y, ‖y‖ ^ β * convCounterSignal n y ≤ 1 := by
  have hpd := isProbabilityDensity_convCounterSignal n
  have hle : ∀ y : ℝ, ‖y‖ ^ β * convCounterSignal n y ≤ convCounterSignal n y := by
    intro y
    rw [convCounterSignal_apply]
    by_cases hy : y ∈ Set.Icc (0 : ℝ) (((n : ℝ) + 1)⁻¹)
    · rw [Set.indicator_of_mem hy]
      have hy1 : ‖y‖ ≤ 1 := by
        rw [Real.norm_of_nonneg hy.1]
        exact hy.2.trans (inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
      have hrp : ‖y‖ ^ β ≤ 1 := Real.rpow_le_one (norm_nonneg y) hy1 hβ.le
      nlinarith
    · simp [Set.indicator_of_notMem hy]
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ ‖y‖ ^ β * convCounterSignal n y) volume :=
    ((continuous_norm.measurable.pow_const β).aestronglyMeasurable).mul
      hpd.integrable.aestronglyMeasurable
  have hint : Integrable (fun y ↦ ‖y‖ ^ β * convCounterSignal n y) volume := by
    refine hpd.integrable.mono' hmeas (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg y) β) (hpd.nonneg y))]
    exact hle y
  refine ⟨hint, ?_⟩
  calc ∫ y, ‖y‖ ^ β * convCounterSignal n y
      ≤ ∫ y, convCounterSignal n y := integral_mono hint hpd.integrable hle
    _ = 1 := hpd.integral_eq_one

end NoiseAndSignalProperties

section ConvolutionProperties

private lemma integrable_convCounterIntegrand (n : ℕ) (x : ℝ) :
    Integrable (fun y ↦ convCounterSignal n y * convCounterNoise (x - y)) volume := by
  have hX := isProbabilityDensity_convCounterSignal n
  have hZ := isProbabilityDensity_convCounterNoise
  have hmp := Measure.measurePreserving_sub_left (volume : Measure ℝ) x
  have hmeas_z : AEStronglyMeasurable (fun y ↦ convCounterNoise (x - y)) volume :=
    hZ.integrable.aestronglyMeasurable.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  refine hX.integrable.mono' (hX.integrable.aestronglyMeasurable.mul hmeas_z)
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hX.nonneg y) (hZ.nonneg _))]
  calc convCounterSignal n y * convCounterNoise (x - y)
      ≤ convCounterSignal n y * 1 :=
        mul_le_mul_of_nonneg_left (convCounterNoise_mem_Icc _).2 (hX.nonneg y)
    _ = convCounterSignal n y := mul_one _

/-- Each convolved density `convCounterDensity n` takes values in `[0, 1]`. -/
theorem convCounterDensity_mem_Icc (n : ℕ) (x : ℝ) :
    0 ≤ convCounterDensity n x ∧ convCounterDensity n x ≤ 1 := by
  have hX := isProbabilityDensity_convCounterSignal n
  have hZ := isProbabilityDensity_convCounterNoise
  rw [convCounterDensity_apply]
  refine ⟨integral_nonneg fun y ↦ mul_nonneg (hX.nonneg y) (hZ.nonneg _), ?_⟩
  calc ∫ y, convCounterSignal n y * convCounterNoise (x - y)
      ≤ ∫ y, convCounterSignal n y :=
        integral_mono (integrable_convCounterIntegrand n x) hX.integrable fun y ↦ by
          simpa using mul_le_mul_of_nonneg_left (convCounterNoise_mem_Icc _).2 (hX.nonneg y)
    _ = 1 := hX.integral_eq_one

/-- Each convolved density `convCounterDensity n` is a Lebesgue probability density on `ℝ`. -/
theorem isProbabilityDensity_convCounterDensity (n : ℕ) :
    IsProbabilityDensity (convCounterDensity n) := by
  have hX := isProbabilityDensity_convCounterSignal n
  have hZ := isProbabilityDensity_convCounterNoise
  have hX_ae : AEMeasurable (fun p : ℝ × ℝ ↦ convCounterSignal n p.2) (volume.prod volume) :=
    hX.integrable.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hZ_ae : AEMeasurable (fun p : ℝ × ℝ ↦ convCounterNoise (p.1 - p.2)) (volume.prod volume) :=
    hZ.integrable.aemeasurable.comp_quasiMeasurePreserving
      (MeasureTheory.quasiMeasurePreserving_sub (μ := volume) (ν := volume))
  have hprod_ae : AEMeasurable
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (convCounterSignal n p.2 * convCounterNoise (p.1 - p.2)))
      (volume.prod volume) :=
    (hX_ae.mul hZ_ae).ennreal_ofReal
  have hofReal : ∀ x, ENNReal.ofReal (convCounterDensity n x) =
      ∫⁻ y, ENNReal.ofReal (convCounterSignal n y * convCounterNoise (x - y)) := fun x ↦ by
    rw [convCounterDensity_apply]
    exact ofReal_integral_eq_lintegral_ofReal (integrable_convCounterIntegrand n x)
      (ae_of_all _ fun y ↦ mul_nonneg (hX.nonneg y) (hZ.nonneg _))
  have hnn : ∀ x, 0 ≤ convCounterDensity n x := fun x ↦ (convCounterDensity_mem_Icc n x).1
  have hmeas_enn : AEMeasurable (fun x ↦ ENNReal.ofReal (convCounterDensity n x)) volume :=
    hprod_ae.lintegral_prod_right'.congr (ae_of_all _ fun x ↦ (hofReal x).symm)
  have hmeas : AEStronglyMeasurable (convCounterDensity n) volume :=
    hmeas_enn.ennreal_toReal.aestronglyMeasurable.congr
      (ae_of_all _ fun x ↦ ENNReal.toReal_ofReal (hnn x))
  have hlint : ∫⁻ x, ENNReal.ofReal (convCounterDensity n x) = ENNReal.ofReal 1 := by
    calc ∫⁻ x, ENNReal.ofReal (convCounterDensity n x)
        = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (convCounterSignal n y * convCounterNoise (x - y)) := by
          simp_rw [hofReal]
      _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (convCounterSignal n y * convCounterNoise (x - y)) :=
          lintegral_lintegral_swap hprod_ae
      _ = ∫⁻ y, ENNReal.ofReal (convCounterSignal n y) *
            ∫⁻ x, ENNReal.ofReal (convCounterNoise (x - y)) := by
          refine lintegral_congr fun y ↦ ?_
          simp_rw [ENNReal.ofReal_mul (hX.nonneg y)]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ∫⁻ y, ENNReal.ofReal (convCounterSignal n y) * ENNReal.ofReal 1 := by
          refine lintegral_congr fun y ↦ ?_
          congr 1
          rw [MeasureTheory.lintegral_sub_right_eq_self
              (fun z ↦ ENNReal.ofReal (convCounterNoise z)) y,
            ← ofReal_integral_eq_lintegral_ofReal hZ.integrable (ae_of_all _ hZ.nonneg),
            hZ.integral_eq_one]
      _ = ENNReal.ofReal 1 := by
          simp only [ENNReal.ofReal_one, mul_one]
          rw [← ofReal_integral_eq_lintegral_ofReal hX.integrable (ae_of_all _ hX.nonneg),
            hX.integral_eq_one, ENNReal.ofReal_one]
  rw [isProbabilityDensity_iff]
  refine ⟨hnn, ⟨hmeas, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn), hlint]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hmeas, hlint,
      ENNReal.toReal_ofReal zero_le_one]

/-- Off the countable left-endpoint set `{10 k : k ∈ ℕ}`, `convCounterDensity n x` is eventually
equal to `convCounterNoise x`, hence `f_n → f_Z` almost everywhere. -/
theorem tendsto_ae_convCounterDensity :
    ∀ᵐ x ∂(volume : Measure ℝ),
      Tendsto (fun n ↦ convCounterDensity n x) atTop (𝓝 (convCounterNoise x)) := by
  have hnull : volume (Set.range fun k : ℕ ↦ (10 : ℝ) * k) = 0 :=
    (Set.countable_range _).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
  by_cases hmem : x ∈ convCounterSupport
  · obtain ⟨k, hk1, hk2⟩ := (mem_convCounterSupport x).mp hmem
    have hne : x ≠ 10 * (k : ℝ) := fun heq ↦ hx ⟨k, heq.symm⟩
    have hlt : 10 * (k : ℝ) < x := lt_of_le_of_ne hk1 hne.symm
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    dsimp only
    rw [convCounterDensity_apply, convCounterNoise_apply, Set.indicator_of_mem hmem]
    have hinv : ((n : ℝ) + 1)⁻¹ < x - 10 * (k : ℝ) := by
      calc ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
            inv_anti₀ (by positivity) (by gcongr)
        _ < x - 10 * (k : ℝ) := by simpa [one_div] using hN
    have heq : (fun y ↦ convCounterSignal n y * convCounterNoise (x - y)) =
        convCounterSignal n := by
      funext y
      by_cases hy : y ∈ Set.Icc (0 : ℝ) (((n : ℝ) + 1)⁻¹)
      · have hxy : x - y ∈ convCounterSupport :=
          (mem_convCounterSupport (x - y)).mpr ⟨k, by linarith [hy.2], by linarith [hy.1]⟩
        rw [convCounterNoise_apply, Set.indicator_of_mem hxy, mul_one]
      · rw [convCounterSignal_apply, Set.indicator_of_notMem hy, zero_mul]
    rw [heq, (isProbabilityDensity_convCounterSignal n).integral_eq_one]
  · rw [convCounterNoise_apply, Set.indicator_of_notMem hmem]
    by_cases hx0 : x < 0
    · refine tendsto_const_nhds.congr fun n ↦ ?_
      rw [convCounterDensity_apply]
      have hzero : (fun y ↦ convCounterSignal n y * convCounterNoise (x - y)) = fun _ ↦ 0 := by
        funext y
        by_cases hy : y ∈ Set.Icc (0 : ℝ) (((n : ℝ) + 1)⁻¹)
        · have hxy : x - y ∉ convCounterSupport := by
            rw [mem_convCounterSupport]
            rintro ⟨j, hj1, _⟩
            linarith [hy.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
          rw [convCounterNoise_apply, Set.indicator_of_notMem hxy, mul_zero]
        · rw [convCounterSignal_apply, Set.indicator_of_notMem hy, zero_mul]
      rw [hzero, integral_zero]
    · push Not at hx0
      set k : ℕ := Nat.floor (x / 10)
      have hk_le : 10 * (k : ℝ) ≤ x := by
        have := Nat.floor_le (div_nonneg hx0 (by norm_num : (0 : ℝ) ≤ 10))
        linarith
      have hk_lt : x < 10 * ((k : ℝ) + 1) := by
        have := Nat.lt_floor_add_one (x / 10)
        linarith
      have hgt : 10 * (k : ℝ) + convCounterWidth k < x := by
        by_contra hle
        push Not at hle
        exact hmem ((mem_convCounterSupport x).mpr ⟨k, hk_le, hle⟩)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
      dsimp only
      rw [convCounterDensity_apply]
      have hinv : ((n : ℝ) + 1)⁻¹ < x - (10 * (k : ℝ) + convCounterWidth k) := by
        calc ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
              inv_anti₀ (by positivity) (by gcongr)
          _ < x - (10 * (k : ℝ) + convCounterWidth k) := by simpa [one_div] using hN
      have hzero : (fun y ↦ convCounterSignal n y * convCounterNoise (x - y)) = fun _ ↦ 0 := by
        funext y
        by_cases hy : y ∈ Set.Icc (0 : ℝ) (((n : ℝ) + 1)⁻¹)
        · have hxy : x - y ∉ convCounterSupport := by
            rw [mem_convCounterSupport]
            rintro ⟨j, hj1, hj2⟩
            rcases lt_trichotomy j k with hlt | rfl | hgt'
            · have hstep : (j : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
              linarith [hy.2, convCounterWidth_le_one_third j, convCounterWidth_nonneg k]
            · linarith [hy.2]
            · have hstep : (k : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hgt'
              linarith [hy.1]
          rw [convCounterNoise_apply, Set.indicator_of_notMem hxy, mul_zero]
        · rw [convCounterSignal_apply, Set.indicator_of_notMem hy, zero_mul]
      rw [hzero, integral_zero]

end ConvolutionProperties

section EntropyDivergence

private lemma not_summable_one_div_mul_log :
    ¬ Summable (fun k : ℕ ↦ 1 / (((k : ℝ) + 4) * Real.log ((k : ℝ) + 4))) := by
  set f : ℕ → ℝ := fun k ↦ 1 / (((k : ℝ) + 4) * Real.log ((k : ℝ) + 4))
  have hf_nn : ∀ k, 0 ≤ f k := fun k ↦ by
    dsimp [f]
    exact div_nonneg zero_le_one (mul_nonneg (by positivity) (log_add_four_pos k).le)
  have hf_anti : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → f n ≤ f m := by
    intro m n _ hmn
    dsimp [f]
    have hmn' : (m : ℝ) + 4 ≤ (n : ℝ) + 4 := by gcongr
    refine one_div_le_one_div_of_le (mul_pos (by positivity) (log_add_four_pos m)) ?_
    exact mul_le_mul hmn' (Real.log_le_log (by positivity) hmn')
      (log_add_four_pos m).le (by positivity)
  rw [← summable_condensed_iff_of_nonneg hf_nn hf_anti]
  intro hcond
  have hlow : ∀ k : ℕ, 2 ≤ k →
      (1 / (2 * Real.log 2)) * (1 / ((k : ℝ) + 1)) ≤ (2 : ℝ) ^ k * f (2 ^ k) := by
    intro k hk
    dsimp [f]
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
      have : (2 : ℕ) ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      exact_mod_cast this
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hsum_le : ((2 ^ k : ℕ) : ℝ) + 4 ≤ (2 : ℝ) ^ (k + 1) := by
      push_cast
      rw [pow_succ']
      linarith
    have hlog_le : Real.log (((2 ^ k : ℕ) : ℝ) + 4) ≤ ((k : ℝ) + 1) * Real.log 2 := by
      calc Real.log (((2 ^ k : ℕ) : ℝ) + 4)
          ≤ Real.log ((2 : ℝ) ^ (k + 1)) := Real.log_le_log (by positivity) hsum_le
        _ = ((k + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (k + 1)
        _ = ((k : ℝ) + 1) * Real.log 2 := by push_cast; ring
    have hden_le : (((2 ^ k : ℕ) : ℝ) + 4) * Real.log (((2 ^ k : ℕ) : ℝ) + 4) ≤
        (2 * (2 : ℝ) ^ k) * (((k : ℝ) + 1) * Real.log 2) := by
      refine mul_le_mul ?_ hlog_le (log_add_four_pos _).le (by positivity)
      rw [← pow_succ']
      exact hsum_le
    have hdiv := div_le_div_of_nonneg_left hpow_pos.le
      (mul_pos (by positivity) (log_add_four_pos (2 ^ k))) hden_le
    have hlhs : (2 : ℝ) ^ k / (2 * (2 : ℝ) ^ k * (((k : ℝ) + 1) * Real.log 2)) =
        1 / (2 * Real.log 2) * (1 / ((k : ℝ) + 1)) := by
      field_simp
    rw [hlhs] at hdiv
    simpa [mul_one_div, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
  have hshift : Summable (fun k : ℕ ↦ (1 / (2 * Real.log 2)) * (1 / (((k + 2 : ℕ) : ℝ) + 1))) :=
    ((summable_nat_add_iff 2).mpr hcond).of_nonneg_of_le
      (fun k ↦ by positivity) (fun k ↦ hlow (k + 2) (Nat.le_add_left 2 k))
  have hharm : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 3 : ℕ) : ℝ)) := by
    have h := hshift.mul_left (2 * Real.log 2)
    refine h.congr fun k ↦ ?_
    have hne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    push_cast
    field_simp
    ring
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 3).mp hharm)

private lemma mem_convCounterSupport_near_block (m : ℕ) {z : ℝ}
    (hz1 : 10 * (m : ℝ) - 1 ≤ z) (hz2 : z ≤ 10 * (m : ℝ) + 1) :
    z ∈ convCounterSupport ↔ 10 * (m : ℝ) ≤ z ∧ z ≤ 10 * (m : ℝ) + convCounterWidth m := by
  rw [mem_convCounterSupport]
  refine ⟨?_, fun h ↦ ⟨m, h⟩⟩
  rintro ⟨j, hj1, hj2⟩
  rcases lt_trichotomy j m with hlt | rfl | hgt
  · have hstep : (j : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [convCounterWidth_le_one_third j]
  · exact ⟨hj1, hj2⟩
  · have hstep : (m : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith

private lemma convCounterDensity_eq_on_plateau (n m : ℕ) {x : ℝ}
    (hx1 : 10 * (m : ℝ) + convCounterWidth m ≤ x)
    (hx2 : x ≤ 10 * (m : ℝ) + ((n : ℝ) + 1)⁻¹) :
    convCounterDensity n x = ((n : ℝ) + 1) * convCounterWidth m := by
  rw [convCounterDensity_apply]
  set a : ℝ := x - 10 * (m : ℝ) - convCounterWidth m
  set b : ℝ := x - 10 * (m : ℝ)
  have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hfun : (fun y ↦ convCounterSignal n y * convCounterNoise (x - y)) =
      (Set.Icc a b).indicator (fun _ ↦ (n : ℝ) + 1) := by
    funext y
    by_cases hy : y ∈ Set.Icc a b
    · have hy_sig : y ∈ Set.Icc (0 : ℝ) (((n : ℝ) + 1)⁻¹) :=
        ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hxy : x - y ∈ convCounterSupport :=
        (mem_convCounterSupport (x - y)).mpr ⟨m, by linarith [hy.2], by linarith [hy.1]⟩
      rw [convCounterSignal_apply, Set.indicator_of_mem hy_sig, convCounterNoise_apply,
        Set.indicator_of_mem hxy, Set.indicator_of_mem hy, mul_one]
    · rw [Set.indicator_of_notMem hy]
      by_cases hy_sig : y ∈ Set.Icc (0 : ℝ) (((n : ℝ) + 1)⁻¹)
      · have hxy_not : x - y ∉ convCounterSupport := by
          rw [mem_convCounterSupport_near_block m
            (by linarith [hy_sig.2, hinv_le, convCounterWidth_nonneg m])
            (by linarith [hy_sig.1, hinv_le])]
          intro ⟨h1, h2⟩
          exact hy ⟨by linarith, by linarith⟩
        rw [convCounterNoise_apply, Set.indicator_of_notMem hxy_not, mul_zero]
      · rw [convCounterSignal_apply, Set.indicator_of_notMem hy_sig, zero_mul]
  rw [hfun, integral_indicator_const _ measurableSet_Icc, Measure.real, Real.volume_Icc]
  have hba : b - a = convCounterWidth m := by dsimp [a, b]; ring
  rw [hba, ENNReal.toReal_ofReal (convCounterWidth_nonneg m), smul_eq_mul, mul_comm]

private lemma neg_log_plateau_ge (n m : ℕ) (hm : (n + 1) ^ 2 ≤ m) :
    Real.log ((m : ℝ) + 4) / 4 ≤ -Real.log (((n : ℝ) + 1) * convCounterWidth m) := by
  have hm_sq : ((n : ℝ) + 1) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hw_pos : 0 < ((n : ℝ) + 1) * convCounterWidth m :=
    mul_pos (by positivity) (convCounterWidth_pos m)
  have hm4_pos : (0 : ℝ) < (m : ℝ) + 4 := by positivity
  have hpow4 : (((n : ℝ) + 1) * convCounterWidth m) ^ 4 ≤ 1 / ((m : ℝ) + 4) := by
    have h1 : ((n : ℝ) + 1) * convCounterWidth m ≤ ((n : ℝ) + 1) / ((m : ℝ) + 3) := by
      calc ((n : ℝ) + 1) * convCounterWidth m
          ≤ ((n : ℝ) + 1) * (1 / ((m : ℝ) + 3)) :=
            mul_le_mul_of_nonneg_left (convCounterWidth_le_one_div m) (by positivity)
        _ = ((n : ℝ) + 1) / ((m : ℝ) + 3) := by ring
    have h2 : (((n : ℝ) + 1) * convCounterWidth m) ^ 4 ≤
        (((n : ℝ) + 1) / ((m : ℝ) + 3)) ^ 4 :=
      pow_le_pow_left₀ hw_pos.le h1 4
    refine h2.trans ?_
    rw [div_pow, div_le_div_iff₀ (by positivity) hm4_pos, one_mul]
    have h4 : ((n : ℝ) + 1) ^ 4 ≤ (m : ℝ) ^ 2 := by
      have : (((n : ℝ) + 1) ^ 2) ^ 2 ≤ (m : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hm_sq 2
      linarith
    have hpoly : (m : ℝ) ^ 2 * ((m : ℝ) + 4) ≤ ((m : ℝ) + 3) ^ 4 := by
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith [sq_nonneg (m : ℝ), sq_nonneg ((m : ℝ) ^ 2)]
    exact (mul_le_mul_of_nonneg_right h4 hm4_pos.le).trans hpoly
  have hlog : Real.log ((((n : ℝ) + 1) * convCounterWidth m) ^ 4) ≤
      Real.log (1 / ((m : ℝ) + 4)) :=
    Real.log_le_log (pow_pos hw_pos 4) hpow4
  rw [Real.log_pow, one_div, Real.log_inv] at hlog
  push_cast at hlog
  linarith

/-- For every `n`, the negative entropy integrand `-(f_n log f_n)` has infinite `lintegral`. -/
theorem lintegral_neg_mul_log_convCounterDensity_eq_top (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal
      (-(convCounterDensity n x * Real.log (convCounterDensity n x))) = ∞ := by
  set N : ℕ := max ((n + 1) ^ 2) (2 * (n + 1))
  let J : ℕ → Set ℝ := fun k ↦
    Set.Icc (10 * ((k + N : ℕ) : ℝ) + convCounterWidth (k + N))
      (10 * ((k + N : ℕ) : ℝ) + ((n : ℝ) + 1)⁻¹)
  have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hdisj : Pairwise (Function.onFun Disjoint J) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hstep : ((i + N : ℕ) : ℝ) + 1 ≤ ((j + N : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.add_lt_add_right hlt N)
      linarith [hxi.2, hxj.1, hinv_le, convCounterWidth_nonneg (j + N)]
    · have hstep : ((j + N : ℕ) : ℝ) + 1 ≤ ((i + N : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.add_lt_add_right hlt N)
      linarith [hxj.2, hxi.1, hinv_le, convCounterWidth_nonneg (i + N)]
  have hterm : ∀ k : ℕ,
      ENNReal.ofReal
        ((Real.log 3 / 8) / ((((k + N : ℕ) : ℝ) + 4) * Real.log (((k + N : ℕ) : ℝ) + 4))) ≤
        ∫⁻ x in J k, ENNReal.ofReal
          (-(convCounterDensity n x * Real.log (convCounterDensity n x))) := by
    intro k
    set m : ℕ := k + N
    have hm_sq : (n + 1) ^ 2 ≤ m := le_trans (le_max_left _ _) (Nat.le_add_left N k)
    have hm_2 : 2 * (n + 1) ≤ m := le_trans (le_max_right _ _) (Nat.le_add_left N k)
    have hw_half : convCounterWidth m ≤ 1 / (2 * ((n : ℝ) + 1)) := by
      refine (convCounterWidth_le_one_div m).trans ?_
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hm2' : 2 * ((n : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast hm_2
      linarith
    have hlen : 1 / (2 * ((n : ℝ) + 1)) ≤ ((n : ℝ) + 1)⁻¹ - convCounterWidth m := by
      have : ((n : ℝ) + 1)⁻¹ - 1 / (2 * ((n : ℝ) + 1)) = 1 / (2 * ((n : ℝ) + 1)) := by
        field_simp
        ring
      linarith
    have hval_ge :
        ((n : ℝ) + 1) * convCounterWidth m * (Real.log ((m : ℝ) + 4) / 4) ≤
          -(((n : ℝ) + 1) * convCounterWidth m *
            Real.log (((n : ℝ) + 1) * convCounterWidth m)) := by
      have hlog := neg_log_plateau_ge n m hm_sq
      have hmul := mul_le_mul_of_nonneg_left hlog
        (mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity) (convCounterWidth_nonneg m))
      linarith
    have hpt : ∀ x ∈ J k,
        ENNReal.ofReal (((n : ℝ) + 1) * convCounterWidth m * (Real.log ((m : ℝ) + 4) / 4)) ≤
          ENNReal.ofReal
            (-(convCounterDensity n x * Real.log (convCounterDensity n x))) := by
      intro x hx
      rw [convCounterDensity_eq_on_plateau n m hx.1 hx.2]
      exact ENNReal.ofReal_le_ofReal hval_ge
    have hprod_ge :
        (Real.log 3 / 8) / (((m : ℝ) + 4) * Real.log ((m : ℝ) + 4)) ≤
          ((n : ℝ) + 1) * convCounterWidth m * (Real.log ((m : ℝ) + 4) / 4) *
            (((n : ℝ) + 1)⁻¹ - convCounterWidth m) := by
      have hlog_pos : 0 < Real.log ((m : ℝ) + 4) := log_add_four_pos m
      have hcoef_nn : 0 ≤ ((n : ℝ) + 1) * convCounterWidth m * (Real.log ((m : ℝ) + 4) / 4) :=
        mul_nonneg (mul_nonneg (by positivity) (convCounterWidth_nonneg m)) (by positivity)
      calc (Real.log 3 / 8) / (((m : ℝ) + 4) * Real.log ((m : ℝ) + 4))
          = (Real.log 3 / (((m : ℝ) + 4) * (Real.log ((m : ℝ) + 4)) ^ 2)) *
              (Real.log ((m : ℝ) + 4) / 8) := by
            field_simp
        _ ≤ convCounterWidth m * (Real.log ((m : ℝ) + 4) / 8) :=
            mul_le_mul_of_nonneg_right (convCounterWidth_lower m) (by positivity)
        _ = ((n : ℝ) + 1) * convCounterWidth m * (Real.log ((m : ℝ) + 4) / 4) *
              (1 / (2 * ((n : ℝ) + 1))) := by
            field_simp
            ring
        _ ≤ ((n : ℝ) + 1) * convCounterWidth m * (Real.log ((m : ℝ) + 4) / 4) *
              (((n : ℝ) + 1)⁻¹ - convCounterWidth m) :=
            mul_le_mul_of_nonneg_left hlen hcoef_nn
    calc ENNReal.ofReal ((Real.log 3 / 8) / (((m : ℝ) + 4) * Real.log ((m : ℝ) + 4)))
        ≤ ENNReal.ofReal (((n : ℝ) + 1) * convCounterWidth m * (Real.log ((m : ℝ) + 4) / 4) *
            (((n : ℝ) + 1)⁻¹ - convCounterWidth m)) := ENNReal.ofReal_le_ofReal hprod_ge
      _ = ENNReal.ofReal (((n : ℝ) + 1) * convCounterWidth m * (Real.log ((m : ℝ) + 4) / 4)) *
            volume (J k) := by
          rw [ENNReal.ofReal_mul (mul_nonneg
            (mul_nonneg (by positivity) (convCounterWidth_nonneg m))
            (div_nonneg (log_add_four_pos m).le (by norm_num))), Real.volume_Icc]
          congr 2
          ring
      _ = ∫⁻ _ in J k,
            ENNReal.ofReal (((n : ℝ) + 1) * convCounterWidth m *
              (Real.log ((m : ℝ) + 4) / 4)) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in J k, ENNReal.ofReal
            (-(convCounterDensity n x * Real.log (convCounterDensity n x))) :=
          setLIntegral_mono' measurableSet_Icc hpt
  have hsum_top :
      ∑' k : ℕ, ENNReal.ofReal
        ((Real.log 3 / 8) / ((((k + N : ℕ) : ℝ) + 4) * Real.log (((k + N : ℕ) : ℝ) + 4))) =
        ∞ := by
    refine not_summable_of_tsum_ofReal_eq_top (fun k ↦ by
      exact div_nonneg (div_nonneg log_three_pos.le (by norm_num))
        (mul_nonneg (by positivity) (log_add_four_pos _).le)) ?_
    intro hs
    have hs1 : Summable
        (fun k : ℕ ↦ 1 / ((((k + N : ℕ) : ℝ) + 4) * Real.log (((k + N : ℕ) : ℝ) + 4))) := by
      have h := hs.mul_left (Real.log 3 / 8)⁻¹
      refine h.congr fun k ↦ ?_
      have hne : Real.log 3 ≠ 0 := log_three_pos.ne'
      field_simp
    exact not_summable_one_div_mul_log ((summable_nat_add_iff N).mp hs1)
  refine eq_top_iff.mpr ?_
  calc ∞ = ∑' k : ℕ, ENNReal.ofReal
          ((Real.log 3 / 8) /
            ((((k + N : ℕ) : ℝ) + 4) * Real.log (((k + N : ℕ) : ℝ) + 4))) := hsum_top.symm
    _ ≤ ∑' k : ℕ, ∫⁻ x in J k, ENNReal.ofReal
          (-(convCounterDensity n x * Real.log (convCounterDensity n x))) :=
        tsum_le_tsum hterm
    _ = ∫⁻ x in ⋃ k, J k, ENNReal.ofReal
          (-(convCounterDensity n x * Real.log (convCounterDensity n x))) :=
        (lintegral_iUnion (fun _ ↦ measurableSet_Icc) hdisj _).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal
          (-(convCounterDensity n x * Real.log (convCounterDensity n x))) :=
        setLIntegral_le_lintegral _ _

/-- For every `n`, the entropy integrand `f_n log f_n` is not integrable. -/
theorem not_integrable_mul_log_convCounterDensity (n : ℕ) :
    ¬ Integrable (fun x ↦ convCounterDensity n x * Real.log (convCounterDensity n x)) volume := by
  intro hint
  have hneg : Integrable
      (fun x ↦ -(convCounterDensity n x * Real.log (convCounterDensity n x))) volume :=
    hint.neg
  have hnn : ∀ x, 0 ≤ -(convCounterDensity n x * Real.log (convCounterDensity n x)) := fun x ↦ by
    have ⟨h0, h1⟩ := convCounterDensity_mem_Icc n x
    rcases eq_or_lt_of_le h0 with hzero | hpos
    · simp [← hzero]
    · exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos h0 (Real.log_nonpos h0 h1))
  have hlt : ∫⁻ x, ENNReal.ofReal
      (-(convCounterDensity n x * Real.log (convCounterDensity n x))) < ∞ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)).mp hneg.2
  rw [lintegral_neg_mul_log_convCounterDensity_eq_top n] at hlt
  exact lt_irrefl ∞ hlt

/-- The entropy integrands `{f_n |log f_n|}` fail uniform integrability and tightness. -/
theorem not_isUIAndTight_convCounterDensity_entropy :
    ¬ IsUIAndTight
      (fun n x ↦ convCounterDensity n x * |Real.log (convCounterDensity n x)|) volume := by
  intro hUI
  have hmeas : ∀ n, AEStronglyMeasurable (convCounterDensity n) volume :=
    fun n ↦ (isProbabilityDensity_convCounterDensity n).integrable.aestronglyMeasurable
  have hUI_log := (isUIAndTight_mul_log_iff_mul_abs_log hmeas).mpr hUI
  have hint := ((uiAndTight_characterization _ _).mp hUI_log).1 0
  exact not_integrable_mul_log_convCounterDensity 0 hint

/-- **Counterexample to the unrepaired Table 2 convolution criterion**:
there exist Lebesgue probability densities `f_{X_n}` and `f_Z` on `ℝ` with `f_Z ≤ 1`,
`∫ ‖y‖^β f_{X_n}(y) ≤ 1` for every `β > 0` and `n`, and `H(f_Z) = 0`, such that the
convolutions `f_n = f_{X_n} * f_Z` satisfy `0 ≤ f_n ≤ 1`, `f_n → f_Z` almost everywhere,
`‖f_n - f_Z‖₁ → 0`, and `f_n → f_Z` in measure, yet for every `n` the entropy integral diverges
(`∫⁻ -(f_n log f_n) = ∞`), `f_n log f_n` is not integrable, and `{f_n |log f_n|}` fails `UI&T`. -/
theorem convolution_without_noise_moment_counterexample :
    ∃ (f_X : ℕ → ℝ → ℝ) (f_Z : ℝ → ℝ) (f_seq : ℕ → ℝ → ℝ),
      (∀ n, IsProbabilityDensity (f_X n)) ∧
      IsProbabilityDensity f_Z ∧
      (∀ n x, f_seq n x = ∫ y, f_X n y * f_Z (x - y)) ∧
      (∀ n, IsProbabilityDensity (f_seq n)) ∧
      (∀ z, f_Z z ≤ 1) ∧
      (∀ β : ℝ, 0 < β → (∀ n, Integrable (fun y ↦ ‖y‖ ^ β * f_X n y) volume) ∧
        (∀ n, ∫ y, ‖y‖ ^ β * f_X n y ≤ 1)) ∧
      Integrable (fun x ↦ f_Z x * Real.log (f_Z x)) volume ∧
      shannonDiffEntropy f_Z = 0 ∧
      (∀ᵐ x ∂(volume : Measure ℝ), Tendsto (fun n ↦ f_seq n x) atTop (𝓝 (f_Z x))) ∧
      Tendsto (fun n ↦ ∫ x, ‖f_seq n x - f_Z x‖) atTop (𝓝 0) ∧
      TendstoInMeasure volume f_seq atTop f_Z ∧
      (∀ n x, 0 ≤ f_seq n x ∧ f_seq n x ≤ 1) ∧
      (∀ n, ∫⁻ x, ENNReal.ofReal (-(f_seq n x * Real.log (f_seq n x))) = ∞) ∧
      (∀ n, ¬ Integrable (fun x ↦ f_seq n x * Real.log (f_seq n x)) volume) ∧
      ¬ IsUIAndTight (fun n x ↦ f_seq n x * |Real.log (f_seq n x)|) volume := by
  have hconv_l1_meas := tendstoInMeasure_of_tendsto_ae_pdf
    isProbabilityDensity_convCounterDensity isProbabilityDensity_convCounterNoise
    tendsto_ae_convCounterDensity
  refine ⟨convCounterSignal, convCounterNoise, convCounterDensity,
    isProbabilityDensity_convCounterSignal,
    isProbabilityDensity_convCounterNoise,
    convCounterDensity_apply,
    isProbabilityDensity_convCounterDensity,
    fun z ↦ (convCounterNoise_mem_Icc z).2,
    fun β hβ ↦ ⟨fun n ↦ (convCounterSignal_rpow_moment (β := β) hβ n).1,
      fun n ↦ (convCounterSignal_rpow_moment (β := β) hβ n).2⟩,
    integrable_convCounterNoise_mul_log,
    shannonDiffEntropy_convCounterNoise,
    tendsto_ae_convCounterDensity,
    hconv_l1_meas.1,
    hconv_l1_meas.2,
    convCounterDensity_mem_Icc,
    lintegral_neg_mul_log_convCounterDensity_eq_top,
    not_integrable_mul_log_convCounterDensity,
    not_isUIAndTight_convCounterDensity_entropy⟩

end EntropyDivergence

end Papers.arxiv_2602_13493
